"""No Rust test passes because a variable is unset.

A test that reads an environment variable and returns when it is not there is
green in every run that does not set it, so it looks like coverage and checks
nothing. Such a test says so with `#[ignore = "why, and which variable"]`: it
is then listed as skipped, and the job that sets the variable runs it with
`--ignored` (`--run-ignored` under nextest). And an ignored test that no job
runs checks nothing either: each is run by a workflow or a script, or listed in
`BY_HAND` with why.

Flagged: a `#[test]` function, ignored or not, which, when a variable is
unset, returns successfully from a branch that asserts and panics nothing
(`let ... else`, `if`, `match`), whether it reads the variable itself,
through a local, or through a helper of the same file that answers an
`Option`, a `Result` or a `bool`.

Accepted: the child process of a test that runs itself again. Its file starts
`current_exe` with that variable set and names the child's test function, so
the parent is what checks.

Not seen: a helper in another file, and a test whose whole body sits inside
`if the variable is set`. The snapshot cases on a generated corpus are of the
first kind (`check_generated` in `crates/opentide-cli/tests/common/snapshot.rs`):
CI sets `OPENTIDE_SNAPSHOT_REQUIRE_GENERATED`, which fails them without it.
"""

from __future__ import annotations

import re
from functools import cache
from itertools import pairwise
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
#: Where the workspace's Rust tests are.
SOURCES = ("crates", "xtask", "bindings")

#: The ignored tests no job runs, and why each is run by hand.
BY_HAND = {
    "crates/opentide-connectors/src/reply.rs": {
        "throughput": "a measurement, run in release",
    },
    "crates/opentide-connectors/tests/live.rs": dict.fromkeys(
        (
            "live_microsoft_defender_deploy_validate_query_disable",
            "live_elastic_deploy_validate_query_disable",
            "live_sentinel_one_deploy_validate_query_disable",
            "live_splunk_deploy_validate_query_delete",
            "live_carbon_black_deploy_validate_query_retire",
            "live_sentinel_deploy_validate_query_delete",
        ),
        "writes to a private test tenant",
    ),
    **{
        f"crates/opentide-fuzz/src/{path}.rs": {"regenerate_seeds": "writes the committed seeds"}
        for path in (
            "generate/query/elastic",
            "generate/query/mod",
            "generate/query/validity",
        )
    },
    "crates/opentide-fuzz/src/generate/query/rule_validity.rs": {
        "regenerate_seeds": "writes the committed seeds",
        "why_draws_are_not_clean": "prints a histogram for whoever tunes the generator",
    },
    "crates/opentide-fuzz/src/targets/tide/workspace.rs": {
        "write_seeds": "writes the committed seeds",
    },
    "crates/opentide-fuzz/tests/budgets.rs": {
        "print_sweep": "prints a sweep to set the budgets from",
    },
    "crates/opentide-fuzz/tests/bug_history.rs": {
        "the_engine_finds_2272_on_kql_within_the_limit": (
            "minutes of engine build; the weekly history jobs hunt the same bug "
            "(scripts/ci/fuzz_history.py)"
        ),
    },
    "crates/opentide-parse/tests/token_cache.rs": {
        "regenerate_colliding_names": "a long search that regenerates test data",
    },
    "crates/opentide-datadog/tests/tenant_rules.rs": {
        "tenant_rules_get_no_error": "reads a dump of a private tenant's proprietary rules",
    },
}

#: Comments and literals, whose braces and words are not code.
NOT_CODE = re.compile(
    r"""//[^\n]* | /\*.*?\*/
    | (?<![A-Za-z0-9_])[bc]?r(?P<hashes>\#*)".*?"(?P=hashes)
    | "(?:\\.|[^"\\])*"
    | '(?:\\[^'\n]+|[^'\\\n])'""",
    re.DOTALL | re.VERBOSE,
)
#: A function with its attributes.
FUNCTION = re.compile(
    r"(?P<attributes>(?:\#\[(?:[^\[\]]|\[[^\[\]]*\])*\]\s*)*)"
    r"(?:\bpub(?:\([^)]*\))?\s+)?(?:\basync\s+)?\bfn\s+(?P<name>\$?\w+)"
    r"(?P<signature>[^{;]*)\{"
)
TEST = re.compile(r"#\[\s*(?:\w+::)*(?:test|rstest|test_case)\s*[\]\(]")
#: Any `#[ignore]`, with a reason or without.
ANY_IGNORE = re.compile(r"#\[\s*ignore\b")
#: A `cargo` test command that runs ignored tests, up to the flag that says so.
RUNS_IGNORED = re.compile(
    r"\bcargo (?:test|nextest run)(?P<arguments>(?: (?!cargo )\S+){0,30}?)"
    r" (?:-- (?:\S+ )*?)?(?:--ignored|--include-ignored|--run-ignored)\b"
)
#: The options of cargo whose value is the next word.
VALUED = {"-p", "--package", "--test", "--features", "--profile", "--target", "-j", "-E"}
ENV_READ = r"\b(?:env::var(?:_os)?|var_os)\s*\("
LET_ELSE = re.compile(r"\blet\s+(?:Ok|Some)\s*\([^=;]*=(?P<value>[^;]*?)\belse\s*\{")
IF = re.compile(r"\bif\s+(?P<condition>[^{};]+)\{")
MATCH = re.compile(r"\bmatch\s+(?P<value>[^{};]+)\{")
UNSET_ARM = re.compile(r"(?:\bErr\s*\([^)]*\)|\bNone|\b_)\s*=>\s*")
#: A return that passes the test: bare, or `Ok`.
PASSES = re.compile(r"\breturn\b(?:\s*(?=[;,}]|$)|\s+Ok\b)")
CHECKS = re.compile(r"\b(?:assert\w*|panic|unreachable|todo|unimplemented)!")
#: A read that has a value whatever the environment, or that failed the test.
SETTLED = re.compile(r"\.(?:unwrap|expect)\w*\s*\(")
UNSET = re.compile(r"\.is_err\(\)|\.is_none\(\)|\.is_empty\(\)|!=|==\s*(?:None|Err)\b")


@cache
def code_of(source: str) -> str:
    """*source* with comments and the insides of literals blanked, offsets kept."""

    def blank(found: re.Match[str]) -> str:
        text = found.group()
        if text.startswith("/"):
            return re.sub(r"[^\n]", " ", text)
        quote = "'" if text.startswith("'") else '"'
        first, last = text.index(quote) + 1, text.rindex(quote)
        return text[:first] + re.sub(r"[^\n]", " ", text[first:last]) + text[last:]

    return NOT_CODE.sub(blank, source)


def block(code: str, opening: int) -> str:
    """What the brace at *opening* encloses."""
    depth = 0
    for at in range(opening, len(code)):
        depth += {"{": 1, "}": -1}.get(code[at], 0)
        if depth == 0:
            return code[opening + 1 : at]
    return code[opening + 1 :]


def unset_branches(body: str, reads: str) -> list[tuple[str, str]]:
    """The `(expression read, block)` of each branch *body* takes on an unset variable."""
    # Each local that holds a read, with the expression it holds.
    held: dict[str, str] = {
        name: value.strip()
        for name, value in re.findall(r"\blet\s+(?:mut\s+)?(\w+)[^=;]*=([^;{]*);", body)
        if re.search(reads, value)
    }
    open_names = [name for name, value in held.items() if not SETTLED.search(value)]
    if open_names:
        reads = rf"{reads}|\b(?:{'|'.join(open_names)})\b"
    found: list[tuple[str, str]] = []
    for at in LET_ELSE.finditer(body):
        if re.search(r"\b(?:if|while)\s+$", body[: at.start()]):
            continue
        if re.search(reads, at["value"]):
            found.append((at["value"], block(body, at.end() - 1)))
    for at in IF.finditer(body):
        condition = re.sub(
            r"\b\w+\b", lambda word: held.get(word.group(), word.group()), at["condition"].strip()
        )
        if not re.search(reads, condition):
            continue
        if condition.startswith("let "):
            unset = re.match(r"let\s+(?:Err|None)\b", condition) is not None
        else:
            unset = (UNSET.search(condition) is not None) != condition.startswith("!")
        taken = block(body, at.end() - 1)
        if not unset:
            # The variable is there: what runs without it is the `else`.
            after = body[at.end() + len(taken) + 1 :]
            otherwise = re.match(r"\s*else\s*\{", after)
            if otherwise is None:
                continue
            taken = block(after, otherwise.end() - 1)
        found.append((condition, taken))
    for at in MATCH.finditer(body):
        if not re.search(reads, at["value"]):
            continue
        arms = block(body, at.end() - 1)
        for arm in UNSET_ARM.finditer(arms):
            rest = arms[arm.end() :]
            taken = block(rest, 0) if rest.startswith("{") else rest.split(",")[0]
            found.append((at["value"], taken))
    return found


def is_child(source: str, code: str, name: str, read: str, body_at: int) -> bool:
    """Whether the test *name* is what its file runs again with the variable set."""
    call = re.search(rf"(?:{ENV_READ})", read)
    if call is None or "current_exe" not in code:
        return False
    # The argument as written, from the source: the code's literals are blank.
    start = code.index(read, body_at) + call.end()
    variable = source[start : source.index(")", start)].strip()
    sets = re.search(rf"\.env\(\s*{re.escape(variable)}\s*,", source)
    named = re.search(rf'"(?:\w+::)*{re.escape(name)}"', source)
    return sets is not None and named is not None


def skips(source: str) -> list[tuple[int, str]]:
    """The `(line, name)` of each test of *source* that passes on an unset variable."""
    code = code_of(source)
    functions = list(FUNCTION.finditer(code))
    helpers = [
        function["name"].lstrip("$")
        for function in functions
        if not TEST.search(function["attributes"])
        and re.search(r"->\s*(?:\w+::)*(?:Option|Result|bool)\b", function["signature"])
        and re.search(ENV_READ, block(code, function.end() - 1))
    ]
    reads = ENV_READ
    if helpers:
        reads = rf"{ENV_READ}|(?<![.:\w])(?:{'|'.join(helpers)})\s*\("
    found: list[tuple[int, str]] = []
    for function in functions:
        attributes = function["attributes"]
        if not TEST.search(attributes):
            continue
        name = function["name"]
        for read, taken in unset_branches(block(code, function.end() - 1), reads):
            if not PASSES.search(taken) or CHECKS.search(taken):
                continue
            if is_child(source, code, name, read, function.end()):
                continue
            found.append((code.count("\n", 0, function.start("name")) + 1, name))
            break
    return found


def rust_sources() -> list[Path]:
    return [
        path
        for top in SOURCES
        for path in sorted((ROOT / top).rglob("*.rs"))
        if not {"target", "node_modules"} & set(path.relative_to(ROOT).parts)
    ]


def ignored(source: str) -> list[str]:
    """The name of each ignored test of *source*."""
    return [
        function["name"]
        for function in FUNCTION.finditer(code_of(source))
        if TEST.search(function["attributes"]) and ANY_IGNORE.search(function["attributes"])
    ]


def ignored_runs(script: str, *, python: bool = False) -> list[tuple[str, str | None]]:
    """The `(package, test target or None)` of each command of *script* that runs ignored tests."""
    text = re.sub(r"(?m)^\s*#.*$", "", script).replace("\\\n", " ")
    if python:
        # A command is a list of strings, over as many lines as it takes.
        text = " ".join(re.sub(r"""["',*()\[\]]""", " ", text).split())
    found = []
    for line in text.splitlines():
        for command in RUNS_IGNORED.finditer(" ".join(line.split())):
            arguments = command["arguments"].replace("--package=", "-p ").split()
            options = dict(pairwise(arguments))
            package = options.get("-p") or options.get("--package")
            # A bare word is a filter by test name: which tests it runs is not known here.
            valued = {i + 1 for i, a in enumerate(arguments) if a in VALUED}
            filtered = any(
                not a.startswith("-") and i not in valued for i, a in enumerate(arguments)
            )
            if package and not filtered:
                found.append((package, options.get("--test")))
    return found


def run_by_jobs() -> list[tuple[str, str | None]]:
    scripts = [*(ROOT / ".github" / "workflows").glob("*.yml"), *(ROOT / "scripts").rglob("*")]
    return [
        run
        for path in scripts
        if path.suffix in {".yml", ".sh", ".py"}
        for run in ignored_runs(path.read_text(encoding="utf-8"), python=path.suffix == ".py")
    ]


def is_run(path: str, runs: list[tuple[str, str | None]]) -> bool:
    """Whether a job runs the ignored tests of *path* (`crates/<package>/...`)."""
    parts = path.split("/")
    # A test target is `tests/<target>.rs`, or the folder `tests/<target>/` around its `main.rs`.
    return any(
        parts[1] == package
        and (
            target is None
            or parts[2:] == ["tests", f"{target}.rs"]
            or (len(parts) > 4 and parts[2:4] == ["tests", target])
        )
        for package, target in runs
    )


def test_a_test_target_is_a_file_or_a_folder() -> None:
    runs = [("a", "b")]
    assert is_run("crates/a/tests/b.rs", runs) and is_run("crates/a/tests/b/eql.rs", runs)
    assert not is_run("crates/a/tests/c/eql.rs", runs) and not is_run("crates/a/src/b.rs", runs)


def test_every_ignored_rust_test_is_run_by_a_job_or_listed() -> None:
    runs = run_by_jobs()
    found = {
        path.relative_to(ROOT).as_posix(): ignored(path.read_text(encoding="utf-8"))
        for path in rust_sources()
    }
    unrun = [
        f"{path}: {name}"
        for path, names in found.items()
        for name in names
        if not is_run(path, runs) and name not in BY_HAND.get(path, {})
    ]
    assert unrun == [], (
        "no workflow or script runs these ignored tests with --ignored; run each in a job, or "
        "list it in BY_HAND with why:\n" + "\n".join(unrun)
    )
    gone = [
        f"{path}: {name}"
        for path, names in BY_HAND.items()
        for name in names
        if name not in found.get(path, [])
    ]
    assert gone == [], "BY_HAND lists tests that are not there:\n" + "\n".join(gone)


@pytest.mark.parametrize(
    ("script", "python", "runs"),
    [
        ("run: cargo test --locked -p a --test b -- --ignored --nocapture", False, [("a", "b")]),
        ("cargo test -p a \\\n  -- --ignored", False, [("a", None)]),
        ("cargo nextest run -p a --run-ignored all", False, [("a", None)]),
        (
            '[*("cargo", "test", "-p", "a"),\n *("--test", "b", "--", "--ignored")]',
            True,
            [("a", "b")],
        ),
        ("# cargo test -p a -- --ignored", False, []),
        ("cargo test -p a --test b\ncargo test -p c -- --ignored", False, [("c", None)]),
    ],
)
def test_the_guard_reads_the_commands_that_run_ignored_tests(
    script: str, python: bool, runs: list[tuple[str, str | None]]
) -> None:
    assert ignored_runs(script, python=python) == runs


def test_the_guard_matches_a_run_to_its_files() -> None:
    assert is_run("crates/a/tests/b.rs", [("a", "b")])
    assert is_run("crates/a/src/lib.rs", [("a", None)])
    assert not is_run("crates/a/tests/c.rs", [("a", "b")])
    assert not is_run("crates/c/tests/b.rs", [("a", "b")])


def test_no_rust_test_passes_because_a_variable_is_unset() -> None:
    offenders = [
        f"{path.relative_to(ROOT).as_posix()}:{line} {name}"
        for path in rust_sources()
        for line, name in skips(path.read_text(encoding="utf-8"))
    ]
    assert offenders == [], (
        'these tests pass without checking when a variable is unset; mark each `#[ignore = "why, '
        'and which variable"]` and run it with --ignored where the variable is set:\n'
        + "\n".join(offenders)
    )


def a_test(body: str, attributes: str = "#[test]") -> str:
    return f"{attributes}\nfn t() {{\n{body}\n    assert!(checked());\n}}\n"


SKIPPING = {
    "let-else on var": 'let Ok(x) = std::env::var("X") else { return; };',
    "let-else on var_os": 'let Some(x) = std::env::var_os("X") else { return };',
    "if is_err": 'if env::var("X").is_err() { return; }',
    "if not ok": 'if !env::var("X").is_ok() { eprintln!("skipped {}"); return; }',
    "if another value": 'if env::var("X").as_deref() != Ok("1") { return; }',
    "if let Err": 'if let Err(_) = env::var("X") { return; }',
    "match": 'let x = match env::var("X") { Ok(x) => x, Err(_) => return, };',
    "through a local": 'let x = std::env::var_os("X");\n let Some(x) = x else { return };',
    "through a local bool": 'let off = env::var_os("X").is_none();\n if off { return; }',
    "an empty default": 'let x = env::var("X").unwrap_or_default(); if x.is_empty() { return; }',
    "the else of an if let": 'if let Ok(x) = env::var("X") { run(x); } else { return; }',
    "the else of an if": 'if env::var("X").is_ok() { run(); } else { return; }',
    "after a cleanup": 'let Ok(x) = env::var("X") else { clean().unwrap(); return; };',
    "a test that answers a Result": 'let Ok(x) = env::var("X") else { return Ok(()); };',
}


@pytest.mark.parametrize("body", SKIPPING.values(), ids=SKIPPING.keys())
def test_the_guard_catches_a_return_on_an_unset_variable(body: str) -> None:
    assert skips(a_test(body)) == [(2, "t")]


@pytest.mark.parametrize("attributes", ["#[tokio::test]", "#[test]\n#[ignore]"])
def test_the_guard_reads_other_test_attributes(attributes: str) -> None:
    source = a_test('let Ok(x) = env::var("X") else { return; };', attributes)
    assert [name for _, name in skips(source)] == ["t"]


def test_the_guard_follows_a_helper_of_the_file() -> None:
    helper = 'fn tenant() -> Option<String> {\n    std::env::var("X").ok()\n}\n'
    source = helper + a_test("let Some(x) = tenant() else { return };")
    assert skips(source) == [(5, "t")]
    assert skips(helper + a_test("if tenant().is_none() { return; }")) == [(5, "t")]


HARMLESS = {
    "a default": 'let x = env::var("X").unwrap_or_else(|_| "1".to_owned());',
    "a set variable returns": 'if env::var_os("X").is_some() { return; }',
    "a value read before": 'let h = env::var("H").unwrap(); let Some(x) = f(&h) else { return };',
    "an unset one fails": 'let Ok(x) = env::var("X") else { panic!("set X") };',
    "an error return": 'let Ok(x) = env::var("X") else { return Err("set X".into()) };',
    "a check before the return": 'if env::var_os("X").is_none() { assert!(run()); return; }',
    "extra output": 'if let Some(dir) = env::var_os("X") { write(dir); }',
    "another value returns": 'let Some(x) = find("X") else { return };',
    "a comment": '// let Ok(x) = env::var("X") else { return; };',
    "a string": 'let s = r#"if env::var("X").is_err() { return; }"#;',
}


@pytest.mark.parametrize("body", HARMLESS.values(), ids=HARMLESS.keys())
def test_the_guard_leaves_other_uses_alone(body: str) -> None:
    assert skips(a_test(body)) == []


def test_the_guard_reads_an_ignored_test_too() -> None:
    source = a_test(
        'let Ok(x) = env::var("X") else { return; };',
        '#[test]\n#[ignore = "needs a checkout (X)"]',
    )
    assert [name for _, name in skips(source)] == ["t"]
    assert ignored(source) == ["t"]


CHILD = """
#[test]
fn child() {
    if std::env::var_os(CHILD).is_none() {
        return;
    }
    work();
}
"""
PARENT = """
fn parent() {
    Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "tests::child"])
        .env(CHILD, "1");
}
"""


def test_the_guard_accepts_the_child_of_a_test_that_runs_itself() -> None:
    assert skips(CHILD + PARENT) == []
    # Each part of the rule is needed: the binary, the variable set, the name.
    for broken in (
        PARENT.replace("current_exe", "current_dir"),
        PARENT.replace(".env(CHILD", ".env(OTHER"),
        PARENT.replace("tests::child", "tests::other"),
    ):
        assert skips(CHILD + broken) == [(3, "child")], broken


def test_a_command_with_a_test_name_is_not_a_run_of_the_whole_package() -> None:
    assert ignored_runs("cargo test -p a one_test -- --ignored") == []
    assert ignored_runs("cargo test --package=a --test b -- --ignored") == [("a", "b")]
