"""scripts/ci/nightly_mutants.py: the nightly's mutation testing of each night's new code.

The plan diffs from the commit the last night tested; the report files an issue
per pull request for survivors nobody reported, never for code the Linux test
build leaves out. gh is a fake that answers from a table; git runs in a
repository of the test's own.
"""

from __future__ import annotations

import argparse
import fnmatch
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tomllib
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "nightly_mutants", ROOT / "scripts" / "ci" / "nightly_mutants.py"
)
assert _SPEC is not None and _SPEC.loader is not None
nm: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("nightly_mutants", nm)
_SPEC.loader.exec_module(nm)

_GIT_ENV = {
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_AUTHOR_NAME": "t",
    "GIT_AUTHOR_EMAIL": "t@example.invalid",
    "GIT_COMMITTER_NAME": "t",
    "GIT_COMMITTER_EMAIL": "t@example.invalid",
}


def git_in(repo: Path) -> Callable[..., str]:
    def git(*argv: str) -> str:
        return subprocess.run(
            list(argv),
            cwd=repo,
            env={**os.environ, **_GIT_ENV},
            check=True,
            capture_output=True,
            text=True,
        ).stdout

    return git


def commit(repo: Path, files: dict[str, str], message: str, when: int) -> str:
    git = git_in(repo)
    for name, text in files.items():
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_text(text, encoding="utf-8")
    git("git", "add", "-A")
    stamp = f"@{when} +0000"
    subprocess.run(
        ["git", "commit", "-q", "--allow-empty", "-m", message],
        cwd=repo,
        env={**os.environ, **_GIT_ENV, "GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp},
        check=True,
    )
    return git("git", "rev-parse", "HEAD").strip()


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    path = tmp_path / "repo"
    path.mkdir()
    git_in(path)("git", "init", "-q", "-b", "development")
    return path


def entry(file: str, line: int, description: str, *, package: str = "p", fn: str = "f") -> dict:
    """One mutant as cargo-mutants' mutants.json writes it."""
    return {
        "name": f"{file}:{line}:9: {description}",
        "package": package,
        "file": file,
        "function": {"function_name": fn, "span": {"start": {"line": line - 1}}},
        "span": {"start": {"line": line, "column": 9}, "end": {"line": line, "column": 20}},
        "diff": f"--- {file}\n+++ {description}\n-a\n+b\n",
    }


# --- Keys ----------------------------------------------------------------------


def test_the_repositorys_gates_are_mutated_and_its_other_tools_named_one_by_one() -> None:
    """A gate too weak to fail passes: only a surviving mutant says so."""
    settings = tomllib.loads((nm.ROOT / ".cargo" / "mutants.toml").read_text(encoding="utf-8"))
    excluded = [glob for glob in settings["exclude_globs"] if glob.startswith("xtask/")]
    files = {file.relative_to(nm.ROOT).as_posix() for file in nm.ROOT.glob("xtask/**/*.rs")}
    for glob in excluded:
        assert fnmatch.filter(files, glob), f"{glob} names no file"
    mutated = {file for file in files if not any(fnmatch.fnmatch(file, g) for g in excluded)}
    for gate in (
        "bench/check", "bench/growth", "cassettes", "coverage", "coverage/fuzz", "fuzz_floors",
        "languages", "layers", "spec_fields", "throughput", "toml_values", "vocab/sync",
    ):  # fmt: skip
        assert f"xtask/src/{gate}.rs" in mutated, gate
    for gate in ("compare", "pin", "scope", "timings", "unsafe_gate"):
        assert f"xtask/verus/src/{gate}.rs" in mutated, gate


def test_a_key_holds_across_line_moves_and_tells_twins_apart() -> None:
    before = [nm.Mutant.from_json(entry("src/a.rs", 10, "replace == with != in f"))]
    after = [nm.Mutant.from_json(entry("src/a.rs", 42, "replace == with != in f"))]
    assert list(nm.keys(before).values()) == list(nm.keys(after).values())
    twins = [
        nm.Mutant.from_json(entry("src/a.rs", 12, "replace == with != in f")),
        nm.Mutant.from_json(entry("src/a.rs", 10, "replace == with != in f")),
    ]
    found = nm.keys(twins)
    assert len(set(found.values())) == 2
    other = [nm.Mutant.from_json(entry("src/b.rs", 10, "replace == with != in f"))]
    assert set(nm.keys(other).values()).isdisjoint(found.values())


def test_a_twins_key_does_not_depend_on_which_lines_the_night_changed(tmp_path: Path) -> None:
    """The keys count over every mutant of the file, not the night's: the twin on line 20
    keeps its key whether or not the night's diff also holds the one on line 10."""
    first = entry("src/a.rs", 10, "replace == with != in f")
    second = entry("src/a.rs", 20, "replace == with != in f")

    def cargo(*argv: str, cwd: Path | None = None) -> str:
        assert argv[:4] == ("cargo", "mutants", "--list", "--json") and "-f" in argv
        return json.dumps([first, second, entry("src/a.rs", 30, "replace f -> u8 with 0")])

    alone = nm.file_keys([nm.Mutant.from_json(second)], tmp_path, cargo)
    both = nm.file_keys([nm.Mutant.from_json(e) for e in (first, second)], tmp_path, cargo)
    assert alone[second["name"]] == both[second["name"]] != both[first["name"]]


def test_a_mutant_name_without_a_location_is_refused() -> None:
    with pytest.raises(ValueError, match="not a mutant name"):
        nm.Mutant.from_json({"name": "replace x with y"})


# --- cfg ------------------------------------------------------------------------


@pytest.mark.parametrize(
    ("predicate", "features", "holds"),
    [
        ("unix", set(), True),
        ("windows", set(), False),
        ("not(windows)", set(), True),
        ('target_os = "linux"', set(), True),
        ('target_os = "macos"', set(), False),
        ('all(unix, not(target_os = "macos"))', set(), True),
        ('any(windows, target_family = "wasm")', set(), False),
        # cargo-mutants runs the unit tests: code only they compile is tested.
        ("test", set(), True),
        ("all(test, unix)", set(), True),
        ('any(target_os = "wasi", test)', set(), True),
        ("not(test)", set(), False),
        ('target_vendor = "unknown"', set(), True),
        ('feature = "stubs"', set(), False),
        ('feature = "stubs"', {"stubs"}, True),
        ('not(feature = "stubs")', set(), True),
        ("coverage", set(), False),
        ("any(coverage, windows)", set(), False),
        ('all(target_family = "wasm", target_os = "unknown")', set(), False),
    ],
)
def test_a_cfg_is_read_as_the_linux_runner_builds(
    predicate: str, features: set[str], holds: bool
) -> None:
    assert nm.evaluate_cfg(predicate, features) is holds


SOURCE = """\
use std::fmt;

#[cfg(windows)]
fn on_windows(a: u8, b: u8) -> u8 {
    if a == b { '{' as u8 } else { b'}' }
}

#[cfg(not(windows))]
fn on_unix() -> bool {
    true
}

struct S {
    #[cfg(windows)]
    handle: Vec<(u8, u8)>,
    kept: bool,
}

#[cfg(feature = "stubs")]
/// A doc comment between the attribute and the item.
#[inline]
fn generic<A, B>(a: A, b: B) -> (A, B) {
    let s = "} not the end {";
    (a, b)
}

fn after() -> u8 {
    // #[cfg(windows)] in a comment is no attribute
    1
}
"""


def test_the_lines_a_false_cfg_leaves_out() -> None:
    ranges = nm.gated_lines(SOURCE, set())
    lines = SOURCE.splitlines()

    def gated(text: str) -> bool:
        number = next(i for i, line in enumerate(lines, 1) if text in line)
        return any(start <= number <= end for start, end in ranges)

    assert gated("if a == b")  # the body of a windows function, past '{' and b'}'
    assert not gated("true")  # not(windows) holds
    assert gated("handle: Vec")  # a field ends at its comma
    assert not gated("kept: bool")
    assert gated("let s =") and gated("    (a, b)")  # generics' commas do not end it
    assert not gated("    1")  # after the string with braces; the comment is no attribute
    assert nm.gated_lines(SOURCE, {"stubs"}) == ranges[:2]


def test_a_file_under_a_false_cfg_is_left_out_whole() -> None:
    source = "//! Windows only.\n#![cfg(windows)]\n\nfn f() {}\n"
    assert nm.gated_lines(source, set()) == [(1, 4)]
    assert nm.gated_lines(source.replace("windows", "unix"), set()) == []


def test_an_inner_cfg_of_an_inline_module_does_not_gate_the_file() -> None:
    source = "fn kept() -> u8 {\n    1\n}\n\nmod win {\n    #![cfg(windows)]\n    fn w() {}\n}\n"
    assert nm.gated_lines(source, set()) == []


def test_a_statement_under_a_cfg_ends_at_its_semicolon() -> None:
    source = (
        "fn f(c: bool) -> u8 {\n    #[cfg(windows)]\n    let a = if c {\n        1\n"
        "    } else {\n        2\n    };\n    3\n}\n"
    )
    assert nm.gated_lines(source, set()) == [(2, 7)]


def test_a_module_declared_under_a_false_cfg_is_left_out(tmp_path: Path) -> None:
    src = tmp_path / "crates" / "p" / "src"
    (src / "win").mkdir(parents=True)
    (src / "lib.rs").write_text("#[cfg(windows)]\nmod win;\nmod both;\n", encoding="utf-8")
    (src / "win.rs").write_text("mod deep;\nfn f() -> u8 {\n    1\n}\n", encoding="utf-8")
    (src / "win" / "deep.rs").write_text("fn g() -> u8 {\n    2\n}\n", encoding="utf-8")
    (src / "both.rs").write_text("fn h() -> u8 {\n    3\n}\n", encoding="utf-8")
    features = {"p": set()}

    def mutant(file: str) -> Any:
        return nm.Mutant.from_json(entry(f"crates/p/src/{file}", 3, "replace f -> u8 with 0"))

    assert nm.is_gated(mutant("win.rs"), tmp_path, features)
    assert nm.is_gated(mutant("win/deep.rs"), tmp_path, features)
    assert not nm.is_gated(mutant("both.rs"), tmp_path, features)


BODY = """\
fn f(a: bool) -> u8 {
    #[cfg(windows)]
    if a {
        return 2;
    }
    3
}
"""


def test_a_body_replaced_whole_is_gated_only_when_all_of_it_is(tmp_path: Path) -> None:
    (tmp_path / "f.rs").write_text(BODY, encoding="utf-8")
    features: dict[str, set[str]] = {"p": set()}

    def mutant(line: int, end: int | None, description: str) -> Any:
        listed = entry("f.rs", line, description)
        if end is None:
            del listed["span"]["end"]
        else:
            listed["span"]["end"]["line"] = end
        return nm.Mutant.from_json(listed)

    # The body starts at the gated `if`, but `3` is code every build runs.
    whole = mutant(2, 6, "replace f -> u8 with 0")
    assert whole.end_line == 6
    assert not nm.is_gated(whole, tmp_path, features)
    # A mutant inside the gated statement, and one whose span ends at its last line.
    assert nm.is_gated(mutant(3, 3, "delete ! in f"), tmp_path, features)
    assert nm.is_gated(mutant(4, 5, "replace 2 with 0 in f"), tmp_path, features)
    # A listing without the span's end reads the start line alone.
    bare = mutant(3, None, "delete ! in f")
    assert bare.end_line == 0
    assert nm.is_gated(bare, tmp_path, features)


def test_a_cfg_is_read_in_the_build_it_is_given(tmp_path: Path) -> None:
    without_test = {k: v for k, v in nm.LINUX.items() if k != "test"}
    assert nm.evaluate_cfg("test", set()) is True
    assert nm.evaluate_cfg("test", set(), without_test) is False
    assert nm.evaluate_cfg("not(test)", set(), without_test) is True
    assert nm.evaluate_cfg('all(not(test), target_os = "linux")', set(), without_test) is True
    source = "fn f() {\n    #[cfg(test)]\n    g();\n    #[cfg(not(test))]\n    h();\n}\n"
    assert nm.gated_lines(source, set()) == [(4, 5)]
    assert nm.gated_lines(source, set(), without_test) == [(2, 3)]
    (tmp_path / "f.rs").write_text(source, encoding="utf-8")
    tested = nm.Mutant.from_json(entry("f.rs", 3, "replace g with ()"))
    live = nm.Mutant.from_json(entry("f.rs", 5, "replace h with ()"))
    features: dict[str, set[str]] = {"p": set()}
    assert [nm.is_gated(m, tmp_path, features) for m in (tested, live)] == [False, True]
    assert [nm.is_gated(m, tmp_path, features, {}, without_test) for m in (tested, live)] == [
        True,
        False,
    ]


def test_default_features_follow_the_features_they_enable() -> None:
    metadata = {
        "packages": [
            {
                "name": "p",
                "features": {
                    "default": ["terminal", "dep:x", "y/z"],
                    "terminal": ["colour"],
                    "colour": [],
                    "stubs": [],
                },
            }
        ]
    }
    assert nm.default_features(metadata) == {"p": {"terminal", "colour"}}


# --- Plan -----------------------------------------------------------------------

DAY = 24 * 3600


def test_the_base_is_the_last_nights_commit_or_a_day_back(repo: Path) -> None:
    git = git_in(repo)
    old = commit(repo, {"a.rs": "fn a() {}\n"}, "old", 1_790_000_000)
    yesterday = commit(repo, {"a.rs": "fn a() { }\n"}, "yesterday", 1_790_000_000 + DAY)
    head = commit(repo, {"a.rs": "fn a() {  }\n"}, "today", 1_790_000_000 + 2 * DAY + 60)
    assert nm.choose_base(old, head, git)[0] == old  # a missed night leaves no gap
    base, reason = nm.choose_base(None, head, git)
    assert base == yesterday and "no earlier night" in reason
    git("git", "checkout", "-q", "-b", "side", old)
    side = commit(repo, {"b.rs": "fn b() {}\n"}, "side", 1_790_000_000 + 10)
    base, reason = nm.choose_base(side, head, git)
    assert base == yesterday and "not behind the head" in reason
    assert nm.choose_base(None, old, git)[0] is None  # nothing a day before the first commit


def item(name: str, value: int) -> str:
    """A function whose lines are its own, as a file's are."""
    return (
        f"/// The {name} of an object.\npub fn {name}(size: usize) -> usize {{\n"
        f"    let {name}_total = size + {value};\n    {name}_total.saturating_mul({value})\n}}\n\n"
    )


def added(diff: str) -> dict[str, list[str]]:
    """The lines each file's diff adds and a mutant can stand on, trimmed: no blank line, no
    comment, no lone bracket."""
    found: dict[str, list[str]] = {}
    for file, text in nm.cut(diff).items():
        lines = [t[1:].strip() for t in text.split("\n@@ ", 1)[1].split("\n") if t[:1] == "+"]
        if kept := [line for line in lines if len(line) > 1 and not line.startswith("//")]:
            found[file] = kept
    return found


ITEMS = [item(name, value) for value, name in enumerate(("alpha", "beta", "gamma", "delta"), 3)]


COSTS = {"slow": {"seconds": 100.0, "mutants": 50.0}, "fast": {"seconds": 5.0, "mutants": 50.0}}


def test_a_slow_package_gets_shards_of_its_own_and_fast_ones_share() -> None:
    """Run 47460346599's shard 1 held `opentide-cli` mutants by count and reached about 25
    of 143: shards are cut by time, not by count."""
    shards = nm.plan_shards({"slow": 100, "fast": 300, "other": 10}, COSTS, budget=4000)
    slow = [s for s in shards if s.packages == ("slow",)]
    # 100 x 100 s = 10,000 s: three parts of about 3,333 s, each `--shard k/3`.
    assert [(s.part, s.parts, s.mutants) for s in slow] == [(0, 3, 34), (1, 3, 34), (2, 3, 34)]
    assert slow[1].arguments() == ["--package", "slow", "--shard", "1/3"]
    # 300 x 5 s and 10 x 40 s (unmeasured: DEFAULT_SECONDS) share one shard, no `--shard`.
    (shared,) = (s for s in shards if s.packages != ("slow",))
    assert shared.packages == ("fast", "other")
    assert shared.arguments() == ["--package", "fast", "--package", "other"]
    assert (shared.mutants, shared.seconds) == (310, 300 * 5 + 10 * nm.DEFAULT_SECONDS)
    assert all(s.seconds <= 4000 for s in shards)


def test_packages_that_do_not_fit_together_take_the_first_shard_they_fit() -> None:
    costs = {name: {"seconds": 10.0, "mutants": 1.0} for name in "abcd"}
    shards = nm.pack({"a": 70, "b": 50, "c": 30, "d": 20}, costs, budget=1000)
    # 700, 500, 300, 200 s into 1,000 s shards, largest first: a+c, b+d.
    assert [s.packages for s in shards] == [("a", "c"), ("b", "d")]


def test_more_work_than_the_shards_reach_stays_within_the_cap() -> None:
    shards = nm.plan_shards({"slow": 10_000}, COSTS, budget=4000, cap=4)
    assert len(shards) <= 4 and {s.parts for s in shards} == {len(shards)}
    assert sum(s.mutants for s in shards) >= 10_000
    assert nm.plan_shards({}, COSTS) == []


def test_the_seeds_hold_until_a_night_measures_a_package() -> None:
    costs = nm.costs_from({"opentide-cli": {"seconds": 90, "mutants": 30}})
    assert nm.cost_of(costs, "opentide-cli") == 90
    assert nm.cost_of(costs, "opentide-core") == nm.SEED_SECONDS["opentide-core"]
    assert nm.cost_of(costs, "opentide-new") == nm.DEFAULT_SECONDS


def test_a_nights_measurement_moves_a_packages_cost_within_days() -> None:
    a, b = entry("src/a.rs", 1, "replace a", package="p"), entry("src/b.rs", 1, "x", package="q")
    shard = nm.Shard(
        0, [nm.Mutant.from_json(a), nm.Mutant.from_json(b)], {}, 2,
        seconds={a["name"]: 60.0, b["name"]: 9.0},
    )  # fmt: skip
    planned = {"p": {"seconds": 20.0, "mutants": 1000.0}, "seed": {"seconds": 5.0, "mutants": 0}}
    costs = nm.measured_costs(planned, [shard])
    # p's thousand earlier mutants weigh as COST_HISTORY: (20 x 100 + 60) / 101.
    assert costs["p"] == {"seconds": round((20 * nm.COST_HISTORY + 60) / 101, 1), "mutants": 1001}
    # q was never measured: DEFAULT_SECONDS weighs as SEED_WEIGHT mutants against tonight's one.
    weighted = (nm.DEFAULT_SECONDS * nm.SEED_WEIGHT + 9) / (nm.SEED_WEIGHT + 1)
    assert costs["q"] == {"seconds": round(weighted, 1), "mutants": 1}
    # A seed nothing measured is not written back as a measurement.
    assert "seed" not in costs


def test_a_few_fast_mutants_do_not_make_a_slow_package_fast() -> None:
    """A night that reached two fast unviable `opentide-cli` mutants keeps its seed's weight:
    planned from their 4.5 s alone, 600 mutants would be one shard instead of eleven."""
    fast = [entry(f"src/{n}.rs", 1, "x", package="opentide-cli") for n in "ab"]
    shard = nm.Shard(
        0, [nm.Mutant.from_json(e) for e in fast], {}, 2,
        seconds={fast[0]["name"]: 5.0, fast[1]["name"]: 4.0},
    )  # fmt: skip
    costs = nm.measured_costs(nm.costs_from({}), [shard])
    assert costs["opentide-cli"]["seconds"] > 60
    assert len(nm.plan_shards({"opentide-cli": 600}, costs)) > 8


def test_a_mutant_without_a_package_fails_the_plan(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    commit(repo, {"src/a.rs": "fn a() -> u8 { 1 }\n"}, "head", 1_790_000_000 + DAY + 1)
    plan_env(tmp_path, monkeypatch)
    nameless = [{"name": "src/a.rs:1:1: replace a"}]
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True)
    with pytest.raises(ValueError, match="without a package"):
        nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=lambda *a: json.dumps(nameless))


def test_a_shards_arguments_come_from_the_plan(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    shards = [nm.ShardPlan(("a", "b"), 0, 1, 5, 50.0), nm.ShardPlan(("c",), 1, 2, 9, 900.0)]
    (tmp_path / nm.SHARDS_FILE).write_text(json.dumps([s.to_json() for s in shards]), "utf-8")
    assert nm.main(["shard-args", "--plan", str(tmp_path), "--shard", "1"]) == 0
    assert capsys.readouterr().out == "--package\nc\n--shard\n1/2\n"


class FakeGh:
    """gh, answering `api <path>` from a table; records what it was asked and filed."""

    def __init__(
        self,
        answers: dict[str, str] | None = None,
        issues: list[str] = (),
        closed: list[str] = (),
    ) -> None:
        self.answers = answers or {}
        #: Bodies of closed issues: served only to `state=all`.
        self.closed = list(closed)
        #: The bodies of the issues already labelled `mutants`, served 100 a page.
        self.existing = list(issues)
        self.calls: list[tuple[str, ...]] = []
        self.issues: list[dict[str, Any]] = []
        #: The open issues by title.
        self.open: dict[str, int] = {}
        self.labels_missing = True

    def __call__(self, *argv: str, stdin: str | None = None) -> str:
        self.calls.append(argv)
        if argv[:2] == ("api", "-X"):
            payload = json.loads(stdin or "{}")
            if argv[3].endswith("/labels"):
                self.labels_missing = False
                return ""
            assert argv[2] == "POST", "a report files; it edits and closes nothing"
            self.issues.append(payload)
            return f"https://github.com/o/r/issues/{len(self.issues)}\n"
        if argv[0] == "run" and argv[1] == "download":
            target = Path(argv[argv.index("--dir") + 1])
            target.mkdir(parents=True, exist_ok=True)
            (target / nm.STATE_FILE).write_text(self.answers["state"], encoding="utf-8")
            return ""
        if "/labels/" in argv[1]:
            if self.labels_missing:
                raise subprocess.CalledProcessError(1, argv, stderr="gh: Not Found (HTTP 404)")
            return "mutants\n"
        if argv[1] == "--paginate":
            assert argv[2].endswith("/issues?labels=mutants&state=open&per_page=100")
            [asked] = re.findall(r'startswith\("([^"]+)"\)', argv[-1])
            return "".join(f"{n}\n" for title, n in self.open.items() if title.startswith(asked))
        if "/issues?labels=" in argv[1]:
            page = int(argv[1].rsplit("page=", 1)[1])
            held = self.existing if "state=open" in argv[1] else [*self.existing, *self.closed]
            bodies = held[(page - 1) * 100 : page * 100]
            return "".join(json.dumps(body) + "\n" for body in bodies)
        for prefix, answer in self.answers.items():
            if argv[1].startswith(prefix):
                return answer
        return ""


def artifact_listing(created: str = "2026-12-02") -> str:
    return (
        json.dumps(
            {"id": 1, "expired": False, "run": 7, "branch": "development", "created": created}
        )
        + "\n"
    )


def plan_env(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> tuple[Path, Path]:
    outputs, summary = tmp_path / "outputs", tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_OUTPUT", str(outputs))
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    return outputs, summary


def read_outputs(outputs: Path) -> dict[str, str]:
    return dict(line.split("=", 1) for line in outputs.read_text().splitlines())


def test_the_plan_reads_the_last_state_and_lists_the_diffs_mutants(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    base = commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    after = {"src/a.rs": "fn a() -> u8 { 1 }\n", "src/b.rs": "fn b() {}\n", "x.md": "x"}
    head = commit(repo, after, "head", 1_790_000_100)
    gh = FakeGh(
        {
            "repos/o/r/actions/artifacts": artifact_listing(),
            "state": json.dumps(
                {"schema": 2, "sha": base, "pending": {},
                 "costs": {"slow": {"seconds": 60, "mutants": 500}}}
            ),
        }
    )  # fmt: skip
    listed: list[str] = []

    def cargo(*argv: str) -> str:
        listed.append(Path(argv[-1]).read_text(encoding="utf-8"))
        slow = [entry("src/a.rs", 1, "replace a -> u8 with 0", package="slow")] * 100
        return json.dumps([*slow, entry("src/b.rs", 1, "replace b", package="fast")])

    outputs, summary = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    assert nm.plan(args, run_gh=gh, git=git_in(repo), cargo=cargo) == 0
    assert read_outputs(outputs) == {
        "base": base,
        "head": head,
        "count": "101",
        "shard-count": "3",
        "shards": "[0, 1, 2]",
    }
    # The Rust files only.
    assert "src/a.rs" in listed[0] and "x.md" not in listed[0]
    # 100 mutants at the last night's 60 s are two shards' time; `fast` gets the seed's
    # default cost and a shard of its own.
    shards = json.loads((tmp_path / "plan" / nm.SHARDS_FILE).read_text(encoding="utf-8"))
    assert [(s["packages"], s["part"], s["parts"]) for s in shards] == [
        (["slow"], 0, 2),
        (["slow"], 1, 2),
        (["fast"], 0, 1),
    ]
    costs = json.loads((tmp_path / "plan" / nm.COSTS_FILE).read_text(encoding="utf-8"))
    assert costs["slow"] == {"seconds": 60, "mutants": 500}
    assert "| 0 | `slow` | 1 of 2 | 50 | 50 |" in summary.read_text(encoding="utf-8")


def test_the_night_takes_whole_files_that_fit_the_newest_code_first() -> None:
    """The files that changed tonight before the carried ones, the cheapest first; a file that
    does not fit is left out whole, and a smaller one after it still gets in. After four days a
    carried file goes first, or a large one never would; after seven it gives way."""
    box = nm.SHARD_SECONDS
    costs = {name: {"seconds": box / 10, "mutants": 50.0} for name in ("p", "q")}
    sizes = {"old.rs": 10, "older.rs": 10, "big.rs": 10 * nm.MAX_SHARDS, "small.rs": 5,
             "mid.rs": 10 * (nm.MAX_SHARDS - 3)}  # fmt: skip
    listed = [
        {"file": file, "package": "p" if file == "small.rs" else "q", "name": f"{file}:{n}"}
        for file, count in sizes.items()
        for n in range(count)
    ]
    tonight = ["big.rs", "mid.rs", "small.rs"]
    waited = {"older.rs": 3.0, "old.rs": 2.0, "small.rs": 2.0}
    taken = nm.whole_files(listed, tonight, waited, costs)
    assert taken == ["small.rs", "mid.rs", "older.rs", "old.rs"]
    waited = {"older.rs": 8.0, "old.rs": 4.5, "small.rs": 2.0}
    taken = nm.whole_files(listed, tonight, waited, costs)
    assert taken == ["old.rs", "small.rs", "mid.rs", "older.rs"]
    # The largest of those that waited is taken, though the night's own would fill the night.
    assert nm.whole_files(listed, tonight, {"big.rs": 4.5}, costs)[0] == "big.rs"
    # They have half the shards: the night's own code is tested too, then they take what is left.
    half = 10 * nm.MAX_SHARDS // 2
    sizes = {"w1.rs": half - 10, "w2.rs": 20, "new.rs": half - 10, "w3.rs": 10}
    busy = [
        {"file": file, "package": "q", "name": f"{file}:{n}"}
        for file, count in sizes.items()
        for n in range(count)
    ]
    waited = {"w1.rs": 6.0, "w2.rs": 5.0, "w3.rs": 4.5}
    taken = nm.whole_files(busy, ["new.rs"], waited, costs)
    assert taken == ["w1.rs", "w3.rs", "new.rs"]
    # Alone, a file over every shard's box is taken all the same: else no night would.
    assert nm.whole_files([m for m in listed if m["file"] == "big.rs"] * 2, [], {}, costs) == [
        "big.rs"
    ]
    assert nm.whole_files([], ["big.rs"], {}, costs) == []


def test_a_file_that_does_not_fit_is_left_to_the_next_night_whole(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Its section leaves the diff, so no shard tests a part of it, and `deferred.json` holds the
    base to diff it from: tonight's, or its own when it was already carried."""
    old = commit(
        repo, {"src/a.rs": "".join(ITEMS), "src/w.rs": "fn w() {}\n"}, "old", 1_790_000_000
    )
    last = commit(repo, {"src/w.rs": "fn w() -> u8 { 1 }\n"}, "last", 1_790_000_100)
    (repo / "src/a.rs").rename(repo / "src/b.rs")
    edited = "".join(ITEMS).replace("+ 3", "+ 9")
    commit(repo, {"src/b.rs": edited, "src/big.rs": ITEMS[0]}, "head", 1_790_000_200)
    state = {"schema": 2, "sha": last, "pending": {"src/w.rs": old}, "costs": {}}
    gh = FakeGh({"repos/o/r/actions/artifacts": artifact_listing(), "state": json.dumps(state)})
    monkeypatch.setattr(nm, "MAX_SHARDS", 1)
    full = nm.SHARD_SECONDS // int(nm.DEFAULT_SECONDS)
    listed = [entry("src/b.rs", 1, f"replace b with {n}", package="new") for n in range(full)]
    listed += [
        entry("src/big.rs", 1, f"replace c with {n}", package="new") for n in range(full + 1)
    ]
    listed += [entry("src/w.rs", 1, "replace w -> u8 with 0", package="new")]
    outputs, summary = plan_env(tmp_path, monkeypatch)
    plan = tmp_path / "plan"
    args = argparse.Namespace(out=plan, no_state=False)
    nm.plan(args, run_gh=gh, git=git_in(repo), cargo=lambda *a: json.dumps(listed))
    diff = (plan / "mutants.diff").read_text(encoding="utf-8")
    # A renamed file stays a rename: its other lines are not new code.
    assert "rename from src/a.rs" in diff
    assert added(diff) == {"src/b.rs": ["let alpha_total = size + 9;"]}
    planned = json.loads((plan / nm.PLANNED_FILE).read_text(encoding="utf-8"))
    assert planned == {"src/b.rs": [e["name"] for e in listed[:full]]}
    deferred = json.loads((plan / nm.DEFERRED_FILE).read_text(encoding="utf-8"))
    assert deferred == {"src/big.rs": last, "src/w.rs": old}
    assert read_outputs(outputs)["count"] == str(full)
    assert "2 file(s) that do not fit are left to the next." in summary.read_text(encoding="utf-8")


def test_a_carried_file_is_carried_on_under_its_new_name(repo: Path) -> None:
    """Else a rename would drop its untested code; a file that is gone is dropped by name."""
    old = commit(repo, {"src/a.rs": ITEMS[0], "src/b.rs": ITEMS[1]}, "old", 1_790_000_000)
    last = commit(repo, {"src/a.rs": ITEMS[0] + ITEMS[2]}, "last", 1_790_000_100)
    (repo / "src/a.rs").rename(repo / "src/c.rs")
    (repo / "src/b.rs").unlink()
    head = commit(repo, {"src/d.rs": ITEMS[3]}, "head", 1_790_000_200)
    pending = {"src/a.rs": last, "src/b.rs": last, "src/d.rs": old}
    due, dropped = nm.carried_files(pending, last, head, git_in(repo))
    assert (list(due.items()), dropped) == ([("src/d.rs", old), ("src/c.rs", last)], ["src/b.rs"])


def test_a_file_past_every_shards_time_is_named(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    commit(repo, {"src/a.rs": "fn a() -> u8 { 1 }\n"}, "head", 1_790_000_000 + DAY + 1)
    many = [entry("src/a.rs", 1, "replace a", package="opentide-cli")] * 2_000
    outputs, summary = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True)
    nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=lambda *a: json.dumps(many))
    assert read_outputs(outputs)["shard-count"] == str(nm.MAX_SHARDS)
    assert "`opentide-cli`" in summary.read_text(encoding="utf-8")
    assert "`src/a.rs` alone needs more than the 16 shards' time boxes" in summary.read_text(
        "utf-8"
    )


def test_a_carried_file_is_diffed_from_its_own_base_however_old(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The time box did not reach some of b.rs's mutants two nights ago: tonight's diff
    holds b.rs from that night's base, the other files from last night's."""
    old = commit(repo, {"src/a.rs": "fn a() {}\n", "src/b.rs": "fn b() {}\n"}, "old", 1_790_000_000)
    commit(repo, {"src/b.rs": "fn b() -> u8 { 1 }\n"}, "b", 1_790_000_000 + 60)
    last = commit(repo, {"src/c.rs": "fn c() {}\n"}, "last", 1_790_000_000 + DAY)
    commit(repo, {"src/a.rs": "fn a() -> u8 { 2 }\n"}, "a", 1_790_000_000 + 2 * DAY)
    state = {"schema": 2, "sha": last, "pending": {"src/b.rs": old, "src/gone.rs": old}}
    gh = FakeGh({"repos/o/r/actions/artifacts": artifact_listing(), "state": json.dumps(state)})
    diffs: list[str] = []

    def cargo(*argv: str) -> str:
        diffs.append(Path(argv[-1]).read_text(encoding="utf-8"))
        return "[]"

    _, summary = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    nm.plan(args, run_gh=gh, git=git_in(repo), cargo=cargo)
    assert "+fn a() -> u8 { 2 }" in diffs[0] and "+fn b() -> u8 { 1 }" in diffs[0]
    assert "src/c.rs" not in diffs[0]
    bases = json.loads((tmp_path / "plan" / "bases.json").read_text(encoding="utf-8"))
    assert bases == {"src/b.rs": old}
    assert "Gone: `src/gone.rs`." in summary.read_text(encoding="utf-8")
    # Weeks on, it is still untested: it is late, not forgotten.
    commit(repo, {"src/a.rs": "fn a() -> u8 { 3 }\n"}, "later", 1_790_000_000 + 30 * DAY)
    nm.plan(args, run_gh=gh, git=git_in(repo), cargo=cargo)
    assert "+fn b() -> u8 { 1 }" in diffs[1]


def test_a_night_without_rust_changes_plans_no_shard(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"a.md": "a"}, "base", 1_790_000_000)
    commit(repo, {"a.md": "b"}, "head", 1_790_000_000 + DAY + 1)

    def cargo(*argv: str) -> str:
        raise AssertionError("no mutants to list")

    outputs, _ = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True)
    nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=cargo)
    values = read_outputs(outputs)
    assert (values["count"], values["shard-count"], values["shards"]) == ("0", "0", "[]")


def test_no_state_yet_starts_a_day_back(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    commit(repo, {"a.md": "a"}, "old", 1_790_000_000)
    yesterday = commit(repo, {"a.md": "b"}, "yesterday", 1_790_000_000 + DAY)
    commit(repo, {"a.md": "c"}, "today", 1_790_000_000 + 2 * DAY + 60)
    outputs, _ = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=lambda *a: "[]")
    assert read_outputs(outputs)["base"] == yesterday


def test_the_default_gh_runs_the_gh_program(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The nightly of 2026-12-04: with no `run_gh` given, the plan ran `api`
    # as a program. The default must run `gh api ...`.
    calls = tmp_path / "gh-calls"
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    fake = bin_dir / "gh"
    fake.write_text(
        "#!/usr/bin/env python3\n"
        "import sys\n"
        f"open({str(calls)!r}, 'a').write(' '.join(sys.argv[1:]) + '\\n')\n",
        encoding="utf-8",
    )
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", f"{bin_dir}{os.pathsep}{os.environ['PATH']}")
    commit(repo, {"a.md": "a"}, "old", 1_790_000_000)
    yesterday = commit(repo, {"a.md": "b"}, "yesterday", 1_790_000_000 + DAY)
    commit(repo, {"a.md": "c"}, "today", 1_790_000_000 + 2 * DAY + 60)
    outputs, _ = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    assert nm.plan(args, git=git_in(repo), cargo=lambda *a: "[]") == 0
    assert read_outputs(outputs)["base"] == yesterday
    asked = calls.read_text(encoding="utf-8").splitlines()
    assert asked[0].startswith("api repos/o/r/actions/artifacts?"), asked
    assert nm.gh("api", "x") == ""
    assert calls.read_text(encoding="utf-8").splitlines()[-1] == "api x"


@pytest.mark.parametrize(
    "state",
    [None, json.dumps({"schema": 1, "sha": "a" * 40}), json.dumps({"schema": 2, "sha": "x"})],
    ids=["download fails", "old schema", "not a commit"],
)
def test_a_state_that_cannot_be_read_fails_the_plan(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch, state: str | None
) -> None:
    """Not a fallback to a day: that would skip the nights since the state."""
    commit(repo, {"a.md": "a"}, "head", 1_790_000_000)
    gh = FakeGh({"repos/o/r/actions/artifacts": artifact_listing()})
    if state is None:

        def failing(*argv: str, stdin: str | None = None) -> str:
            if argv[0] == "run":
                raise subprocess.CalledProcessError(1, argv)
            return gh(*argv, stdin=stdin)

        run_gh: Callable[..., str] = failing
    else:
        gh.answers["state"] = state
        run_gh = gh
    plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False)
    with pytest.raises((subprocess.CalledProcessError, ValueError)):
        nm.plan(args, run_gh=run_gh, git=git_in(repo), cargo=lambda *a: "[]")


# --- Report ---------------------------------------------------------------------


def write_shard(
    folder: Path,
    listed: list[dict],
    outcomes: dict[str, list[str]],
    status: int | None,
    seconds: dict[str, float] | None = None,
) -> None:
    out = folder / "mutants.out"
    out.mkdir(parents=True)
    (out / "mutants.json").write_text(json.dumps(listed), encoding="utf-8")
    if seconds is not None:
        by_name = {e["name"]: e for e in listed}
        timed = [{"scenario": "Baseline", "phase_results": [{"phase": "Build", "duration": 120}]}]
        timed += [
            {"scenario": {"Mutant": by_name[name]},
             "phase_results": [{"phase": "Build", "duration": t / 2},
                               {"phase": "Test", "duration": t / 2}]}
            for name, t in seconds.items()
        ]  # fmt: skip
        (out / "outcomes.json").write_text(json.dumps({"outcomes": timed}), encoding="utf-8")
    for outcome, names in outcomes.items():
        (out / f"{outcome}.txt").write_text("".join(f"{n}\n" for n in names), encoding="utf-8")
    if status is not None:
        (folder / "status").write_text(f"{status}\n", encoding="utf-8")


LIB = "fn a(x: u8) -> bool {\n    x == 1\n}\n\nfn b(x: u8) -> bool {\n    x > 2\n}\n"
WIN = "#[cfg(windows)]\nfn w(x: u8) -> bool {\n    x == 3\n}\n"


@pytest.fixture
def night(repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> dict[str, Any]:
    """Two pull requests' code, one survivor each, a survivor in Windows code, one already
    reported, and one mutant of shard 1 the time box did not reach."""
    base = commit(repo, {"README.md": "r"}, "start", 1_790_000_000)
    commit(repo, {"src/lib.rs": LIB.split("\n\n")[0] + "\n"}, "feat: a (#11)", 1_790_000_100)
    head = commit(
        repo, {"src/lib.rs": LIB, "src/win.rs": WIN}, "fix: b @org/team (#12)", 1_790_000_200
    )
    metadata = tmp_path / "metadata.json"
    metadata.write_text(json.dumps({"packages": [{"name": "p", "features": {}}]}), "utf-8")
    a = entry("src/lib.rs", 2, "replace == with != in a", fn="a")
    b = entry("src/lib.rs", 6, "replace > with >= in b", fn="b")
    known = entry("src/lib.rs", 6, "replace > with < in b", fn="b")
    windows = entry("src/win.rs", 3, "replace == with != in w", fn="w")
    caught = entry("src/lib.rs", 2, "replace a -> bool with true", fn="a")
    unreached = entry("src/lib.rs", 6, "replace b -> bool with false", fn="b")
    every = [a, b, known, windows, caught, unreached]
    known_key = nm.keys([nm.Mutant.from_json(e) for e in every])[known["name"]]
    shards = tmp_path / "shards"
    write_shard(
        shards / "mutants-shard-0",
        [a, b, known],
        {"missed": [a["name"], b["name"], known["name"]]},
        2,
        seconds={a["name"]: 30.0, b["name"]: 60.0, known["name"]: 90.0},
    )
    write_shard(
        shards / "mutants-shard-1",
        [windows, caught, unreached],
        {"missed": [windows["name"]], "caught": [caught["name"]]},
        124,
    )
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "bases.json").write_text("{}", encoding="utf-8")
    planned = [nm.ShardPlan(("p",), 0, 2, 3, 600.0), nm.ShardPlan(("p",), 1, 2, 3, 600.0)]
    (plan / nm.SHARDS_FILE).write_text(json.dumps([s.to_json() for s in planned]), "utf-8")
    (plan / nm.COSTS_FILE).write_text(json.dumps({"p": {"seconds": 40, "mutants": 0}}), "utf-8")
    names = {f: [e["name"] for e in every if e["file"] == f] for f in ("src/lib.rs", "src/win.rs")}
    (plan / nm.PLANNED_FILE).write_text(json.dumps(names), encoding="utf-8")
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_RUN_ID", "99")
    monkeypatch.setattr(nm, "today", lambda: "2026-12-26")
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    known_bodies = [f"x <!-- mutants-keys: {known_key} -->"]

    def cargo(*argv: str, cwd: Path | None = None) -> str:
        files = {argv[i + 1] for i, a in enumerate(argv) if a == "-f"}
        return json.dumps([e for e in every if e["file"] in files])

    args = argparse.Namespace(
        shards=shards,
        shard_count=2,
        plan=plan,
        base=base,
        head=head,
        root=repo,
        state_dir=tmp_path / "state",
        metadata=metadata,
        known=True,
        kind="tests",
        # `file`'s own.
        file_issues=True,
        dry_run=None,
        spec_state=tmp_path / "spec-state",
        tests_state=tmp_path / "state",
    )
    return {
        "args": args,
        "gh": FakeGh(issues=known_bodies),
        "git": git_in(repo),
        "cargo": cargo,
        "summary": summary,
        "base": base,
        "head": head,
        "known": known_bodies,
    }


def report(night: dict[str, Any], gh: FakeGh | None = None) -> FakeGh:
    used = gh or night["gh"]
    find(night, used)
    nm.file_report(night["args"], run_gh=used)
    return used


def find(night: dict[str, Any], gh: FakeGh, kind: str = "tests") -> None:
    """One kind's `report`: the same shards, under the kind's name and with its own state."""
    args = argparse.Namespace(**vars(night["args"]))
    args.kind, args.state_dir = kind, getattr(args, f"{kind}_state")
    other = {"tests": "spec", "spec": "tests"}[kind]
    for index in (0, 1):
        shard = args.shards / f"{nm.KINDS[other].shard_prefix}-{index}"
        if shard.exists():
            shard.rename(args.shards / f"{nm.KINDS[kind].shard_prefix}-{index}")
    nm.report(args, run_gh=gh, git=night["git"], cargo=night["cargo"])


def test_a_run_files_one_issue_with_every_new_survivor(night: dict[str, Any]) -> None:
    gh = report(night)
    [issue] = gh.issues
    assert issue["title"] == "Mutation testing report 2026-12-26: 2 survivors in 1 file"
    assert issue["labels"] == ["mutants"]
    body = issue["body"]
    # By file, with who wrote the lines, then by function.
    link = f"https://github.com/o/r/blob/{night['head']}/src/lib.rs"
    assert f"### [src/lib.rs]({link}): 2\n\nPackage `p`, written in #11, #12.\n" in body
    assert "| `a` | 2 | `replace == with !=` |\n| `b` | 6 | `replace > with >=` |\n" in body
    # Neither the reported one nor the Windows one.
    assert "replace > with <`" not in body and "win.rs" not in body
    assert len(nm.shown_keys(body, nm.KEY_MARKER)) == 2
    assert "actions/runs/99" in body
    # The label is created when GitHub says it is missing.
    assert any(call[:4] == ("api", "-X", "POST", "repos/o/r/labels") for call in gh.calls)
    summary = night["summary"].read_text(encoding="utf-8")
    assert "1 in code the Linux test build leaves out" in summary
    assert "1 already reported, 2 new" in summary
    assert "1 not reached. 1 file(s) finished; 1 unfinished and 0 that did not fit" in summary
    state = json.loads((night["args"].state_dir / "state.json").read_text(encoding="utf-8"))
    assert state["sha"] == night["head"] and state["schema"] == 2
    assert state["pending"] == {"src/lib.rs": night["base"]}


def test_a_carried_file_keeps_its_own_base_and_its_survivors_their_pull_requests(
    night: dict[str, Any],
) -> None:
    """The night's base is after #11, whose code an earlier night did not finish."""
    args = night["args"]
    (args.plan / "bases.json").write_text(json.dumps({"src/lib.rs": args.base}), "utf-8")
    args.base = night["git"]("git", "rev-parse", f"{args.head}~1").strip()
    [issue] = report(night).issues
    assert "written in #11, #12." in issue["body"]
    state = json.loads((args.state_dir / "state.json").read_text(encoding="utf-8"))
    assert state["pending"] == {"src/lib.rs": night["base"]}


def test_the_report_measures_each_packages_cost_and_each_shards_time(
    night: dict[str, Any],
) -> None:
    report(night)
    state = json.loads((night["args"].state_dir / "state.json").read_text(encoding="utf-8"))
    # Three of p's mutants took 30, 60 and 90 s; the plan's unmeasured 40 s weighs as
    # SEED_WEIGHT mutants: (40 x 20 + 180) / 23.
    seconds = round((40 * nm.SEED_WEIGHT + 180) / (nm.SEED_WEIGHT + 3), 1)
    assert state["costs"] == {"p": {"seconds": seconds, "mutants": 3}}
    summary = night["summary"].read_text(encoding="utf-8")
    # Shard 0: a 120 s baseline and 180 s of mutants, against the plan's 10 minutes.
    assert "| 0 | p | 10 | 5 | 3 of 3 |" in summary
    assert "| 1 | p | 10 | 0 | 2 of 3 |" in summary


def test_a_night_whose_issue_is_refused_fails(night: dict[str, Any]) -> None:
    """The workflow then keeps the base, and the next night tests the window again: a base moved
    on would lose the survivors."""

    class Refusing(FakeGh):
        def __call__(self, *argv: str, stdin: str | None = None) -> str:
            if argv[:4] == ("api", "-X", "POST", "repos/o/r/issues"):
                raise subprocess.CalledProcessError(1, argv, stderr="gh: Bad Gateway (HTTP 502)")
            return super().__call__(*argv, stdin=stdin)

    with pytest.raises(subprocess.CalledProcessError):
        report(night, Refusing(issues=night["known"]))


def test_the_proved_codes_gaps_are_a_part_of_the_nights_one_issue(night: dict[str, Any]) -> None:
    """One report a run, whichever night found what: the gaps first, each kind under its marker,
    and a tests' issue with the same mutant does not hide a gap."""
    gh = night["gh"]
    find(night, gh, "spec")
    [issue] = report(night, gh).issues
    title, body = issue["title"], issue["body"]
    assert title == (
        "Mutation testing report 2026-12-26: 3 proved-code gaps in 1 file, 2 survivors in 1 file"
    )
    gaps, tests = body.split("## Code no test holds")
    assert "## Proved code" in gaps and "cargo xtask verify" in gaps
    assert "mutants-spec-cargo.sh" in gaps and "mutants-spec-cargo.sh" not in tests
    assert "`replace > with <`" in gaps and "`replace > with <`" not in tests
    assert len(nm.shown_keys(body, nm.SPEC.pattern)) == 3
    assert len(nm.shown_keys(body, nm.KEY_MARKER)) == 2
    summary = night["summary"].read_text(encoding="utf-8")
    assert "## Spec-gap mutants" in summary and "verified and passed the tests" in summary
    # Reported once: the next run has nothing to say of either.
    again = FakeGh(issues=[*night["known"], body])
    find(night, again, "spec")
    assert report(night, again).issues == []
    assert "Nothing new to report." in night["summary"].read_text(encoding="utf-8")


def test_a_kind_whose_report_failed_leaves_the_others_to_file(night: dict[str, Any]) -> None:
    gh = FakeGh(issues=night["known"])
    find(night, gh, "spec")
    nm.file_report(night["args"], run_gh=gh)
    [issue] = gh.issues
    assert issue["title"].endswith(": 3 proved-code gaps in 1 file")
    assert "## Proved code" not in issue["body"]  # its only part


def test_a_second_report_of_the_same_night_files_nothing(night: dict[str, Any]) -> None:
    gh = report(night)
    second = report(night, FakeGh(issues=[*night["known"], *(i["body"] for i in gh.issues)]))
    assert second.issues == []


def test_the_known_keys_are_read_from_every_page(night: dict[str, Any]) -> None:
    filler = [f"<!-- mutants-keys: {i:016x} -->" for i in range(250)]
    gh = report(night, FakeGh(issues=[*filler, *night["known"]]))
    [issue] = gh.issues  # the known one, on page 3, is still known
    assert ": 2 survivors in " in issue["title"]
    pages = [call[1] for call in gh.calls if "/issues?labels=" in call[1]]
    assert [page.rsplit("=", 1)[1] for page in pages] == ["1", "2", "3"]


def test_off_development_the_report_files_nothing(night: dict[str, Any], tmp_path: Path) -> None:
    args = night["args"]
    args.file_issues = False
    args.dry_run = tmp_path / "issue.md"
    gh = report(night)
    assert gh.issues == [] and not any("-X" in call for call in gh.calls)
    text = args.dry_run.read_text(encoding="utf-8")
    assert text.startswith("# Mutation testing report 2026-12-26: 2 survivors in 1 file\n")


@pytest.mark.parametrize("status", [None, 70])
def test_a_shard_that_did_not_report_keeps_the_others_progress(
    night: dict[str, Any], status: int | None
) -> None:
    """Its files come back, with the ones the plan left out; what the others finished stands. One
    that failed (70: a proof could not run) may have uploaded outcomes: they do not count."""
    args = night["args"]
    shard = args.shards / "mutants-shard-1"
    if status is None:
        shutil.rmtree(shard)
    else:
        (shard / "status").write_text(f"{status}\n", encoding="utf-8")
    planned = json.loads((args.plan / nm.PLANNED_FILE).read_text(encoding="utf-8"))
    tested = json.loads((args.shards / "mutants-shard-0/mutants.out/mutants.json").read_text())
    planned["src/done.rs"] = [mutant["name"] for mutant in tested]
    (args.plan / nm.PLANNED_FILE).write_text(json.dumps(planned), encoding="utf-8")
    (args.plan / nm.DEFERRED_FILE).write_text(json.dumps({"src/x.rs": args.head}), "utf-8")
    report(night)
    state = json.loads((args.state_dir / "state.json").read_text(encoding="utf-8"))
    base = night["base"]
    assert state["sha"] == night["head"]
    assert state["pending"] == {"src/lib.rs": base, "src/win.rs": base, "src/x.rs": args.head}
    summary = night["summary"].read_text(encoding="utf-8")
    assert "Shard(s) 1 did not report: their files are carried." in summary
    assert "1 file(s) finished; 2 unfinished and 1 that did not fit" in summary


def test_a_night_no_shard_reported_keeps_the_base(night: dict[str, Any]) -> None:
    args = night["args"]
    for shard in (0, 1):
        (args.shards / f"mutants-shard-{shard}" / "status").write_text("101\n", encoding="utf-8")
    report(night)
    assert not (args.state_dir / "state.json").exists()
    assert "Shard(s) 0, 1 did not report: the next night tests" in night["summary"].read_text(
        "utf-8"
    )


def test_the_report_names_the_files_no_night_had_room_for(night: dict[str, Any]) -> None:
    """A large file waited behind small ones for a week, and then only a job's summary said so."""
    args = night["args"]
    later = commit(args.root, {"README.md": "s"}, "later", 1_790_000_200 + 8 * DAY)
    deferred = {"src/big.rs": args.base, "src/new.rs": later}
    (args.plan / nm.DEFERRED_FILE).write_text(json.dumps(deferred), encoding="utf-8")
    (args.plan / nm.PLANNED_FILE).write_text("{}", encoding="utf-8")
    args.head = later
    # In the survivors' report, when there is one.
    [issue] = report(night).issues
    title = "Mutation testing report 2026-12-26"
    assert issue["title"] == f"{title}: 2 survivors in 1 file, 1 file unfinished"
    assert (
        f"| `src/big.rs` | {args.base} | tests |" in issue["body"] and "new.rs" not in issue["body"]
    )
    # Alone, in one of its own, which holds no key.
    everything = [*night["known"], issue["body"]]
    alone = FakeGh(issues=everything)
    alone.open = {"Flaky baseline: another issue": 40}
    [issue] = report(night, alone).issues
    assert issue["title"] == f"{title}: 1 file unfinished" and "<!--" not in issue["body"]
    assert "every test of its package" not in issue["body"]
    # Not while an earlier report of the kind is open.
    waiting = FakeGh(issues=everything)
    waiting.open = {"Mutation testing report 2026-12-25: 3 survivors in 1 file": 41}
    assert report(night, waiting).issues == []
    assert "1 file(s) no night has finished in 7 days" in night["summary"].read_text("utf-8")


def test_a_shard_that_reached_nothing_carries_its_files(night: dict[str, Any]) -> None:
    """The build and baseline took the whole box: its files come back the next night."""
    args = night["args"]
    folder = args.shards / "mutants-shard-1" / "mutants.out"
    for outcome in ("missed", "caught"):
        (folder / f"{outcome}.txt").write_text("", encoding="utf-8")
    report(night)
    assert "Shard(s) 1 reached no mutant" in night["summary"].read_text(encoding="utf-8")
    state = json.loads((args.state_dir / "state.json").read_text(encoding="utf-8"))
    assert state["pending"] == {"src/lib.rs": night["base"], "src/win.rs": night["base"]}


def test_the_only_shard_is_read_from_the_download_folder_itself(tmp_path: Path) -> None:
    """download-artifact puts a single match straight into its path, with no folder of its name."""
    a = entry("src/lib.rs", 2, "replace a -> bool with true")
    write_shard(tmp_path, [a], {"caught": [a["name"]]}, 0)
    [only] = nm.read_shards(tmp_path, "spec-shard", 1)
    assert only.reported and only.outcomes == {a["name"]: "caught"}
    # One of two shards came through: which one it is, nothing says, so neither reported.
    assert not any(s.reported for s in nm.read_shards(tmp_path, "spec-shard", 2))
    write_shard(tmp_path / "x" / "spec-shard-0", [a], {"missed": [a["name"]]}, 2)
    [only] = nm.read_shards(tmp_path / "x", "spec-shard", 1)
    assert only.outcomes == {a["name"]: "missed"}


def test_a_label_lookup_that_fails_otherwise_is_an_error() -> None:
    def gh(*argv: str, stdin: str | None = None) -> str:
        raise subprocess.CalledProcessError(1, argv, stderr="gh: Server Error (HTTP 502)")

    with pytest.raises(subprocess.CalledProcessError):
        nm.ensure_label(gh, "o/r")


def test_a_report_of_very_many_survivors_says_to_check_the_run(
    night: dict[str, Any], monkeypatch: pytest.MonkeyPatch
) -> None:
    warning = "first check that the run was sound"
    assert warning not in report(night).issues[0]["body"]
    monkeypatch.setattr(nm, "MAX_NEW", 1)
    [issue] = report(night, FakeGh(issues=night["known"])).issues
    assert warning in issue["body"] and len(nm.shown_keys(issue["body"], nm.KEY_MARKER)) == 2


CONTEXT = {
    "run_url": "u", "window": "a..b", "repo": "o/r", "head": "h", "server": "s", "date": "D",
}  # fmt: skip


def render(
    mutants: list[Any], keys: dict[str, str], wrote: dict[str, str] | None = None, **options: Any
) -> tuple[str, str]:
    part = nm.Part(nm.WORDINGS["tests"], mutants, keys, wrote or {})
    return nm.render_report(nm.REPORT, [part], CONTEXT, **options)


def test_a_long_report_holds_the_keys_of_the_survivors_it_lists_and_no_other() -> None:
    """A key in a hidden marker says "reported": of #2872's 636 survivors, 195 had a row."""
    mutants = [
        nm.Mutant.from_json(entry(f"src/m{n % 50}.rs", n, f"replace x with {n} in f"))
        for n in range(1, 1001)
    ]
    keys = nm.keys(mutants)
    title, body = render(mutants, keys, limit=20_000)
    assert 19_000 < len(body) <= 20_000
    rows = [m for m in mutants if f"`{m.description.removesuffix(' in f')}`" in body]
    assert 200 < len(rows) < len(mutants)
    assert nm.shown_keys(body, nm.KEY_MARKER) == {keys[m.name] for m in rows}
    assert f"(The first {len(rows)} of 1000:" in body
    assert title == "Mutation testing report D: 1000 survivors in 50 files"
    _, body = render(mutants[:3], keys)
    assert "The first" not in body and len(nm.shown_keys(body, nm.KEY_MARKER)) == 3


def test_a_night_of_three_hundred_survivors_fits_in_one_report() -> None:
    """The largest night of December had 177, in names of this length."""
    file = "crates/opentide-connectors/src/platforms/m{}.rs"
    mutants = [
        nm.Mutant.from_json(
            entry(file.format(n % 40), n, "replace assemble_window -> Option<String> with "
                  f"Some({n}) in Exclusions::assemble_window", fn="Exclusions::assemble_window")
        )
        for n in range(1, 301)
    ]  # fmt: skip
    _, body = render(mutants, nm.keys(mutants), wrote={m.name: "#5060" for m in mutants})
    assert len(body) <= 60_000 and len(nm.shown_keys(body, nm.KEY_MARKER)) == 300


def test_the_report_puts_the_file_and_the_function_with_the_most_together() -> None:
    few = nm.Mutant.from_json(entry("src/a.rs", 1, "replace x | y with 0 in f"))
    many = [
        nm.Mutant.from_json(entry("src/b.rs", line, f"replace {line} with 0 in {fn}", fn=fn))
        for line, fn in ((9, "g"), (3, "h"), (5, "g"))
    ]
    _, body = render([few, *many], nm.keys([few, *many]))
    assert body.index("src/b.rs") < body.index("src/a.rs")
    # A function is named on its first row; a pipe in the code does not split a cell.
    assert (
        "| `g` | 5 | `replace 5 with 0` |\n|  | 9 | `replace 9 with 0` |\n"
        "| `h` | 3 | `replace 3 with 0` |\n" in body
    )
    assert "| `f` | 1 | `replace x \\| y with 0` |" in body


def test_a_survivor_the_report_has_no_room_for_comes_back_the_next_night(
    night: dict[str, Any], monkeypatch: pytest.MonkeyPatch
) -> None:
    """The next night's diff starts at this head: only a carried file is tested again."""
    args = night["args"]
    finished = {"src/lib.rs": [entry("src/lib.rs", 2, "replace == with != in a")["name"]]}
    (args.plan / nm.PLANNED_FILE).write_text(json.dumps(finished), encoding="utf-8")
    report(night)
    state = args.state_dir / "state.json"
    assert json.loads(state.read_text(encoding="utf-8"))["pending"] == {}
    whole = nm.render_report
    monkeypatch.setattr(nm, "render_report", lambda *a, **k: whole(*a, **k, limit=0))
    report(night, FakeGh(issues=night["known"]))
    assert json.loads(state.read_text(encoding="utf-8"))["pending"] == {"src/lib.rs": args.base}


def test_a_diff_with_backticks_cannot_close_its_fence() -> None:
    mutant = nm.Mutant.from_json({**entry("src/a.rs", 3, "replace f -> u8 with 0"),
                                  "diff": "-```\n+````x"})  # fmt: skip
    _, body = render([mutant], nm.keys([mutant]))
    assert "`````diff\n-```\n+````x\n`````" in body


def test_a_flaky_baseline_is_in_the_report_once(night: dict[str, Any]) -> None:
    """A baseline that failed and passed on its re-run reaches a human: a heading in the
    summary and a part of the report, deduplicated as the survivors are."""
    (night["args"].shards / "mutants-shard-1" / "flaky").write_text(
        "opentide-cli::mcp_stdio flaky_one\n", encoding="utf-8"
    )
    [first] = report(night).issues
    assert first["title"].endswith(": 2 survivors in 1 file, 1 flaky test")
    assert "- `opentide-cli::mcp_stdio flaky_one`" in first["body"]
    assert len(nm.shown_keys(first["body"], nm.KEY_MARKER)) == 3
    summary = night["summary"].read_text(encoding="utf-8")
    assert "### Flaky baseline" in summary and "mcp_stdio flaky_one" in summary
    # Its report still open: not filed again.
    held = [*night["known"], first["body"]]
    assert report(night, FakeGh(issues=held)).issues == []
    # Closed as fixed, and back: filed again (the survivors' known keys stay known).
    [back] = report(night, FakeGh(closed=held)).issues
    assert back["title"] == "Mutation testing report 2026-12-26: 1 flaky test"


def test_no_flaky_section_when_no_baseline_flaked(night: dict[str, Any]) -> None:
    report(night)
    assert "Flaky baseline" not in night["summary"].read_text(encoding="utf-8")


# --- Proved code ----------------------------------------------------------------

PROVED = """\
use vstd::prelude::*;

/// Trusted: its body is not proved.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == 1)]
fn inflate() -> u8 {
    1
}

#[verus_spec(r =>
    requires
        a < 10,
    ensures
        r == a,
)]
pub fn proved(a: u8) -> u8 {
    // fn in_a_comment() {} and "fn in_a_string() {}"
    a
}

#[verus_verify]
fn proved_without_a_contract() {}

fn plain(a: u8) -> u8 {
    a
}

#[verus_verify]
struct Kind(u8);

#[verus_verify]
impl<T> Wrapper<T> {
    #[must_use]
    #[verus_spec(r => ensures r == 2)]
    pub const fn two(&self) -> u8 {
        2
    }

    fn inherited(&self) {}

    #[verus_verify(external_body)]
    fn trusted(&self) {}
}

impl Kind {
    fn unproved(&self) {}

    #[verus_spec(r => ensures r == 3)]
    fn three(&self) -> u8 {
        3
    }
}

#[verus_verify]
impl Display for Kind {
    fn fmt(&self) {}
}

mod inner {
    #[verus_spec(ensures true)]
    pub fn nested() {}
}

verus! {

fn inside_the_macro() {}

} // verus!
"""


def test_the_proved_functions_are_read_from_their_attributes() -> None:
    assert nm.proved_functions(PROVED) == [
        (None, "nested"),
        (None, "proved"),
        (None, "proved_without_a_contract"),
        ("Kind", "fmt"),
        ("Kind", "three"),
        ("Wrapper", "inherited"),
        ("Wrapper", "two"),
    ]


def exclusions_of(tmp_path: Path, source: str, crates: str = '"c"') -> list[str]:
    (tmp_path / "xtask").mkdir()
    (tmp_path / "xtask" / "verus.toml").write_text(
        f"[crates]\nverified = [{crates}]\n", encoding="utf-8"
    )
    (tmp_path / "crates" / "c" / "src").mkdir(parents=True)
    (tmp_path / "crates" / "c" / "src" / "lib.rs").write_text(source, encoding="utf-8")
    return nm.proved_exclusions(tmp_path)


def test_the_exclusions_match_the_names_cargo_mutants_gives_the_mutants_of_proved_code(
    tmp_path: Path,
) -> None:

    (pattern,) = exclusions_of(tmp_path, PROVED)

    def excluded(name: str) -> bool:
        return re.search(pattern, name) is not None

    here = "crates/c/src/lib.rs"
    for name in (
        f"{here}:20:5: replace proved -> u8 with 0",
        f"{here}:20:5: replace proved -> u8 with 1",
        f"{here}:22:7: replace < with <= in proved",
        f"{here}:22:7: delete match arm Some(_) in proved",
        f"{here}:30:7: replace proved_without_a_contract with ()",
        f"{here}:40:9: replace Wrapper<T>::inherited with ()",
        f"{here}:40:9: replace Wrapper<T>::two -> u8 with 0",
        f"{here}:40:9: replace - with + in Wrapper<T>::inherited",
        f"{here}:40:9: replace Kind::three -> u8 with 0",
        f"{here}:41:9: replace == with != in <impl Display for Kind>::fmt",
        f"{here}:90:5: delete field x from struct S expression in proved",
    ):
        assert excluded(name), name
    for name in (
        f"{here}:5:5: replace inflate -> u8 with 0",  # trusted: its tests are its check
        f"{here}:5:5: replace + with - in inflate",
        f"{here}:60:5: replace plain -> u8 with 0",
        f"{here}:60:5: replace + with - in plain",
        f"{here}:70:5: replace Kind::unproved with ()",
        f"{here}:70:5: replace Wrapper<T>::trusted with ()",
        "crates/c/src/other.rs:20:5: replace proved -> u8 with 0",
        f"{here}:20:5: replace not_proved -> u8 with 0",
        f"{here}:20:5: replace + with - in not_proved",
        f"{here}:20:5: replace + with - in Other::proved",
    ):
        assert not excluded(name), name


def test_a_function_that_returns_unit_is_excluded_too(tmp_path: Path) -> None:

    (pattern,) = exclusions_of(tmp_path, "#[verus_verify]\nfn f() {}\n")
    # cargo-mutants names a unit function's mutant "replace f with ()", with no arrow.
    assert re.search(pattern, "crates/c/src/lib.rs:1:5: replace f with ()")


def test_an_unproved_crate_or_a_workspace_without_proofs_excludes_nothing(tmp_path: Path) -> None:
    assert nm.proved_exclusions(tmp_path) == []
    assert exclusions_of(tmp_path, "fn plain() {}\n") == []


def test_a_listed_crate_without_a_directory_fails_loudly(tmp_path: Path) -> None:
    (tmp_path / "xtask").mkdir()
    (tmp_path / "xtask" / "verus.toml").write_text(
        '[crates]\nverified = ["gone"]\n', encoding="utf-8"
    )
    with pytest.raises(ValueError, match="gone"):
        nm.proved_exclusions(tmp_path)


def test_the_workspaces_proved_functions_are_read_and_none_of_them_trusted() -> None:
    patterns = nm.proved_exclusions(ROOT)
    # Every crate the pin lists is scanned without error; a file with a `#[verus_spec]`
    # outside `external_body` has a pattern.
    assert all(pattern.startswith("^crates/") for pattern in patterns)
    assert nm.exclusion_args(ROOT)[::2] == ["--exclude-re"] * len(patterns)


def test_the_patterns_stay_small_enough_for_cargo_mutants_to_compile(tmp_path: Path) -> None:
    """Run 51852509813 (#5448): cargo-mutants compiles all the patterns into one set of 10 MiB
    at most, and 370 files' passed it. A type's name costs most, so it stands once for all its
    methods, and a digit is not `\\d`, which is every script's. Run 53043197220 (#5958): a day of
    proofs passed it again, so what replaces a function and what is mutated inside it share the
    one list of names."""
    source = "#[verus_verify]\nimpl S {\n" + "".join(f"fn f{i}() {{}}\n" for i in range(9)) + "}\n"
    (pattern,) = exclusions_of(tmp_path, source)
    assert pattern.count("bS") == 1 and "\\d" not in pattern
    for i in range(9):
        assert re.search(pattern, f"crates/c/src/lib.rs:1:5: replace S::f{i} with ()")
        assert re.search(pattern, f"crates/c/src/lib.rs:1:5: replace < with > in S::f{i}")
    assert not re.search(pattern, "crates/c/src/lib.rs:1:5: replace S::f with ()")


def test_no_crates_patterns_come_near_what_cargo_mutants_compiles() -> None:
    """A shard passes its packages' patterns, and one crate cannot be split. They compile to about
    45 bytes for each of theirs, so 200 kB is about 8.6 of the 10 MiB: past it, shorten them in
    `proved_exclusions` before a night fails on them."""
    sizes: Counter[str] = Counter()
    for pattern in nm.proved_exclusions(ROOT):
        sizes[pattern.split("/")[1]] += len(pattern)
    crate, size = sizes.most_common(1)[0]
    assert size < 200_000, crate


def test_a_shard_passes_the_patterns_of_its_own_packages(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "crates" / "c-d" / "src").mkdir(parents=True)
    (tmp_path / "crates" / "c-d" / "src" / "lib.rs").write_text("#[verus_verify]\nfn g() {}\n")
    exclusions_of(tmp_path, "#[verus_verify]\nfn f() {}\n", crates='"c", "c-d"')
    files = ("crates/c/src/lib.rs", "crates/c-d/src/lib.rs")
    diff = tmp_path / "mutants.diff"
    diff.write_text("".join(
        f"diff --git a/{f} b/{f}\n--- a/{f}\n+++ b/{f}\n@@ -1 +1 @@\n-x\n+y\n" for f in files
    ))  # fmt: skip
    shards = [nm.ShardPlan((name,), 0, 1, 1, 1.0).to_json() for name in ("c", "c-d")]
    (tmp_path / nm.SHARDS_FILE).write_text(json.dumps(shards))
    argv = ["exclude-args", "--root", str(tmp_path), "--diff", str(diff), "--plan", str(tmp_path)]
    for shard, file in enumerate(files):
        assert nm.main([*argv, "--shard", str(shard)]) == 0
        flag, pattern = capsys.readouterr().out.splitlines()
        assert flag == "--exclude-re"
        assert re.search(pattern, f"{file}:1:5: replace {'fg'[shard]} with ()")
    assert nm.main(argv) == 0
    assert len(capsys.readouterr().out.splitlines()) == 4


def test_the_patterns_are_those_of_the_diffs_files(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    exclusions_of(tmp_path, "#[verus_verify]\nfn f() {}\n")
    (tmp_path / "crates" / "c" / "src" / "b.rs").write_text(
        "#[verus_verify]\nfn g() {}\n", encoding="utf-8"
    )
    diff = tmp_path / "mutants.diff"
    header = "diff --git a/{0} b/{0}\n--- a/{0}\n+++ b/{0}\n@@ -1 +1 @@\n-x\n+y\n"
    diff.write_text(header.format("crates/c/src/b.rs"), encoding="utf-8")
    for select, flag in (([], "--exclude-re"), (["--select"], "--re")):
        argv = ["exclude-args", "--root", str(tmp_path), *select]
        assert nm.main([*argv, "--diff", str(diff)]) == 0
        lines = capsys.readouterr().out.splitlines()
        assert lines[::2] == [flag] and lines[1].startswith("^crates/c/src/b\\.rs:")
        assert nm.main(argv) == 0
        assert capsys.readouterr().out.splitlines()[::2] == [flag] * 2


def test_a_command_that_fails_says_why_in_the_log(capsys: pytest.CaptureFixture[str]) -> None:
    script = "import sys; sys.exit('the pattern is too large')"
    with pytest.raises(subprocess.CalledProcessError):
        nm.run(sys.executable, "-c", script)
    assert "the pattern is too large" in capsys.readouterr().err


def test_the_plan_lists_the_mutants_without_the_proved_ones(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    here = "crates/c/src/lib.rs"
    commit(repo, {here: "fn a() {}\n"}, "base", 1_790_000_000)
    commit(repo, {here: "fn a() -> u8 { 1 }\n"}, "head", 1_790_000_000 + DAY + 1)
    workspace = tmp_path / "workspace"
    (workspace / "xtask").mkdir(parents=True)
    (workspace / "xtask" / "verus.toml").write_text(
        '[crates]\nverified = ["c"]\n', encoding="utf-8"
    )
    (workspace / "crates" / "c" / "src").mkdir(parents=True)
    (workspace / "crates" / "c" / "src" / "lib.rs").write_text(
        "#[verus_spec(ensures true)]\nfn proved() {}\n", encoding="utf-8"
    )
    seen: list[tuple[str, ...]] = []

    def cargo(*argv: str) -> str:
        seen.append(argv)
        return json.dumps(
            [
                entry(here, 2, "replace proved with ()", package="c"),
                entry(here, 9, "replace plain with ()", package="c"),
            ]
        )

    plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True)
    assert nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=cargo, root=workspace) == 0
    (argv,) = seen
    # No pattern among the arguments: cargo-mutants fails on those of a day of proofs (#5958).
    assert argv[:5] == ("cargo", "mutants", "--list", "--json", "--in-diff") and len(argv) == 6
    planned = json.loads((tmp_path / "plan" / nm.PLANNED_FILE).read_text(encoding="utf-8"))
    assert planned == {here: [f"{here}:9:9: replace plain with ()"]}


def test_exclude_args_are_one_a_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    exclusions_of(tmp_path, "#[verus_verify]\nfn f() -> u8 { 1 }\n")
    assert nm.main(["exclude-args", "--root", str(tmp_path)]) == 0
    lines = capsys.readouterr().out.splitlines()
    assert len(lines) == 2 and lines[0] == "--exclude-re"
    assert nm.main(["exclude-args", "--root", str(tmp_path / "nowhere")]) == 0
    assert capsys.readouterr().out == ""


# --- The spec-gap night (#4122) ----------------------------------------------------------


def spec_workspace(
    tmp_path: Path, source: str = "#[verus_spec(ensures true)]\nfn proved() {}\n"
) -> Path:
    """A workspace whose crate `c` is verified, with a proof budget for it."""
    workspace = tmp_path / "workspace"
    (workspace / "xtask").mkdir(parents=True)
    (workspace / "xtask" / "verus.toml").write_text(
        '[crates]\nverified = ["c"]\n', encoding="utf-8"
    )
    (workspace / "crates" / "c" / "src").mkdir(parents=True)
    (workspace / "crates" / "c" / "src" / "lib.rs").write_text(source, encoding="utf-8")
    (workspace / "tests" / "bench").mkdir(parents=True)
    (workspace / "tests" / "bench" / "verus.toml").write_text(
        "[seconds]\nc = 20.5\n\n[budget]\nc = 900.0\n", "utf-8"
    )
    return workspace


def test_the_selection_is_the_exclusions_patterns_passed_as_re(tmp_path: Path) -> None:
    workspace = spec_workspace(tmp_path)
    patterns = nm.proved_exclusions(workspace)
    assert len(patterns) == 1
    assert nm.selection_args(workspace) == ["--re", patterns[0]]
    assert nm.exclusion_args(workspace) == ["--exclude-re", patterns[0]]


def test_exclude_args_select_prints_re_arguments_and_nothing_when_nothing_is_proved(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    workspace = spec_workspace(tmp_path)
    assert nm.main(["exclude-args", "--select", "--root", str(workspace)]) == 0
    lines = capsys.readouterr().out.splitlines()
    assert lines[0] == "--re" and lines[1].startswith("^crates/c/src/lib\\.rs:")
    bare = spec_workspace(tmp_path / "bare", "fn plain() {}\n")
    assert nm.main(["exclude-args", "--select", "--root", str(bare)]) == 0
    assert capsys.readouterr().out == ""


def test_a_spec_gap_mutant_costs_its_crates_proof_and_its_tests(tmp_path: Path) -> None:
    workspace = spec_workspace(tmp_path)
    assert nm.spec_seeds(workspace) == {"c": round(20.5 + nm.DEFAULT_SECONDS, 1)}
    # A crate with no known time is planned at the default one: its budget is the solver's work.
    (workspace / "tests" / "bench" / "verus.toml").write_text(
        "[budget]\nc = 900.0\n", encoding="utf-8"
    )
    assert nm.spec_seeds(workspace) == {
        "c": round(nm.SPEC_DEFAULT_PROOF_SECONDS + nm.DEFAULT_SECONDS, 1)
    }
    # A crate that xtask/verus.toml splits in parts takes the time of all of them.
    (workspace / "tests" / "bench" / "verus.toml").write_text(
        '[seconds]\n"c:1" = 300.5\n"c:2" = 200.0\n"cc:1" = 9000.0\nd = 1.0\n', encoding="utf-8"
    )
    assert nm.spec_seeds(workspace) == {"c": round(500.5 + nm.DEFAULT_SECONDS, 1)}
    # Its own entry, when it has one, is the whole.
    (workspace / "tests" / "bench" / "verus.toml").write_text(
        '[seconds]\nc = 7.0\n"c:1" = 300.5\n', encoding="utf-8"
    )
    assert nm.spec_seeds(workspace) == {"c": round(7.0 + nm.DEFAULT_SECONDS, 1)}
    # The workspace's own: every verified crate has a seed.
    assert set(nm.spec_seeds(ROOT)) == set(nm.verified_crates(ROOT))
    # `opentide-lower` is proved in parts: its seed counts all of them, never the default.
    table = tomllib.loads((ROOT / "tests" / "bench" / "verus.toml").read_text(encoding="utf-8"))
    parts = sum(
        seconds for name, seconds in table["seconds"].items() if name.startswith("opentide-lower:")
    )
    assert nm.spec_seeds(ROOT)["opentide-lower"] >= parts


def test_the_spec_plan_lists_only_the_proved_mutants_from_its_own_state(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    base = commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    commit(repo, {"crates/c/src/lib.rs": "fn proved() {}\n"}, "head", 1_790_000_100)
    workspace = spec_workspace(tmp_path)
    gh = FakeGh(
        {
            "repos/o/r/actions/artifacts": artifact_listing(),
            "state": json.dumps({"schema": 2, "sha": base, "pending": {}, "costs": {}}),
        }
    )
    seen: list[tuple[str, ...]] = []

    def cargo(*argv: str) -> str:
        seen.append(argv)
        return json.dumps(
            [
                entry("crates/c/src/lib.rs", 2, "replace proved with ()", package="c"),
                entry("crates/c/src/lib.rs", 9, "replace plain with ()", package="c"),
            ]
        )

    outputs, summary = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=False, kind="spec")
    assert nm.plan(args, run_gh=gh, git=git_in(repo), cargo=cargo, root=workspace) == 0
    (listing,) = seen
    # The patterns are held against the list, never passed: cargo-mutants fails on many (#5958).
    assert "--re" not in listing and "--exclude-re" not in listing
    assert read_outputs(outputs)["count"] == "1" and read_outputs(outputs)["base"] == base
    # Its own base: the artifact asked for is the spec night's, not the tests' night's.
    asked = [call for call in gh.calls if call[0] == "api" and "artifacts" in call[1]]
    assert "name=spec-gaps-state" in asked[0][1]
    assert any(call[:2] == ("run", "download") and "spec-gaps-state" in call for call in gh.calls)
    assert "Spec-gap mutants plan" in summary.read_text(encoding="utf-8")
    # The shards are costed by proof time plus test time, not the tests' seeds alone.
    shards = json.loads((tmp_path / "plan" / nm.SHARDS_FILE).read_text(encoding="utf-8"))
    assert shards[0]["seconds"] == round(20.5 + nm.DEFAULT_SECONDS)


FIELD = "delete field a from struct S expression in "


@pytest.mark.parametrize(("kind", "planned"), [("spec", {"c": 1}), ("tests", {"c": 1, "x": 1})])
def test_the_plan_reads_the_deleted_fields_that_cargo_mutants_lists_for_every_function(
    repo: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    kind: str,
    planned: dict[str, int],
) -> None:
    """Run 51480787614: cargo-mutants holds a deleted struct field to no `--re` and no
    `--exclude-re`, so the spec-gap night planned two crates with no proof, and their shards'
    baselines failed. Each night takes its own functions' fields."""
    files = ("crates/c/src/lib.rs", "crates/x/src/lib.rs")
    commit(repo, dict.fromkeys(files, "fn a() {}\n"), "base", 1_790_000_000)
    commit(repo, dict.fromkeys(files, "fn a() -> u8 { 1 }\n"), "head", 1_790_000_000 + DAY + 1)
    listed = [
        entry("crates/c/src/lib.rs", 2, FIELD + "proved", package="c"),
        entry("crates/c/src/lib.rs", 9, FIELD + "plain", package="c"),
        entry("crates/x/src/lib.rs", 2, FIELD + "proved", package="x"),
    ]
    plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True, kind=kind)
    workspace = spec_workspace(tmp_path)
    nm.plan(
        args,
        run_gh=FakeGh(),
        git=git_in(repo),
        cargo=lambda *_argv: json.dumps(listed),
        root=workspace,
    )
    shards = json.loads((tmp_path / "plan" / nm.SHARDS_FILE).read_text(encoding="utf-8"))
    assert {name for shard in shards for name in shard["packages"]} == set(planned)
    assert sum(shard["mutants"] for shard in shards) == sum(planned.values())


@pytest.mark.parametrize(("kind", "filed"), [("spec", "a"), ("tests", "b")])
def test_the_report_counts_only_the_nights_own_mutants(
    night: dict[str, Any], monkeypatch: pytest.MonkeyPatch, kind: str, filed: str
) -> None:
    """`a` is proved: its survivor is the spec-gap night's, and `b`'s the tests' night's."""
    pattern = r"^src/lib\.rs:\d+:\d+: (?:replace (?:a) -> |.* in (?:a)$)"
    args = night["args"]
    monkeypatch.setattr(nm, "proved_exclusions", lambda _root, _files: [pattern])
    gh = FakeGh()
    find(night, gh, kind)
    nm.file_report(args, run_gh=gh)
    bodies = "\n".join(issue["body"] for issue in gh.issues)
    survivors = {"a": "replace == with != in a", "b": "replace > with >= in b"}
    ours = survivors.pop(filed)
    assert ours in bodies
    assert all(other not in bodies for other in survivors.values())
    summary = night["summary"].read_text(encoding="utf-8")
    assert ("1 caught, 1 missed" if kind == "spec" else "0 caught, 3 missed") in summary


def test_with_nothing_proved_the_spec_plan_lists_nothing_rather_than_everything(
    repo: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """An empty `--re` selects every mutant of the diff: the plan must not ask."""
    commit(repo, {"src/a.rs": "fn a() {}\n"}, "base", 1_790_000_000)
    commit(repo, {"src/a.rs": "fn a() -> u8 { 1 }\n"}, "head", 1_790_000_000 + DAY + 1)
    workspace = spec_workspace(tmp_path, "fn plain() {}\n")

    def cargo(*argv: str) -> str:
        raise AssertionError("a plan with nothing proved lists no mutant")

    outputs, _ = plan_env(tmp_path, monkeypatch)
    args = argparse.Namespace(out=tmp_path / "plan", no_state=True, kind="spec")
    assert nm.plan(args, run_gh=FakeGh(), git=git_in(repo), cargo=cargo, root=workspace) == 0
    assert read_outputs(outputs)["count"] == "0"
