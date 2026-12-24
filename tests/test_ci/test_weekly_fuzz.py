"""scripts/ci/weekly_fuzz.py: the weekly fuzz checks (engine-fuzz-weekly.yml, #2783).

The mutation score of the replay: the sample, its shards, one issue per crate. The
differentials: the week's new corpus entries, the pinned last release, and the comparison
of its `validate query --json` with the current binary's, on fixture outputs. gh and
cargo are fakes that answer from a table; the binaries are fakes that print recorded JSON.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import re
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location(
    "weekly_fuzz", ROOT / "scripts" / "ci" / "weekly_fuzz.py"
)
assert _SPEC is not None and _SPEC.loader is not None
wf: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("weekly_fuzz", wf)
_SPEC.loader.exec_module(wf)
nm = wf.nm


def entry(file: str, line: int, description: str, *, package: str, fn: str = "f") -> dict:
    return {
        "name": f"{file}:{line}:5: {description}",
        "package": package,
        "file": file,
        "span": {"start": {"line": line, "column": 5}},
        "function": {"function_name": fn},
        "diff": f"--- a\n+++ b\n@@ -{line} @@\n-old\n+new\n",
    }


# --- Names and the sample ----------------------------------------------------------


def test_a_names_regex_matches_that_name_and_no_other() -> None:
    name = "crates/opentide-kuery/src/lib.rs:116:9: replace <impl Q for E>::f -> Vec<X> with vec![]"
    pattern = wf.rust_regex(name)
    assert pattern.startswith("^") and pattern.endswith("$")
    assert re.fullmatch(pattern, name)
    # A look-alike differs in one character the escapes keep literal.
    assert not re.search(
        wf.rust_regex("a.rs:1:1: replace f -> u8 with 0"), "a.rs:1:1: replace f -> u8 with 01"
    )
    assert not re.search(wf.rust_regex("a+b"), "aab")
    # Spaces, colons and arrows stay readable: only operators are escaped.
    assert wf.rust_regex("a b: c -> d") == "^a b: c \\-> d$"


@pytest.mark.parametrize("operator", list("\\.+*?()|[]{}^$#&~-"))
def test_every_regex_operator_is_escaped(operator: str) -> None:
    assert wf.rust_regex(f"x{operator}y") == f"^x\\{operator}y$"


def test_a_sample_is_bounded_ordered_and_the_same_for_the_same_seed() -> None:
    names = [f"m{i:03d}" for i in range(50)]
    first = wf.sample(names, 10, "2026-W49:c")
    assert len(first) == 10 and first == sorted(first) and set(first) <= set(names)
    assert wf.sample(list(reversed(names)), 10, "2026-W49:c") == first
    assert wf.sample(names, 10, "2026-W50:c") != first
    assert wf.sample(names, 200, "s") == names


def test_the_week_is_the_iso_week() -> None:
    import datetime

    assert wf.week_seed(datetime.date(2026, 12, 6)) == "2026-W49"
    assert wf.week_seed(datetime.date(2027, 1, 1)) == "2026-W53"


def test_every_parser_crate_is_a_workspace_crate_and_a_fuzz_target_reads_it() -> None:
    crates = {p.name for p in (ROOT / "crates").iterdir() if (p / "Cargo.toml").is_file()}
    assert set(wf.PARSER_CRATES) <= crates
    assert len(set(wf.PARSER_CRATES)) == len(wf.PARSER_CRATES)


# --- Shards ------------------------------------------------------------------------


def test_the_sample_is_packed_and_a_crate_over_the_budget_is_sliced_without_loss() -> None:
    samples = {"big": [f"b{i}" for i in range(10)], "a": ["a1", "a2"], "b": ["b1"]}
    shards = wf.plan_replay_shards(samples, budget=300, seconds=100.0)
    assert len(shards) >= 3
    for crate, names in samples.items():
        got = [n for s in shards for n in s.names.get(crate, [])]
        assert sorted(got) == sorted(names), crate
    assert all(s.seconds <= 300 + 1e-6 for s in shards)
    # Two small crates share a shard.
    small = [s for s in shards if "a" in s.names]
    assert small and "b" in small[0].names


def test_a_shards_arguments_name_the_crates_the_replay_and_each_mutant() -> None:
    shard = wf.ReplayShard(
        {
            "opentide-lucene": ["a.rs:1:1: replace f -> u8 with 0"],
            "opentide-kql": ["b.rs:2:2: delete !"],
        },
        10.0,
    )
    argv = shard.arguments()
    assert argv[:4] == ["--package", "opentide-kql", "--package", "opentide-lucene"]
    assert argv[4:6] == ["--test-package", "opentide-fuzz"]
    assert [argv[i + 1] for i, a in enumerate(argv) if a == "--re"] == [
        wf.rust_regex("b.rs:2:2: delete !"),
        wf.rust_regex("a.rs:1:1: replace f -> u8 with 0"),
    ]
    assert wf.ReplayShard.from_json(shard.to_json()) == shard


def plan_args(tmp_path: Path, **over: Any) -> argparse.Namespace:
    metadata = tmp_path / "metadata.json"
    metadata.write_text(json.dumps({"packages": []}), encoding="utf-8")
    values = {
        "out": tmp_path / "plan",
        "root": tmp_path,
        "per_crate": 3,
        "crates": "opentide-kql,opentide-lucene",
        "seed": "s",
        "metadata": metadata,
    }
    return argparse.Namespace(**{**values, **over})


def listing(crate: str, count: int) -> str:
    return json.dumps(
        [
            entry(f"crates/{crate}/src/lib.rs", i + 1, f"replace {i} with {i + 1}", package=crate)
            for i in range(count)
        ]
    )


def test_the_plan_samples_each_crate_and_writes_the_shards(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    outputs = tmp_path / "outputs"
    monkeypatch.setenv("GITHUB_OUTPUT", str(outputs))
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    asked: list[Sequence[str]] = []

    def cargo(*argv: str, cwd: Path | None = None) -> str:
        asked.append(argv)
        return listing(argv[argv.index("--package") + 1], 8)

    assert wf.plan_mutants(plan_args(tmp_path), cargo=cargo) == 0
    assert [a[a.index("--package") + 1] for a in asked] == ["opentide-kql", "opentide-lucene"]
    shards = json.loads((tmp_path / "plan" / wf.SHARDS_FILE).read_text())
    assert sum(len(v) for s in shards for v in s["names"].values()) == 6
    assert dict(line.split("=", 1) for line in outputs.read_text().splitlines())[
        "shard-count"
    ] == str(len(shards))
    assert "| opentide-kql | 8 | 0 | 3 |" in (tmp_path / "summary.md").read_text()


def test_the_plan_refuses_a_crate_that_is_not_a_parser_and_one_with_no_mutant(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    with pytest.raises(ValueError, match="not parser crates: opentide-cli"):
        wf.plan_mutants(plan_args(tmp_path, crates="opentide-cli"), cargo=lambda *a, **k: "[]")
    with pytest.raises(ValueError, match="lists no mutant"):
        wf.plan_mutants(plan_args(tmp_path, crates="opentide-kql"), cargo=lambda *a, **k: "[]")


# --- What the sample leaves out ----------------------------------------------------

LUCENE = """\
pub fn debug_kinds(s: &str) -> u8 {
    s.len() as u8 + 1
}
pub fn debug_kinds_of(s: &str) -> u8 {
    s.len() as u8 + 2
}
fn scan(a: bool) -> u8 {
    #[cfg(test)]
    if !a {
        return 1;
    }
    #[cfg(not(test))]
    let _ = a + 0;
    3
}
"""


def spanned(file: str, line: int, end: int, description: str, *, package: str, fn: str) -> dict:
    listed = entry(file, line, description, package=package, fn=fn)
    listed["span"]["end"] = {"line": end, "column": 9}
    return listed


def unreached_repo(root: Path) -> dict[str, list[dict]]:
    """Three crates: what each lists, a mutant of `UNREACHED` code, of `#[cfg(test)]` code
    and of code the replay's build runs in each."""
    lucene = "crates/opentide-lucene/src/lib.rs"
    for file, text in {
        lucene: LUCENE,
        "crates/opentide-kuery/src/lib.rs": "pub fn debug_kinds() -> u8 {\n    1 + 1\n}\n",
        "crates/opentide-parse/src/conformance.rs": "fn check() -> u8 {\n    1 + 1\n}\n",
        "crates/opentide-parse/src/debug.rs": "fn debug_tree() -> u8 {\n    1 + 1\n}\n",
    }.items():
        (root / file).parent.mkdir(parents=True, exist_ok=True)
        (root / file).write_text(text, encoding="utf-8")
    lu, ku, pa = "opentide-lucene", "opentide-kuery", "opentide-parse"
    return {
        lu: [
            spanned(lucene, 2, 2, "replace + with - in debug_kinds", package=lu, fn="debug_kinds"),
            spanned(
                lucene, 5, 5, "replace + with - in debug_kinds_of", package=lu, fn="debug_kinds_of"
            ),
            spanned(lucene, 9, 9, "delete ! in scan", package=lu, fn="scan"),
            spanned(lucene, 8, 14, "replace scan -> u8 with 0", package=lu, fn="scan"),
            spanned(lucene, 13, 13, "replace + with - in scan", package=lu, fn="scan"),
        ],
        ku: [
            spanned(
                "crates/opentide-kuery/src/lib.rs",
                2,
                2,
                "replace + with - in debug_kinds",
                package=ku,
                fn="debug_kinds",
            ),
        ],
        pa: [
            spanned(
                "crates/opentide-parse/src/conformance.rs",
                2,
                2,
                "replace + with - in check",
                package=pa,
                fn="check",
            ),
            spanned(
                "crates/opentide-parse/src/debug.rs",
                2,
                2,
                "replace + with - in debug_tree",
                package=pa,
                fn="debug_tree",
            ),
        ],
    }


def test_the_plan_leaves_out_code_no_target_reaches_and_samples_the_rest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "outputs"))
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    listed = unreached_repo(tmp_path)

    def cargo(*argv: str, cwd: Path | None = None) -> str:
        return json.dumps(listed[argv[argv.index("--package") + 1]])

    args = plan_args(
        tmp_path, per_crate=100, crates="opentide-lucene,opentide-kuery,opentide-parse"
    )
    assert wf.plan_mutants(args, cargo=cargo) == 0
    shards = json.loads((tmp_path / "plan" / wf.SHARDS_FILE).read_text())
    sampled = sorted(n for s in shards for names in s["names"].values() for n in names)
    lucene = "crates/opentide-lucene/src/lib.rs"
    assert sampled == sorted(
        [
            # A function named like a left-out one, in its file, is not it.
            f"{lucene}:5:5: replace + with - in debug_kinds_of",
            # A body replaced whole is code the replay runs, though its first statement is a test's.
            f"{lucene}:8:5: replace scan -> u8 with 0",
            # `#[cfg(not(test))]`: what the replay's build compiles.
            f"{lucene}:13:5: replace + with - in scan",
            # Kibana KQL's `debug_kinds` is the `gate` check's: kept, in another crate's file.
            "crates/opentide-kuery/src/lib.rs:2:5: replace + with - in debug_kinds",
            # `debug_tree` is kept: Kibana KQL's `debug_parse` prints through it.
            "crates/opentide-parse/src/debug.rs:2:5: replace + with - in debug_tree",
        ]
    )
    summary = (tmp_path / "summary.md").read_text()
    assert "| opentide-lucene | 5 | 2 | 3 |" in summary
    assert "| opentide-kuery | 1 | 0 | 1 |" in summary
    assert "| opentide-parse | 2 | 1 | 1 |" in summary


def test_a_crate_whose_every_mutant_is_left_out_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    listed = unreached_repo(tmp_path)
    only = [listed["opentide-parse"][0]]
    with pytest.raises(ValueError, match="opentide-parse: every mutant is left out"):
        wf.plan_mutants(
            plan_args(tmp_path, crates="opentide-parse"), cargo=lambda *a, **k: json.dumps(only)
        )


def test_each_left_out_mutant_gives_its_reason(tmp_path: Path) -> None:
    listed = unreached_repo(tmp_path)
    mutants = [nm.Mutant.from_json(e) for e in listed["opentide-lucene"] + listed["opentide-parse"]]
    reasons = [wf.unreached(m, tmp_path, {}, {}) for m in mutants]
    lucene, conformance = (
        next(u for u in wf.UNREACHED if u.file == f) for f in (mutants[0].file, mutants[5].file)
    )
    assert reasons == [
        lucene.reason,
        "",
        "a `cfg` the replay's build leaves out",
        "",
        "",
        conformance.reason,
        "",
    ]


def test_every_entry_left_out_names_a_file_and_functions_that_exist() -> None:
    files = [u.file for u in wf.UNREACHED]
    assert len(files) == len(set(files))
    for entry_ in wf.UNREACHED:
        assert entry_.reason.strip(), entry_.file
        assert entry_.file.split("/")[1] in wf.PARSER_CRATES, entry_.file
        text = (ROOT / entry_.file).read_text(encoding="utf-8")
        for function in entry_.functions:
            name = function.rsplit("::", 1)[-1]
            assert re.search(rf"\bfn {re.escape(name)}\b", text), f"{entry_.file}: no fn {name}"


def calls_from_other_crates() -> dict[str, list[tuple[str, int, str]]]:
    """Each line of a crate's or a binding's `src/` that names a parser crate's path
    (`opentide_kql::`), by that crate's identifier, outside a comment."""
    found: dict[str, list[tuple[str, int, str]]] = {}
    sources = sorted([*ROOT.glob("crates/*/src/**/*.rs"), *ROOT.glob("bindings/*/src/**/*.rs")])
    idents = {c.replace("-", "_") for c in wf.PARSER_CRATES}
    for path in sources:
        rel = path.relative_to(ROOT).as_posix()
        for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            if "opentide_" not in line or line.lstrip().startswith("//"):
                continue
            for ident in idents:
                if f"{ident}::" in line:
                    found.setdefault(ident, []).append((rel, number, line))
    return found


@pytest.fixture(scope="module")
def outside_calls() -> dict[str, list[tuple[str, int, str]]]:
    return calls_from_other_crates()


def callers(calls: dict[str, list[tuple[str, int, str]]], file: str, function: str) -> list[str]:
    """The lines of another crate that name `function` of `file`'s crate (a call by path
    or an import of it on one line) in code the replay's build compiles. Calls inside the
    function's own crate are not read here (checked by hand when an entry is added)."""
    crate = file.split("/")[1]
    own = f"crates/{crate}/"
    name = re.compile(rf"\b{re.escape(function.rsplit('::', 1)[-1])}\b")
    cache: dict[Path, tuple[str, list[tuple[int, int]]]] = {}
    found = []
    for rel, number, line in calls.get(crate.replace("-", "_"), []):
        if rel.startswith(own) or not name.search(line):
            continue
        at = nm.Mutant(name="", package="", file=rel, line=number, function="", description="")
        if not nm.is_gated(at, ROOT, {}, cache, wf.REPLAY_CFGS):
            found.append(f"{rel}:{number}")
    return found


def test_no_function_left_out_is_called_from_code_the_replay_runs(
    outside_calls: dict[str, list[tuple[str, int, str]]],
) -> None:
    called = {
        f"{u.file} {f}": where
        for u in wf.UNREACHED
        for f in u.functions
        if (where := callers(outside_calls, u.file, f))
    }
    assert called == {}


def test_the_callers_check_sees_the_targets_calls_and_not_the_censuses(
    outside_calls: dict[str, list[tuple[str, int, str]]],
) -> None:
    # The `gate` check calls Kibana KQL's `debug_kinds`, the connectors' backtest Exabeam's:
    # an entry for either would fail the test above.
    gate = "crates/opentide-fuzz/src/targets/lang/gate.rs"
    assert any(
        c.startswith(gate) for c in callers(outside_calls, "crates/opentide-kuery/src/lib.rs",
                                            "debug_kinds")
    )  # fmt: skip
    assert any(
        c.startswith("crates/opentide-connectors/")
        for c in callers(outside_calls, "crates/opentide-exabeam/src/lib.rs", "debug_kinds")
    )
    # Falco's `debug_kinds` is named by the generators' census, a `#[cfg(test)]` module.
    named = [r for r, _, line in outside_calls["opentide_falco"] if "debug_kinds" in line]
    assert "crates/opentide-fuzz/src/generate/query/validity.rs" in named
    assert callers(outside_calls, "crates/opentide-falco/src/lib.rs", "debug_kinds") == []


# --- The report --------------------------------------------------------------------


class FakeGh:
    """gh: the issues already labelled `fuzz-mutants`, and what is filed."""

    def __init__(self, existing: Sequence[str] = ()) -> None:
        self.existing = list(existing)
        self.filed: list[dict[str, Any]] = []
        self.labels: list[str] = []
        self.queried: list[str] = []

    def __call__(self, *argv: str, stdin: str | None = None) -> str:
        if argv[:2] == ("api", "-X"):
            payload = json.loads(stdin or "{}")
            if argv[3].endswith("/labels"):
                self.labels.append(payload["name"])
                return ""
            self.filed.append(payload)
            return f"https://github.com/o/r/issues/{len(self.filed)}\n"
        if "/labels/" in argv[1]:
            raise subprocess.CalledProcessError(1, argv, stderr="HTTP 404: Not Found")
        if "/issues?labels=" in argv[1]:
            self.queried.append(argv[1])
            page = int(argv[1].rsplit("page=", 1)[1])
            return "".join(
                json.dumps(b) + "\n" for b in self.existing[(page - 1) * 100 : page * 100]
            )
        return ""


def write_shard(
    folder: Path, listed: list[dict], outcomes: dict[str, list[str]], status: int
) -> None:
    out = folder / "mutants.out"
    out.mkdir(parents=True)
    (out / "mutants.json").write_text(json.dumps(listed), encoding="utf-8")
    for outcome, names in outcomes.items():
        (out / f"{outcome}.txt").write_text("".join(f"{n}\n" for n in names), encoding="utf-8")
    (folder / "status").write_text(f"{status}\n", encoding="utf-8")


@pytest.fixture
def week(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> dict[str, Any]:
    """Two crates: kql with two survivors, lucene with one and one Windows-only; one kql
    survivor is already held by an issue."""
    root = tmp_path / "repo"
    (root / "crates/opentide-kql/src").mkdir(parents=True)
    (root / "crates/opentide-lucene/src").mkdir(parents=True)
    (root / "crates/opentide-kql/src/lib.rs").write_text("fn a() {}\nfn b() {}\n")
    (root / "crates/opentide-lucene/src/lib.rs").write_text(
        "fn c() {}\n#[cfg(windows)]\nfn w() {}\n"
    )
    a = entry(
        "crates/opentide-kql/src/lib.rs", 1, "replace a with ()", package="opentide-kql", fn="a"
    )
    held = entry(
        "crates/opentide-kql/src/lib.rs", 2, "replace b with ()", package="opentide-kql", fn="b"
    )
    c = entry(
        "crates/opentide-lucene/src/lib.rs",
        1,
        "replace c with ()",
        package="opentide-lucene",
        fn="c",
    )
    w = entry(
        "crates/opentide-lucene/src/lib.rs",
        3,
        "replace w with ()",
        package="opentide-lucene",
        fn="w",
    )
    caught = entry(
        "crates/opentide-lucene/src/lib.rs", 1, "delete c", package="opentide-lucene", fn="c"
    )
    every = [a, held, c, w, caught]
    key = nm.keys([nm.Mutant.from_json(e) for e in every])[held["name"]]
    shards = tmp_path / "shards"
    write_shard(shards / "replay-shard-0", [a, held], {"missed": [a["name"], held["name"]]}, 2)
    write_shard(
        shards / "replay-shard-1",
        [c, w, caught],
        {"missed": [c["name"], w["name"]], "caught": [caught["name"]]},
        2,
    )
    (tmp_path / "plan").mkdir()
    metadata = tmp_path / "metadata.json"
    metadata.write_text(
        json.dumps(
            {
                "packages": [
                    {"name": "opentide-kql", "features": {}},
                    {"name": "opentide-lucene", "features": {}},
                ]
            }
        )
    )
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_RUN_ID", "99")
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))

    def cargo(*argv: str, cwd: Path | None = None) -> str:
        files = {argv[i + 1] for i, x in enumerate(argv) if x == "-f"}
        return json.dumps([e for e in every if e["file"] in files])

    args = argparse.Namespace(
        shards=shards,
        shard_count=2,
        plan=tmp_path / "plan",
        head="abc",
        corpus_run="42",
        root=root,
        metadata=metadata,
        file_issues=True,
        known=False,
        dry_run_dir=None,
    )
    return {
        "args": args,
        "cargo": cargo,
        "summary": summary,
        "gh": FakeGh([f"x <!-- fuzz-mutants-keys: {key} -->"]),
        "held": held,
        "a": a,
    }


def report(week: dict[str, Any]) -> FakeGh:
    wf.mutants_report(week["args"], run_gh=week["gh"], cargo=week["cargo"])
    return week["gh"]


def test_the_report_files_one_issue_per_crate_for_new_survivors_only(week: dict[str, Any]) -> None:
    gh = report(week)
    titles = sorted(i["title"] for i in gh.filed)
    assert titles == [
        "Fuzz replay mutation testing: 1 survivor in opentide-kql",
        "Fuzz replay mutation testing: 1 survivor in opentide-lucene",
    ]
    for issue in gh.filed:
        assert issue["labels"] == ["area:fuzzing", "fuzz-mutants"]
        assert re.search(r"<!-- fuzz-mutants-keys: [0-9a-f ]+ -->\n$", issue["body"])
        assert (
            "--test-package opentide-fuzz" in issue["body"] and "-- --test replay" in issue["body"]
        )
        assert "run 42" in issue["body"]
    kql = next(i for i in gh.filed if "opentide-kql" in i["title"])
    assert "replace a with ()" in kql["body"] and "replace b with ()" not in kql["body"]
    assert gh.labels == ["fuzz-mutants", "area:fuzzing"]
    # Its keys are looked up under its own label, not the nightly's `mutants`.
    assert all("labels=fuzz-mutants" in q for q in gh.queried)
    text = week["summary"].read_text()
    assert "Replay mutation score" in text
    assert "1 already reported, 2 new" in text and "left out by a `cfg`" in text
    assert "caught" in text and "missed" in text


def test_a_second_report_of_the_same_week_files_nothing(week: dict[str, Any]) -> None:
    first = report(week)
    keys = " ".join(
        re.search(r"fuzz-mutants-keys: ([0-9a-f ]+) -->", i["body"]).group(1) for i in first.filed
    )
    again = FakeGh([f"<!-- fuzz-mutants-keys: {keys} -->", week["gh"].existing[0]])
    week["gh"] = again
    report(week)
    assert again.filed == []


def test_the_nightlys_label_does_not_hold_the_replays_keys(week: dict[str, Any]) -> None:
    key = nm.keys([nm.Mutant.from_json(week["a"]), nm.Mutant.from_json(week["held"])])[
        week["a"]["name"]
    ]
    # An issue of the nightly (its marker) holding a's key is no reason to skip the replay's.
    week["gh"].existing.append(f"y <!-- mutants-keys: {key} -->")
    gh = report(week)
    assert any("opentide-kql" in i["title"] for i in gh.filed)


def test_off_development_nothing_is_filed_and_the_issues_are_written(
    week: dict[str, Any], tmp_path: Path
) -> None:
    week["args"].file_issues = False
    week["args"].known = True
    week["args"].dry_run_dir = tmp_path / "dry"
    gh = report(week)
    assert gh.filed == [] and gh.labels == []
    assert sorted(p.name for p in (tmp_path / "dry").iterdir()) == [
        "opentide-kql.md",
        "opentide-lucene.md",
    ]
    assert "not filed" in week["summary"].read_text()


def test_a_single_shard_downloaded_straight_into_the_folder_is_read(
    week: dict[str, Any], tmp_path: Path
) -> None:
    only = tmp_path / "only"
    (tmp_path / "shards" / "replay-shard-0").rename(only)
    week["args"].shards = only
    week["args"].shard_count = 1
    report(week)
    assert "2 mutants sampled in 1 shard(s)" in week["summary"].read_text()


def test_a_shard_that_did_not_report_is_named(week: dict[str, Any], tmp_path: Path) -> None:
    (tmp_path / "shards" / "replay-shard-1" / "status").unlink()
    report(week)
    assert "Shard(s) 1 did not report" in week["summary"].read_text()


def test_a_survivor_only_the_replays_build_compiles_is_reported_and_a_tests_is_not(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The replay builds the crate without `cfg(test)`: `#[cfg(not(test))]` code is what it
    # ran, `#[cfg(test)]` code it never compiled. The nightly's test build reads them the
    # other way round.
    root = tmp_path / "repo"
    file = "crates/opentide-lucene/src/lib.rs"
    (root / file).parent.mkdir(parents=True)
    (root / file).write_text(
        "#[cfg(not(test))]\nfn live() -> u8 {\n    1\n}\n#[cfg(test)]\nfn tested() -> u8 {\n"
        "    2\n}\n",
        encoding="utf-8",
    )
    lu = "opentide-lucene"
    live = entry(file, 3, "replace live -> u8 with 0", package=lu, fn="live")
    tested = entry(file, 7, "replace tested -> u8 with 0", package=lu, fn="tested")
    write_shard(tmp_path / "shards", [live, tested], {"missed": [live["name"], tested["name"]]}, 2)
    metadata = tmp_path / "metadata.json"
    metadata.write_text(json.dumps({"packages": [{"name": lu, "features": {}}]}))
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    args = argparse.Namespace(
        shards=tmp_path / "shards", shard_count=1, plan=tmp_path / "plan", head="abc",
        corpus_run="42", root=root, metadata=metadata, file_issues=False, known=False,
        dry_run_dir=None,
    )  # fmt: skip
    every = [live, tested]
    wf.mutants_report(args, run_gh=FakeGh(), cargo=lambda *a, **k: json.dumps(every))
    text = summary.read_text()
    assert "2 survived: 1 in code the replay's build leaves out" in text
    assert f"- `{live['name']}`" in text
    assert f"- left out by a `cfg`: `{tested['name']}`" in text
    assert f"- left out by a `cfg`: `{live['name']}`" not in text


@pytest.mark.parametrize(
    ("outcomes", "code"),
    [
        ({"unviable": 2}, 1),
        ({}, 1),
        ({"unviable": 1, "caught": 1}, 0),
        ({"missed": 1}, 0),
        ({"timeout": 1}, 0),
    ],
)
def test_a_run_that_tested_no_mutant_is_red(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, outcomes: dict[str, int], code: int
) -> None:
    """2026-12-23: "0 caught, 0 missed, 293 unviable", and the run was green."""
    listed = [
        entry("src/lib.rs", 1, f"replace a -> u8 with {n}", package="p", fn="a") for n in (0, 1)
    ]
    left = iter(m["name"] for m in listed)
    by_outcome = {outcome: [next(left) for _ in range(n)] for outcome, n in outcomes.items()}
    write_shard(tmp_path / "shards", listed, by_outcome, 0)
    (tmp_path / "metadata.json").write_text('{"packages": [{"name": "p", "features": {}}]}')
    (tmp_path / "src").mkdir()
    (tmp_path / "src" / "lib.rs").write_text("fn a() -> u8 { 2 }\n", encoding="utf-8")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    args = argparse.Namespace(
        shards=tmp_path / "shards", shard_count=1, plan=tmp_path / "plan", head="abc",
        corpus_run="42", root=tmp_path, metadata=tmp_path / "metadata.json", file_issues=False,
        known=False, dry_run_dir=None,
    )  # fmt: skip
    cargo = json.dumps(listed)
    assert wf.mutants_report(args, run_gh=FakeGh(), cargo=lambda *a, **k: cargo) == code


def test_groups_past_the_cap_fold_into_one_issue_that_names_its_crates() -> None:
    groups = [
        nm.Group(title="", reference=f"c{i}", mutants=[object()] * (20 - i)) for i in range(12)
    ]
    folded = wf.fold_groups(groups, 10)
    assert len(folded) == 10
    assert folded[-1].reference == "3 more crates"
    assert folded[-1].title == "c9, c10, c11"
    assert len(folded[-1].mutants) == 11 + 10 + 9
    assert wf.fold_groups(groups[:4], 10) == groups[:4]


# --- The week's new corpus entries -------------------------------------------------


def corpus(root: Path, files: dict[str, bytes]) -> Path:
    for rel, data in files.items():
        path = root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return root


def test_new_entries_are_those_last_weeks_corpus_does_not_hold_by_content(tmp_path: Path) -> None:
    now = corpus(
        tmp_path / "now", {"kql/a": b"1", "kql/b": b"2", "yara/c": b"3", "kql/.lock": b"x"}
    )
    before = corpus(tmp_path / "before", {"kql/renamed": b"1", "yara/c": b"3"})
    found = wf.new_inputs(now, before, 10, "s", ["kql", "yara", "spl"])
    assert {t: [p.name for p in files] for t, files in found.items()} == {"kql": ["b"]}


def test_without_last_weeks_corpus_every_entry_is_new_and_a_target_is_capped(
    tmp_path: Path,
) -> None:
    now = corpus(tmp_path / "now", {f"kql/{i}": str(i).encode() for i in range(30)})
    everything = wf.new_inputs(now, None, 100, "s", ["kql"])
    assert len(everything["kql"]) == 30
    capped = wf.new_inputs(now, None, 7, "s", ["kql"])
    assert len(capped["kql"]) == 7
    assert capped == wf.new_inputs(now, None, 7, "s", ["kql"])


def test_a_grown_corpus_is_read_through_its_corpus_folder(tmp_path: Path) -> None:
    now = corpus(tmp_path / "now", {"kql/corpus/a": b"1", "kql/crashes/z": b"2"})
    assert [p.name for p in wf.target_inputs(now, "kql")] == ["a"]


def test_the_vendor_feed_holds_the_five_languages_by_content_hash(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    now = corpus(tmp_path / "now", {"kql/a": b"a", "spl/b": b"b", "yara/c": b"c"})
    rows = {
        "kql/a": {
            "target": "kql",
            "id": "a" * 64,
            "platform": "",
            "profile": "file",
            "text": "T | take 1",
            "path": "kql/a",
        },
        "spl/b": {
            "target": "spl",
            "id": "b" * 64,
            "platform": "",
            "profile": "file",
            "text": "index=a",
            "path": "spl/b",
        },
        "yara/c": {
            "target": "yara",
            "id": "c" * 64,
            "platform": "",
            "profile": "file",
            "text": "  ",
            "path": "yara/c",
        },
    }
    binary = tmp_path / "fuzz-render"
    script = (
        "#!/usr/bin/env python3\nimport sys, json\n"
        f"rows = json.load(open({str(tmp_path / 'rows.json')!r}))\n"
        "for line in sys.stdin:\n    print(json.dumps(rows[line.strip()]))\n"
    )
    binary.write_text(script)
    binary.chmod(0o755)
    (tmp_path / "rows.json").write_text(json.dumps(rows))
    args = argparse.Namespace(
        corpus=now, previous=None, render=binary, out=tmp_path / "out", per_target=10, seed="s"
    )
    assert wf.new_entries(args) == 0
    queries = [
        json.loads(line) for line in (tmp_path / "out/queries.jsonl").read_text().splitlines()
    ]
    # A blank query is not fed; spl is compared with the release, not a vendor.
    assert sorted(q["target"] for q in queries) == ["kql", "spl"]
    assert [p.name for p in (tmp_path / "out/feed/kql").iterdir()] == ["a" * 16 + ".kql"]
    assert not (tmp_path / "out/feed/spl").exists()
    assert "no last week: all new" in (tmp_path / "summary.md").read_text()


def test_the_corpus_runs_are_the_newest_and_the_newest_a_week_older() -> None:
    def artifact(run: int, created: str, branch: str = "development", expired: bool = False) -> str:
        return json.dumps({"expired": expired, "run": run, "branch": branch, "created": created})

    listing = "\n".join(
        [
            artifact(5, "2026-12-06T03:00:00Z"),
            artifact(4, "2026-12-05T03:00:00Z"),
            artifact(3, "2026-11-29T02:00:00Z"),
            artifact(2, "2026-11-28T03:00:00Z"),
            artifact(9, "2026-11-20T03:00:00Z", branch="other"),
            artifact(8, "2026-11-29T01:00:00Z", expired=True),
        ]
    )
    assert wf.corpus_runs(lambda *a, **k: listing, "o/r", "development") == ("5", "3")
    assert wf.corpus_runs(
        lambda *a, **k: artifact(5, "2026-12-06T03:00:00Z"), "o/r", "development"
    ) == ("5", "")
    assert wf.corpus_runs(lambda *a, **k: "", "o/r", "development") == ("", "")


def test_a_branch_without_a_nightly_reads_developments_corpus(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "outputs"))
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setenv("BASE_BRANCH", "ci/some-change")
    listing = "\n".join(
        json.dumps({"expired": False, "run": run, "branch": branch, "created": created})
        for run, branch, created in (
            (7, "development", "2026-12-06T03:00:00Z"),
            (6, "development", "2026-11-29T03:00:00Z"),
        )
    )
    assert wf.corpus_runs_command(argparse.Namespace(), run_gh=lambda *a, **k: listing) == 0
    outputs = dict(line.split("=", 1) for line in (tmp_path / "outputs").read_text().splitlines())
    assert outputs == {"corpus-run": "7", "previous-run": "6"}
    # A branch with a nightly of its own reads that.
    monkeypatch.setenv("BASE_BRANCH", "development")
    assert wf.corpus_runs_command(argparse.Namespace(), run_gh=lambda *a, **k: "") == 0
    assert "No `fuzz-corpus` artifact" in (tmp_path / "summary.md").read_text()


# --- The last release --------------------------------------------------------------


def test_the_pinned_release_is_well_formed() -> None:
    pin = wf.read_pin()
    assert re.fullmatch(r"[0-9a-f]{64}", pin.sha256)
    assert pin.tag.startswith("v") and pin.tag.lstrip("v") in pin.asset
    assert pin.asset.endswith("x86_64-unknown-linux-gnu")


def test_a_pin_whose_asset_is_not_its_tag_or_whose_digest_is_short_is_refused(
    tmp_path: Path,
) -> None:
    pin = tmp_path / "pin.toml"
    pin.write_text('tag = "v1.2.0"\nasset = "opentide-v1.1.0-x"\nsha256 = "' + "a" * 64 + '"\n')
    with pytest.raises(ValueError, match="is not the tag"):
        wf.read_pin(pin)
    pin.write_text('tag = "v1.2.0"\nasset = "opentide-v1.2.0-x"\nsha256 = "abc"\n')
    with pytest.raises(ValueError, match="64 hex digits"):
        wf.read_pin(pin)


def test_a_binary_whose_sha256_is_not_the_pins_is_refused(tmp_path: Path) -> None:
    binary = tmp_path / "opentide"
    binary.write_bytes(b"release")
    wf.verify(binary, hashlib.sha256(b"release").hexdigest())
    wf.verify(binary, hashlib.sha256(b"release").hexdigest().upper())
    with pytest.raises(ValueError, match="the pin says"):
        wf.verify(binary, hashlib.sha256(b"replaced").hexdigest())


def release_gh(content: bytes, latest: str = "v1.2.0"):
    calls: list[tuple[str, ...]] = []

    def fake(*argv: str, stdin: str | None = None) -> str:
        calls.append(argv)
        if argv[:2] == ("release", "download"):
            out = Path(argv[argv.index("--dir") + 1])
            out.mkdir(parents=True, exist_ok=True)
            (out / argv[argv.index("--pattern") + 1]).write_bytes(content)
            return ""
        if argv[0] == "api":
            return latest + "\n"
        return ""

    return fake, calls


def pin_file(tmp_path: Path, content: bytes) -> Path:
    pin = tmp_path / "pin.toml"
    digest = hashlib.sha256(content).hexdigest()
    asset = "opentide-v1.2.0-x86_64-unknown-linux-gnu"
    pin.write_text(f'tag = "v1.2.0"\nasset = "{asset}"\nsha256 = "{digest}"\n')
    return pin


def test_the_release_is_downloaded_checked_and_made_executable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "outputs"))
    fake, calls = release_gh(b"binary")
    args = argparse.Namespace(out=tmp_path / "bin", pin=pin_file(tmp_path, b"binary"))
    assert wf.fetch_release(args, run_gh=fake) == 0
    binary = tmp_path / "bin" / "opentide-release"
    assert binary.read_bytes() == b"binary" and binary.stat().st_mode & 0o111
    assert calls[0][:3] == ("release", "download", "v1.2.0")
    assert "verified" in (tmp_path / "summary.md").read_text()
    assert "update `scripts/ci/last_release.toml`" not in (tmp_path / "summary.md").read_text()


def test_a_replaced_asset_never_becomes_executable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    fake, _ = release_gh(b"tampered")
    args = argparse.Namespace(out=tmp_path / "bin", pin=pin_file(tmp_path, b"binary"))
    with pytest.raises(ValueError, match="the pin says"):
        wf.fetch_release(args, run_gh=fake)
    assert not (tmp_path / "bin" / "opentide-release").exists()


def test_a_newer_release_than_the_pin_is_said_in_the_summary(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "outputs"))
    fake, _ = release_gh(b"binary", latest="v1.3.0")
    wf.fetch_release(
        argparse.Namespace(out=tmp_path / "bin", pin=pin_file(tmp_path, b"binary")), run_gh=fake
    )
    assert "The latest release is v1.3.0" in (tmp_path / "summary.md").read_text()


# --- The comparison: fixture outputs ----------------------------------------------


def output(exit_code: int, *codes: tuple[str, str]) -> str:
    """What `opentide --json validate query` prints, as the versions print it."""
    return json.dumps(
        {
            "exit_code": exit_code,
            "ok": exit_code == 0,
            "diagnostics": [{"code": c, "severity": s, "message": "m"} for s, c in codes],
            "failure": None,
        }
    )


ROW = {"id": "i" * 64, "target": "kql", "platform": "", "text": "T | where"}
OLD_CODES = frozenset({"kql_parse_error", "kql_unknown_table", "kql_old_name", "kql_dropped"})
NEW_CODES = frozenset({"kql_parse_error", "kql_unknown_table", "kql_new_name", "kql_added"})


def outcome(exit_code: int, *codes: tuple[str, str]) -> Any:
    return wf.Outcome.read(exit_code, output(exit_code, *codes))


def test_an_outcome_reads_the_exit_status_and_each_findings_severity_and_code() -> None:
    got = outcome(
        1,
        ("error", "kql_parse_error"),
        ("warning", "kql_where_not_first"),
        ("error", "kql_parse_error"),
    )
    assert got.exit == 1 and not got.accepted
    assert got.codes == {"error:kql_parse_error", "warning:kql_where_not_first"}
    assert outcome(0).accepted and outcome(0).codes == frozenset()
    assert wf.Outcome.read(1, "not json").failure == "not json"
    assert wf.Outcome.read(1, "[]").failure == "not an object"
    failed = wf.Outcome.read(1, json.dumps({"failure": {"code": "command_failed"}, "ok": False}))
    assert failed.failure == "command_failed" and failed.codes == frozenset()


def test_two_versions_that_say_the_same_agree() -> None:
    same = outcome(1, ("error", "kql_parse_error"))
    assert (
        wf.compare_outcomes(
            ROW, same, outcome(1, ("error", "kql_parse_error")), OLD_CODES, NEW_CODES
        )
        is None
    )
    assert wf.compare_outcomes(ROW, outcome(0), outcome(0), OLD_CODES, NEW_CODES) is None


def test_a_change_of_acceptance_not_explained_by_the_catalogs_is_a_disagreement() -> None:
    old, new = outcome(0), outcome(1, ("error", "kql_parse_error"))
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and found.kind == "acceptance" and not found.explained
    assert found.added == {"error:kql_parse_error"} and found.removed == frozenset()
    # The other way round: the last release rejected what the current accepts.
    found = wf.compare_outcomes(ROW, new, old, OLD_CODES, NEW_CODES)
    assert found is not None and found.kind == "acceptance" and not found.explained


def test_the_same_verdict_with_other_codes_is_a_codes_difference() -> None:
    old = outcome(1, ("error", "kql_parse_error"))
    new = outcome(1, ("error", "kql_parse_error"), ("warning", "kql_unknown_table"))
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and found.kind == "codes" and not found.explained
    assert found.added == {"warning:kql_unknown_table"}


def test_a_severity_that_moved_is_a_difference() -> None:
    old, new = (
        outcome(1, ("error", "kql_unknown_table")),
        outcome(1, ("warning", "kql_unknown_table"), ("error", "kql_parse_error")),
    )
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and found.removed == {"error:kql_unknown_table"}
    assert found.added == {"warning:kql_unknown_table", "error:kql_parse_error"}


def test_a_code_new_in_the_current_version_explains_a_difference() -> None:
    old = outcome(0)
    new = outcome(1, ("error", "kql_added"))
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and found.kind == "acceptance" and found.explained


def test_a_code_the_last_release_had_and_the_current_lacks_explains_a_difference() -> None:
    old = outcome(1, ("error", "kql_dropped"))
    found = wf.compare_outcomes(ROW, old, outcome(0), OLD_CODES, NEW_CODES)
    assert found is not None and found.explained and found.removed == {"error:kql_dropped"}


def test_a_renamed_code_is_explained_only_when_both_names_are_the_catalogs() -> None:
    old = outcome(1, ("error", "kql_old_name"))
    new = outcome(1, ("error", "kql_new_name"))
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and found.kind == "codes" and found.explained
    # The release's catalog never had the old name: the code vanished from nowhere.
    odd = wf.compare_outcomes(ROW, outcome(1, ("error", "kql_ghost")), new, OLD_CODES, NEW_CODES)
    assert odd is not None and not odd.explained
    # The current catalog lacks the new name: the binary reports a code it does not explain.
    undocumented = wf.compare_outcomes(
        ROW, old, outcome(1, ("error", "kql_secret")), OLD_CODES, NEW_CODES
    )
    assert undocumented is not None and not undocumented.explained


def test_a_difference_is_not_explained_when_only_part_of_it_is() -> None:
    old = outcome(1, ("error", "kql_old_name"))
    new = outcome(1, ("error", "kql_new_name"), ("warning", "kql_unknown_table"))
    found = wf.compare_outcomes(ROW, old, new, OLD_CODES, NEW_CODES)
    assert found is not None and not found.explained


def test_a_failure_that_only_one_version_reports_is_a_difference() -> None:
    plain = wf.Outcome(1, frozenset(), "")
    timed_out = wf.Outcome(124, frozenset(), "timeout")
    found = wf.compare_outcomes(ROW, plain, timed_out, OLD_CODES, NEW_CODES)
    assert found is not None and not found.explained
    assert (
        wf.compare_outcomes(
            ROW, plain, wf.Outcome(1, frozenset(), "command_failed"), OLD_CODES, NEW_CODES
        )
        is not None
    )


def test_a_catalog_is_the_codes_explain_lists() -> None:
    class Done:
        def __init__(self, stdout: str) -> None:
            self.stdout, self.returncode = stdout, 0

    listed = json.dumps({"codes": [{"code": "a", "meaning": "x"}, {"code": "b", "meaning": "y"}]})
    assert wf.catalog(Path("opentide"), call=lambda argv, **k: Done(listed)) == {"a", "b"}
    assert wf.catalog(Path("opentide"), call=lambda argv, **k: Done(json.dumps(["x", "y"]))) == {
        "x",
        "y",
    }
    assert wf.catalog(Path("opentide"), call=lambda argv, **k: Done("nope")) == frozenset()


class FakeBinaries:
    """Two binaries that print recorded JSON: the last release and the current."""

    def __init__(self) -> None:
        self.asked: list[list[str]] = []

    def __call__(self, argv: Sequence[str], cwd: Path | None = None, timeout: float = 0) -> Any:
        self.asked.append(list(argv))
        who = "old" if "release" in argv[0] else "new"
        if argv[1:3] == ["--json", "explain"]:
            codes = OLD_CODES if who == "old" else NEW_CODES
            out = json.dumps({"codes": [{"code": c} for c in sorted(codes)]})
        else:
            text = Path(argv[argv.index("--file") + 1]).read_text(encoding="utf-8")
            out = TABLE[(who, text)]
        return subprocess.CompletedProcess(argv, int(json.loads(out).get("exit_code", 0)), out, "")


TABLE = {
    # Both accept.
    ("old", "T | take 1"): output(0),
    ("new", "T | take 1"): output(0),
    # Both reject, the same finding.
    ("old", "T | wher"): output(1, ("error", "kql_parse_error")),
    ("new", "T | wher"): output(1, ("error", "kql_parse_error")),
    # The current rejects what the last release accepted: a regression.
    ("old", "T | where x"): output(0),
    ("new", "T | where x"): output(1, ("error", "kql_parse_error")),
    # Renamed code, and a code new in the current version.
    ("old", "T | renamed"): output(1, ("error", "kql_old_name")),
    ("new", "T | renamed"): output(1, ("error", "kql_new_name")),
    ("old", "T | newer"): output(0),
    ("new", "T | newer"): output(1, ("error", "kql_added")),
}


def rows_for(*texts: str) -> list[dict[str, Any]]:
    return [
        {"id": hashlib.sha256(t.encode()).hexdigest(), "target": "kql", "platform": "", "text": t}
        for t in texts
    ]


def test_every_query_goes_through_both_binaries_and_the_differences_are_sorted(
    tmp_path: Path,
) -> None:
    fake = FakeBinaries()
    rows = rows_for("T | take 1", "T | wher", "T | where x", "T | renamed", "T | newer")
    result = wf.compare_all(
        rows, Path("release/opentide"), Path("target/opentide-cli"), tmp_path, jobs=2, call=fake
    )
    assert result.total == 5 and result.by_target == {"kql": 5}
    assert [d.id for d in result.disagreements] == [rows[2]["id"]]
    assert sorted(d.id for d in result.explained) == sorted([rows[3]["id"], rows[4]["id"]])
    checks = [a for a in fake.asked if "validate" in a]
    assert len(checks) == 10
    # The checks run in the scratch folder, so the binaries' paths are absolute.
    assert all(Path(a[0]).is_absolute() for a in fake.asked)
    assert all(
        a[1:4] == ["--json", "validate", "query"] and a[a.index("--file") + 1].endswith(".kql")
        for a in checks
    )
    assert not any(tmp_path.iterdir()), "no query file is left behind"


def test_a_platform_is_passed_and_a_language_names_its_extension(tmp_path: Path) -> None:
    fake = FakeBinaries()
    row = {"id": "y" * 64, "target": "yara", "platform": "harfanglab", "text": "T | take 1"}
    wf.check_query(Path("opentide"), row, tmp_path, call=fake)
    (argv,) = fake.asked
    assert argv[argv.index("--platform") + 1] == "harfanglab"
    assert argv[argv.index("--file") + 1].endswith(".yar")
    assert set(wf.QUERY_TARGETS.values()) >= {"kql", "yar", "yaral", "falco", "lucene"}


def test_a_query_that_times_out_is_an_outcome_not_a_crash(tmp_path: Path) -> None:
    def slow(argv: Sequence[str], cwd: Path | None = None, timeout: float = 0) -> Any:
        raise subprocess.TimeoutExpired(argv, 1)

    got = wf.check_query(Path("opentide"), rows_for("T")[0], tmp_path, call=slow)
    assert got.exit == 124 and got.failure == "timeout"


def test_the_summary_lists_disagreements_before_what_the_catalogs_explain(tmp_path: Path) -> None:
    rows = rows_for("T | take 1", "T | where x", "T | renamed")
    result = wf.compare_all(
        rows, Path("release/opentide"), Path("target/opentide-cli"), tmp_path, call=FakeBinaries()
    )
    text = wf.render_comparison(result, "v1.2.0")
    assert "Differential against v1.2.0" in text
    assert "3 queries" in text and "1 disagreement(s), 1 explained" in text
    assert text.index("#### Disagreements") < text.index("#### Explained")
    assert "accepts; no findings" in text and "rejects (exit 1); `error:kql_parse_error`" in text
    assert "`error:kql_old_name`" in text and "`error:kql_new_name`" in text


def test_a_clean_comparison_says_so(tmp_path: Path) -> None:
    result = wf.compare_all(
        rows_for("T | take 1"),
        Path("release/opentide"),
        Path("target/opentide-cli"),
        tmp_path,
        call=FakeBinaries(),
    )
    text = wf.render_comparison(result, "v1.2.0")
    assert "0 disagreement(s), 0 explained" in text and "####" not in text


def test_the_compare_command_writes_the_json_and_the_summary(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setattr(wf, "_call", FakeBinaries())
    queries = tmp_path / "queries.jsonl"
    queries.write_text("".join(json.dumps(r) + "\n" for r in rows_for("T | take 1", "T | where x")))
    args = argparse.Namespace(
        queries=queries,
        old=Path("release/opentide"),
        new=Path("target/opentide-cli"),
        tag="v1.2.0",
        out=tmp_path / "out" / "diff.json",
        limit=0,
        jobs=1,
    )
    assert wf.compare_command(args) == 0
    document = json.loads((tmp_path / "out" / "diff.json").read_text())
    assert document["queries"] == 2 and document["tag"] == "v1.2.0"
    assert [d["kind"] for d in document["disagreements"]] == ["acceptance"]
    assert document["disagreements"][0]["added"] == ["error:kql_parse_error"]
    assert "1 disagreement(s)" in (tmp_path / "summary.md").read_text()


# --- The vendor feed's reports -----------------------------------------------------


def test_the_summary_lists_each_oracles_disagreements(tmp_path: Path) -> None:
    for language, reference, rows in (
        ("kql", "Kusto.Language", [{"id": "a.kql", "ours": "accepts", "theirs": "rejects (x)"}]),
        ("yara", "YARA-X 1.23.0", []),
    ):
        folder = tmp_path / f"oracle-feed-reports-{language}"
        folder.mkdir()
        (folder / f"oracle-feed-{language}.json").write_text(
            json.dumps(
                {"language": language, "reference": reference, "queries": 7, "disagreements": rows}
            )
        )
    text = "\n".join(wf.vendor_rows(tmp_path))
    assert "| kql | Kusto.Language | 7 | 1 |" in text and "| yara | YARA-X 1.23.0 | 7 | 0 |" in text
    assert "| `a.kql` | accepts | rejects (x) |" in text
    assert "No oracle reported" in "\n".join(wf.vendor_rows(tmp_path / "none"))


# --- The canary, the cap, the broken binary, the annotations -----------------------


def test_the_canary_is_one_mutant_judged_by_the_replay() -> None:
    argv = wf.canary_arguments()
    assert argv[:4] == ["--package", "opentide-kuery", "--test-package", "opentide-fuzz"]
    assert argv[argv.index("-f") + 1] == "crates/opentide-kuery/src/lib.rs"
    pattern = argv[argv.index("--re") + 1]
    lex = (
        "crates/opentide-kuery/src/lib.rs:153:5: "
        "replace debug_lex -> Vec<(String, std::ops::Range<usize>)>"
    )
    assert re.search(pattern, f"{lex} with vec![]")
    assert not re.search(pattern, f"{lex} with vec![(String::new(), Range::new())]")
    assert not re.search(pattern, 'lib.rs:21:5: replace cut -> &str with ""')


def canary_out(tmp_path: Path, **outcomes: list[str]) -> argparse.Namespace:
    out = tmp_path / "canary" / "mutants.out"
    out.mkdir(parents=True)
    for outcome, names in outcomes.items():
        (out / f"{outcome}.txt").write_text("".join(f"{n}\n" for n in names))
    return argparse.Namespace(out=tmp_path / "canary")


def test_a_caught_canary_passes_and_a_surviving_or_untested_one_fails(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    assert wf.canary_check(canary_out(tmp_path / "a", caught=["m"])) == 0
    assert wf.canary_check(canary_out(tmp_path / "b", caught=["m"], missed=["n"])) == 1
    assert "survived: n" in capsys.readouterr().out
    assert wf.canary_check(canary_out(tmp_path / "c", unviable=["m"])) == 1
    assert "no judge" in capsys.readouterr().out
    assert wf.canary_check(argparse.Namespace(out=tmp_path / "none")) == 1


def test_a_run_has_at_most_three_new_issues_and_the_rest_fold_into_the_last() -> None:
    assert wf.MAX_ISSUES == 3
    groups = [nm.Group(title="", reference=f"c{i}", mutants=[object()] * (9 - i)) for i in range(7)]
    folded = wf.fold_groups(groups, wf.MAX_ISSUES)
    assert [g.reference for g in folded] == ["c0", "c1", "5 more crates"]


def test_every_query_unreadable_from_one_binary_is_a_failure_not_zero_disagreements(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))

    class Broken(FakeBinaries):
        def __call__(self, argv: Sequence[str], cwd: Path | None = None, timeout: float = 0) -> Any:
            if "release" in argv[0] and "validate" in argv:
                return subprocess.CompletedProcess(argv, 127, "not a binary", "")
            return super().__call__(argv, cwd, timeout)

    monkeypatch.setattr(wf, "_call", Broken())
    queries = tmp_path / "queries.jsonl"
    queries.write_text("".join(json.dumps(r) + "\n" for r in rows_for("T | take 1", "T | wher")))
    args = argparse.Namespace(queries=queries, old=Path("release/opentide"), new=Path("target/x"),
                              tag="v1.2.0", out=tmp_path / "o.json", limit=0, jobs=1)  # fmt: skip
    assert wf.compare_command(args) == 1
    assert "the last release answered every one of the 2 queries" in capsys.readouterr().out
    # One unreadable answer among readable ones is a difference, not a broken run.
    result = wf.Comparison(total=2, unreadable_old=1)
    assert result.broken == ""
    assert wf.Comparison(total=2, unreadable_new=2).broken == "the current binary"
    assert wf.Comparison().broken == ""


def test_a_disagreement_is_a_warning_annotation_with_its_data_escaped(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert wf.annotate("warning", "a: b, c", "x\ny%") == "::warning title=a%3A b%2C c::x%0Ay%25"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setattr(wf, "_call", FakeBinaries())
    queries = tmp_path / "queries.jsonl"
    queries.write_text("".join(json.dumps(r) + "\n" for r in rows_for("T | where x")))
    args = argparse.Namespace(queries=queries, old=Path("release/opentide"), new=Path("target/x"),
                              tag="v1.2.0", out=tmp_path / "o.json", limit=0, jobs=1)  # fmt: skip
    assert wf.compare_command(args) == 0
    assert capsys.readouterr().out.count("::warning title=Differential against v1.2.0") == 1
    reports = tmp_path / "reports"
    reports.mkdir()
    (reports / "oracle-feed-kql.json").write_text(json.dumps({
        "language": "kql", "reference": "Kusto.Language", "queries": 3,
        "disagreements": [
            {"id": "a.kql", "ours": "rejects (kql_parse_error: m)", "theirs": "accepts"}
        ],
    }))  # fmt: skip
    assert wf.summary_command(argparse.Namespace(reports=reports, feed=None)) == 0
    assert (
        "::warning title=kql against Kusto.Language::a.kql: ours rejects" in capsys.readouterr().out
    )


def test_a_stale_pin_is_a_notice(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    monkeypatch.setenv("GITHUB_OUTPUT", str(tmp_path / "outputs"))
    fake, _ = release_gh(b"binary", latest="v1.3.0")
    wf.fetch_release(
        argparse.Namespace(out=tmp_path / "bin", pin=pin_file(tmp_path, b"binary")), run_gh=fake
    )
    assert (
        "::notice::The last release pin is v1.2.0, the latest release is v1.3.0"
        in capsys.readouterr().out
    )


# --- Issues for the differentials' findings ----------------------------------------


def differential_inputs(tmp_path: Path) -> argparse.Namespace:
    reports, feed = tmp_path / "reports", tmp_path / "feed"
    (reports / "kql").mkdir(parents=True)
    (feed / "kql").mkdir(parents=True)
    (feed / "kql" / "a.kql").write_text(".create table X (a:string) | take 100")
    (feed / "kql" / "b.kql").write_text(".drop table X")
    (reports / "kql" / "oracle-feed-kql.json").write_text(json.dumps({
        "language": "kql", "reference": "Kusto.Language", "queries": 9,
        "disagreements": [
            {"id": "a.kql", "ours": "rejects (kql_parse_error: unexpected)", "theirs": "accepts"},
            {"id": "b.kql", "ours": "rejects (kql_parse_error: other words)", "theirs": "accepts"},
        ],
    }))  # fmt: skip
    release = tmp_path / "diff.json"
    release.write_text(json.dumps({"tag": "v1.2.0", "disagreements": [
        {"id": "r" * 64, "target": "kql", "kind": "acceptance", "added": ["error:kql_parse_error"],
         "removed": [], "old": "accepts", "new": "rejects"},
    ]}))  # fmt: skip
    queries = tmp_path / "queries.jsonl"
    queries.write_text(json.dumps({"id": "r" * 64, "text": "T | where x"}) + "\n")
    return argparse.Namespace(reports=reports, feed=feed, release_report=release, queries=queries,
                              file_issues=True, known=False)  # fmt: skip


def test_findings_are_grouped_by_oracle_and_signature_not_by_the_querys_words(
    tmp_path: Path,
) -> None:
    args = differential_inputs(tmp_path)
    found = wf.findings_of(args.reports, args.feed, args.release_report, args.queries)
    assert [(f.signature, len(f.entries)) for f in found] == [
        ("kql|rejects (kql_parse_error|accepts", 2),
        ("release|kql|acceptance|+error:kql_parse_error|-", 1),
    ]
    assert found[0].minimal[3] == ".drop table X"
    assert found[1].entries[0][3] == "T | where x"
    assert found[0].key != found[1].key and len(found[0].key) == 16


def test_one_issue_per_new_signature_deduped_by_key_under_its_own_label(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    args = differential_inputs(tmp_path)
    gh = FakeGh()
    assert wf.differential_report(args, run_gh=gh) == 0
    assert len(gh.filed) == 2
    for issue in gh.filed:
        assert issue["labels"] == ["area:fuzzing", "fuzz-differential"]
        assert re.search(r"<!-- fuzz-differential-keys: [0-9a-f]{16} -->\n$", issue["body"])
    vendor = next(i for i in gh.filed if "Kusto.Language" in i["title"])
    assert ".drop table X" in vendor["body"] and "2 entries" in vendor["body"]
    assert all("labels=fuzz-differential" in q and "state=all" in q for q in gh.queried)
    keys = [re.search(r"keys: ([0-9a-f]+) ", i["body"]).group(1) for i in gh.filed]
    again = FakeGh([f"<!-- fuzz-differential-keys: {k} -->" for k in keys])
    wf.differential_report(args, run_gh=again)
    assert again.filed == []


def test_differential_issues_are_capped_and_the_rest_fold_into_the_last(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    reports = tmp_path / "reports"
    reports.mkdir()
    (reports / "oracle-feed-kql.json").write_text(json.dumps({
        "language": "kql", "reference": "Kusto.Language", "queries": 9,
        "disagreements": [
            {"id": f"{i}.kql", "ours": f"rejects (code_{i}: m)", "theirs": "accepts"}
            for i in range(6)
        ],
    }))  # fmt: skip
    args = argparse.Namespace(reports=reports, feed=None, release_report=None, queries=None,
                              file_issues=True, known=False)  # fmt: skip
    gh = FakeGh()
    wf.differential_report(args, run_gh=gh)
    assert len(gh.filed) == 3
    assert "4 more signatures" in gh.filed[-1]["title"]
    assert len(re.search(r"keys: ([0-9a-f ]+) -->", gh.filed[-1]["body"]).group(1).split()) == 4


def test_off_development_the_differential_report_files_nothing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    args = differential_inputs(tmp_path)
    args.file_issues, args.known = False, True
    gh = FakeGh()
    wf.differential_report(args, run_gh=gh)
    assert gh.filed == [] and "not filed" in (tmp_path / "summary.md").read_text()


LEDGERED = ".create table X (a:string)"


def ledgered_report(tmp_path: Path) -> argparse.Namespace:
    """A feed whose one KQL disagreement is the query `exceptions.toml`'s
    `kql-control-command-arguments` entry lists (as fuzz-render wrote it, spacing aside)."""
    reports, feed = tmp_path / "reports", tmp_path / "feed"
    (reports / "kql").mkdir(parents=True)
    (feed / "kql").mkdir(parents=True)
    (feed / "kql" / "a.kql").write_text(f"  {LEDGERED}\n\n")
    (feed / "kql" / "b.kql").write_text("T | where")
    (reports / "kql" / "oracle-feed-kql.json").write_text(
        json.dumps(
            {
                "language": "kql",
                "reference": "Kusto.Language",
                "queries": 2,
                "disagreements": [
                    {"id": "a.kql", "ours": "rejects (kql_parse_error: m)", "theirs": "accepts"},
                    {"id": "b.kql", "ours": "accepts", "theirs": "rejects (x)"},
                ],
            }
        )
    )
    return argparse.Namespace(
        reports=reports, feed=feed, release_report=None, queries=None, file_issues=True, known=False
    )


def test_the_ledger_lists_the_control_command_the_fuzz_found() -> None:
    assert wf.normalise(LEDGERED) in wf.ledger_texts()["kql"]
    # A query inside a Tide rule (`file#field`) is not read as a file.
    assert all("#" not in t for texts in wf.ledger_texts().values() for t in texts)


def test_a_disagreement_the_ledger_lists_is_known_not_warned_and_never_filed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    args = ledgered_report(tmp_path)
    assert wf.summary_command(argparse.Namespace(reports=args.reports, feed=args.feed)) == 0
    out = capsys.readouterr().out
    assert out.count("::warning title=kql against Kusto.Language") == 1
    warnings = [x for x in out.splitlines() if x.startswith("::warning")]
    assert len(warnings) == 1 and "b.kql" in warnings[0] and "a.kql" not in warnings[0]
    text = (tmp_path / "summary.md").read_text()
    assert "| kql | Kusto.Language | 2 | 1 | 1 |" in text
    assert "| `a.kql` | rejects (kql_parse_error: m) | accepts | known (ledger) |" in text
    assert "| `b.kql` | accepts | rejects (x) | new |" in text
    gh = FakeGh()
    wf.differential_report(args, run_gh=gh)
    assert len(gh.filed) == 1 and "T | where" in gh.filed[0]["body"]
    assert LEDGERED not in gh.filed[0]["body"]


# --- Classes of disagreement `exceptions.toml` lists (#3084) ---------------------------------

FIELDLESS = r"/@++[+++++o\/"  # the #3053 entry: Lucene rejects it, the engine only warns


def classed_report(
    tmp_path: Path, rows: list[tuple[str, str, str, str, str]]
) -> argparse.Namespace:
    """A Lucene feed with one entry per (file name, text, ours, theirs, codes)."""
    reports, feed = tmp_path / "reports", tmp_path / "feed"
    (reports / "lucene").mkdir(parents=True)
    (feed / "lucene").mkdir(parents=True)
    for name, text, *_ in rows:
        (feed / "lucene" / name).write_text(text)
    (reports / "lucene" / "oracle-feed-lucene.json").write_text(
        json.dumps(
            {
                "language": "lucene",
                "reference": "Lucene QueryParser",
                "queries": len(rows),
                "disagreements": [
                    {"id": n, "ours": o, "theirs": t, "codes": c} for n, _, o, t, c in rows
                ],
            }
        )
    )
    return argparse.Namespace(
        reports=reports, feed=feed, release_report=None, queries=None, file_issues=True, known=False
    )


def test_the_ledger_lists_the_fieldless_regexp_class() -> None:
    listed = wf.ledger_classes()["lucene"]
    assert [(c.id, c.ours, sorted(c.codes)) for c in listed] == [
        ("lucene-regexp-with-no-field-is-lenient", "accepts", ["lucene_regexp"])
    ]
    # Every entry with `codes` is a class; the others (by path or by name) are not.
    assert "kql" not in wf.ledger_classes()


@pytest.mark.parametrize(
    ("ours", "codes", "klass"),
    [
        ("accepts", "lucene_regexp", True),
        ("accepts", "lucene_lowercase_operator,lucene_regexp", True),
        ("accepts", "lucene_lowercase_operator", False),
        ("accepts", "", False),
        ("rejects (lucene_regexp: m)", "lucene_regexp", False),
    ],
)
def test_a_disagreement_is_of_the_class_only_with_its_verdict_and_one_of_its_codes(
    ours: str, codes: str, klass: bool
) -> None:
    row = {"id": "x", "ours": ours, "theirs": "rejects (e)", "codes": codes}
    found = wf.class_of(row, wf.ledger_classes()["lucene"])
    assert (found is not None and found.id) == (
        "lucene-regexp-with-no-field-is-lenient" if klass else False
    )
    # A row of an older report, with no `codes`, is never of a class.
    assert (
        wf.class_of(
            {"id": "x", "ours": ours, "theirs": "rejects (e)"}, wf.ledger_classes()["lucene"]
        )
        is None
    )


def test_a_listed_class_is_known_and_files_nothing_while_an_unlisted_one_still_files(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(tmp_path / "summary.md"))
    args = classed_report(
        tmp_path,
        [
            # Another field-less regexp the engine only warns on: the listed class.
            (
                "a.lucene",
                FIELDLESS + " OR x",
                "accepts",
                "rejects (unexpected end-of-string)",
                "lucene_regexp",
            ),
            # The engine accepts it with no finding, and Lucene rejects it: not listed.
            ("b.lucene", "a AND (", "accepts", "rejects (m)", ""),
            # The engine rejects what Lucene accepts, with the class's code: not the class.
            ("c.lucene", "x:/a/", "rejects (lucene_regexp: m)", "accepts", "lucene_regexp"),
        ],
    )
    assert wf.summary_command(argparse.Namespace(reports=args.reports, feed=args.feed)) == 0
    out = capsys.readouterr().out
    warned = [x for x in out.splitlines() if x.startswith("::warning")]
    assert len(warned) == 2 and not any("a.lucene" in w for w in warned)
    text = (tmp_path / "summary.md").read_text()
    assert "| lucene | Lucene QueryParser | 3 | 2 | 1 |" in text
    assert (
        "| `a.lucene` | accepts | rejects (unexpected end-of-string) | "
        "known (class lucene-regexp-with-no-field-is-lenient) |"
    ) in text
    assert "| `b.lucene` | accepts | rejects (m) | new |" in text
    assert "| `c.lucene` | rejects (lucene_regexp: m) | accepts | new |" in text
    gh = FakeGh()
    wf.differential_report(args, run_gh=gh)
    bodies = "\n".join(f["body"] for f in gh.filed)
    assert len(gh.filed) == 2
    assert "a AND (" in bodies and "x:/a/" in bodies and "OR x" not in bodies


def test_a_class_entry_without_its_verdict_or_codes_is_refused(tmp_path: Path) -> None:
    for entry in ('codes = ["c"]', 'ours = "accepts"\ncodes = []', 'ours = "maybe"\ncodes = ["c"]'):
        root = tmp_path / str(abs(hash(entry)))
        (root / "crates/testdata/oracles").mkdir(parents=True)
        (root / "crates/testdata/oracles/exceptions.toml").write_text(
            f'[[lucene]]\nid = "x"\nreason = "r"\n{entry}\npaths = []\n'
        )
        with pytest.raises(ValueError, match=r"\[\[lucene\]\] x"):
            wf.ledger_classes(root)
