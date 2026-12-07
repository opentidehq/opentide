"""scripts/ci/pr_fuzz.py: what a pull request fuzzes (#2766).

The selection runs on a small fixture workspace and config (a parser per language, the
dispatching `analysis`, the command line, the harness) and, for the contract with the repository,
on the real `xtask/fuzz.toml` and the real crate graph. `gh` is a fake: nothing is read or filed.
"""

from __future__ import annotations

import functools
import importlib.util
import json
import subprocess
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
_SPEC = importlib.util.spec_from_file_location("pr_fuzz", ROOT / "scripts" / "ci" / "pr_fuzz.py")
assert _SPEC is not None and _SPEC.loader is not None
pf: ModuleType = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("pr_fuzz", pf)
_SPEC.loader.exec_module(pf)

CONFIG = ROOT / "xtask" / "fuzz.toml"

#: name -> (directory, dependencies)
WORKSPACE: dict[str, tuple[str, list[str]]] = {
    "opentide-core": ("crates/opentide-core", []),
    "opentide-parse": ("crates/opentide-parse", []),
    "opentide-highlight": ("crates/opentide-highlight", ["opentide-core"]),
    "opentide-kql": ("crates/opentide-kql", ["opentide-core", "opentide-parse"]),
    "opentide-spl": ("crates/opentide-spl", ["opentide-core", "opentide-parse"]),
    "opentide-analysis": (
        "crates/opentide-analysis",
        ["opentide-core", "opentide-kql", "opentide-spl", "opentide-highlight"],
    ),
    "opentide-cli": ("crates/opentide-cli", ["opentide-analysis"]),
    "opentide-wasm": ("crates/opentide-wasm", ["opentide-analysis"]),
    "opentide-fuzz": (
        "crates/opentide-fuzz",
        ["opentide-cli", "opentide-analysis", "opentide-kql", "opentide-spl", "opentide-core"],
    ),
    "opentide-fuzz-engine": ("crates/opentide-fuzz-engine", ["opentide-fuzz"]),
    "xtask": ("xtask", ["opentide-fuzz"]),
}

FUZZ_TOML = """
[class.deep]
cores = 4
minutes = 30
[target]
kql = { class = "deep", crates = ["opentide-kql", "opentide-analysis"] }
spl = { class = "deep", crates = ["opentide-spl", "opentide-analysis"] }
core = { class = "deep", crates = ["opentide-core"] }
jsonc = { class = "deep", crates = ["opentide-cli", "opentide-core"] }
cli = { class = "deep", crates = ["opentide-cli"], deep = true }
"""


def _id(name: str) -> str:
    return f"path+file://{ROOT}/{WORKSPACE[name][0]}#{name}@0.1.0"


def metadata() -> dict[str, Any]:
    packages = [
        {
            "id": _id(name),
            "name": name,
            "manifest_path": f"{ROOT}/{directory}/Cargo.toml",
            "dependencies": [
                {"name": dep, "kind": None, "path": f"{ROOT}/{WORKSPACE[dep][0]}"} for dep in deps
            ],
        }
        for name, (directory, deps) in WORKSPACE.items()
    ]
    return {
        "workspace_root": str(ROOT),
        "workspace_members": [_id(n) for n in WORKSPACE],
        "packages": packages,
    }


@pytest.fixture
def config(tmp_path: Path) -> dict[str, Any]:
    path = tmp_path / "fuzz.toml"
    path.write_text(FUZZ_TOML, encoding="utf-8")
    return pf.read_targets(path)


def pick(config: dict[str, Any], *paths: str) -> Any:
    return pf.select([pf.parse_path(p) for p in paths], config, metadata())


# --- What is selected ---------------------------------------------------------------------


def test_a_changed_crate_selects_the_targets_that_name_it_first(config: dict[str, Any]) -> None:
    out = pick(config, "crates/opentide-kql/src/schema/new_tree.rs:40")
    assert out.mode == "targets"
    assert out.crates == ["opentide-kql"]
    # `kql` names the crate; `cli` reaches it by following everything (`deep`); `core` and
    # `jsonc` do not reach it: `jsonc`'s command line is a dispatcher, not followed.
    assert out.targets == ["kql", "cli"]
    assert out.instrument == "opentide-kql"
    assert out.waiting == []


def test_a_lower_crate_reaches_what_depends_on_it_but_not_below_a_dispatcher(
    config: dict[str, Any],
) -> None:
    out = pick(config, "crates/opentide-core/src/lib.rs")
    assert out.targets[0] == "core"
    assert set(out.targets) == {"core", "jsonc", "kql", "spl", "cli"}
    assert out.instrument == "opentide-core"


def test_a_dispatcher_change_selects_the_targets_that_name_it(config: dict[str, Any]) -> None:
    out = pick(config, "crates/opentide-analysis/src/lib.rs")
    assert set(out.targets) == {"kql", "spl", "cli"}
    assert "core" not in out.targets and "jsonc" not in out.targets


def test_the_most_changed_lines_come_first_and_the_rest_wait_for_the_nightly() -> None:
    names = [f"t{i}" for i in range(10)]
    targets = {n: pf.Target(n, "deep", ("opentide-kql",)) for n in names}
    out = pf.select([("crates/opentide-kql/src/a.rs", 5)], targets, metadata())
    assert len(out.targets) == pf.MAX_TARGETS
    assert out.targets == names[: pf.MAX_TARGETS]
    assert out.waiting == names[pf.MAX_TARGETS :]


def test_lines_changed_in_several_crates_add_up_per_target(config: dict[str, Any]) -> None:
    out = pick(config, "crates/opentide-kql/src/a.rs:3", "crates/opentide-spl/src/a.rs:50")
    assert out.targets[:2] == ["spl", "kql"] or out.targets[:2] == ["kql", "spl"]
    assert out.instrument == "opentide-kql,opentide-spl"


@pytest.mark.parametrize(
    "paths",
    [
        ["docs/cli/query.md", "README.md", "CHANGELOG.md"],
        [".github/workflows/ci.yml", ".github/AGENTS.md"],
        [
            "tests/test_ci/test_pr_fuzz.py",
            "crates/opentide-kql/tests/a.rs",
            "crates/opentide-kql/README.md",
        ],
        ["crates/opentide-wasm/src/lib.rs"],  # a crate the harness does not depend on
        ["crates/opentide-fuzz/tests/classes.rs", "crates/opentide-fuzz/README.md"],
        ["src/opentide/cli.py", "scripts/ci/changes.py"],
        [],
    ],
)
def test_a_change_that_touches_no_fuzzable_code_runs_nothing(
    config: dict[str, Any], paths: list[str]
) -> None:
    out = pick(config, *paths)
    assert (out.mode, out.targets, out.instrument) == ("none", [], "")
    assert pf.shards_for(out) == []
    assert "nothing to run" in pf.summary(out)


@pytest.mark.parametrize(
    "path",
    [
        "crates/opentide-fuzz/src/targets/lang.rs",
        "crates/opentide-fuzz/Cargo.toml",
        "crates/opentide-fuzz-engine/src/main.rs",
        "xtask/src/fuzz/mod.rs",
        "xtask/fuzz.toml",
        "scripts/ci/pr_fuzz.py",
        "Cargo.lock",
        "rust-toolchain.toml",
    ],
)
def test_the_harness_or_the_toolchain_runs_every_target_briefly(
    config: dict[str, Any], path: str
) -> None:
    out = pick(config, path, "crates/opentide-kql/src/a.rs")
    assert out.mode == "all"
    assert out.targets == sorted(config)
    assert out.minutes == pf.FULL_MINUTES < pf.MINUTES
    assert out.instrument == ""  # every crate is instrumented
    shards = pf.shards_for(out)
    assert sorted(t for s in shards for t in s["targets"]) == sorted(config)
    assert all(s["minutes"] == pf.FULL_MINUTES for s in shards)


def test_a_crate_no_target_names_runs_every_target_briefly(config: dict[str, Any]) -> None:
    # `opentide-highlight` is below the dispatcher `analysis`, which no target here follows
    # (without the `deep` command line's target): no target reaches it.
    targets = {n: t for n, t in config.items() if n != "cli"}
    out = pf.select([("crates/opentide-highlight/src/lib.rs", 1)], targets, metadata())
    assert out.mode == "all"
    assert any("no target names it" in r for r in out.reasons)


def test_a_saved_input_selects_its_target_and_a_known_toml_none(config: dict[str, Any]) -> None:
    out = pick(
        config, "crates/opentide-fuzz/seeds/kql/a1", "crates/opentide-fuzz/regressions/spl/b2"
    )
    assert (out.mode, sorted(out.targets), out.instrument) == ("targets", ["kql", "spl"], "")
    assert pick(config, "crates/opentide-fuzz/known.toml").mode == "none"
    assert pick(config, "crates/opentide-fuzz/seeds/nope/x").mode == "none"


def test_a_target_with_no_crates_is_selected_by_any_fuzzed_crate(config: dict[str, Any]) -> None:
    targets = config | {"bare": pf.Target("bare", "deep", None)}
    out = pf.select([("crates/opentide-spl/src/a.rs", 1)], targets, metadata())
    assert "bare" in out.targets
    assert pf.select([("docs/a.md", 1)], targets, metadata()).targets == []


@pytest.mark.parametrize(
    ("path", "readers"),
    [(f"data/catalogs/{d}/functions.toml", r) for d, r in sorted(pf.CATALOG_READERS.items())]
    + [("data/catalogs/tide/generated/fields.json", pf.CATALOG_READERS["tide"])]
    + [("highlights/spec.toml", ("opentide-highlight",))],
)
def test_a_data_file_is_read_by_the_crates_that_compile_it_in(
    path: str, readers: tuple[str, ...]
) -> None:
    assert pf.data_readers(path) == readers


@pytest.mark.parametrize("lang", ["eql", "esql", "cql", "datadog", "kql", "spl", "falco", "yara"])
def test_a_language_catalog_selects_its_target_and_instruments_its_crate(lang: str) -> None:
    targets = pf.read_targets(CONFIG)
    out = pf.select([(f"data/catalogs/{lang}/functions.toml", 5)], targets, real_metadata())
    assert out.mode == "targets" and out.targets[0] == lang
    assert f"opentide-{lang}" in out.instrument.split(",")
    assert "opentide-highlight" in out.instrument.split(",")


def test_the_ecs_and_carbon_black_catalogs_select_the_crates_that_read_them() -> None:
    targets = pf.read_targets(CONFIG)
    ecs = pf.select([("data/catalogs/ecs/fields.json", 1)], targets, real_metadata())
    assert ecs.instrument == "opentide-ecs" and {"eql", "esql", "kuery"} <= set(ecs.targets)
    cb = pf.select([("data/catalogs/carbon_black/x.toml", 1)], targets, real_metadata())
    assert cb.instrument == "opentide-lucene" and cb.targets[0] == "lucene"


def test_a_catalog_no_crate_is_known_to_read_runs_every_target() -> None:
    targets = pf.read_targets(CONFIG)
    for path in ("data/catalogs/newlang/functions.toml", "data/catalogs/stray.json"):
        out = pf.select([(path, 1)], targets, real_metadata())
        assert out.mode == "all" and out.targets == sorted(targets), path
        assert any("no crate is known to read" in r for r in out.reasons)


def test_every_directory_of_the_real_catalogs_has_its_readers() -> None:
    directories = {p.name for p in (ROOT / "data" / "catalogs").iterdir() if p.is_dir()}
    assert directories <= set(pf.CATALOG_READERS), directories - set(pf.CATALOG_READERS)


def test_grammar_files_in_a_crate_count_as_that_crate(config: dict[str, Any]) -> None:
    out = pick(config, "crates/opentide-kql/kql.ungram:12")
    assert out.crates == ["opentide-kql"] and out.targets[0] == "kql"


# --- The plan -----------------------------------------------------------------------------


def test_the_shards_deal_the_targets_over_at_most_eight_runners(config: dict[str, Any]) -> None:
    out = pick(config, "crates/opentide-core/src/lib.rs")
    shards = pf.shards_for(out)
    assert len(shards) == min(pf.SHARDS, len(out.targets))
    assert [t for s in shards for t in s["targets"]] != []
    assert {t for s in shards for t in s["targets"]} == set(out.targets)
    for shard in shards:
        assert (shard["cores"], shard["minutes"]) == (pf.CORES, pf.MINUTES)
        # the nightly's shard reads these keys
        assert {"name", "targets", "cores", "minutes", "plateau_minutes", "timeout"} <= set(shard)


def test_the_budget_bounds_the_cost() -> None:
    # Targeted: 8 targets x 3 min, one a runner of 2 cores; harness: ~50 x 45 s over the same 8.
    assert (pf.MAX_TARGETS, pf.SHARDS, pf.CORES, pf.MINUTES) == (8, 8, 2, 3.0)
    assert pf.MAX_TARGETS <= pf.SHARDS  # one target a runner
    assert pf.FULL_MINUTES == 0.5  # 30 s a target: the harness tier is not held to 10 minutes


# --- The command ----------------------------------------------------------------------------


def run_select(*argv: str, cwd: Path = ROOT) -> dict[str, Any]:
    done = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "ci" / "pr_fuzz.py"), "select", "--dry-run", *argv],
        cwd=cwd, capture_output=True, text=True, check=True,
    )  # fmt: skip
    return json.loads(done.stdout)


def test_the_dry_run_prints_the_selection_and_writes_nothing(tmp_path: Path) -> None:
    meta = tmp_path / "meta.json"
    meta.write_text(json.dumps(metadata()), encoding="utf-8")
    cfg = tmp_path / "fuzz.toml"
    cfg.write_text(FUZZ_TOML, encoding="utf-8")
    out = run_select("--config", str(cfg), "--metadata", str(meta), "--paths",
                     "crates/opentide-kql/src/a.rs:7")  # fmt: skip
    assert out["mode"] == "targets" and out["targets"][0] == "kql"
    assert out["instrument"] == "opentide-kql"
    assert out["budget"]["max_targets"] == pf.MAX_TARGETS
    assert sorted(p.name for p in tmp_path.iterdir()) == ["fuzz.toml", "meta.json"]


def test_select_needs_a_diff_or_paths(tmp_path: Path) -> None:
    done = subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "ci" / "pr_fuzz.py"), "select"],
        capture_output=True, text=True, check=False,
    )  # fmt: skip
    assert done.returncode == 2 and "--base" in done.stderr


def test_a_diff_git_cannot_read_runs_every_target(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        pf.subprocess, "run", lambda *a, **k: subprocess.CompletedProcess(a, 128, "", "bad")
    )
    assert pf.changed_lines("nope", "nope") == [("Cargo.lock", 1)]


def test_numstat_counts_added_and_removed_lines(monkeypatch: pytest.MonkeyPatch) -> None:
    out = "3\t1\ta.rs\n-\t-\tlogo.png\n"
    monkeypatch.setattr(
        pf.subprocess, "run", lambda *a, **k: subprocess.CompletedProcess(a, 0, out, "")
    )
    assert pf.changed_lines("b", "h") == [("a.rs", 4), ("logo.png", 1)]


# --- The real repository ----------------------------------------------------------------------


@functools.cache
def real_metadata() -> dict[str, Any]:
    return pf.changes.cargo_metadata()


def test_every_fuzzed_target_names_crates_of_the_workspace() -> None:
    targets = pf.read_targets(CONFIG)
    members = set(pf.changes.workspace_graph(real_metadata())[0])
    for name, target in targets.items():
        assert target.crates, f"{name}: xtask/fuzz.toml names no `crates`"
        assert set(target.crates) <= members, (name, set(target.crates) - members)


def test_every_crate_the_harness_tests_is_named_by_a_target() -> None:
    """Else a change to it runs every target (the fail-open rule): wanted for a new crate, but
    a crate the harness already reaches should have its targets."""
    targets = pf.read_targets(CONFIG)
    deps = pf.forward_graph(pf.changes.workspace_graph(real_metadata())[1])
    named: set[str] = set()
    for target in targets.values():
        named |= pf.reach(target, deps) or set()
    fuzzed = pf.closure(["opentide-fuzz"], deps, True) - pf.TOOLING
    # The facade, the binding-only crates and the cassette recorder are never what a target
    # runs: they are dependencies of the harness's own helpers.
    assert fuzzed - named <= {"opentide", "opentide-cassette"} | set(), fuzzed - named


def test_the_kql_example_of_the_issue_selects_kql_and_instruments_only_kql() -> None:
    targets = pf.read_targets(CONFIG)
    out = pf.select([("crates/opentide-kql/src/schema/new_tree.rs", 30)], targets, real_metadata())
    assert out.mode == "targets" and out.targets[0] == "kql"
    assert out.instrument == "opentide-kql"
    assert len(out.targets) <= pf.MAX_TARGETS


def test_docs_only_on_the_real_config_selects_nothing() -> None:
    targets = pf.read_targets(CONFIG)
    out = pf.select([("docs/cli/query.md", 4), ("CHANGELOG.md", 1)], targets, real_metadata())
    assert out.mode == "none"


# --- What a crash means -------------------------------------------------------------------------


def crash(target: str = "kql", message: str = "boom at x", signature: str = "sig-a") -> Any:
    return pf.nightly.Crash(
        signature, "panic", target, message, "a.rs:1:2", True, Path(f"{target}-{signature}")
    )


def test_a_crash_that_is_new_fails_and_one_that_is_known_does_not() -> None:
    classes = {("jsonc", "jsonc_missing_comma")}
    new = crash("kql", "index out of bounds")
    issue = crash("spl", "x", "sig-b")
    known_class = crash("jsonc", "oracle: jsonc_missing_comma accepted", "sig-c")
    same_code_other_target = crash("kql", "jsonc_missing_comma", "sig-d")
    fresh, known = pf.classify_crashes(
        [new, issue, known_class, same_code_other_target], classes, {issue.key: 2841}
    )
    assert fresh == [new, same_code_other_target]
    assert [(c.target, why) for c, why in known] == [
        ("spl", "open issue #2841"),
        ("jsonc", "known class `jsonc_missing_comma`"),
    ]


def write_triage(folder: Path, crashes: list[Any]) -> None:
    folder.mkdir(parents=True)
    for c in crashes:
        entry = {
            "signature": c.signature, "kind": c.kind, "target": c.target,
            "message": c.message, "location": c.location, "minimised": f"x/{c.minimised.name}",
            "reproduces": True,
        }  # fmt: skip
        (folder / f"{c.target}.json").write_text(json.dumps([entry]), encoding="utf-8")


class Args:
    def __init__(self, triage: Path, known: Path) -> None:
        self.triage, self.known = triage, known


def test_classify_exits_one_for_a_new_crash_and_reads_the_open_issues(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    known = tmp_path / "known.toml"
    known.write_text('[[class]]\ntarget = "jsonc"\ncode = "jc"\nissue = 1\nreason = "r"\n')
    triage = tmp_path / "triage"
    seen = crash("spl", "x", "sig-b")
    write_triage(triage, [crash("kql"), seen])
    calls: list[tuple[str, ...]] = []

    def gh(*argv: str, **_: Any) -> str:
        calls.append(argv)
        return json.dumps({"number": 7, "body": f"<!-- fuzz-signature: {seen.key} -->"})

    assert pf.classify_command(Args(triage, known), gh) == 1
    assert len(calls) == 1 and calls[0][0] == "api"  # read only
    only_known = tmp_path / "triage2"
    write_triage(only_known, [seen])
    assert pf.classify_command(Args(only_known, known), gh) == 0


def test_classify_with_no_crash_reads_nothing_and_passes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    (tmp_path / "triage").mkdir()

    def gh(*argv: str, **_: Any) -> str:
        raise AssertionError("no crash: no request")

    assert (
        pf.classify_command(Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh)
        == 0
    )


def test_issues_that_cannot_be_read_never_make_a_crash_known(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    triage = tmp_path / "triage"
    write_triage(triage, [crash()])

    def gh(*argv: str, **_: Any) -> str:
        raise subprocess.CalledProcessError(1, "gh", stderr="403")

    code = pf.classify_command(Args(triage, ROOT / "crates/opentide-fuzz/known.toml"), gh)
    assert code == 1


def test_known_classes_are_the_target_and_code_of_each_class_row(tmp_path: Path) -> None:
    known = tmp_path / "known.toml"
    known.write_text(
        '[[class]]\ntarget = "jsonc"\ncode = "jc"\nissue = 1\nreason = "r"\n'
        '[[class]]\ntarget = "kql"\ncode = "kc"\nissue = 2\nreason = "r"\n',
        encoding="utf-8",
    )
    assert pf.known_classes(known) == {("jsonc", "jc"), ("kql", "kc")}
    # The real file parses, whatever it holds tonight.
    real = pf.known_classes(ROOT / "crates" / "opentide-fuzz" / "known.toml")
    assert all(isinstance(t, str) and isinstance(c, str) for t, c in real)


def test_a_targeted_run_is_one_target_a_runner_and_the_cache_key_has_no_comma() -> None:
    targets = pf.read_targets(CONFIG)
    out = pf.select([("crates/opentide-kql/src/a.rs", 3)], targets, real_metadata())
    shards = pf.shards_for(out)
    assert [len(s["targets"]) for s in shards] == [1] * len(out.targets)
    assert pf.instrument_key("") == "all"
    key = pf.instrument_key("opentide-kql,opentide-highlight")
    assert len(key) == 12 and "," not in key
    assert key != pf.instrument_key("opentide-kql")


@pytest.mark.parametrize("kind", ["timeout", "out-of-memory"])
def test_a_timeout_or_an_out_of_memory_is_a_warning_and_does_not_fail(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], kind: str
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    summary = tmp_path / "summary.md"
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    slow = pf.nightly.Crash(
        "sig-t", kind, "mcp_protocol", "a run took too long", None, True, Path("t")
    )
    write_triage(tmp_path / "triage", [slow])

    def gh(*argv: str, **_: Any) -> str:
        return ""

    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh
    )
    assert code == 0
    assert f"::warning::fuzz target mcp_protocol: {kind}" in capsys.readouterr().out
    assert "does not fail the PR tier" in summary.read_text(encoding="utf-8")


def test_a_panic_still_fails_beside_a_timeout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    slow = pf.nightly.Crash("sig-t", "timeout", "spl", "slow", None, True, Path("t"))
    bad = pf.nightly.Crash(
        "sig-p", "panic", "kql", "index out of bounds", "a.rs:1:1", True, Path("p")
    )
    write_triage(tmp_path / "triage", [slow, bad])

    def gh(*argv: str, **_: Any) -> str:
        return ""

    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml"), gh
    )
    assert code == 1
