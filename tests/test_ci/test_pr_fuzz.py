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
    assert out.reached == "opentide-kql"
    assert out.waiting == []


def test_a_lower_crate_reaches_what_depends_on_it_but_not_below_a_dispatcher(
    config: dict[str, Any],
) -> None:
    out = pick(config, "crates/opentide-core/src/lib.rs")
    assert out.targets[0] == "core"
    assert set(out.targets) == {"core", "jsonc", "kql", "spl", "cli"}
    assert out.reached == "opentide-core"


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
    assert out.reached == "opentide-kql,opentide-spl"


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
    assert (out.mode, out.targets, out.reached) == ("none", [], "")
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
    assert out.reached == ""  # every crate is instrumented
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
    assert (out.mode, sorted(out.targets), out.reached) == ("targets", ["kql", "spl"], "")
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
    assert f"opentide-{lang}" in out.reached.split(",")
    assert "opentide-highlight" in out.reached.split(",")


def test_the_ecs_and_carbon_black_catalogs_select_the_crates_that_read_them() -> None:
    targets = pf.read_targets(CONFIG)
    ecs = pf.select([("data/catalogs/ecs/fields.json", 1)], targets, real_metadata())
    assert ecs.reached == "opentide-ecs" and {"eql", "esql", "kuery"} <= set(ecs.targets)
    cb = pf.select([("data/catalogs/carbon_black/x.toml", 1)], targets, real_metadata())
    assert cb.reached == "opentide-lucene" and cb.targets[0] == "lucene"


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
    # Targeted: 8 targets x 2 min, one a runner of 2 cores; harness: ~50 x 45 s over the same 8.
    assert (pf.MAX_TARGETS, pf.SHARDS, pf.CORES, pf.MINUTES) == (8, 8, 2, 2.0)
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
    assert out["reached_crates"] == "opentide-kql"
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
    assert out.reached == "opentide-kql"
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
    def __init__(self, triage: Path, known: Path, baseline: Path | None = None) -> None:
        self.triage, self.known, self.baseline = triage, known, baseline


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


def test_a_targeted_run_is_one_target_a_runner_of_the_pr_class() -> None:
    targets = pf.read_targets(CONFIG)
    out = pf.select([("crates/opentide-kql/src/a.rs", 3)], targets, real_metadata())
    shards = pf.shards_for(out)
    assert [len(s["targets"]) for s in shards] == [1] * len(out.targets)
    assert {s["class"] for s in shards} == {"pr"}


def test_a_pr_shard_runs_through_the_nightlys_shard_and_keeps_its_figures(
    tmp_path: Path,
) -> None:
    """#2978: the plan lacked the `class` the nightly's `shard` files each target's figures
    under, so every shard of the PR tier died on a KeyError once a target had run."""
    import argparse

    from tests.test_ci.test_nightly_fuzz import FakeCall

    targets = pf.read_targets(CONFIG)
    selection = pf.select([("crates/opentide-kql/src/a.rs", 3)], targets, real_metadata())
    shards = pf.shards_for(selection)
    plan = tmp_path / "plan"
    plan.mkdir()
    (plan / "shards.json").write_text(json.dumps(shards), encoding="utf-8")
    first = shards[0]

    class WithFigures(FakeCall):
        def __call__(self, argv: Any, stdout_path: Path | None = None) -> int:
            code = super().__call__(argv, stdout_path)
            if argv[3] == "run":
                out = Path(argv[argv.index("--out") + 1])
                (out / "stats").mkdir(parents=True)
                (out / "stats" / "summary.json").write_text('{"inputs": 5}', encoding="utf-8")
            return code

    args = argparse.Namespace(plan=plan, shard=first["name"], work=tmp_path / "work", carried=None)
    assert pf.nightly.shard(args, WithFigures({})) == 0
    kept = json.loads(
        (tmp_path / "work" / "stats" / f"{first['targets'][0]}.json").read_text(encoding="utf-8")
    )
    assert kept["class_"] == "pr" and kept["minutes"] == pf.MINUTES and kept["inputs"] == 5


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


# --- A crash the base branch's engine has too (#2976) --------------------------------------------


@pytest.mark.parametrize(
    ("returncode", "signature", "verdict"),
    [
        (0, False, pf.PASSES),  # the input passes
        (2, False, pf.UNUSABLE),  # unknown target, unreadable input: nothing was run
        (55, False, pf.CRASHES),  # a panic's exit status, no signature file
        (134, False, pf.CRASHES),  # an abort
        (-11, False, pf.CRASHES),  # a signal
        (1, False, pf.CRASHES),
        (55, True, pf.CRASHES),
        (2, True, pf.CRASHES),  # a signature is a failure whatever the status
    ],
)
def test_a_probe_run_is_read_as_crashes_passes_or_unusable(
    returncode: int, signature: bool, verdict: str
) -> None:
    assert pf.replay_verdict(returncode, signature) == verdict


def test_a_crash_the_base_engine_has_is_inherited_one_it_lacks_is_introduced() -> None:
    both, mine, broken = crash("kql", "a", "s1"), crash("spl", "b", "s2"), crash("core", "c", "s3")
    verdicts = {
        both.target: (pf.CRASHES, "panic: a"),
        mine.target: (pf.PASSES, "the input passes"),
        broken.target: (pf.UNUSABLE, "unknown target core"),
    }
    introduced, inherited, unchecked = pf.split_by_baseline(
        [both, mine, broken], lambda c: verdicts[c.target]
    )
    assert introduced == [mine, broken], "nothing is excused without a proof"
    assert inherited == [(both, "panic: a")]
    assert unchecked == [(broken, "unknown target core")]


def test_no_new_crash_replays_nothing() -> None:
    def replay(_: Any) -> tuple[str, str]:
        raise AssertionError("nothing to replay")

    assert pf.split_by_baseline([], replay) == ([], [], [])


def fake_engine(tmp_path: Path, body: str) -> Path:
    """A stand-in for the engine: `probe <target> <input> --sidecar <file>` runs `body`."""
    binary = tmp_path / "engine"
    binary.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    binary.chmod(0o755)
    return binary


def with_input(tmp_path: Path, c: Any) -> Any:
    c.minimised.parent.mkdir(parents=True, exist_ok=True)
    c.minimised.write_bytes(b"x")
    return c


def an_input(tmp_path: Path) -> Any:
    c = pf.nightly.Crash("s", "panic", "kql", "m", None, True, tmp_path / "in")
    return with_input(tmp_path, c)


def test_replaying_runs_the_engine_with_the_target_the_input_and_a_sidecar(
    tmp_path: Path,
) -> None:
    seen = tmp_path / "args"
    engine = fake_engine(tmp_path, f'echo "$@" > {seen}\nexit 0\n')
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (pf.PASSES, "the input passes")
    words = seen.read_text(encoding="utf-8").split()
    assert words[:3] == ["probe", "kql", str(tmp_path / "in")] and words[3] == "--sidecar"


def test_replaying_reads_the_signature_the_engine_wrote(tmp_path: Path) -> None:
    engine = fake_engine(
        tmp_path,
        'printf \'{"kind":"panic","message":"index out of bounds"}\' > "$5"\nexit 55\n',
    )
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (
        pf.CRASHES,
        "panic: index out of bounds",
    )


def test_replaying_a_status_with_no_signature_is_a_crash_with_the_status(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, "exit 134\n")
    assert pf.replay_on_baseline(engine, an_input(tmp_path)) == (pf.CRASHES, "exit status 134")


def test_replaying_an_engine_that_cannot_run_the_input_is_unusable(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, 'echo "unknown target kql" >&2\nexit 2\n')
    c = an_input(tmp_path)
    assert pf.replay_on_baseline(engine, c) == (pf.UNUSABLE, "unknown target kql")
    # A missing input and a missing engine prove nothing either.
    gone = pf.nightly.Crash("s", "panic", "kql", "m", None, True, tmp_path / "absent")
    assert pf.replay_on_baseline(engine, gone) == (pf.UNUSABLE, "no input at absent")
    verdict, why = pf.replay_on_baseline(tmp_path / "no-engine", c)
    assert verdict == pf.UNUSABLE and why.startswith("the engine did not start")


def test_a_replay_that_never_ends_is_a_crash_of_the_base_engine(tmp_path: Path) -> None:
    engine = fake_engine(tmp_path, "sleep 30\n")
    assert pf.replay_on_baseline(engine, an_input(tmp_path), seconds=0.2) == (
        pf.CRASHES,
        "no end after 0.2 s",
    )


def classify_with_engine(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, engine: Path | None, summary: Path
) -> int:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GITHUB_STEP_SUMMARY", str(summary))
    bad = pf.nightly.Crash("sig-p", "panic", "kql", "oob", "a.rs:1:1", True, Path("p"))
    triage = tmp_path / "triage"
    if not triage.exists():
        write_triage(triage, [bad])
    (triage / "kql").mkdir(exist_ok=True)
    (triage / "kql" / "p").write_bytes(b"x")
    return pf.classify_command(
        Args(triage, ROOT / "crates/opentide-fuzz/known.toml", engine), lambda *a, **k: ""
    )


def test_classify_does_not_fail_on_a_crash_the_base_engine_has(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    summary = tmp_path / "summary.md"
    engine = fake_engine(tmp_path, 'printf \'{"kind":"panic","message":"oob"}\' > "$5"\nexit 55\n')
    assert classify_with_engine(tmp_path, monkeypatch, engine, summary) == 0
    assert "the base branch's engine crashes on this input too" in capsys.readouterr().out
    text = summary.read_text(encoding="utf-8")
    assert "0 new, 0 known, 1 already on the base branch" in text and "reported, not failed" in text


def test_classify_fails_on_a_crash_the_base_engine_lacks(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    engine = fake_engine(tmp_path, "exit 0\n")
    assert classify_with_engine(tmp_path, monkeypatch, engine, tmp_path / "s.md") == 1
    assert "::error::fuzz target kql crashed" in capsys.readouterr().out


def test_classify_fails_with_no_engine_to_replay_on(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert classify_with_engine(tmp_path, monkeypatch, None, tmp_path / "s.md") == 1
    assert "no nightly engine" in capsys.readouterr().out
    # An engine named but not downloaded (an expired artifact) is the same.
    assert classify_with_engine(tmp_path, monkeypatch, tmp_path / "missing", tmp_path / "s.md") == 1


def test_classify_names_a_replay_that_could_not_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    summary = tmp_path / "summary.md"
    engine = fake_engine(tmp_path, 'echo "unknown target kql" >&2\nexit 2\n')
    assert classify_with_engine(tmp_path, monkeypatch, engine, summary) == 1
    assert "not replayed on the base branch's engine (`kql`): unknown target kql" in (
        summary.read_text(encoding="utf-8")
    )


def test_a_timeout_is_never_replayed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    slow = pf.nightly.Crash("sig-t", "timeout", "spl", "slow", None, True, Path("t"))
    write_triage(tmp_path / "triage", [slow])
    marker = tmp_path / "ran"
    engine = fake_engine(tmp_path, f"touch {marker}\n")
    code = pf.classify_command(
        Args(tmp_path / "triage", ROOT / "crates/opentide-fuzz/known.toml", engine),
        lambda *a, **k: "",
    )
    assert code == 0 and not marker.exists()


def test_the_selection_names_the_run_of_the_nightly_engine(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    asked: list[str] = []

    def corpus_run(_gh: Any, _repo: str, branch: str, artifact: str = "fuzz-corpus") -> str:
        asked.append(f"{branch}:{artifact}")
        return {"fuzz-corpus": "11", "fuzz-engine": "12"}[artifact]

    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GH_TOKEN", "t")
    monkeypatch.setenv("BASE_BRANCH", "development")
    monkeypatch.setattr(pf.nightly, "corpus_run", corpus_run)
    assert pf.nightly_corpus_run() == "11"
    assert pf.nightly_corpus_run(pf.ENGINE_ARTIFACT) == "12"
    assert asked == ["development:fuzz-corpus", "development:fuzz-engine"]


def test_a_pr_shard_has_no_floor_and_files_figures_under_the_prs_minutes() -> None:
    """No `floors`: a floor of the nightly's classes would warn a 2-minute run for few inputs."""
    targets = pf.read_targets(CONFIG)
    selection = pf.select([("crates/opentide-kql/src/a.rs", 3)], targets, real_metadata())
    for shard in pf.shards_for(selection):
        assert shard["floors"] == {} and shard["class_minutes"] == pf.MINUTES
        assert shard["cmin"] is False, "the PR tier keeps no corpus: `cmin` cost 140-280 s"


def test_the_selection_writes_the_runs_of_the_corpus_and_of_the_engine(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import argparse

    def corpus_run(_gh: Any, _repo: str, _branch: str, artifact: str = "fuzz-corpus") -> str:
        return {"fuzz-corpus": "11", "fuzz-engine": "12"}[artifact]

    output = tmp_path / "output"
    monkeypatch.setenv("GITHUB_OUTPUT", str(output))
    monkeypatch.delenv("GITHUB_STEP_SUMMARY", raising=False)
    monkeypatch.setenv("GITHUB_REPOSITORY", "o/r")
    monkeypatch.setenv("GH_TOKEN", "t")
    monkeypatch.setattr(pf.nightly, "corpus_run", corpus_run)
    meta = tmp_path / "meta.json"
    meta.write_text(json.dumps(real_metadata()), encoding="utf-8")
    args = argparse.Namespace(
        config=CONFIG, metadata=meta, paths=["crates/opentide-kql/src/a.rs:3"],
        base="", head="HEAD", dry_run=False, out=None,
    )  # fmt: skip
    assert pf.select_command(args) == 0
    written = dict(line.split("=", 1) for line in output.read_text("utf-8").splitlines())
    assert written["any"] == "true"
    assert written["corpus-run"] == "11" and written["engine-run"] == "12"
    assert "instrument" not in written, "the build instruments every crate"
