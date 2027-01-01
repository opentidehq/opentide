"""scripts/ci/changes.py: what a CI run checks (ci.yml's `changes` job).

A pull request is checked where it changed; shared configuration and any path
no rule knows mark everything (fail open); a push and Run workflow mark
everything. The workspace is synthetic (cargo metadata's shape).
"""

from __future__ import annotations

import importlib.util
import json
import math
import re
import subprocess
import sys
import tomllib
from collections.abc import Mapping
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest

_SPEC = importlib.util.spec_from_file_location(
    "changes", Path(__file__).resolve().parents[2] / "scripts" / "ci" / "changes.py"
)
assert _SPEC is not None and _SPEC.loader is not None
changes: ModuleType = importlib.util.module_from_spec(_SPEC)
# Registered first: its dataclass looks its module up.
sys.modules.setdefault("changes", changes)
_SPEC.loader.exec_module(changes)

ROOT = "/repo"
REPO = Path(__file__).resolve().parents[2]
# name -> (directory, [(dependency, kind)]); a dependency outside the
# workspace (serde) has no path and never counts.
CRATES: dict[str, tuple[str, list[tuple[str, str | None]]]] = {
    # The Verus proofs' ghost specs (xtask/verus.toml): no workspace dependency.
    "opentide-spec": ("crates/opentide-spec", [("vstd", None)]),
    "opentide-parse": ("crates/opentide-parse", [("serde", None)]),
    # Verified (xtask/verus.toml), below opentide-schema and the parsers.
    "opentide-core": ("crates/opentide-core", [("opentide-spec", None)]),
    "opentide-dataset": ("crates/opentide-dataset", []),
    "opentide-kql": (
        "crates/opentide-kql",
        [("opentide-parse", None), ("opentide-core", None), ("opentide-dataset", None)],
    ),
    "opentide-datadog": (
        "crates/opentide-datadog",
        [("opentide-parse", None), ("opentide-core", None), ("opentide-dataset", None)],
    ),
    "opentide-kuery": ("crates/opentide-kuery", [("opentide-parse", None)]),
    # The registry reads the languages' crates: opentide-schema is below
    # opentide-connectors (verified) and above opentide-core (verified).
    "opentide-schema": (
        "crates/opentide-schema",
        [
            ("opentide-kql", None),
            ("opentide-datadog", None),
            ("opentide-dataset", None),
            ("opentide-core", None),
        ],
    ),
    "opentide-schema-derive": ("crates/opentide-schema-derive", []),
    "opentide-analysis": (
        "crates/opentide-analysis",
        [
            ("opentide-kql", None),
            ("opentide-kuery", None),
            ("opentide-parse", None),
            ("opentide-schema", None),
        ],
    ),
    # Verified (xtask/verus.toml): the path segment encoder.
    "opentide-compile": ("crates/opentide-compile", [("opentide-schema", None), ("vstd", None)]),
    "opentide-cli": (
        "crates/opentide-cli",
        [("opentide-analysis", None), ("opentide-compile", None)],
    ),
    "opentide": ("crates/opentide", [("opentide-cli", None)]),
    "opentide-native": ("bindings/python", [("opentide", None)]),
    "opentide-node": ("bindings/node", [("opentide", None)]),
    "opentide-wasm": ("crates/opentide-wasm", [("opentide-analysis", None)]),
    "opentide-lsp": ("crates/opentide-lsp", [("opentide-analysis", None)]),
    # A test-only dependency affects the crate that tests with it.
    "xtask": ("xtask", [("opentide-schema", "dev")]),
    "opentide-compare": ("crates/opentide-compare", []),
    # The fuzzing engine (#2761): a binary no other crate reads.
    "opentide-fuzz-engine": ("crates/opentide-fuzz-engine", []),
    "opentide-fuzz": ("crates/opentide-fuzz", []),
    # Both verified (xtask/verus.toml), as in the real workspace: the
    # connectors read the workspace, which reads opentide-schema.
    "opentide-connectors": (
        "crates/opentide-connectors",
        [("opentide-schema", None), ("opentide-workspace", None), ("vstd", None)],
    ),
    "opentide-workspace": (
        "crates/opentide-workspace",
        [("opentide-schema", None), ("opentide-spec", None)],
    ),
    # Built with every shard (changes.ANCHOR): no code, no test.
    "opentide-ci-anchor": ("crates/opentide-ci-anchor", []),
}
MEMBERS = sorted(CRATES)
ABOVE_PARSE = {
    "opentide-parse",
    "opentide-kql",
    "opentide-datadog",
    "opentide-kuery",
    "opentide-schema",
    "opentide-analysis",
    "opentide-compile",
    "opentide-cli",
    "opentide",
    "opentide-native",
    "opentide-node",
    "opentide-wasm",
    "opentide-lsp",
    "opentide-connectors",
    "opentide-workspace",
    "xtask",
}
# Above opentide-kuery.
ABOVE_KUERY = {
    "opentide-kuery",
    "opentide-analysis",
    "opentide-cli",
    "opentide",
    "opentide-native",
    "opentide-node",
    "opentide-wasm",
    "opentide-lsp",
}


# The crates the synthetic workspace treats as verified (xtask/verus.toml lists
# the real ones): fixed, so a case's meaning does not move as proofs land.
# opentide-kuery stands for a crate no proof covers.
VERIFIED = (
    "opentide-spec",
    "opentide-parse",
    "opentide-core",
    "opentide-kql",
    "opentide-datadog",
    "opentide-schema",
    "opentide-compile",
    "opentide-connectors",
    "opentide-analysis",
)
# The pin's own list and its crates' times, read before the fixture below replaces them.
PINNED: tuple[str, ...] = changes.VERIFIED
TIMES: Mapping[str, float] = changes.PROOF_SECONDS


@pytest.fixture(autouse=True)
def fixed_verified(monkeypatch: pytest.MonkeyPatch) -> None:
    """Plans see `VERIFIED`, not whatever xtask/verus.toml lists today, nor its crates' times."""
    monkeypatch.setattr(changes, "VERIFIED", VERIFIED)
    monkeypatch.setattr(changes, "PROOF_SECONDS", {})


def _id(name: str) -> str:
    return f"path+file://{ROOT}/{CRATES[name][0]}#{name}@0.1.0"


def metadata() -> dict[str, Any]:
    packages: list[dict[str, Any]] = []
    for name, (directory, deps) in CRATES.items():
        packages.append(
            {
                "id": _id(name),
                "name": name,
                "manifest_path": f"{ROOT}/{directory}/Cargo.toml",
                "dependencies": [
                    {
                        "name": dep,
                        "kind": kind,
                        **({"path": f"{ROOT}/{CRATES[dep][0]}"} if dep in CRATES else {}),
                    }
                    for dep, kind in deps
                ],
            }
        )
    # A registry package `cargo metadata` lists without --no-deps: no member.
    packages.append(
        {
            "id": "registry+https://github.com/rust-lang/crates.io-index#serde@1.0.0",
            "name": "serde",
            "manifest_path": "/home/.cargo/registry/serde-1.0.0/Cargo.toml",
            "dependencies": [],
        }
    )
    return {
        "workspace_root": ROOT,
        "workspace_members": [_id(name) for name in CRATES],
        "packages": packages,
    }


def plan(*paths: str) -> dict[str, str]:
    dirs, rdeps = changes.workspace_graph(metadata())
    return changes.plan_for_paths(paths, dirs, rdeps).outputs(dirs)


def shards(outputs: dict[str, str]) -> list[dict[str, str]]:
    """`rust-tests`' jobs, in the order of its matrix."""
    planned = json.loads(outputs["shards"])
    return [{"name": name, **planned[name]} for name in json.loads(outputs["shard_names"])]


def crates_tested(planned: list[dict[str, str]]) -> list[str]:
    """The crates *planned* tests, each named once for each shard but a split one's, sorted."""
    once = [c for s in planned if s["crates"] not in changes.SPLIT for c in s["crates"].split()]
    return sorted(once + sorted({s["crates"] for s in planned} & set(changes.SPLIT)))


def proofs(outputs: dict[str, str]) -> list[str]:
    """What each of the `verify` jobs proves, in the order of its matrix."""
    planned = json.loads(outputs["proofs"])
    names = json.loads(outputs["proof_names"])
    assert list(planned) == names
    return [planned[name] for name in names]


def filters(outputs: dict[str, str]) -> str:
    """The nextest filters of every shard, joined."""
    return " | ".join(shard["filter"] for shard in shards(outputs))


def on(outputs: dict[str, str]) -> set[str]:
    return {key for key, value in outputs.items() if value == "true"}


def test_a_docs_only_change_runs_docs_and_the_website_guard_alone() -> None:
    outputs = plan("docs/usage/configuration.md")
    assert on(outputs) == {"docs", "website"}
    assert outputs["crates"] == ""


@pytest.mark.parametrize("path", ["NOTICE", "LICENSE"])
def test_a_legal_file_alone_runs_the_licence_scan_and_no_other_rust_job(path: str) -> None:
    """`release.py vendor` copies both into every crate's package, which engine-lint's
    licence scan reads (#2350): a forbidden name added to NOTICE must fail the pull
    request, without a build, tests or the lints."""
    outputs = plan(path)
    assert on(outputs) == {"licence"}
    assert outputs["rust"] == "false"
    assert outputs["crates"] == ""
    assert shards(outputs) == []


def test_documentation_cannot_reach_a_package_so_it_runs_no_licence_scan() -> None:
    """docs/ is compiled only as a doctest (crates/opentide/src/lib.rs, `cfg(doctest)`) and
    is no crate's asset (`release.py crate_assets`), so no package carries it."""
    assert plan("docs/usage/configuration.md")["licence"] == "false"


def test_the_fuzz_classes_run_the_harness_test_that_holds_them() -> None:
    """xtask/fuzz.toml is read by crates/opentide-fuzz/tests/classes.rs, and xtask is no
    dependency of the harness: the file marks the harness too."""
    outputs = plan("xtask/fuzz.toml")
    assert {"xtask", "opentide-fuzz"} <= set(outputs["crates"].split())
    assert "package(=opentide-fuzz)" in filters(outputs)


def test_a_crate_runs_itself_and_its_reverse_dependencies() -> None:
    outputs = plan("crates/opentide-parse/src/lib.rs")
    assert set(outputs["crates"].split()) == ABOVE_PARSE
    # The parser layer is compiled into the command line, so the wheel and
    # the Python E2E run (#1715); of the specialised jobs, it runs the
    # WebAssembly lint and modules (WASI and browser) and the analysis's
    # instruction counts, which it is built into.
    # Its own proofs run too (`verify`: xtask/verus.toml lists it).
    assert on(outputs) == {
        "rust",
        "lint",
        "wasm",
        "wasm_modules",
        "throughput",
        "python",
        "native",
        "verify",
        "wiring",
    }
    assert filters(outputs).count("package(=") == len(ABOVE_PARSE)
    # The anchor is built, so the third-party features resolve as on the
    # push that saved the compiler cache; only the affected crates' tests run.
    outputs = plan("crates/opentide-kuery/src/lib.rs")
    assert set(outputs["crates"].split()) == ABOVE_KUERY
    for shard in shards(outputs):
        built = set(shard["packages"].replace("-p ", "").split())
        assert built == set(shard["crates"].split()) | {changes.ANCHOR}
    assert "opentide-connectors" not in filters(outputs)
    assert "opentide-workspace" not in filters(outputs)
    assert filters(outputs).count("package(=") == len(ABOVE_KUERY)
    # A test-only dependency counts.
    assert "xtask" in plan("crates/opentide-schema/src/lib.rs")["crates"].split()


def test_a_shard_builds_the_query_engines_as_the_workspace_does() -> None:
    """opentide-cli asks opentide-analysis for `queries`; a shard without it must too, or it
    compiles opentide-analysis, and all above it, apart from the push's."""
    for shard in shards(plan("crates/opentide-parse/src/lib.rs")):
        crates = set(shard["crates"].split())
        assert ("opentide-ci-anchor/queries" in shard["features"]) == bool(
            crates & set(changes.SHARD_FEATURES)
        )
        assert ("opentide/cli" in shard["features"]) == ("opentide" in crates)
        # One argument, whatever it turns on.
        assert shard["features"].count("--features") <= 1
        assert shard["features"].count("opentide-ci-anchor/queries") <= 1
    # The whole workspace has it from opentide-cli: a full run's argument is the facade's alone.
    assert "opentide-ci-anchor" not in changes.features(MEMBERS)


@pytest.mark.parametrize(
    ("path", "jobs"),
    [
        # A query language: clippy on the wasm32 targets. The push builds the modules.
        ("crates/opentide-kuery/src/lib.rs", {"wasm"}),
        ("crates/opentide-kql/src/parse.rs", {"wasm"}),
        ("highlights/spec.toml", {"wasm"}),
        # The parsers' depth limits: the modules' stack is smaller than a native one.
        ("crates/opentide-parse/src/lib.rs", {"wasm", "wasm_modules"}),
        # The modules' own paths; the browser module also runs the client's tests.
        ("crates/opentide-wasm/src/lib.rs", {"wasm", "wasm_modules", "ts_packages"}),
        ("vendor/memmap2/src/lib.rs", {"wasm", "wasm_modules"}),
        ("packages/lsp-client/src/index.ts", {"wasm_modules", "ts_packages"}),
        # The server the browser module holds, and the workspace it loads (#4768).
        ("crates/opentide-lsp/src/checks.rs", {"ts_packages"}),
        ("crates/opentide-workspace/src/fs.rs", {"ts_packages"}),
        ("crates/opentide-workspace/tests/unreadable.rs", set()),
        # The build's script, whose `clippy` engine-lint-wasm runs, and the smoke tests'.
        ("scripts/engine/build-wasm.sh", {"wasm", "wasm_modules"}),
        ("scripts/engine/wasm-smoke.mjs", {"wasm_modules"}),
        ("bindings/node/src/lib.rs", {"node"}),
        # Elsewhere, none.
        ("docs/usage/configuration.md", set()),
        ("crates/opentide-schema/src/lib.rs", set()),
        ("crates/opentide-cli/src/main.rs", set()),
        ("highlights/test/embedded.test.mjs", set()),
    ],
)
def test_the_packages_are_built_for_their_own_inputs(path: str, jobs: set[str]) -> None:
    outputs = plan(path)
    assert on(outputs) & {"wasm", *changes.PACKAGES} == jobs
    if path.startswith(("scripts/", "packages/")):
        assert outputs["rust"] == "false"  # no Rust job for a script or a client


@pytest.mark.parametrize(
    ("paths", "packages"),
    [
        # Shared configuration that no package's build reads.
        (["scripts/ci/changes.py"], set()),
        ([".config/nextest.toml", "clippy.toml", ".github/workflows/nightly.yml"], set()),
        # Another file of the change still runs its own package, whichever comes first.
        (["scripts/ci/changes.py", "bindings/node/src/lib.rs"], {"node"}),
        (["bindings/node/src/lib.rs", "scripts/ci/changes.py"], {"node"}),
        # What every build reads.
        (["scripts/ci/changes.py", "Cargo.toml"], set(changes.PACKAGES)),
        ([".github/actions/rust-setup/action.yml"], set(changes.PACKAGES)),
        ([".github/workflows/ci.yml"], set(changes.PACKAGES)),
    ],
)
def test_shared_configuration_builds_the_packages_only_when_they_read_it(
    paths: list[str], packages: set[str]
) -> None:
    outputs = plan(*paths)
    assert on(outputs) & set(changes.PACKAGES) == packages
    # Everything else runs, all the same.
    everything = {area for area in changes.AREAS if area not in changes.PACKAGES}
    assert everything <= on(outputs)
    assert set(crates_tested(shards(outputs))) == set(CRATES) - {changes.ANCHOR}


LOCK = """
[[package]]
name = "opentide-kql"
version = "0.1.0"
dependencies = ["logos"]

[[package]]
name = "logos"
version = "0.15.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "aa"
"""


@pytest.mark.parametrize(
    ("old", "new", "changed"),
    [
        # A crate of the workspace gains an edge, or a version.
        ('["logos"]', '["logos", "opentide-parse"]', False),
        ('version = "0.1.0"', 'version = "0.2.0"', False),
        # A crate from the registry moves.
        ('version = "0.15.0"', 'version = "0.15.1"', True),
        ('checksum = "aa"', 'checksum = "bb"', True),
        # A lock nobody can read.
        ("[[package]]", "[[package", True),
    ],
)
def test_a_lock_that_changes_no_registry_crate_builds_no_package(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, old: str, new: str, changed: bool
) -> None:
    def git(*args: str) -> str:
        identity = ["-c", "user.name=t", "-c", "user.email=t@example.com"]
        return subprocess.run(
            ["git", *identity, *args], cwd=tmp_path, check=True, capture_output=True, text=True
        ).stdout.strip()

    git("init", "-q")
    commits = []
    for lock in (LOCK, LOCK.replace(old, new)):
        (tmp_path / "Cargo.lock").write_text(lock, encoding="utf-8")
        git("add", "Cargo.lock")
        git("commit", "-q", "--no-gpg-sign", "-m", "lock")
        commits.append(git("rev-parse", "HEAD"))
    monkeypatch.setattr(changes, "ROOT", tmp_path)
    assert changes.locks_new_crates(*commits) is changed
    assert changes.locks_new_crates("0" * 40, commits[1])  # git cannot tell: they are built

    env = {"EVENT": "pull_request", "BASE_SHA": commits[0], "HEAD_SHA": commits[1]}
    planned = changes.plan_run(env, metadata())
    assert planned.areas & set(changes.PACKAGES) == (set(changes.PACKAGES) if changed else set())
    assert "wasm" in planned.areas  # the wasm32 targets are still compiled


@pytest.mark.parametrize(
    ("path", "gitlab"),
    [
        # What `setup ci gitlab` renders: the command, the templates, the
        # annotations.
        ("crates/opentide-cli/src/commands/setup/mod.rs", True),
        ("crates/opentide-compile/src/ci/mod.rs", True),
        ("crates/opentide-compile/src/ci/templates/gitlab-ci.yml.j2", True),
        ("crates/opentide-cli/src/render/ci.rs", True),
        # Elsewhere in the crate, no GitLab lint.
        ("crates/opentide-compile/src/plan.rs", False),
    ],
)
def test_the_gitlab_lint_runs_when_the_pipeline_can_change(path: str, gitlab: bool) -> None:
    assert plan(path)["gitlab"] == str(gitlab).lower()


def test_build_wasm_runs_its_own_tests_in_the_python_job() -> None:
    # tests/test_scripts/test_build_wasm.py holds the script's artifact paths;
    # a change to the script alone must run it, not only the `wasm` job.
    outputs = plan("scripts/engine/build-wasm.sh")
    assert outputs["wasm"] == "true"
    assert outputs["python"] == "true"


def test_the_python_job_runs_on_the_python_surface() -> None:
    for path in (
        "src/opentide/sdk.py",
        "bindings/python/src/lib.rs",
        "crates/opentide/src/lib.rs",
        "tests/test_sdk/test_workspace.py",
        "tests/test_docs/test_sdk_snippets.py",
        "pyproject.toml",
    ):
        assert plan(path)["python"] == "true", path
    # The tests that need no wheel run without it.
    assert on(plan("tests/test_ci/test_workflows.py")) == {"ci", "pylint", "lint"}
    assert on(plan("tests/test_docs/test_docs_mdx.py")) == {"docs", "pylint", "lint"}
    # The wheel's `_native` build is the `native` job's, which the Python job
    # installs: a Python run always has it, and nothing else asks for it.
    outputs = plan("src/opentide/sdk.py")
    assert outputs["native"] == "true"
    assert outputs["python"] == "true"


@pytest.mark.parametrize(
    "path",
    [
        # The command line itself (#1715): the Python E2E drives the binary.
        "crates/opentide-cli/src/lib.rs",
        "crates/opentide-cli/src/commands/serve.rs",
        # Its dependencies, direct and transitive: they alter its behaviour.
        "crates/opentide-compile/src/plan.rs",
        "crates/opentide-schema/src/lib.rs",
        "crates/opentide-kql/src/parse.rs",
        "crates/opentide-parse/src/lib.rs",
        # The facade and the binding, which the wheel links.
        "crates/opentide/src/lib.rs",
        "bindings/python/src/lib.rs",
        # Data compiled into the binary.
        "data/catalogs/platforms.toml",
        "highlights/spec.toml",
    ],
)
def test_a_change_that_can_alter_the_binary_runs_the_python_e2e(path: str) -> None:
    outputs = plan(path)
    assert outputs["python"] == "true"
    assert outputs["native"] == "true"  # the wheel is built once, by `native`


@pytest.mark.parametrize(
    "path",
    [
        # Crates the command line does not depend on.
        "crates/opentide-wasm/src/lib.rs",
        "bindings/node/src/lib.rs",
        "xtask/src/main.rs",
        "crates/opentide-compare/src/lib.rs",
        # What a crate holds that is not the binary: docs, tests, benches.
        "crates/opentide-cli/README.md",
        "crates/opentide-cli/tests/cli_snapshots.rs",
        "crates/opentide-analysis/benches/parse.rs",
        # Docs and scripts alone.
        "docs/cli/serve.md",
        "CHANGELOG.md",
        "changelog.d/2028-fragments.added.md",
        "crates/changelog.d/2028-fragments.added.md",
        "scripts/engine/check-names.sh",
    ],
)
def test_a_change_that_cannot_alter_the_binary_does_not_run_the_python_e2e(path: str) -> None:
    outputs = plan(path)
    assert outputs["python"] == "false"
    assert outputs["native"] == "false"


@pytest.mark.parametrize(
    "path", ["changelog.d/2028-fragments.fixed.md", "crates/changelog.d/2028-fragments.fixed.md"]
)
def test_a_changelog_fragment_alone_runs_the_docs_check_and_nothing_else(path: str) -> None:
    """A fragment is a docs test (`test_changelog_fragments.py`), not a build."""
    outputs = plan(path)
    assert outputs["docs"] == "true"
    assert outputs["rust"] == "false"
    assert outputs["python"] == "false"
    assert outputs["crates"] == ""


def test_an_opentide_schema_change_runs_stubs_and_the_python_job() -> None:
    outputs = plan("crates/opentide-schema/src/lib.rs")
    assert outputs["stubs"] == "true"
    assert outputs["python"] == "true"


def test_the_wheel_roots_are_the_real_workspace_packages() -> None:
    # A renamed root would silently stop the Python job for the command line.
    root = Path(__file__).resolve().parents[2]
    for crate, directory in zip(
        changes.WHEEL_ROOTS, ("crates/opentide-cli", "bindings/python"), strict=True
    ):
        manifest = (root / directory / "Cargo.toml").read_text(encoding="utf-8")
        assert f'name = "{crate}"' in manifest


@pytest.mark.parametrize(
    "path", ["Cargo.lock", ".github/workflows/ci.yml", "rust-toolchain.toml", "a/new/place.txt"]
)
def test_shared_configuration_and_unknown_paths_mark_everything(path: str) -> None:
    outputs = plan(path)
    tested = {c for shard in shards(outputs) for c in shard["crates"].split()}
    assert tested == set(CRATES) - {changes.ANCHOR}
    expected = {"rust", "python", "wasm", "docs", "deny", "facade", *changes.PACKAGES}
    assert expected <= on(outputs)


@pytest.mark.parametrize(
    ("base", "head", "labels", "release"),
    [
        ("development", "release/1.0", [], True),
        ("development", "integration/unified-core", [], False),
        ("train/1.1", "fix/x", ["release"], True),
        ("train/1.1", "fix/x", [], False),
    ],
)
def test_release_pull_requests(base: str, head: str, labels: list[str], release: bool) -> None:
    assert changes.is_release_pr(base, head, labels) is release


def test_a_merge_group_is_checked_where_it_changed_like_a_pull_request(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The queue's run (#2028): the group's diff from the base branch's tip, no labels, and the
    base ref as GitHub names it in a merge_group payload (`refs/heads/development`)."""
    seen: list[tuple[str, str]] = []

    def changed_paths(base: str, head: str) -> list[str]:
        seen.append((base, head))
        return ["docs/usage/configuration.md"]

    monkeypatch.setattr(changes, "changed_paths", changed_paths)
    env = {
        "EVENT": "merge_group",
        "BASE_SHA": "aaa",
        "HEAD_SHA": "bbb",
        "BASE_REF": "refs/heads/development",
        "HEAD_REF": "",
        "LABELS": "null",
    }
    result: Any = changes.plan_run(env, metadata())
    assert seen == [("aaa", "bbb")]
    assert result.mode == "pr"
    dirs, _ = changes.workspace_graph(metadata())
    assert on(result.outputs(dirs)) == {"docs", "website"}


def test_a_run_with_no_commits_to_diff_checks_everything_not_nothing() -> None:
    """Empty SHAs make `git diff` answer with an empty list, which would run no job."""
    assert changes.changed_paths("", "") is None
    result: Any = changes.plan_run(
        {"EVENT": "merge_group", "BASE_SHA": "", "HEAD_SHA": ""}, metadata()
    )
    assert set(result.crates) == set(MEMBERS)


def test_a_merge_group_whose_change_git_cannot_read_checks_everything(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(changes, "changed_paths", lambda base, head: None)
    result: Any = changes.plan_run({"EVENT": "merge_group"}, metadata())
    assert result.mode == "pr"
    assert set(result.crates) == set(MEMBERS)


@pytest.mark.parametrize("event", ["push", "workflow_dispatch"])
def test_pushes_and_run_workflow_check_everything(event: str) -> None:
    result: Any = changes.plan_run({"EVENT": event}, metadata())
    assert result.mode == "full"
    assert set(result.crates) == set(MEMBERS)
    dirs, _ = changes.workspace_graph(metadata())
    outputs = result.outputs(dirs)
    assert {outputs[check] for check in changes.CHECKS} == {"true"}


def test_the_nightlys_features_are_a_full_runs() -> None:
    """nightly.yml's engine tests build with what a push's `build` builds with."""
    full: Any = changes.plan_run({"EVENT": "push"}, metadata())
    dirs, _ = changes.workspace_graph(metadata())
    build = shards(full.outputs(dirs))[0]
    assert changes.all_features(metadata()) == build["features"]


@pytest.mark.parametrize(
    ("path", "checks"),
    [
        ("src/opentide/data/vocabulary/mitre/attack.vocab.toml", {"vocab"}),
        ("bindings/python/src/sdk.rs", {"stubs", "wiring"}),
        ("crates/opentide/src/lib.rs", {"stubs", "wiring"}),
        ("src/opentide/_native/models.pyi", {"stubs"}),
        ("xtask/src/stubs.rs", {"stubs", "wiring"}),
        ("src/opentide/data/pins/specifications.toml", {"vocab"}),
        ("data/specifications.lock.json", {"vocab", "fields"}),
        ("xtask/src/vocab/sync.rs", {"vocab", "wiring"}),
        ("crates/opentide-schema/src/objects/tide.rs", {"fields", "stubs", "verify", "wiring"}),
        ("xtask/src/spec_fields.rs", {"fields", "wiring"}),
        ("crates/opentide-schema/src/lib.rs", {"stubs", "verify", "wiring"}),
        # A crate's manifest is also the website guard's: the site lists every
        # crate a release publishes from them.
        ("crates/opentide-schema/Cargo.toml", {"stubs", "website", "verify"}),
        ("crates/opentide-schema-derive/src/lib.rs", {"stubs", "wiring"}),
        # Not their inputs: another crate (one no proof covers), another xtask
        # command.
        ("crates/opentide-cli/src/lib.rs", {"wiring"}),
        # A verified crate, below opentide-connectors (verified) too: the
        # proofs, none of `build`'s checks.
        ("crates/opentide-kql/src/lib.rs", {"verify", "wiring"}),
        ("xtask/src/codegen.rs", {"wiring"}),
        ("src/opentide/data/vocabulary/README.md", set()),
        # Shared configuration runs every check, as a push does.
        ("Cargo.lock", {"vocab", "fields", "stubs", "wiring", "website", "verify"}),
        (
            ".github/workflows/ci.yml",
            {"vocab", "fields", "stubs", "wiring", "website", "verify"},
        ),
        # The fuzzing engine and harness: no check of their own on a pull request or a
        # push; the nightly fuzzes them (engine-fuzz.yml). A crate's `build` checks stay quiet.
        ("crates/opentide-fuzz-engine/src/hooks.rs", {"wiring"}),
        ("crates/opentide-fuzz-engine/Cargo.toml", {"website"}),
        ("xtask/src/fuzz/wrapper.rs", {"wiring"}),
        ("crates/opentide-fuzz/src/targets/builtin.rs", {"wiring"}),
        ("crates/opentide-fuzz/seeds/magic/zeros", set()),
        (
            "rust-toolchain.toml",
            {"vocab", "fields", "stubs", "wiring", "website", "verify"},
        ),
        ("xtask/src/bench/mod.rs", {"wiring"}),
        # The files outside a crate that the language wiring test reads.
        ("scripts/engine/wasm-smoke.mjs", {"wiring"}),
        ("xtask/fuzz.toml", {"wiring"}),
        ("packages/lsp-client/src/index.ts", {"wiring"}),
        ("editors/zed/opentide.json", {"wiring"}),
        ("src/opentide/_native/__init__.pyi", {"wiring", "stubs"}),
        ("tests/bench/instructions.toml", {"wiring"}),
        # The tables that hold a fuzz floor: the floors-only-rise step (#2891).
        ("xtask/coverage.toml", set()),
        ("scripts/engine/oracles/README.md", {"wiring"}),
        ("highlights/generated/kql.tmLanguage.json", {"wiring"}),
        ("docs/engine/LANGUAGE.md", {"wiring", "website"}),
        # The pages that restate the platform registry (platform_docs).
        ("AGENTS.md", {"wiring"}),
        ("docs/cli/deploy.md", {"wiring", "website"}),
        ("docs/cli/diagnostics.md", {"wiring", "website"}),
        ("docs/cli/new.md", {"wiring", "website"}),
        ("docs/cli/query.md", {"wiring", "website"}),
        ("docs/cli/setup.md", {"wiring", "website"}),
        ("docs/cli/validate-query.md", {"wiring", "website"}),
        ("docs/usage/concepts/platforms.md", {"wiring", "website"}),
        ("crates/testdata/corpus/kql/take.kql", {"wiring"}),
        # What opentidehq/website syncs and publishes: docs/ (the website guard).
        ("docs/sdk/typescript.md", {"website"}),
        ("docs/meta.json", {"website"}),
        ("docs/engine/THROUGHPUT.md", {"wiring", "website"}),
        # Not docs/: the root guides and the changelog are not synced.
        ("README.md", set()),
        ("CHANGELOG.md", set()),
    ],
)
def test_build_s_checks_run_when_their_inputs_change(path: str, checks: set[str]) -> None:
    """`build`'s specifications and compile-fail checks read these outputs."""
    assert on(plan(path)) & set(changes.CHECKS) == checks


@pytest.mark.parametrize(
    ("path", "runs"),
    [
        # A verified crate's own file (xtask/verus.toml lists opentide-parse).
        ("crates/opentide-parse/src/token_set.rs", True),
        ("crates/opentide-parse/Cargo.toml", True),
        # opentide-compile's own proofs (#2655-#2658, #2662), and a crate below
        # it whose change the compile proofs build against.
        ("crates/opentide-compile/src/graylog.rs", True),
        ("crates/opentide-compile/src/path.rs", True),
        ("crates/opentide-workspace/src/coverage.rs", True),
        # The shared ghost specs, a crate of their own below every other.
        ("crates/opentide-spec/src/lib.rs", True),
        # A verified crate above the others (opentide-compile: the deploy
        # gates, the walks, promotion, Splunk).
        ("crates/opentide-compile/src/plan.rs", True),
        # The pin, the command (xtask-verus, #2716), the proof budgets (#2718)
        # and the script that installs Verus.
        ("xtask/verus.toml", True),
        ("xtask/verus/src/lib.rs", True),
        ("xtask/verus/src/timings.rs", True),
        ("xtask/verus/Cargo.toml", True),
        ("tests/bench/verus.toml", True),
        ("scripts/verus-install.sh", True),
        # The rest of xtask: its `verify` only calls xtask-verus.
        ("xtask/src/lib.rs", False),
        ("xtask/src/throughput.rs", False),
        ("crates/opentide-workspace/src/fix.rs", True),
        # A verified crate above opentide-parse: its own proofs run.
        ("crates/opentide-kql/src/check.rs", True),
        # An unverified crate above a verified one: its proofs cannot change.
        ("crates/opentide-cli/src/lib.rs", False),
        # An unverified crate below a verified one (opentide-analysis): its
        # proofs run.
        ("crates/opentide-kuery/src/parse.rs", True),
        # A verified crate below another (opentide-connectors): both run.
        ("crates/opentide-schema/src/lib.rs", True),
        # A verified crate's own proofs: the retry policy and its send loops.
        ("crates/opentide-connectors/src/retry.rs", True),
        ("crates/opentide-connectors/src/lib.rs", True),
        # A crate no verified crate depends on.
        ("crates/opentide-wasm/src/lib.rs", False),
        # A verified crate (opentide-analysis, #2617).
        ("crates/opentide-analysis/src/lib.rs", True),
        # A path that marks every crate's tests reads no proof's source.
        ("crates/testdata/corpus/kql/take.kql", False),
        ("src/opentide/data/vocabulary/mitre/attack.vocab.toml", False),
        ("docs/engine/LANGUAGE.md", False),
        # Shared configuration (a vstd bump in Cargo.lock) runs everything.
        ("Cargo.lock", True),
        ("Cargo.toml", True),
    ],
)
def test_the_proofs_run_when_a_verified_crate_or_the_pin_changes(path: str, runs: bool) -> None:
    """The `verify` job (#2588): `cargo xtask verify` on the crates xtask/verus.toml
    lists, when one of them, a workspace crate below one, or the pin changes."""
    assert plan(path)["verify"] == str(runs).lower()


@pytest.mark.parametrize(
    ("paths", "crates"),
    [
        # A verified crate: its own proofs, and those of the verified crates
        # above it, in xtask/verus.toml's order.
        (("crates/opentide-connectors/src/lib.rs",), ("opentide-connectors",)),
        (
            ("crates/opentide-kql/src/check.rs",),
            (
                "opentide-kql",
                "opentide-schema",
                "opentide-compile",
                "opentide-connectors",
                "opentide-analysis",
            ),
        ),
        # An unverified crate below a verified one: the proofs built on it.
        (("crates/opentide-kuery/src/parse.rs",), ("opentide-analysis",)),
        # A crate above every verified one: no proof.
        (("crates/opentide-cli/src/main.rs",), ()),
        # The pin or the command: every proof, with a crate or not.
        (("xtask/verus.toml",), VERIFIED),
        (("xtask/verus/src/lib.rs", "crates/opentide-kql/src/check.rs"), VERIFIED),
        # No proof to run.
        (("docs/usage/configuration.md",), ()),
    ],
)
def test_a_pull_request_proves_only_the_verified_crates_it_reaches(
    paths: tuple[str, ...], crates: tuple[str, ...]
) -> None:
    """The `verify` jobs' `cargo xtask verify` arguments (#2631): a pull request
    proves the verified crates its change reaches; the pin or the command
    proves every one. (These few take one job.)"""
    expected = [" ".join(f"-p {crate}" for crate in crates)] if crates else []
    assert proofs(plan(*paths)) == expected


def test_the_proofs_run_in_the_fewest_jobs_that_are_done_in_time(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A machine proves its slowest crate after the others, which prove two at a time."""
    monkeypatch.setattr(changes, "VERIFIED", ("a", "b", "c", "d", "new"))
    monkeypatch.setattr(changes, "DEFAULT_PROOF_SECONDS", 10.0)
    seconds = {"a": 20.0, "b": 90.0, "c": 70.0, "d": 6.0}
    monkeypatch.setattr(changes, "PROOF_SECONDS", seconds)
    assert changes.proof_time([90.0, 20.0, 10.0]) == 105.0
    assert changes.proof_time([]) == 0.0
    # One machine: 90 + (70 + 20 + 10 + 6) / 2 = 143 s. `new` has no time yet.
    monkeypatch.setattr(changes, "PROOF_TARGET_SECONDS", 143.0)
    assert changes.proof_shards(changes.VERIFIED) == [["a", "b", "c", "d", "new"]]
    # Two: the two slowest apart, and the rest where they are done first.
    monkeypatch.setattr(changes, "PROOF_TARGET_SECONDS", 142.0)
    assert changes.proof_shards(changes.VERIFIED) == [["b"], ["a", "c", "d", "new"]]
    # No more machines help once the slowest crate alone takes the time.
    monkeypatch.setattr(changes, "PROOF_TARGET_SECONDS", 1.0)
    assert len(changes.proof_shards(changes.VERIFIED)) == 2
    assert changes.proof_shards([]) == []


<<<<<<< HEAD
def test_the_proofs_run_in_at_most_eleven_jobs(monkeypatch: pytest.MonkeyPatch) -> None:
    assert changes.PROOF_SHARDS == 11
    crates = tuple(f"c{n}" for n in range(88))
=======
def test_the_proofs_run_in_at_most_ten_jobs(monkeypatch: pytest.MonkeyPatch) -> None:
    assert changes.PROOF_SHARDS == 10
    crates = tuple(f"c{n}" for n in range(80))
>>>>>>> origin/development
    monkeypatch.setattr(changes, "VERIFIED", crates)
    monkeypatch.setattr(changes, "PROOF_SECONDS", dict.fromkeys(crates, 100.0))
    shards = changes.proof_shards(crates)
    assert [len(shard) for shard in shards] == [8] * changes.PROOF_SHARDS


def test_the_workspaces_proofs_are_each_in_one_job(monkeypatch: pytest.MonkeyPatch) -> None:
    """The real pin and times: no proof is left out or run twice, and the two slowest crates,
    where the second would wait for the first's proof on one machine, are apart."""
    monkeypatch.setattr(changes, "VERIFIED", PINNED)
    monkeypatch.setattr(changes, "PROOF_SECONDS", TIMES)
    shards = changes.proof_shards(PINNED)
    units = sorted(unit for crate in PINNED for unit in changes.proof_units(crate))
    assert sorted(c for shard in shards for c in shard) == units
    assert len(shards) > 1
    slowest = sorted(units, key=lambda c: -TIMES.get(c, 0))[:2]
    assert not any(set(slowest) <= set(shard) for shard in shards)


#: What a proof job may take by the plan's reckoning: the 30-minute limit of ci.yml's `verify`,
#: less 8 minutes. A job spends 2 to 3 minutes besides proving (checking out, restoring Verus and
#: the build, compiling the driver and the crates' code: 146 s of the 974 s of the job that proved
#: `opentide-lower` alone, #5776), and a crate's time varies by a third from run to run
#: (opentide-mir: 425 to 793 s at the same solver work).
PROOF_JOB_SECONDS = 1320.0


def test_the_proof_table_names_every_verified_crate_and_each_part_of_a_split_one() -> None:
    """A crate the table does not name takes the default, and one it names no longer does not
    belong in it (xtask/verus.toml lists the crates and the parts of those it splits)."""
    units = {
        unit
        for crate in PINNED
        for unit in ([crate] if crate not in changes.PROOF_PARTS else changes.proof_units(crate))
    }
    assert set(TIMES) == units
    assert changes.PROOF_PARTS["opentide-lower"] >= 2


def test_the_slowest_crate_proves_alone_in_a_job_of_its_own(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The slowest crate is a shard by itself where it takes more than the others' target: a
    tenth over its own time was room for a second crate, and a job of 22 minutes became 30."""
    seconds = {"big": 1200.0, "a": 400.0, "b": 300.0, "c": 200.0, "d": 100.0}
    monkeypatch.setattr(changes, "VERIFIED", tuple(seconds))
    monkeypatch.setattr(changes, "PROOF_SECONDS", seconds)
    shards = changes.proof_shards(seconds)
    assert ["big"] in shards
    assert sorted(c for shard in shards for c in shard) == sorted(seconds)
    # The crates beside it are in as few jobs as hold them in its time.
    assert len(shards) == 2
    assert max(changes.proof_time([seconds[c] for c in shard]) for shard in shards) == 1200.0
    # No room for another beside it, though one proves in a tenth of its time: the two would take
    # 1075 s, and a tenth over the slowest was allowed once.
    seconds = {"big": 1000.0, "small": 150.0}
    monkeypatch.setattr(changes, "VERIFIED", tuple(seconds))
    monkeypatch.setattr(changes, "PROOF_SECONDS", seconds)
    assert changes.proof_shards(seconds) == [["big"], ["small"]]


@pytest.mark.parametrize("growth", [0.0, 200.0, 400.0])
def test_no_proof_job_of_the_workspace_passes_its_time_while_the_language_proofs_land(
    monkeypatch: pytest.MonkeyPatch, growth: float
) -> None:
    """The real pin and times (#5769, #5717 hit the limit when the table said that
    `opentide-lower` took 69 s: it took 885 s, in a job with 19 other crates, and 1230 s a day
    later, alone). The language proofs of the open pull requests add 200 to 400 s to the part
    that holds their language. No job takes more than a proof job may.
    When this fails, the table has grown past what the parts hold: move modules between the
    parts of xtask/verus.toml, or add one, before raising PROOF_JOB_SECONDS."""
    seconds = {**TIMES, "opentide-lower:1": TIMES["opentide-lower:1"] + growth}
    monkeypatch.setattr(changes, "VERIFIED", PINNED)
    monkeypatch.setattr(changes, "PROOF_SECONDS", seconds)
    shards = changes.proof_shards(PINNED)
    assert sorted(c for shard in shards for c in shard) == sorted(seconds)
    times = [changes.proof_time([seconds[c] for c in shard]) for shard in shards]
    assert max(times) <= PROOF_JOB_SECONDS
    assert len(shards) <= changes.PROOF_SHARDS


def test_the_parts_of_a_crate_each_prove_alone_and_the_others_share_what_is_left(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A part is a job of its own (Verus's module arguments are for one crate), the longest
    first, and the whole crates fill the jobs the parts leave of the five."""
    crates = ("big", "a", "b", "c")
    monkeypatch.setattr(changes, "VERIFIED", crates)
    monkeypatch.setattr(changes, "PROOF_PARTS", {"big": 3})
    seconds = {"big:1": 500.0, "big:2": 700.0, "big:3": 600.0, "a": 400.0, "b": 380.0, "c": 20.0}
    monkeypatch.setattr(changes, "PROOF_SECONDS", seconds)
    assert changes.proof_units("big") == ["big:1", "big:2", "big:3"]
    assert changes.proof_units("a") == ["a"]
    # Five jobs less the three of the parts: the two crates that take longest, apart.
    assert changes.proof_shards(crates) == [["big:2"], ["big:3"], ["big:1"], ["a"], ["b", "c"]]
    # Only a part's crate is reached: only its parts.
    assert changes.proof_shards(["big"]) == [["big:2"], ["big:3"], ["big:1"]]
    # A crate with no part of its own in the table takes its time divided by the parts.
    monkeypatch.setattr(changes, "PROOF_SECONDS", {"big": 900.0})
    assert changes.proof_shards(["big"]) == [["big:1"], ["big:2"], ["big:3"]]
    assert changes.proof_shards([]) == []


@pytest.mark.parametrize(
    ("unit", "arguments"),
    [
        ("opentide-lower", "-p opentide-lower"),
        ("opentide-lower:1", "-p opentide-lower --part 1"),
        ("opentide-lower:12", "-p opentide-lower --part 12"),
    ],
)
def test_a_part_of_a_crate_is_proved_with_the_crates_name_and_its_number(
    unit: str, arguments: str
) -> None:
    assert changes.proof_arguments(unit) == arguments


def test_the_planned_jobs_prove_each_part_with_its_number(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The `proofs` output ci.yml's matrix reads: `-p <crate> --part N` for a part."""
    monkeypatch.setattr(changes, "PROOF_PARTS", {"opentide-kql": 2})
    result: Any = changes.plan_run(
        {
            "EVENT": "pull_request",
            "BASE_SHA": "aaa",
            "HEAD_SHA": "bbb",
            "BASE_REF": "development",
            "HEAD_REF": "release/1.0",
            "LABELS": "[]",
        },
        metadata(),
    )
    dirs, _ = changes.workspace_graph(metadata())
    outputs = result.outputs(dirs)
    planned = json.loads(outputs["proofs"])
    assert sorted(planned.values()) == [
        "-p opentide-kql --part 1",
        "-p opentide-kql --part 2",
        "-p opentide-spec -p opentide-parse -p opentide-core -p opentide-datadog "
        "-p opentide-schema -p opentide-compile -p opentide-connectors -p opentide-analysis",
    ]


def test_a_release_pull_request_proves_every_verified_crate(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A release pull request checks everything (#2631): its `verify` job proves
    every verified crate, even when its change reaches only one."""
    monkeypatch.setattr(
        changes, "changed_paths", lambda base, head: ["crates/opentide-connectors/src/lib.rs"]
    )
    env = {
        "EVENT": "pull_request",
        "BASE_SHA": "aaa",
        "HEAD_SHA": "bbb",
        "BASE_REF": "development",
        "HEAD_REF": "release/1.0",
        "LABELS": "[]",
    }
    result: Any = changes.plan_run(env, metadata())
    assert set(result.crates) == set(MEMBERS)
    dirs, _ = changes.workspace_graph(metadata())
    outputs = result.outputs(dirs)
    assert outputs["verify"] == "true"
    assert proofs(outputs) == [" ".join(f"-p {crate}" for crate in VERIFIED)]


def test_the_verify_jobs_pass_their_crates_to_the_command() -> None:
    """ci.yml hands each shard of `proofs` to `cargo xtask verify`, which keeps its
    pin check whatever it proves."""
    workflow = (Path(__file__).resolve().parents[2] / ".github" / "workflows" / "ci.yml").read_text(
        encoding="utf-8"
    )
    assert "proof_names: ${{ steps.plan.outputs.proof_names }}" in workflow
    assert "proofs: ${{ steps.plan.outputs.proofs }}" in workflow
    assert "shard: ${{ fromJSON(needs.changes.outputs.proof_names) }}" in workflow
    assert "PACKAGES: ${{ fromJSON(needs.changes.outputs.proofs)[matrix.shard] }}" in workflow
    assert 'read -ra pkg_args <<< "${PACKAGES}"' in workflow
    # The driver alone (#2716), not xtask and the workspace it links, with
    # the proof budgets (#2718).
    assert (
        "cargo run --locked --quiet --package xtask-verus -- "
        '--budget tests/bench/verus.toml "${pkg_args[@]}"'
    ) in workflow


def test_the_verified_crates_are_the_pins() -> None:
    """changes.py reads the list from xtask/verus.toml, the file xtask reads."""
    import tomllib

    pin = Path(__file__).resolve().parents[2] / "xtask" / "verus.toml"
    listed = tomllib.loads(pin.read_text(encoding="utf-8"))["crates"]["verified"]
    assert list(PINNED) == listed
    assert "opentide-parse" in listed


@pytest.mark.parametrize(
    ("path", "runs"),
    [
        # The bench, its budgets and the command.
        ("crates/opentide-analysis/benches/throughput.rs", True),
        ("tests/bench/instructions.toml", True),
        ("xtask/src/throughput.rs", True),
        ("xtask/src/parallel.rs", True),
        ("xtask/src/lib.rs", True),
        # A crate the analysis is built from, and the analysis itself.
        ("crates/opentide-kql/src/parse.rs", True),
        ("crates/opentide-parse/src/lib.rs", True),
        ("crates/opentide-analysis/src/lib.rs", True),
        # The modifiers' deploy plan (#3401): its bench, the crate that runs it,
        # and the schema that applies each edit.
        ("crates/opentide-compile/benches/modifiers.rs", True),
        ("crates/opentide-compile/src/modifiers.rs", True),
        ("crates/opentide-schema/src/configuration/modifiers.rs", True),
        # Not what the analysis is built from: above it, beside it, docs.
        ("crates/opentide-cli/src/main.rs", False),
        ("crates/opentide-compare/src/lib.rs", False),
        ("xtask/src/codegen.rs", False),
        ("docs/engine/THROUGHPUT.md", False),
        # Shared configuration runs everything, as a push does.
        ("Cargo.lock", True),
        (".github/workflows/ci.yml", True),
    ],
)
def test_the_throughput_gate_runs_when_the_analysis_or_its_counts_change(
    path: str, runs: bool
) -> None:
    """The `throughput` job: instruction counts move with any crate the analysis
    is built from (#1571, ADR 0014)."""
    assert plan(path)["throughput"] == str(runs).lower()


def test_a_budgets_only_change_runs_the_throughput_gate_and_the_wiring_test_alone() -> None:
    """The budgets are the gate's, and the wiring test holds a section per language."""
    outputs = plan("tests/bench/instructions.toml")
    assert on(outputs) == {"throughput", "wiring"}
    assert outputs["crates"] == ""
    (shard,) = shards(outputs)
    assert shard["crates"] == "xtask"
    assert shard["filter"].startswith("binary_id(/^xtask::(")


def test_the_wiring_tests_have_a_shard_of_their_own_only_when_xtask_is_not_tested() -> None:
    # A page the platform tables are in: those tests, and no Rust job.
    outputs = plan("docs/cli/new.md")
    assert on(outputs) == {"docs", "website", "wiring"}
    assert [shard["crates"] for shard in shards(outputs)] == ["xtask"]
    # A crate xtask does not depend on: its own shard, and theirs.
    outputs = plan("crates/opentide-fuzz-engine/src/engine.rs")
    assert [s["name"] for s in shards(outputs)] == ["1/2", "2/2"]
    assert [s["crates"] for s in shards(outputs)] == ["opentide-fuzz-engine", "xtask"]
    assert all(name in shards(outputs)[1]["filter"] for name in changes.WIRING_TESTS)
    # xtask affected: all its tests run, in one shard.
    outputs = plan("crates/opentide-schema/src/lib.rs")
    assert sum("xtask" in shard["crates"].split() for shard in shards(outputs)) == 1
    assert "binary_id(/^xtask" not in filters(outputs)


@pytest.mark.parametrize(
    ("path", "facade"),
    [
        ("crates/opentide/src/lib.rs", True),
        # RuleConfigurations: the facade re-exports it from opentide-schema,
        # where cargo semver-checks run on the facade never sees it (#1911).
        ("crates/opentide-schema/src/objects/rule.rs", True),
        # A feature or a build script of such a crate decides what it defines.
        ("crates/opentide-connectors/Cargo.toml", True),
        ("crates/opentide-schema/build.rs", True),
        # A crate the facade re-exports nothing from, and a test of one it does.
        ("crates/opentide-kql/src/lib.rs", False),
        ("crates/opentide-schema/tests/models.rs", False),
    ],
)
def test_the_facade_job_runs_when_what_it_re_exports_can_change(path: str, facade: bool) -> None:
    assert plan(path)["facade"] == str(facade).lower()


@pytest.mark.parametrize(
    "path",
    [
        # A crate xtask does not depend on: xtask's tests are not in its reverse closure, yet
        # `unsafe_listing` reads its source (#3074).
        "crates/opentide-fuzz-engine/src/engine.rs",
        "crates/opentide-wasm/src/lib.rs",
        "bindings/node/src/lib.rs",
        "publishing/opentide/src/lib.rs",
    ],
)
def test_any_rust_change_runs_the_whole_tree_source_checks(path: str) -> None:
    assert plan(path)["wiring"] == "true"


@pytest.mark.parametrize("path", ["docs/usage/configuration.md", "crates/opentide-kql/README.md"])
def test_a_change_with_no_rust_in_it_does_not(path: str) -> None:
    assert plan(path)["wiring"] == "false"


@pytest.mark.parametrize(
    "path",
    [
        "scripts/engine/oracles/datadog/Cargo.lock",
        "scripts/engine/oracles/datadog/Cargo.toml",
        "publishing/placeholders/crates/opentide/Cargo.lock",
    ],
)
def test_a_lock_outside_the_workspace_that_deny_reads_runs_deny(path: str) -> None:
    assert plan(path)["deny"] == "true"


def test_a_push_builds_the_workspace_once_and_tests_it_in_shards_under_the_ci_profile() -> None:
    """The first job (the one that saves the compiler cache, ci.yml) builds the whole workspace,
    which the other runs' shards restore, and tests nothing; the shards test every crate, with
    the slow tests the `pr` profile leaves out."""
    full: Any = changes.plan_run({"EVENT": "push"}, metadata())
    dirs, _ = changes.workspace_graph(metadata())
    outputs = full.outputs(dirs)
    build, *tested = shards(outputs)
    assert build["packages"] == "--workspace"
    assert build["crates"] == build["filter"] == ""
    assert crates_tested(tested) == sorted(set(MEMBERS) - {changes.ANCHOR})
    count = min(changes.SHARDS, len(tested))
    assert [shard["name"] for shard in tested] == [f"{i}/{count}" for i in range(1, count + 1)]
    assert all(shard["filter"] for shard in tested)
    assert outputs["profile"] == "ci"


def test_a_pushs_shards_are_balanced_with_the_slow_tests(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(changes, "SHARDS", 5)
    monkeypatch.setattr(changes, "WEIGHTS", dict.fromkeys(MEMBERS, 1.0))
    monkeypatch.setattr(
        changes, "PUSH_WEIGHTS", {**dict.fromkeys(MEMBERS, 0.1), "opentide-fuzz": 9.0}
    )
    dirs, _ = changes.workspace_graph(metadata())
    full: Any = changes.plan_run({"EVENT": "push"}, metadata())
    assert "opentide-fuzz" in [shard["crates"] for shard in full.shards(sorted(dirs))]
    assert "opentide-fuzz" not in [s["crates"] for s in shards(plan("Cargo.lock"))]


def test_a_pull_request_runs_the_pr_profile() -> None:
    assert plan("crates/opentide-parse/src/lib.rs")["profile"] == "pr"


def test_every_affected_crate_is_tested_in_exactly_one_shard() -> None:
    outputs = plan("Cargo.lock")
    # The anchor has no test: every shard builds it, and none is its own.
    assert crates_tested(shards(outputs)) == sorted(set(CRATES) - {changes.ANCHOR})
    assert shards(plan("crates/opentide-ci-anchor/src/lib.rs"))[0]["crates"] == "xtask"
    assert len(shards(outputs)) == min(changes.SHARDS, len(CRATES))
    for index, shard in enumerate(shards(outputs), 1):
        assert shard["name"] == f"{index}/{len(shards(outputs))}"
        if shard["crates"] not in changes.SPLIT:
            assert shard["filter"] == " | ".join(f"package(={c})" for c in shard["crates"].split())
            assert (shard["targets"], shard["doctests"]) == ("", "true")


def test_a_split_crate_runs_each_of_its_test_binaries_in_one_shard() -> None:
    parts = [s for s in shards(plan("Cargo.lock")) if s["crates"] == "opentide-cli"]
    assert len(parts) == changes.SPLIT["opentide-cli"]
    files = {path.stem for path in (REPO / "crates/opentide-cli/tests").glob("*.rs")}
    assert len(files) > 50
    built = [re.findall(r"--test (\S+)", part["targets"]) for part in parts]
    assert sorted(name for names in built for name in names) == sorted(files)
    for part, names in zip(parts, built, strict=True):
        # A shard runs the binaries it builds.
        assert set(re.findall(r"binary_id\(=opentide-cli::(\w+)\)", part["filter"])) == set(names)
        units = "--lib --bins" in part["targets"]
        assert ("(package(=opentide-cli) & not kind(test))" in part["filter"]) == units
        assert part["doctests"] == ("true" if units else "false")
        # The snapshots read the workspaces xtask writes.
        assert part["generated"] == ("true" if "cli_snapshots" in names else "false")
    assert [part["doctests"] for part in parts].count("true") == 1
    # Neither suite lost its balance: no part is twice another.
    for weights in (changes.BINARY_WEIGHTS, changes.PUSH_BINARY_WEIGHTS):
        weight = {
            b: weights.get(b, changes.DEFAULT_BINARY_WEIGHT)
            for b in changes.test_binaries("opentide-cli")
        }
        loads = [sum(weight[b] for b in part) for part in changes.balanced(weight, 3)]
        assert max(loads) < 2 * min(loads)


def test_a_split_crate_leaves_its_test_binaries_where_cargo_finds_them() -> None:
    """`test_binaries` reads the folder: a target named or placed by the manifest would run
    nowhere."""
    for crate in changes.SPLIT:
        manifest = tomllib.loads((REPO / "crates" / crate / "Cargo.toml").read_text("utf-8"))
        assert "test" not in manifest and "autotests" not in manifest["package"]
        assert not list((REPO / "crates" / crate / "tests").glob("*/main.rs"))


def test_shards_balance_the_crates(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    weights = {"e": 4.0, "a": 2.0, "b": 2.0, "c": 1.0, "d": 1.0}
    monkeypatch.setattr(changes, "WEIGHTS", weights)
    monkeypatch.setattr(changes, "SHARDS", 3)
    result = changes.shard_crates(weights)
    assert sorted(result) == [["a", "c"], ["b", "d"], ["e"]]


def test_a_light_change_is_one_shard(monkeypatch: pytest.MonkeyPatch) -> None:
    """A shard costs its setup and the dependencies' build: a change lighter than
    SHARD_MINUTES runs in one job, not one per crate."""
    monkeypatch.setattr(changes, "WEIGHTS", {"a": 0.2, "b": 0.3, "c": 0.4})
    assert changes.shard_crates(["a", "b", "c"]) == [["a", "b", "c"]]
    assert changes.shard_crates([]) == []


def test_a_crate_without_a_weight_counts_as_the_default(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(changes, "WEIGHTS", {})
    monkeypatch.setattr(changes, "SHARDS", 6)
    crates = [f"c{i}" for i in range(10)]
    expected = math.ceil(len(crates) * changes.DEFAULT_WEIGHT / changes.SHARD_MINUTES)
    assert len(changes.shard_crates(crates)) == expected


def test_the_shard_weights_name_only_workspace_crates() -> None:
    """A renamed or removed crate leaves a stale weight: regenerate the file
    (scripts/ci/shard_weights.py)."""
    root = Path(__file__).resolve().parents[2]
    members = {
        line.split('"')[1]
        for manifest in root.glob("*/**/Cargo.toml")
        if "target" not in manifest.parts and "node_modules" not in manifest.parts
        for line in manifest.read_text(encoding="utf-8").splitlines()[:5]
        if line.startswith("name = ")
    }
    assert set(changes.WEIGHTS) | set(changes.PUSH_WEIGHTS) <= members


def test_the_verusfmt_installer_and_the_pin_run_the_engine_lint() -> None:
    """engine-lint's `verusfmt` step (#4122) installs the release xtask/verus.toml pins and
    holds every `verus!` block to it: a change to the installer, the pin or the command
    runs the job, with the Rust jobs' area."""
    assert plan("scripts/verusfmt-install.sh")["rust"] == "true"
    assert plan("xtask/verus.toml")["rust"] == "true"
    assert plan("xtask/verus/src/fmt.rs")["rust"] == "true"
