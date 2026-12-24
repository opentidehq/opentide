"""scripts/ci/anchor_drift.py: a library a shard compiles that the push's cache does not hold."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest
import yaml

_SPEC = importlib.util.spec_from_file_location(
    "anchor_drift", Path(__file__).resolve().parents[2] / "scripts" / "ci" / "anchor_drift.py"
)
assert _SPEC is not None and _SPEC.loader is not None
anchor_drift: ModuleType = importlib.util.module_from_spec(_SPEC)
# Registered first: its dataclass looks its module up.
sys.modules.setdefault("anchor_drift", anchor_drift)
_SPEC.loader.exec_module(anchor_drift)
changes: ModuleType = anchor_drift.changes

REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"


def unit(name: str, *features: str, needs: tuple[int, ...] = (), kind: str = "lib") -> dict:
    """One unit of `cargo --unit-graph`, as far as the script reads it."""
    return {
        "pkg_id": f"{REGISTRY}#{name}@1.0.0",
        "target": {"name": name, "kind": [kind]},
        "mode": "build",
        "platform": None,
        "features": list(features),
        "profile": {"name": "test", "opt_level": "1"},
        "dependencies": [{"extern_crate_name": f"dep{i}", "index": i} for i in needs],
    }


def drift(push: list[dict[str, Any]], shard: list[dict[str, Any]]) -> set[tuple[str, str]]:
    return anchor_drift.drift(
        anchor_drift.compiles({"units": push}), anchor_drift.compiles({"units": shard})
    )


@pytest.mark.parametrize(
    ("pkg_id", "expected"),
    [
        (f"{REGISTRY}#ahash@0.8.12", "ahash@0.8.12"),
        ("path+file:///w/crates/opentide-cli#1.3.0", "opentide-cli@1.3.0"),
        ("path+file:///w/bindings/python#opentide-native@1.3.0", "opentide-native@1.3.0"),
    ],
)
def test_a_package_id_names_its_package(pkg_id: str, expected: str) -> None:
    assert anchor_drift.package_name(pkg_id) == expected


def test_a_shard_that_builds_what_the_push_built_does_not_drift() -> None:
    push = [unit("log"), unit("regex", "std", needs=(0,)), unit("unrelated")]
    assert drift(push, [unit("log"), unit("regex", "std", needs=(0,))]) == set()


def test_the_root_of_a_drift_is_named_not_what_is_built_on_it() -> None:
    push = [unit("log", "kv", "std"), unit("regex", needs=(0,)), unit("grep", needs=(1,))]
    shard = [unit("log", "std"), unit("regex", needs=(0,)), unit("grep", needs=(1,))]
    assert drift(push, shard) == {("log@1.0.0 [std]", "log@1.0.0 [kv, std]")}


def test_a_drift_is_followed_through_a_macro_the_cache_does_not_hold() -> None:
    push = [unit("syn", "full"), unit("derive", needs=(0,), kind="proc-macro")]
    shard = [unit("syn"), unit("derive", needs=(0,), kind="proc-macro")]
    push.append(unit("model", needs=(1,)))
    shard.append(unit("model", needs=(1,)))
    assert drift(push, shard) == {("syn@1.0.0 []", "syn@1.0.0 [full]")}


def test_only_a_library_the_cache_can_hold_is_a_drift() -> None:
    # sccache keeps no binary, test, build script or macro: nothing to miss.
    assert drift([unit("log")], [unit("log"), unit("tool", kind="bin")]) == set()


def test_a_library_the_push_does_not_build_is_a_drift() -> None:
    assert drift([unit("log")], [unit("libc")]) == {("libc@1.0.0 []", "nothing of that name there")}


def test_a_profile_that_differs_is_another_library() -> None:
    slow = unit("log")
    slow["profile"] = {"name": "test", "opt_level": "0"}
    push, shard = (anchor_drift.compiles({"units": [each]}) for each in (unit("log"), slow))
    assert push.keys() != shard.keys()


def test_a_drift_fails_and_only_warns_where_that_is_asked(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    """A dependency bump can cause a drift: ci.yml warns, and the nightly fails."""

    def planned(arguments: list[str]) -> dict[str, Any]:
        push = "--workspace" in arguments
        return {"units": [unit("once_cell", "default", "std") if push else unit("once_cell")]}

    monkeypatch.setattr(anchor_drift, "unit_graph", planned)
    fix = "%0Aonce_cell@1.0.0 []: the push builds once_cell@1.0.0 [default, std]"
    manifest = "file=crates/opentide-ci-anchor/Cargo.toml"
    assert anchor_drift.main(["opentide-kql", "opentide-spl"]) == 1
    [annotation] = [line for line in capsys.readouterr().out.splitlines() if "::" in line]
    # Each library once, whatever the crates it was found for.
    assert annotation.startswith(f"::error {manifest}") and annotation.count(fix) == 1
    assert anchor_drift.main(["--warn", "opentide-kql"]) == 0
    assert f"::warning {manifest}" in capsys.readouterr().out
    monkeypatch.setattr(anchor_drift, "unit_graph", lambda _: {"units": [unit("once_cell")]})
    assert anchor_drift.main(["opentide-kql"]) == 0
    assert "::" not in capsys.readouterr().out


def test_ci_warns_of_a_drift_and_the_nightly_fails() -> None:
    def commands(workflow: str, job: str) -> list[str]:
        path = anchor_drift.ROOT / ".github" / "workflows" / workflow
        steps = yaml.safe_load(path.read_text("utf-8"))["jobs"][job]["steps"]
        return [step["run"] for step in steps if "run" in step]

    assert "python3 scripts/ci/anchor_drift.py --warn" in commands("ci.yml", "engine-lint")
    nightly = commands("nightly.yml", "shard-anchor")
    assert "python3 scripts/ci/anchor_drift.py" in nightly
    # The feature the anchor turns on in every shard, off once a night.
    [tests] = [command for command in nightly if "opentide-analysis" in command]
    assert "--features" not in tests


def test_the_plans_use_the_profile_the_rust_tests_build_with() -> None:
    ci = yaml.safe_load((anchor_drift.ROOT / ".github/workflows/ci.yml").read_text("utf-8"))
    env = ci["jobs"]["rust-tests"]["env"]
    profile = {name: value for name, value in env.items() if name.startswith("CARGO_PROFILE_")}
    assert profile == anchor_drift.PROFILE


def test_the_crates_each_host_builds_its_own_way_are_no_drift() -> None:
    assert drift([unit("opentide", "cli")], [unit("opentide")]) == set()
    # What is built on one is missed for that reason alone, so it is none either.
    push = [unit("opentide", "cli"), unit("host", needs=(0,))]
    assert drift(push, [unit("opentide"), unit("host", needs=(0,))]) == set()


def test_the_anchor_is_a_member_with_nothing_to_run() -> None:
    dirs, _ = changes.workspace_graph(changes.cargo_metadata())
    assert dirs[changes.ANCHOR] == f"crates/{changes.ANCHOR}"
    assert changes.built_with("opentide-cli") == ["opentide-ci-anchor", "opentide-cli"]
