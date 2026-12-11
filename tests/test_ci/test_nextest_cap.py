"""The mutants shards' address-space cap is held on the pull request too, so that a test
that cannot run under it fails the pull request, not the nightly's baseline (and with it a
whole shard: runs 47961310901 and 48203486670)."""

from __future__ import annotations

import tomllib
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]


def scripts(profile: str) -> list[tuple[str, str]]:
    config = tomllib.loads((ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    return [(s["filter"], s["run-wrapper"]) for s in config["profile"][profile]["scripts"]]


def test_the_ci_profile_wraps_the_tests_as_the_mutants_profile_does() -> None:
    assert scripts("ci") == scripts("mutants")
    # `all()` is last: nextest takes the first matching wrapper, so the two big tests keep theirs.
    assert scripts("ci")[-1] == ("all()", "mutants-cap")


def step_env(path: Path, job: str, name: str) -> dict[str, str]:
    workflow = yaml.safe_load(path.read_text(encoding="utf-8"))
    return next(s for s in workflow["jobs"][job]["steps"] if s.get("name") == name)["env"]


def test_the_pull_requests_run_has_the_nightlys_cap() -> None:
    nightly = yaml.safe_load((ROOT / ".github/workflows/nightly.yml").read_text(encoding="utf-8"))
    cap = nightly["jobs"]["mutants"]["env"]["MUTANTS_TEST_AS_MB"]
    ci = yaml.safe_load((ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8"))
    runs = [
        step
        for job in ci["jobs"].values()
        for step in job.get("steps", [])
        if "--profile" in str(step.get("run", "")) and "nextest run" in str(step.get("run", ""))
    ]
    assert runs, "no ci job runs nextest"
    for step in runs:
        assert step["env"]["MUTANTS_TEST_AS_MB"] == cap, step.get("name")


def test_the_pull_requests_profile_is_the_ci_profile_less_the_slow_tests() -> None:
    """`pr` inherits `ci`'s wrappers (the cap) and only filters the tests."""
    config = tomllib.loads((ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    pr = config["profile"]["pr"]
    assert pr["inherits"] == "ci"
    assert set(pr) == {"inherits", "default-filter"}
