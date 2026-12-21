"""Every tracked lock file has a Dependabot entry for its directory (#3161).

Dependabot opens update and security PRs only for the directories its config
lists. The cargo entry once covered only the root, so the Cargo.lock of the
Datadog oracle sat on RustSec advisories until the daily `cargo audit` opened an
issue; the npm lock files had no entry at all. A new lock file in a new
directory must come with its entry, and an entry must not outlive its lock.
"""

from __future__ import annotations

import subprocess
from pathlib import Path, PurePosixPath
from typing import Any

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]

#: Lock file name -> the Dependabot ecosystem that reads it.
LOCKS = {
    "Cargo.lock": "cargo",
    "uv.lock": "uv",
    "package-lock.json": "npm",
    "yarn.lock": "npm",
    "pnpm-lock.yaml": "npm",
}


def tracked_locks() -> list[tuple[str, str]]:
    """``(ecosystem, directory)`` of every lock file git tracks; the root is ``/``."""
    out = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, check=True, capture_output=True, text=True
    ).stdout
    found = set()
    for name in out.split("\0"):
        path = PurePosixPath(name)
        if path.name in LOCKS:
            found.add((LOCKS[path.name], "/" + str(path.parent).removeprefix(".").lstrip("/")))
    return sorted(found)


def configured() -> set[tuple[str, str]]:
    config: dict[str, Any] = yaml.safe_load(
        (ROOT / ".github" / "dependabot.yml").read_text(encoding="utf-8")
    )
    entries = set()
    for update in config["updates"]:
        directories = update.get("directories") or [update["directory"]]
        entries.update((update["package-ecosystem"], d.rstrip("/") or "/") for d in directories)
    return entries


def test_the_lock_scan_sees_the_locks_this_test_exists_for() -> None:
    found = tracked_locks()
    assert ("cargo", "/") in found
    assert ("cargo", "/scripts/engine/oracles/datadog") in found
    assert ("uv", "/") in found
    assert any(ecosystem == "npm" for ecosystem, _ in found)


@pytest.mark.parametrize(("ecosystem", "directory"), tracked_locks())
def test_every_tracked_lock_has_a_dependabot_entry(ecosystem: str, directory: str) -> None:
    assert (ecosystem, directory) in configured(), (
        f"{directory} has a {ecosystem} lock file and no entry in .github/dependabot.yml: "
        "its advisories would wait for the daily audit and a human"
    )


@pytest.mark.parametrize(("ecosystem", "directory"), sorted(configured()))
def test_every_dependabot_directory_of_these_ecosystems_still_has_its_lock(
    ecosystem: str, directory: str
) -> None:
    if ecosystem not in {"cargo", "uv", "npm"}:
        pytest.skip("not a lock-file ecosystem")
    assert (ecosystem, directory) in tracked_locks(), (
        f".github/dependabot.yml lists {ecosystem} {directory}, which has no tracked lock file"
    )


def test_bindings_node_ignores_its_own_release_packages() -> None:
    """bindings/node's ``@opentide/*`` packages are pinned to ``0.0.0`` for the release train.

    Dependabot proposed bumping them to the published version (#3331-#3333); the release
    train writes the lockstep version in, so those PRs can never merge.
    """
    config: dict[str, Any] = yaml.safe_load(
        (ROOT / ".github" / "dependabot.yml").read_text(encoding="utf-8")
    )
    entries = [
        update
        for update in config["updates"]
        if update["package-ecosystem"] == "npm"
        and "/bindings/node" in (update.get("directories") or [update["directory"]])
    ]
    assert len(entries) == 1
    ignored = {rule["dependency-name"] for rule in entries[0].get("ignore", [])}
    assert "@opentide/*" in ignored
    # The ignore is scoped: no other directory shares this entry.
    assert (entries[0].get("directories") or [entries[0]["directory"]]) == ["/bindings/node"]


def test_verusdoc_follows_the_verus_pin() -> None:
    """``xtask/verusdoc``'s html5ever and walkdir move with Verus's pinned manifest (#4150, #4155).

    kuchikiki 0.8.2 is on html5ever 0.26: html5ever 0.40 left two markup5ever in the graph and
    verusdoc did not compile, while PR CI (which never builds verusdoc) stayed green.
    """
    config: dict[str, Any] = yaml.safe_load(
        (ROOT / ".github" / "dependabot.yml").read_text(encoding="utf-8")
    )
    entries = [
        update
        for update in config["updates"]
        if update["package-ecosystem"] == "cargo"
        and "/xtask/verusdoc" in (update.get("directories") or [update["directory"]])
    ]
    assert len(entries) == 1
    rules = {rule["dependency-name"]: rule for rule in entries[0].get("ignore", [])}
    assert rules["html5ever"]["versions"] == [">= 0.27"]
    assert rules["walkdir"]["update-types"] == ["version-update:semver-major"]


def test_the_saphyr_crates_move_together() -> None:
    """``saphyr``, ``saphyr-parser`` and ``serde-saphyr`` are bumped in one PR (#3343).

    ``saphyr`` depends on one ``saphyr-parser`` line; bumping the parser alone leaves two
    versions in the graph and the workspace does not compile. The group takes every update
    type and comes before the catch-all group, which would otherwise claim the crates first.
    """
    config: dict[str, Any] = yaml.safe_load(
        (ROOT / ".github" / "dependabot.yml").read_text(encoding="utf-8")
    )
    root = next(
        update
        for update in config["updates"]
        if update["package-ecosystem"] == "cargo" and update.get("directory") == "/"
    )
    names = list(root["groups"])
    group = root["groups"]["saphyr"]
    assert set(group["patterns"]) == {"saphyr*", "serde-saphyr"}
    assert "update-types" not in group
    assert names.index("saphyr") < names.index("cargo")
