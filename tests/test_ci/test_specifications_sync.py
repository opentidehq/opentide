"""scripts/ci/specifications_sync.py: a change of the specifications becomes a pull request.

git is real, on repositories in a temporary folder. gh and xtask are stand-ins that record
what they are asked.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "ci" / "specifications_sync.py"
BRANCH = "chore/specifications"
VOCABULARY = "src/opentide/data/vocabulary/tlp.vocab.toml"
LOCK = "data/specifications.lock.json"

#: `vocab sync` copies the vocabulary and records the commit; `spec-fields` exits as told.
XTASK = """#!/bin/bash
if [ "$1" = spec-fields ]; then echo "splunk: \\`a\\` differs"; exit "$FIELDS"; fi
cp specs/vocabularies/tlp.vocab.toml src/opentide/data/vocabulary/
printf '{"specifications_git_sha": "%s", "specifications_tag": "spec-2"}' \
  "$(git -C specs rev-parse HEAD)" > data/specifications.lock.json
"""
GH = """#!/bin/bash
if [ "$2" = list ]; then echo "$PULLS"; else printf '%s\\0' "$@" >> "$CALLS"; fi
"""


def git(cwd: Path, *args: str, author: str = "dev@example.com") -> str:
    identity = ["-c", "user.name=t", "-c", f"user.email={author}", "-c", "commit.gpgsign=false"]
    done = subprocess.run(
        ["git", *identity, *args], cwd=cwd, check=True, capture_output=True, text=True
    )
    return done.stdout.strip()


def write(root: Path, name: str, text: str) -> None:
    (root / name).parent.mkdir(parents=True, exist_ok=True)
    (root / name).write_text(text, encoding="utf-8")


def commit(root: Path, message: str, author: str = "dev@example.com") -> str:
    git(root, "add", "-A", author=author)
    git(root, "commit", "-q", "-m", message, author=author)
    return git(root, "rev-parse", "HEAD")


class World:
    """opentide's checkout, its origin, and the specifications beside it."""

    def __init__(self, tmp: Path) -> None:
        self.tmp, self.repo, self.origin = tmp, tmp / "repo", tmp / "origin.git"
        self.specs, self.calls = self.repo / "specs", tmp / "calls"
        for name, text in {"xtask": XTASK, "gh": GH}.items():
            write(tmp / "bin", name, text)
            (tmp / "bin" / name).chmod(0o755)
        git(tmp, "init", "-q", "--bare", "-b", "development", str(self.origin))
        git(tmp, "init", "-q", "-b", "development", str(self.repo))
        write(self.repo, ".gitignore", "specs/\n")
        write(self.repo, VOCABULARY, "old\n")
        write(self.repo, "src/opentide/data/pins/rule.toml", "")
        git(tmp, "init", "-q", "-b", "main", str(self.specs))
        write(self.specs, "vocabularies/tlp.vocab.toml", "old\n")
        recorded = commit(self.specs, "first (#1)")
        lock = {"specifications_git_sha": recorded, "specifications_tag": "spec-1"}
        write(self.repo, LOCK, json.dumps(lock))
        commit(self.repo, "first")
        git(self.repo, "remote", "add", "origin", str(self.origin))
        git(self.repo, "push", "-q", "origin", "development")

    def change_specifications(self) -> None:
        write(self.specs, "rfcs/1.md", "not read here\n")
        commit(self.specs, "RFC 1 (#381)")
        write(self.specs, "vocabularies/tlp.vocab.toml", "new\n")
        commit(self.specs, "tlp 1.1: a level (#382)")

    def sync(self, *, fields: int = 0, pulls: tuple[int, ...] = ()) -> int:
        """Run the job as Actions does, from a fresh checkout of development."""
        git(self.repo, "checkout", "-q", "-f", "development")
        self.calls.write_text("", encoding="utf-8")
        done = subprocess.run(
            [sys.executable, str(SCRIPT), "--specifications", "specs",
             "--xtask", str(self.tmp / "bin" / "xtask")],
            cwd=self.repo, check=False,
            env={
                **os.environ,
                "PATH": f"{self.tmp / 'bin'}{os.pathsep}{os.environ['PATH']}",
                "CALLS": str(self.calls),
                "PULLS": json.dumps([{"number": number} for number in pulls]),
                "FIELDS": str(fields),
            },
        )  # fmt: skip
        return done.returncode

    def asked(self) -> list[str]:
        """The arguments of the one call that writes, or none."""
        return self.calls.read_text(encoding="utf-8").split("\0")[:-1]

    def pushed(self, name: str) -> str | None:
        done = subprocess.run(
            ["git", "show", f"{BRANCH}:{name}"],
            cwd=self.origin, check=False, capture_output=True, text=True,
        )  # fmt: skip
        return done.stdout if done.returncode == 0 else None


@pytest.fixture
def world(tmp_path: Path) -> World:
    return World(tmp_path)


def test_a_change_there_opens_a_pull_request_with_the_synced_files(world: World) -> None:
    world.change_specifications()
    assert world.sync() == 0
    asked = world.asked()
    assert asked[:6] == ["pr", "create", "--base", "development", "--head", BRANCH]
    assert asked[7] == "chore(specs): take the specifications at spec-2"
    body = asked[-1]
    # Their pull request, linked as theirs; a change opentide does not read is left out.
    assert "- tlp 1.1: a level (opentidehq/specifications#382)" in body
    assert "RFC 1" not in body and "first" not in body
    assert "Left to do" not in body
    assert world.pushed(VOCABULARY) == "new\n"
    assert "spec-2" in (world.pushed(LOCK) or "")
    assert git(world.origin, "log", "--format=%s", f"development..{BRANCH}") == asked[7]


def test_the_open_pull_request_follows_the_next_change(world: World) -> None:
    world.change_specifications()
    world.sync()
    write(world.specs, "vocabularies/tlp.vocab.toml", "newer\n")
    commit(world.specs, "tlp 1.2 (#383)")
    # development moved too: the branch starts from it again, with one commit of its own.
    write(world.repo, "other", "x")
    git(world.repo, "checkout", "-q", "development")
    commit(world.repo, "other work")
    git(world.repo, "push", "-q", "origin", "development")
    assert world.sync(pulls=(7,)) == 0
    asked = world.asked()
    assert asked[:3] == ["pr", "edit", "7"]
    assert "#382)" in asked[-1] and "#383)" in asked[-1]
    assert world.pushed(VOCABULARY) == "newer\n"
    assert git(world.origin, "rev-list", "--count", f"development..{BRANCH}") == "1"


def test_a_branch_someone_pushed_to_is_left_as_it_is(world: World) -> None:
    world.change_specifications()
    world.sync()
    git(world.repo, "checkout", "-q", BRANCH)
    write(world.repo, "model", "changed by hand")
    theirs = commit(world.repo, "change the model")
    git(world.repo, "push", "-q", "origin", BRANCH)
    write(world.specs, "vocabularies/tlp.vocab.toml", "newer\n")
    commit(world.specs, "tlp 1.2 (#383)")
    assert world.sync(pulls=(7,)) == 0
    assert git(world.origin, "rev-parse", BRANCH) == theirs
    asked = world.asked()
    assert asked[:3] == ["pr", "edit", "7"] and "#383)" in asked[-1]


def test_a_field_description_that_differs_is_work_the_pull_request_names(world: World) -> None:
    """No vocabulary moved, but a model has to: the pull request says so, and CI on it fails."""
    write(world.specs, "specs/platforms/splunk-1.0.md", "a field\n")
    commit(world.specs, "splunk 1.16 (#384)")
    assert world.sync(fields=1) == 0
    body = world.asked()[-1]
    assert "Left to do" in body and "splunk: `a` differs" in body
    assert world.pushed(VOCABULARY) == "old\n"
    assert "spec-2" in (world.pushed(LOCK) or "")


def test_nothing_to_take_writes_nothing_and_closes_what_a_sync_by_hand_made_old(
    world: World,
) -> None:
    write(world.specs, "rfcs/1.md", "not read here\n")
    commit(world.specs, "RFC 1 (#381)")
    assert world.sync() == 0
    assert world.asked() == [] and world.pushed(LOCK) is None
    assert world.sync(pulls=(7,)) == 0
    assert world.asked()[:3] == ["pr", "close", "7"]


def test_a_comparison_that_could_not_run_is_an_error_and_writes_nothing(world: World) -> None:
    world.change_specifications()
    assert world.sync(fields=2) != 0
    assert world.asked() == [] and world.pushed(LOCK) is None


def test_the_workflow_has_no_schedule_and_its_token_comes_after_the_build() -> None:
    text = (ROOT / ".github" / "workflows" / "specifications.yml").read_text(encoding="utf-8")
    workflow: dict[Any, Any] = yaml.safe_load(text)
    on = workflow.get("on", workflow.get(True))
    assert set(on) == {"repository_dispatch", "push", "workflow_dispatch"}
    assert on["repository_dispatch"]["types"] == ["specifications-changed"]
    assert on["push"] == {"branches": ["development"], "paths": [LOCK]}
    steps = workflow["jobs"]["sync"]["steps"]
    token = next(at for at, step in enumerate(steps) if step.get("id") == "app")
    build = next(at for at, step in enumerate(steps) if "cargo build" in step.get("run", ""))
    assert build < token
    assert [at for at, step in enumerate(steps) if "steps.app.outputs" in str(step)] == [token + 1]
    assert not any(step.get("continue-on-error") for step in steps)
