"""The reasons beside the package's lines that no test can run (docs/internal/test-strength.md,
"The rule"). `cargo xtask coverage reasons` holds the same, and a change to Python alone does not
build it: a reason too many, or one that says nothing, fails here."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
#: The form that takes a line out of the coverage gate: pyproject.toml's, first of its list.
EXCLUDED = re.compile(
    tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["coverage"][
        "report"
    ]["exclude_lines"][0],
    re.MULTILINE,
)


def reasons(text: str) -> list[str]:
    """The reason of each comment that opens as one; empty for one the gate does not take."""
    taken = {found.start(): found.group() for found in EXCLUDED.finditer(text)}
    found = []
    for comment in re.finditer(r"(?im)^[ \t]*#[ \t]*uncovered[ \t]*[(:].*$", text):
        words = taken.get(comment.start(), "").partition("):")[2]
        found.append(" ".join(line.strip(" \t#") for line in words.splitlines()[:-1]).strip())
    return found


def test_every_reason_in_the_package_reads_and_is_counted() -> None:
    found = [
        reason
        for path in sorted((ROOT / "src" / "opentide").rglob("*.py"))
        for reason in reasons(path.read_text(encoding="utf-8"))
    ]
    assert [reason for reason in found if len(reason.split()) < 3] == []
    policy = tomllib.loads((ROOT / "xtask" / "coverage.toml").read_text(encoding="utf-8"))
    assert len(found) == policy["reasons"].get("python", 0), "[reasons] of xtask/coverage.toml"


@pytest.mark.parametrize(
    ("comment", "reason"),
    [
        ("# uncovered(machine): the disk is full", "the disk is full"),
        ("#uncovered( machine ):the disk\n    # is full", "the disk is full"),
        ("# uncovered(lazy): I had no time", ""),
        ("# uncovered: the disk is full", ""),
        ("# Uncovered(machine): the disk is full", ""),
        ("# uncovered(machine)", ""),
    ],
)
def test_only_a_reason_with_a_known_cause_takes_a_line_out(comment: str, reason: str) -> None:
    text = f"def f() -> None:\n    {comment}\n    g()\n    h()\n"
    assert reasons(text) == [reason]
    kept = EXCLUDED.sub("", text)
    assert ("g()" in kept) == (not reason)
    assert "h()" in kept


def test_a_blank_line_after_the_comment_ends_its_reach() -> None:
    text = "# uncovered(machine): the disk is full\n\ng()\n"
    assert "g()" in EXCLUDED.sub("", text)
