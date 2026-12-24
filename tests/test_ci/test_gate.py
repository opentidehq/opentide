"""A test skips for a missing tool only through ``tests/gate.py``."""

from __future__ import annotations

import re
from pathlib import Path

import pytest
from tests.gate import require

ROOT = Path(__file__).resolve().parents[2]
OWN_SKIP = re.compile(r"""pytest\.skip\(\s*["'][^"']*(?:is required|needs )""")


def test_a_job_meant_to_have_it_fails(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_JOB", "python")
    with pytest.raises(pytest.fail.Exception):
        require(False, "uv", jobs=("ci.yml:python",))


def test_elsewhere_it_is_skipped(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("GITHUB_JOB", "lint")
    with pytest.raises(pytest.skip.Exception):
        require(False, "uv", jobs=("ci.yml:python",))
    require(True, "uv", jobs=("ci.yml:python",))


def test_every_job_the_gate_names_exists() -> None:
    """A renamed job would turn a failure into a skip."""
    named = set()
    for path in (ROOT / "tests").rglob("test_*.py"):
        named |= set(re.findall(r'"([a-z-]+\.yml):([\w-]+)"', path.read_text(encoding="utf-8")))
    assert named
    for workflow, job in named:
        text = (ROOT / ".github" / "workflows" / workflow).read_text(encoding="utf-8")
        assert f"\n  {job}:\n" in text, f"{workflow} has no job {job}"


def test_no_test_skips_for_a_missing_tool_by_itself() -> None:
    files = sorted((ROOT / "tests").rglob("test_*.py"))
    assert len(files) > 50
    own = [
        str(path.relative_to(ROOT))
        for path in files
        if path != Path(__file__) and OWN_SKIP.search(path.read_text(encoding="utf-8"))
    ]
    assert own == []
