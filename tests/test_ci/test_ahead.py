"""The nightly's `tests-ahead`: its programs see a clock 400 days ahead, and a run
whose clock did not move fails instead of passing on today's date (#5025)."""

from __future__ import annotations

import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

AHEAD = Path(__file__).resolve().parents[2] / "scripts" / "ci" / "ahead.sh"

pytestmark = pytest.mark.skipif(sys.platform != "linux", reason="ahead.sh is Linux and glibc only")

CLOCKS = (
    "import datetime, subprocess, sys, time;"
    "now = lambda: time.time() // 86400;"
    "child = subprocess.run([sys.executable, '-c', 'import time; print(time.time() // 86400)'],"
    " capture_output=True, text=True, check=True).stdout;"
    "print(now(), datetime.datetime.now().timestamp() // 86400, float(child))"
)


def ahead(folder: Path, *command: str, **env: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(AHEAD), *command],
        capture_output=True,
        text=True,
        encoding="utf-8",
        env={**os.environ, "CARGO_TARGET_DIR": str(folder), **env},
        timeout=60,
    )


def test_a_program_and_what_it_starts_see_the_clock_moved(tmp_path: Path) -> None:
    today = time.time() // 86400
    ran = ahead(tmp_path, sys.executable, "-c", CLOCKS)
    assert ran.returncode == 0, ran.stderr
    seen = [float(day) - today for day in ran.stdout.split()]
    assert len(seen) == 3
    assert all(moved in (400, 401) for moved in seen), seen


def test_the_commands_failure_is_the_runs(tmp_path: Path) -> None:
    assert ahead(tmp_path, sys.executable, "-c", "raise SystemExit(7)").returncode == 7


def test_a_clock_that_did_not_move_fails(tmp_path: Path) -> None:
    """A library the loader ignores: the command must not run on today's clock."""
    broken = tmp_path / "shift_clock.so"
    broken.write_bytes(b"")
    later = time.time() + 3600
    os.utime(broken, (later, later))
    ran = ahead(tmp_path, "echo", "ran")
    assert ran.returncode == 1
    assert "ran" not in ran.stdout
    assert "the clock did not move" in ran.stderr
