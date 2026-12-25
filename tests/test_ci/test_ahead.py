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


WAITS = """
import ctypes, multiprocessing, time

libc = ctypes.CDLL(None)

class Time(ctypes.Structure):
    _fields_ = [("seconds", ctypes.c_long), ("nanoseconds", ctypes.c_long)]

def waited(wait):
    started = time.monotonic()
    wait()
    return round(time.monotonic() - started, 1)

def condition(clock):
    made, mutex = ctypes.create_string_buffer(64), ctypes.create_string_buffer(64)
    kind = ctypes.create_string_buffer(64)
    libc.pthread_condattr_init(kind)
    libc.pthread_condattr_setclock(kind, clock)
    libc.pthread_cond_init(made, kind)
    libc.pthread_mutex_lock(mutex)
    until = time.clock_gettime(clock) + 0.5
    deadline = Time(int(until), int(until % 1 * 1e9))
    libc.pthread_cond_timedwait(made, mutex, ctypes.byref(deadline))

def mutex():
    held = ctypes.create_string_buffer(64)
    libc.pthread_mutex_lock(held)
    until = time.time() + 0.5
    libc.pthread_mutex_timedlock(held, ctypes.byref(Time(int(until), int(until % 1 * 1e9))))

lock = multiprocessing.Lock()
lock.acquire()
print(waited(lambda: lock.acquire(timeout=0.5)))
print(waited(mutex))
print(waited(lambda: condition(time.CLOCK_REALTIME)))
print(waited(lambda: condition(time.CLOCK_MONOTONIC)))
"""


def test_a_wait_until_a_time_of_day_ends_when_it_should(tmp_path: Path) -> None:
    """The deadline is counted from the moved clock and held to the real one: a wait of
    half a second lasted 400 days."""
    ran = ahead(tmp_path, sys.executable, "-c", WAITS)
    assert ran.returncode == 0, ran.stderr
    waits = [float(wait) for wait in ran.stdout.split()]
    assert len(waits) == 4
    assert all(0.4 <= wait < 5 for wait in waits), waits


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
