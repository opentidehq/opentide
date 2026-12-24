"""The one decision a test takes when a tool or a file it needs is missing."""

from __future__ import annotations

import os

import pytest


def require(have: object, what: str, *, jobs: tuple[str, ...] = ()) -> None:
    """Run when *have* is truthy; else fail in a CI job of *jobs*, else skip.

    *jobs* are the jobs meant to have *what*, as ``<workflow file>:<job id>``.
    """
    if have:
        return
    running = os.environ.get("GITHUB_JOB")
    if running and any(job.rpartition(":")[2] == running for job in jobs):
        pytest.fail(f"this CI job is meant to have {what}")
    pytest.skip(f"nothing was checked: no {what}")
