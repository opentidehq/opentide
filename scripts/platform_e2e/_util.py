"""Small helpers the lifecycle and its scenario steps share (stdlib only)."""

from __future__ import annotations

from typing import Any


def short(value: Any, limit: int = 400) -> Any:
    """*value* for a failure message: long text cut."""
    text = repr(value)
    return value if len(text) <= limit else text[:limit] + "..."


def count_by(values: Any) -> dict[str, int]:
    """How many of each of *values*."""
    counted: dict[str, int] = {}
    for value in values:
        counted[str(value)] = counted.get(str(value), 0) + 1
    return counted


def norm(text: str | None) -> str | None:
    """*text* with its white space collapsed (a tenant may re-wrap a query)."""
    return None if text is None else " ".join(text.split())


class StepSkip(Exception):
    """Raised by a step that finds it cannot run here (no Docker): the step is ``skipped``."""
