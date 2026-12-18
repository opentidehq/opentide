"""Small helpers the lifecycle and its scenario steps share (stdlib only)."""

from __future__ import annotations

from collections.abc import Sequence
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


#: The actions of a ``deploy`` result row that write to the tenant: each one is read back.
WRITE_ACTIONS = frozenset({"create", "update", "upsert", "disable", "delete"})

#: ``deploy`` subcommands whose result is not a rule deploy's (no read-back).
DEPLOY_SUBCOMMANDS = frozenset({"replay-state", "migrate-state"})


def verification(argv: Sequence[str], document: Any) -> tuple[int, list[str]]:
    """The read-back of a ``deploy --json`` run: how many rules it wrote, and what is wrong.

    Every row the deploy wrote (status ``deployed``, a write action) must carry ``verified: true``;
    a row that is ``unverified`` or ``unreadable`` (or carries no verdict at all) is a problem, with
    its ``differences`` or ``verify_reason``. A run that is not a sending rule deploy (a dry run,
    ``--no-verify``, ``replay-state``, ``migrate-state``, another command, no JSON document) has
    nothing to verify: ``(0, [])``. Returns ``(written rows, one message per row not verified)``.
    """
    args = list(argv)
    if "deploy" not in args or "--dry-run" in args or "--no-verify" in args:
        return 0, []
    after = args[args.index("deploy") + 1 :]
    if after and after[0] in DEPLOY_SUBCOMMANDS:
        return 0, []
    rows = document.get("results") if isinstance(document, dict) else None
    written = 0
    problems: list[str] = []
    for row in rows if isinstance(rows, list) else []:
        if not isinstance(row, dict):
            continue
        if row.get("status") != "deployed" or row.get("action") not in WRITE_ACTIONS:
            continue
        written += 1
        if row.get("verified") is True:
            continue
        name = row.get("name") or row.get("id")
        verdict = row.get("verification") or "no verdict (the row has no `verification`)"
        detail = row.get("differences") or row.get("verify_reason")
        problems.append(
            f"{name}: written ({row.get('action')}) but {verdict}"
            + (f": {short(detail, 600)}" if detail else "")
        )
    return written, problems


def verification_problems(argv: Sequence[str], document: Any) -> list[str]:
    """What :func:`verification` finds wrong, one message per rule row."""
    return verification(argv, document)[1]


class StepSkip(Exception):
    """Raised by a step that finds it cannot run here (no Docker): the step is ``skipped``."""
