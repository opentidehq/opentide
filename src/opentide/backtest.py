"""Backtest a rule: what it would raise on a tenant, counted on the tenant's own
data, and the offline plan that says how (``opentide backtest``).

:func:`plan` needs no tenant, credential or network. :meth:`opentide.Connection.backtest`
measures the rule on the connection's tenant and returns a :class:`BacktestResult`.
Both run the Rust core (the ``opentide`` crate's ``backtest`` module, UC-5.1) and
hand back the command's document, parsed: counts, never rows.

A rule is a Tide rule document: YAML text, a path to a file, or a mapping (any
JSON object is YAML). The result model is the command's ``data.results[]``
(``specs/backtest.md``, Output); the ``document`` field of each class holds the
whole of it, so nothing a newer opentide adds is lost.
"""

from __future__ import annotations

import json
import os
from collections.abc import Mapping
from dataclasses import dataclass, field
from datetime import date
from pathlib import Path
from typing import Any, Literal

__all__ = [
    "BacktestPlan",
    "BacktestResult",
    "BacktestWindow",
    "Fidelity",
    "Level",
    "LowerBound",
    "Note",
    "PlanKind",
    "Status",
    "plan",
]

#: A rule's status; exactly one, the first of the spec's table that applies.
Status = Literal[
    "skipped",
    "unreachable",
    "unsupported",
    "would_deactivate",
    "excepted",
    "grandfathered",
    "over",
    "incomplete",
    "no_data",
    "within",
]
#: The level a status has under the budget.
Level = Literal["off", "info", "warning", "error"]
#: How the count was obtained.
Fidelity = Literal["native", "replayed", "estimated"]
#: Which of the four plans measured the rule.
PlanKind = Literal["native", "folded", "per_run", "estimate"]
#: Why a count may be too low.
LowerBound = Literal["truncated", "aborted", "partial", "timed_out", "quota_exhausted"]
#: What else a reader should know.
Note = Literal[
    "clipped",
    "retention_unknown",
    "sampled",
    "streaming",
    "retention_limit",
    "self_check_mismatch",
    "time_relative_query",
    "state_reset",
    "exception_pending",
    "exception_expired",
    "config_changed",
]

#: A rule as the SDK takes it: YAML text, a file, or a mapping.
RuleLike = str | os.PathLike[str] | Mapping[str, Any]


@dataclass(frozen=True)
class BacktestWindow:
    """The window measured: whole UTC days, ``from`` inclusive to ``to`` exclusive."""

    start: str
    end: str
    days: int


@dataclass(frozen=True)
class Peak:
    """The busiest whole UTC day."""

    date: str
    alerts: int


@dataclass(frozen=True)
class BacktestResult:
    """What :meth:`opentide.Connection.backtest` found: counts, never rows."""

    #: The status: ``within``, ``over``, ``incomplete``, ``no_data``, ...
    status: Status
    #: The level the status has under the budget.
    level: Level
    platform: str
    tenant: str
    #: How the count was obtained; ``None`` for a result that counted nothing.
    fidelity: Fidelity | None
    #: Which plan measured the rule.
    plan: PlanKind | None
    #: The effective window.
    window: BacktestWindow
    #: The alerts over the effective window.
    alerts: int
    daily_mean: float
    daily_peak: Peak | None
    #: Alerts per UTC day of the effective window, the first of them partial.
    daily: list[int]
    #: The events in the rule's source over the window; ``None`` when not counted.
    source_events: int | None
    #: Why the count may be too low; empty when it is exact.
    lower_bound: list[LowerBound]
    notes: list[Note]
    #: How many queries were sent.
    queries_sent: int
    #: The budget keys the result breached (``daily_mean``, ``daily_peak``).
    breaches: list[str]
    #: The whole document, as ``opentide backtest --format json`` prints it.
    document: dict[str, Any] = field(repr=False, default_factory=dict)
    #: The names of the jobs that may remain on the tenant (a Datadog historical
    #: job whose delete failed): delete them there, or they run on. Never in
    #: :attr:`document`, which carries the note ``job_may_remain``.
    jobs: list[str] = field(default_factory=list)

    @property
    def is_lower_bound(self) -> bool:
        """Whether the count may be too low (``lower_bound`` is not empty)."""
        return bool(self.lower_bound)


@dataclass(frozen=True)
class BacktestPlan:
    """How a rule would be measured on a platform (``opentide backtest --plan``)."""

    #: Which plan measures it.
    plan: PlanKind
    #: The fidelity it is expected to reach.
    fidelity: Fidelity
    #: The window of runs it measures, from the first run whose read span the
    #: platform still holds.
    window: BacktestWindow
    #: How many runs the window holds before sampling; 0 for a streaming rule.
    runs: int
    #: How many queries it would send.
    queries: int
    sampled: bool
    notes: list[Note]
    warnings: list[str]
    #: The whole document.
    document: dict[str, Any] = field(repr=False, default_factory=dict)


def _window(data: Mapping[str, Any]) -> BacktestWindow:
    return BacktestWindow(start=data["from"], end=data["to"], days=int(data["days"]))


def _peak(data: Mapping[str, Any] | None) -> Peak | None:
    return None if data is None else Peak(date=data["date"], alerts=int(data["alerts"]))


def parse_result(data: dict[str, Any], *, jobs: list[str] | None = None) -> BacktestResult:
    """The typed result of *data*, a result document, and the *jobs* that may
    remain on the tenant."""
    return BacktestResult(
        status=data["status"],
        level=data["level"],
        platform=data["platform"],
        tenant=data["tenant"],
        fidelity=data["fidelity"],
        plan=data["plan"],
        window=_window(data["window"]),
        alerts=int(data["alerts"]),
        daily_mean=float(data["daily_mean"]),
        daily_peak=_peak(data["daily_peak"]),
        daily=[int(day) for day in data["daily"]],
        source_events=None if data["source_events"] is None else int(data["source_events"]),
        lower_bound=list(data["lower_bound"]),
        notes=list(data["notes"]),
        queries_sent=int(data["queries_sent"]),
        breaches=list(data["breaches"]),
        document=data,
        jobs=list(jobs or []),
    )


def parse_plan(data: dict[str, Any]) -> BacktestPlan:
    """The typed plan of *data*, a plan document."""
    return BacktestPlan(
        plan=data["plan"],
        fidelity=data["fidelity"],
        window=_window(data["window"]),
        runs=int(data["runs"]),
        queries=len(data["queries"]),
        sampled=bool(data["sampled"]),
        notes=list(data["notes"]),
        warnings=list(data["warnings"]),
        document=data,
    )


def _refuse_a_path(text: str) -> None:
    """A one-line ``str`` that names a file is a path given as text: refused with
    the way to pass it, not read as YAML (a scalar, so the rule "has no block")."""
    if "\n" in text or len(text) > 4096:
        return
    # Unlike `Path.is_file` before Python 3.14, false for a text no file can be named.
    if os.path.isfile(text):
        from opentide.sdk import OpentideError

        raise OpentideError(
            "usage_invalid_value",
            f"rule: a str is YAML text, and {text!r} is a file: "
            f"pass pathlib.Path({text!r}) to read it",
        )


def rule_source(rule: RuleLike) -> tuple[str, str | None]:
    """*rule* as the YAML text the core reads, and the file it came from."""
    if isinstance(rule, str):
        _refuse_a_path(rule)
        return rule, None
    if isinstance(rule, Mapping):
        return json.dumps(rule), None
    path = Path(rule)
    return path.read_text(encoding="utf-8"), os.fspath(path)


def window_days(window: str | int) -> str:
    """*window* as the command's ``14d`` text."""
    if isinstance(window, bool):
        raise TypeError("window: days as an integer or text like '14d', not a boolean")
    return f"{window}d" if isinstance(window, int) else window


def day_text(day: date | str | None) -> str | None:
    """*day* as ``YYYY-MM-DD``."""
    return day.isoformat() if isinstance(day, date) else day


def plan(
    rule: RuleLike,
    platform: str,
    *,
    window: str | int | None = None,
    from_date: date | str | None = None,
    to_date: date | str | None = None,
    max_queries_per_rule: int = 200,
    phases: int = 1,
    now: str | None = None,
) -> BacktestPlan:
    """How *rule* would be measured on *platform*, offline (``opentide backtest
    --plan``): no tenant, no credential, no network.

    *window* is whole days (``"14d"`` or ``14``); *from_date* and *to_date* are
    the explicit alternative. *max_queries_per_rule* is ``[backtest]``'s: past it
    the runs are sampled. *phases* replays an aggregating rule at that many
    anchors. *now* (an RFC 3339 instant) replaces the clock.

    Raises :class:`opentide.OpentideError`: ``operation_unsupported`` for a
    platform or a rule type with no backtest, ``usage_invalid_value`` for a
    platform that is not built in, a rule with nothing to search or an invalid
    window, ``not_modelled`` for a part of the backtest not filled in yet.
    """
    from opentide._native import sdk as _sdk
    from opentide.sdk import _error

    yaml, path = rule_source(rule)
    try:
        text = _sdk.backtest_plan(
            yaml,
            platform,
            window=None if window is None else window_days(window),
            from_date=day_text(from_date),
            to_date=day_text(to_date),
            max_queries_per_rule=max_queries_per_rule,
            phases=phases,
            now=now,
            path=path,
        )
    except _sdk.SdkError as exc:
        raise _error(exc) from None
    return parse_plan(json.loads(text))
