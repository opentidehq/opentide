"""The alert level: a rule's schedule, what an alert is made of, and every part that acts on it."""

from __future__ import annotations

from typing import Any

from plans import Plans, Table
from terms import Scope, predicate, term
from values import Gen, clock

DURATIONS = ["5m", "10m", "15m", "20m", "30m", "1h"]


def schedule(g: Gen) -> tuple[dict, bool]:
    """A schedule, and whether it is a stream's."""
    if g.chance(0.12):
        out: dict[str, Any] = {"stream": True}
        if g.chance(0.7):
            out["lookback"] = g.limit(g.pick(DURATIONS), "7m")
        if g.chance(0.25):
            out["delay"] = g.limit(g.pick(["1m", "5m"]), "0s")
        if g.chance(0.2):
            out["edges"] = g.option(g.pick(["[]", "[)", "(]", "()"]), ["[]", "[)", "(]", "()"])
        return out, True
    out = {"lookback": g.limit(g.pick(["10m", "20m", "30m", "1h"]), "25m")}
    if g.chance(0.1):
        calendar = g.pick(
            [
                {"in": "cron", "text": "*/10 * * * *"},
                {"in": "quartz", "text": "0 0/10 * ? * *"},
                {"in": "rrule", "text": "FREQ=MINUTELY;INTERVAL=10"},
            ]
        )
        zone = g.pick(["UTC", "Europe/Paris"])
        calendar = {**calendar, "zone": g.any_open(zone) if g.chance(0.2) else zone}
        if calendar["in"] == "rrule" and g.chance(0.5):
            calendar["start"] = "2026-01-01T00:00:00"
        out["times"] = [calendar]
    else:
        out["every"] = {"value": "10m", "from": "rule"} if g.chance(0.2) else "10m"
    if g.chance(0.15):
        out["delay"] = g.limit(g.pick(["1m", "5m", "10m"]), "0s")
    if g.chance(0.12):
        out["snap"] = g.limit(g.pick(["1m", "7m", "15m"]), "1h")
    if g.chance(0.15):
        out["edges"] = g.option(g.pick(["[]", "[)", "(]", "()"]), ["[]", "[)", "(]", "()"])
    if g.chance(0.1):
        out["reruns"] = [g.limit(g.pick(["5m", "10m", "20m"]), "1m") for _ in range(g.pick([1, 2]))]
    if g.chance(0.05):
        out["begins"] = clock(0)
    if g.chance(0.05):
        out["ends"] = clock(59)
    return out, False


def alert(p: Plans, table: Table, when: dict) -> dict:
    """When rows become alerts."""
    g = p.g
    scope = Scope(table.columns, runs=True)

    def key() -> dict:
        columns = [
            c
            for c, k in table.columns.items()
            if k in ("key", "int", "bool") and not c.startswith(("$", "bag"))
        ]
        if columns and g.chance(0.8):
            return {"field": g.pick(columns)}
        if g.chance(0.08) and "n" in table.columns:
            return {
                "call": "cast",
                "args": [{"field": "n"}],
                "to": "int",
                "unit": "1s",
                "on_fail": "error",
            }
        return term(g, scope, g.pick(["key", "int", "any", "list"]), g.pick([0, 1]))

    def keys(low: int = 0) -> list[dict]:
        return [key() for _ in range(max(low, g.pick([0, 1, 1, 2])))]

    out: dict[str, Any] = {
        "schedule": when,
        "unit": g.pick(["event", "event", "row", "row", "group", "group", "run"]),
    }
    if out["unit"] == "group":
        out["group_by"] = keys(1)
    if g.chance(0.4):
        ops = ["gt", "ge", "lt", "le", "eq", "ne"]
        out["trigger"] = {"op": g.pick(ops), "count": g.limit(g.pick([0, 1, 2, 3]), 1)}
    how = g.weighted([(20, None), (4, "events"), (5, "by"), (6, "open")])
    lasting = [None, *DURATIONS]
    if how == "events":
        out["dedup"] = {"by": "events", "for": g.pick(lasting)}
    elif how == "by":
        out["dedup"] = {"by": keys(), "for": g.pick(lasting)}
    elif how == "open":
        dedup: dict[str, Any] = {"open_for": g.limit(g.pick(DURATIONS[:4]), "7m"), "by": keys()}
        if g.chance(0.5):
            dedup["at_most"] = g.limit(g.pick(DURATIONS), "7m")
        out["dedup"] = dedup
    if g.chance(0.4):
        held: dict[str, Any] = {
            "for": g.limit(g.pick(DURATIONS), "7m"),
            "by": g.pick([[], keys(), keys(1)]),
            "what": g.pick(["alert", "alert", "alert", "notification"]),
        }
        held["missing_key"] = g.option(g.pick(["same", "alone", "drop"]), ["same", "alone", "drop"])
        out["suppression"] = held
    if g.chance(0.45):
        past = ["drop", "fold", "rest", "all"]
        cap: dict[str, Any] = {
            "n": g.limit(g.pick([0, 1, 1, 2, 3]), 2),
            "past": g.option(g.pick(past), past),
        }
        if g.chance(0.35):
            cap["per"] = g.limit(g.pick(DURATIONS[2:]), "7m")
        if g.chance(0.6):
            cap["order"], _ = p.order(table, 0.6, g.pick([0, 1, 1]))
        out["cap"] = cap
    if g.chance(0.2):
        out["consumes"] = {"per": keys()}
    if g.chance(0.2):
        rails = []
        for _ in range(g.pick([1, 1, 2])):
            rail: dict[str, Any] = {
                "n": g.limit(g.pick([0, 1, 2, 3, 6]), 4),
                "per": g.limit(g.pick(DURATIONS[1:]), "7m"),
            }
            if g.chance(0.35):
                name = g.fresh("volume")
                p.plans[name], _ = p.plan(1, g.pick([0, 1]))
                rail["of"] = name
            rails.append(rail)
        out["guardrails"] = rails
    if g.chance(0.12):
        hours = []
        for _ in range(g.pick([1, 1, 2])):
            day = (
                {"days": g.pick([[4], [1, 4], [5], [3]])}
                if g.chance(0.6)
                else {"dates": g.pick([[1], [31], ["last"], [2, "last"]])}
            )
            hours.append(
                {
                    **day,
                    "from": g.pick(["00:00", "00:15", "00:30", "23:00", "01:00"]),
                    "to": g.pick(["00:20", "00:45", "01:00", "23:59", "00:00"]),
                    "zone": g.pick(["UTC", "UTC", "+00:30", "-01:00", "Europe/Paris"]),
                }
            )
        out["active"] = hours
    if g.chance(0.5):
        names = dict.fromkeys(
            g.pick(["u", "n", "Account.1.Name", "c", "id"]) for _ in range(g.pick([1, 2, 3]))
        )
        payload = []
        for name in names:
            columns = list(table.columns)
            of = (
                {"field": g.pick(columns)}
                if columns and g.chance(0.75)
                else term(g, scope, "any", g.pick([1, 2]))
            )
            if g.chance(0.04):
                of = {"bool": predicate(g, scope, 1)}
            payload.append([name, of])
        out["payload"] = payload
    return out


def runs(g: Gen) -> list[str]:
    return [
        clock(x)
        for x in sorted(g.r.sample([5, 10, 15, 20, 30, 40, 50, 60], g.pick([1, 2, 3, 3, 4, 5, 6])))
    ]
