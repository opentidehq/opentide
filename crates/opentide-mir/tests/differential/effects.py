"""What each option and function of a case does: which of them change the reference's result when
flipped or left out. The fixed set keeps, for each, a case where it does (``--effects``), so that
an evaluator which reads one option as another fails on a kept case.

A name is ``owner.key=value``, a case that has this value and depends on it (with ``/other``
where the option has more than two, a case that tells the two apart); ``owner.key``, one that
depends on having the key at all; and ``call:name``, one that depends on the function. The names
of ``HARD`` are kept in several cases, ``name#2`` and so on: an evaluator may have them right for
some numbers and wrong for others.
"""

from __future__ import annotations

import collections
import copy
from collections.abc import Callable, Iterator
from typing import Any

# The other values of an option, where its own name says them all.
VALUES: dict[str, list] = {
    "method": ["nearest", "linear"],
    "over": ["sample", "population"],
    "one": ["missing", 0],
    "list_key": ["whole", "missing", "each", "every"],
    "missing_key": ["same", "alone", "drop"],
    "clash": ["left", "right"],
    "kind": ["inner", "left", "right", "full", "semi", "anti"],
    "partial": ["keep", "drop"],
    "edge": ["stays", "splits"],
    "past": ["cut", "fail", "off", "partial", "whole", "missing", "all", "fold", "rest", "drop"],
    "ties": ["apart", "pick", "together", "all"],
    "pick": ["one", "every", "pending"],
    "in_order": [True, False],
    "reuse": [True, False],
    "settled": [True, False],
    "match": ["any", "all"],
    "elements": ["any", "all", "whole", "single"],
    "negated": [True, False],
    "missing": [True, False, "unknown", "drop", "keep", "spread"],
    "empty": ["drop", "keep", "list", "missing"],
    "maps": ["one", "entries"],
    "skip_missing": [True, False],
    "on_empty": ["none", "row"],
    "half": ["up", "even", "away"],
    "fraction": ["floor", "round"],
    "negative": ["sign", "complement_32", "complement_64"],
    "result": ["floor", "truncate", "real"],
    "side": ["start", "end", "both"],
    "clock": ["time", "arrived"],
    "window": ["run", "all"],
    "unit": ["row", "group", "event", "run"],
    "what": ["alert", "notification"],
    "span": ["part", "whole"],
    "case": ["exact", "ascii", "simple", "full"],
}
# Values of which the set tells each other one apart.
TOLD = frozenset(("every", "each"))
SECONDS = {"s": 1, "m": 60, "h": 3600}
# Names kept in this many cases.
HARD = dict.fromkeys(
    [
        "variance.over=population",
        "variance.over=population.of-several",
        "stdev.over=population",
        "frame.rows.end=1",
        "sequence.events",
        "session.max_rows",
        "session.max_rows=3",
        "session.max_span.not-max_gap",
        "alert.guardrails",
        "alert.guardrails.edge",
        "alert.guardrails.edge.of",
        "hop.partial=drop",
        "group.list_key=every/each",
        "join.clash=right",
        "percentile.method=nearest",
    ],
    4,
)
# Keys that a case may depend on having.
REMOVED = frozenset(
    [
        "max_rows",
        "max_span",
        "max_gap",
        "max_groups",
        "max",
        "guardrails",
        "suppression",
        "dedup",
        "cap",
        "consumes",
        "delay",
        "active",
        "both_missing",
        "where",
        "elements",
        "empty_list",
        "flags",
        "origin",
        "reset",
        "starts",
        "ends",
        "lists",
        "separator",
        "width",
        "decimals",
        "skip_missing",
    ]
)

# Runs of one case that tell whether a change matters.
PICKS = ("first", "last", 1, 2, 3)
# A name is looked for until this many cases have it, or were tried for it.
ENOUGH, TRIED = 3, 250


def sites(of: Any, owner: str, at: tuple) -> Iterator[tuple[str, tuple, Any]]:
    """Each change to try in a part of a module: its name, where it is and what stands there
    instead, ``REMOVE`` for nothing."""
    if isinstance(of, list):
        for i, part in enumerate(of):
            yield from sites(part, owner, (*at, i))
        return
    if not isinstance(of, dict):
        return
    if "open" in of and "id" in of:
        return
    if "node" in of or "agg" in of:
        owner = of.get("node") or of.get("agg")
    elif "test" in of:
        owner = "test"
    elif "call" in of:
        owner = "call"
    if "call" in of and of.get("args"):
        yield f"call:{of['call']}", at, of["args"][0]
    if "by" in of and "dir" in of and isinstance(of["dir"], str):
        other = {"first": "last", "last": "first"}
        if isinstance(of.get("missing"), str) and of["missing"] in other:
            name = f"order.missing={of['missing']}.{of['dir']}"
            yield name, (*at, "missing"), other[of["missing"]]
        if of["dir"] in ("asc", "desc"):
            yield f"order.dir={of['dir']}", (*at, "dir"), "desc" if of["dir"] == "asc" else "asc"
        yield from sites(of["by"], owner, (*at, "by"))
        return
    if set(of) == {"rows"} and isinstance(of["rows"], list) and len(of["rows"]) == 2:
        for i, end in enumerate(("start", "end")):
            bound = of["rows"][i]
            other = 0 if bound is None else bound + (1 if i == 0 else -1)
            yield f"frame.rows.{end}={bound}", (*at, "rows", i), other
    # A count one larger tells a limit from a rule that only nearly is it.
    for key in ("max_rows", "max_groups", "n"):
        if type(of.get(key)) is int:
            yield f"{owner}.{key}={of[key]}", (*at, key), of[key] + 1
    # A `max_span` is from the session's first row, a `max_gap` from the one before.
    for key, as_other in (("max_span", "max_gap"), ("max_gap", "max_span")):
        if owner == "session" and key in of and as_other not in of:
            moved = {k if k != key else as_other: v for k, v in of.items()}
            yield f"session.{key}.not-{as_other}", at, moved
    # A guardrail a second longer: an alert that stands exactly its time ago is then within it.
    for i, rail in enumerate(of.get("guardrails") or ()):
        per = rail.get("per")
        if isinstance(per, str) and per[-1] in SECONDS and per[:-1].isdigit():
            longer = f"{int(per[:-1]) * SECONDS[per[-1]] + 1}s"
            # The alerts it counts, and the rows of a plan of its own, are two rules.
            name = "alert.guardrails.edge.of" if "of" in rail else "alert.guardrails.edge"
            yield name, (*at, "guardrails", i, "per"), longer
    # `within` is written out, `null` for none.
    if of.get("node") == "sequence" and of.get("within") is not None:
        yield "sequence.within", (*at, "within"), None
    for key, value in of.items():
        if key == "const":
            continue
        here = (*at, key)
        if key in REMOVED:
            yield f"{owner}.{key}", here, REMOVE
        others = VALUES.get(key)
        if others and isinstance(value, (str, bool, int)) and value in others:
            for other in others:
                if other != value or type(other) is not type(value):
                    told = f"/{other}" if len(others) > 2 and value in TOLD else ""
                    yield f"{owner}.{key}={value}{told}", here, other
        yield from sites(value, owner, here)


REMOVE = object()


def changed(module: dict, at: tuple, to: Any) -> dict:
    module = copy.deepcopy(module)
    part = module
    for step in at[:-1]:
        part = part[step]
    if to is REMOVE:
        del part[at[-1]]
    else:
        part[at[-1]] = copy.deepcopy(to)
    return module


class Looked:
    """How often each name was found and tried, over the cases of one run."""

    def __init__(self) -> None:
        self.found: collections.Counter = collections.Counter()
        self.tried: collections.Counter = collections.Counter()


def of(mir: Any, run: Callable, case: dict, looked: Looked) -> list[str]:
    """The names a case depends on, of those still looked for."""
    module = case["module"]
    wanted = [
        site
        for part in ("plans", "alert")
        for site in sites(module[part], part, (part,))
        if looked.found[site[0]] < max(ENOUGH, HARD.get(site[0], 0))
        and looked.tried[site[0]] < TRIED * (1 + HARD.get(site[0], 0))
    ]
    if not wanted:
        return behind(case, looked) + spread(case, looked)
    own = {run(mir, case, pick)[0] for pick in PICKS}
    found: set[str] = set()
    for name, at, to in wanted:
        if name in found:
            continue
        looked.tried[name] += 1
        other = {**case, "module": changed(module, at, to)}
        results = [run(mir, other, pick) for pick in PICKS]
        # A change that makes no module, or one that fails the reference, says nothing.
        if any({"crash", "unread", "noanswer"} & set(out) for _, out in results):
            continue
        if {key for key, _ in results} != own:
            found.add(name)
            looked.found[name] += 1
    return (
        sorted(kept(name, looked) for name in found) + behind(case, looked) + spread(case, looked)
    )


def kept(name: str, looked: Looked) -> str:
    """The name under which a case is kept: of a ``HARD`` one, each of its first cases."""
    number = looked.found[name]
    return f"{name}#{number}" if 1 < number <= HARD.get(name, 0) else name


def behind(case: dict, looked: Looked) -> list[str]:
    """``sequence.events``: the rows of a sequence with the events behind each, three or more."""
    main = case["module"]["plans"]["main"]
    rows = case["outcomes"][0].get("rows", [])
    if main.get("node") == "sequence" and any(len(r["events"]) > 2 for r in rows):
        looked.found["sequence.events"] += 1
        return [kept("sequence.events", looked)]
    return []


def spread(case: dict, looked: Looked) -> list[str]:
    """``variance.over=population.of-several``: a variance of three rows or more that differ."""
    main = case["module"]["plans"]["main"]
    rows = case["outcomes"][0].get("rows", [])
    of = {
        a["name"]: a["of"]["field"]
        for a in main.get("aggs", ())
        if a["agg"] == "variance" and a.get("over") == "population" and "field" in a.get("of", {})
    }
    held = {
        e["id"]: {k for k, v in e["fields"].items() if isinstance(v, (int, float))}
        for e in case["trace"]["events"]
    }
    nothing = (None, 0, {"$real": "0" * 16})
    if any(
        sum(field in held.get(e, ()) for e in r["events"]) > 2
        and r["columns"].get(name) not in nothing
        for r in rows
        for name, field in of.items()
    ):
        name = "variance.over=population.of-several"
        looked.found[name] += 1
        return [kept(name, looked)]
    return []
