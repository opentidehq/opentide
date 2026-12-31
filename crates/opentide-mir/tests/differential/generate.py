#!/usr/bin/env python3
"""Generates modules and traces, and runs the specification's reference evaluator on them.

    python3 -I generate.py --reference mir_reference.py --seed 1 --cases 1000 > cases.jsonl
    python3 -I generate.py --reference mir_reference.py --seed 1 --from 1000 --cases 1000
    python3 -I generate.py --reference mir_reference.py --outcomes cases.jsonl
    python3 -I generate.py --reference mir_reference.py --stop 20 --explain results.jsonl
    python3 -I generate.py --reference mir_reference.py --excuses results.jsonl
    python3 -I generate.py --reference mir_reference.py --effects cases.jsonl
    python3 -I generate.py --reference mir_reference.py --departures

Standard library only. A seed and a case number give one case, byte for byte.

Each line is a case: ``module``, ``trace``, ``environment`` (every open value, reference and box
answered) and ``outcomes``, every result the reference gives in it. Where the engine may pick, one
run of the reference is one outcome of many: it is run with its first and last pick and with
shuffles, and ``tests/differential.rs`` wants each of the engine's results among them. A result that
is not found there goes to ``--explain``: the reference patched by the engine's departures
(``departures.py``) may give it, or the reference with thousands of shuffles. Else it is a
difference.

A result keeps what JSON would lose: ``{"$real": bits}``, ``{"$time": ns}``, ``{"$duration": ns}``
and ``{"$ip": text}``.
"""

from __future__ import annotations

import argparse
import copy
import fractions
import importlib.util
import json
import math
import random
import signal
import struct
import sys
import types
from collections.abc import Callable
from pathlib import Path
from typing import Any

# No bytecode beside the sources; and `-I` leaves the script's directory out: add it for the
# generator's own modules.
sys.dont_write_bytecode = True
sys.path.append(str(Path(__file__).resolve().parent))

import alerts  # noqa: E402 -- after the path
import departures  # noqa: E402
import effects  # noqa: E402
import terms  # noqa: E402
import values  # noqa: E402
from plans import Plans  # noqa: E402

SHARED = random.Random()
FIRST_SHUFFLES = 6
SHUFFLES = 80
DEPARTED_SHUFFLES = 1000
CONFIRM_SHUFFLES = 3000
# A case with more results than this leaves the engine's picks more orders than shuffles find:
# 6! orders are 720.
WIDE = 750


class TooLong(Exception):
    """The reference did not finish."""


def load(path: str, patched: tuple[str, ...] = ()) -> Any:
    """The reference, with its picks made by one generator that each run of it goes on with, and
    the departures of these names patched into it."""
    sys.path.append(str(Path(path).resolve().parent))
    spec = importlib.util.spec_from_file_location("mir_reference", path)
    mir = importlib.util.module_from_spec(spec)
    sys.modules["mir_reference"] = mir
    spec.loader.exec_module(mir)
    # Its `check` reads the schema, which is not copied, with a package that is not Python's. It
    # asks it what an open `any` takes, and every answer here is one its key takes.
    mir.check = lambda *args: []
    mir.random = types.SimpleNamespace(Random=lambda _: SHARED)

    # "Past `max_groups` the engine picks the groups that stay", and the rows that an `apply` with
    # a `max` runs: the reference takes the first or the last, and here a shuffle takes any.
    group, apply = mir.Run.node_group, mir.Run.node_apply

    def node_group(run: Any, node: dict, outer: Any) -> list:
        if "max_groups" not in node or not isinstance(run.pick_by, int):
            return group(run, node, outer)
        rows = group(run, {k: v for k, v in node.items() if k != "max_groups"}, outer)
        return run.in_turn(rows)[: run.limit(node["max_groups"])]

    def node_apply(run: Any, node: dict, outer: Any) -> list:
        if "max" not in node or not isinstance(run.pick_by, int):
            return apply(run, node, outer)
        rows, most = run.plan(node["input"], outer), run.limit(node["max"])
        if len(rows) > most and run.option(node["past"]) != "fail":
            rows = run.in_turn(rows)[:most]
        return apply(run, {**node, "input": {"node": "rows", "rows": rows}}, outer)

    # "Which of two such values `min`, `max` or `any` gives, the engine picks": the reference
    # gives the first of equal values, so for these two the rows come in the engine's turn.
    aggregate = mir.Run.aggregate

    def of_equal(
        run: Any, agg: dict, rows: list, outer: Any, turn: dict[int, int] | None = None
    ) -> Any:
        # Nor does it say which of equal values the nearest `percentile` is.
        nearest = agg["agg"] == "percentile" and run.option(agg["method"]) == "nearest"
        if agg["agg"] not in ("min", "max") and not nearest:
            return aggregate(run, agg, rows, outer, turn)
        # The values as a list with no order gives them, which is in the engine's turn, those of
        # one row's list too.
        listed = {"agg": "list", "order": []}
        listed.update((k, v) for k, v in agg.items() if k in ("name", "of", "where", "elements"))
        values = aggregate(run, listed, rows, outer, turn)
        if values is mir.MISSING or not values:
            return aggregate(run, agg, rows, outer, turn)
        if not nearest:
            return (min if agg["agg"] == "min" else max)(values, key=mir.key)
        times = (mir.Time, mir.Duration)
        numbers = [v if isinstance(v, times) else mir.number(v) for v in values]
        numbers = sorted((v for v in numbers if v is not mir.MISSING), key=mir.key)
        if not numbers:
            return aggregate(run, agg, rows, outer, turn)
        part = fractions.Fraction(agg["p"]) / 100
        return numbers[max(0, math.ceil(part * len(numbers)) - 1)]

    mir.Run.node_group, mir.Run.node_apply = node_group, node_apply
    mir.Run.aggregate = of_equal
    # Python 3.14 reads hour 24 as the next day, and earlier ones as no time, which is RFC 3339.
    instant = mir.instant
    mir.instant = lambda of: (
        mir.MISSING if isinstance(of, str) and of[11:13] == "24" else instant(of)
    )
    mir.Run.node_rows = lambda run, node, outer: node["rows"]
    for name in patched:
        departures.BY_NAME[name].patch(mir)
    # The same `evaluate`, but its results keep their types.
    inner = mir.evaluate.__wrapped__
    mir.typed_evaluate = mir.bounded(
        types.FunctionType(
            inner.__code__,
            {**mir.__dict__, "visible": visible(mir)},
            "evaluate",
            inner.__defaults__,
        )
    )
    return mir


def encoded(mir: Any, value: Any) -> Any:
    if value is mir.MISSING:
        return None
    if isinstance(value, (bool, str)):
        return value
    if isinstance(value, mir.Time):
        return {"$time": int(value)}
    if isinstance(value, mir.Duration):
        return {"$duration": int(value)}
    if isinstance(value, int):
        return value
    if isinstance(value, float):
        return {"$real": struct.pack(">d", value).hex()}
    if isinstance(value, list):
        return [encoded(mir, v) for v in value]
    if isinstance(value, dict):
        return {k: encoded(mir, v) for k, v in value.items()}
    return {"$ip": mir.shown_address(value)}


def visible(mir: Any) -> Callable:
    """A row without the module's own columns and missing values, typed."""

    def of(row: dict) -> dict:
        return {
            k: encoded(mir, mir.one_value(v))
            for k, v in sorted(row.items())
            if not mir.hidden(k) and mir.one_value(v) is not mir.MISSING
        }

    return of


def text(value: Any) -> str:
    return json.dumps(value, sort_keys=True)


def normal(result: dict) -> str:
    """A result as one text in which what has no order is sorted: rows, alerts, a payload's
    values and the lists named ``bag…``."""
    out = {}
    result = {part: renumbered(rows) for part, rows in result.items()}
    for part, rows in result.items():
        said = []
        for row in rows:
            columns = {}
            for name, value in row["columns"].items():
                value = flattened(value)
                unordered = part == "alerts" or name.rsplit(".", 1)[-1].startswith("bag")
                columns[name] = (
                    sorted(value, key=text) if isinstance(value, list) and unordered else value
                )
            said.append({**row, "columns": columns})
        out[part] = sorted(said, key=text)
    return text(out)


def flattened(value: Any) -> Any:
    """ "A list of one value is that value": so at any depth, since the text does not say
    whether an aggregate of lists of one value keeps them as lists."""
    if isinstance(value, list):
        return flattened(value[0]) if len(value) == 1 else [flattened(v) for v in value]
    return value


def renumbered(rows: list) -> list:
    """The rows with the numbers of partitioned sessions (columns ``sp…``) counted anew: "the
    engine picks which partition is counted first", so only which rows share one is compared."""
    named = sorted(
        {
            name
            for row in rows
            for name in row["columns"]
            if name.rsplit(".", 1)[-1].startswith("sp")
        }
    )
    for name in named:
        sessions: dict[str, list[str]] = {}
        for row in rows:
            if name in row["columns"]:
                rest = {k: v for k, v in row["columns"].items() if k.rsplit(".", 1)[-1][:2] != "sp"}
                sessions.setdefault(text(row["columns"][name]), []).append(
                    text([row.get("events"), rest])
                )
        ordered = sorted(sessions, key=lambda number: sorted(sessions[number]))
        new = {number: at for at, number in enumerate(ordered, 1)}
        rows = [
            {**row, "columns": {**row["columns"], name: new[text(row["columns"][name])]}}
            if name in row["columns"]
            else row
            for row in rows
        ]
    return rows


def run(mir: Any, case: dict, pick: Any) -> tuple[str, dict]:
    """One result of the reference."""
    SHARED.seed(pick if isinstance(pick, int) else 0)
    environment = {**case["environment"], "pick": pick}
    part = "alerts" if case["module"]["alert"] else "rows"
    try:
        result = mir.typed_evaluate(copy.deepcopy(case["module"]), case["trace"], environment)
    except mir.NoAnswer as why:
        out: dict = {"noanswer": str(why)}
        return text(out), out
    except mir.BadModule as why:
        # "`evaluate` MUST refuse it by name": the engine answers `Lacks::Pattern`.
        out = {"unread": ""} if " is not read: " in str(why) else {"crash": f"BadModule: {why}"}
        return text(out), out
    except departures.Lacks as why:
        out = {"lacks": str(why)}
        return text(out), out
    except TooLong:
        raise
    except Exception as why:  # a crash of the reference is a finding, not an end of the run
        out = {"crash": f"{type(why).__name__}: {why}"}
        return text(out), out
    out = {part: result[part]}
    return normal(out), out


def explore(mir: Any, case: dict, shuffles: int) -> list[dict]:
    """Every different result found."""
    found: dict[str, dict] = {}
    for pick in ["first", "last", *range(1, FIRST_SHUFFLES + 1)]:
        key, out = run(mir, case, pick)
        found.setdefault(key, out)
    if len(found) > 1:
        for pick in range(FIRST_SHUFFLES + 1, shuffles + 1):
            key, out = run(mir, case, pick)
            found.setdefault(key, out)
    return list(found.values())


def build(seed: int, number: int) -> dict:
    """The module, trace and environment of one case."""
    g = values.Gen(seed, number)
    rule = g.chance(0.4)
    when, stream = alerts.schedule(g) if rule else ({}, False)
    p = Plans(g, rule=rule, stream=stream)
    trace = values.trace(g)
    if rule and g.chance(0.5):
        # A rule with little in its plan: the alert level is the matter.
        main, table = p.plan(1, g.pick([0, 0, 1]))
    else:
        main, table = p.plan(3)
    p.plans["main"] = main
    module: dict[str, Any] = {
        "mir": "1.0",
        "language": "test",
        "profile": "test/1",
        "plans": p.plans,
        "alert": None,
    }
    if rule:
        module["alert"] = alerts.alert(p, table, when)
        trace["runs"] = alerts.runs(g)
    if p.once:
        module["once"] = p.once
    written = text(module)
    used = [name for name in terms.TOKENIZER if f'"{name}"' in written + text(g.environment)]
    if used:
        module["tokenizers"] = {name: terms.TOKENIZER[name] for name in used}
    if g.chance(0.03):
        module["context"] = ["index mapping"]
        module["bounds"] = [{"name": "bytes", "max": 1000, "reason": "generated", "at": [0, 1]}]
    # Fields that nothing names are mostly left out, so that results are short.
    if '"row"' not in written:
        unused = [
            name
            for name in values.FIELDS
            if f'"{name}"' not in written and f'"{name}.' not in written
        ]
        for name in unused:
            if g.chance(0.75):
                for event in trace["events"]:
                    event["fields"].pop(name, None)
    return {
        "name": f"s{seed}-{number}",
        "seed": seed,
        "case": number,
        "module": module,
        "trace": trace,
        "environment": g.environment,
    }


def bounded(seconds: int, run: Callable[[], Any], name: str) -> Any:
    """What *run* gives; ``None`` when it takes longer."""

    def stop(*_: object) -> None:
        raise TooLong

    alarm = getattr(signal, "SIGALRM", None)
    if alarm:
        signal.signal(alarm, stop)
        signal.alarm(seconds)
    try:
        return run()
    except TooLong:
        print(f"{name}: the reference takes too long", file=sys.stderr)  # noqa: T201
        return None
    finally:
        if alarm:
            signal.alarm(0)


def answered(mir: Any, case: dict, shuffles: int) -> dict | None:
    """A case with its outcomes; ``None`` when the reference takes too long."""
    found = bounded(5, lambda: explore(mir, case, shuffles), case["name"])
    return None if found is None else {**case, "outcomes": found}


def lines_of(path: str) -> list[dict]:
    with open(path, encoding="utf-8") as lines:
        return [json.loads(line) for line in lines]


def outcomes(references: References, path: str, shuffles: int) -> None:
    """Each case of *path* again, with the outcomes the reference gives it now, and for a case of
    a departure those it gives when so patched."""
    for case in lines_of(path):
        case.pop("outcomes", None)
        out = answered(references(), case, shuffles)
        if out and "departure" in case:
            out["departed"] = explore(references((case["departure"],)), case, shuffles)
        if out:
            write(out)


def write(case: dict) -> None:
    sys.stdout.write(json.dumps(case, separators=(",", ":")) + "\n")


class References:
    """The reference, as it is or patched, each loaded once."""

    def __init__(self, path: str) -> None:
        self.path = path
        self.loaded: dict[tuple[str, ...], Any] = {}

    def __call__(self, patched: tuple[str, ...] = ()) -> Any:
        if patched not in self.loaded:
            self.loaded[patched] = load(self.path, patched)
        return self.loaded[patched]


def gives(outcome: dict, got: dict) -> bool:
    """Whether the engine's result is this one of the reference, as ``tests/differential.rs``
    asks."""
    lacks = got.get("lacks")
    if "noanswer" in outcome:
        return lacks is not None and lacks.startswith(("box", "reference"))
    if "unread" in outcome:
        return lacks is not None and lacks.startswith("pattern")
    if "lacks" in outcome:
        return outcome["lacks"] == lacks
    if "crash" in outcome or lacks is not None:
        return False
    return normal(outcome) == normal(got)


def key_of(outcome: dict) -> str:
    return normal(outcome) if "rows" in outcome or "alerts" in outcome else text(outcome)


def patched_search(
    mir: Any, case: dict, wanted: Callable[[dict], bool], many: bool
) -> tuple[bool, list]:
    """Whether a patched reference gives a wanted result of a case, and the results of it that
    the reference's own do not have. It is shuffled further where it gives several, or where
    the reference itself is known to (*many*)."""
    own = {key_of(o) for o in case["outcomes"]}
    found: dict[str, dict] = {}
    picks = ["first", "last", *range(1, FIRST_SHUFFLES + 1)]
    for pick in picks:
        key, out = run(mir, case, pick)
        if wanted(out):
            return True, []
        found.setdefault(key, out)
    if many or len(found) > 1:
        for pick in range(FIRST_SHUFFLES + 1, SHUFFLES + 1):
            key, out = run(mir, case, pick)
            if wanted(out):
                return True, []
            found.setdefault(key, out)
    return False, [out for key, out in found.items() if key not in own]


def patched(
    references: References, case: dict, wanted: Callable[[dict], bool], many: bool = False
) -> Any:
    """The departures, one or two, that give a wanted result of a case, and every other result
    that one or two of them give: ``(names, None)`` or ``(None, outcomes)``."""
    others: list[dict] = []
    touching: list[str] = []
    every = [d.name for d in departures.DEPARTURES]
    for name in every:
        hit, new = patched_search(references((name,)), case, wanted, many)
        if hit:
            return (name,), None
        if new:
            touching.append(name)
            others += new
    # A pair is looked for only where one of the two touches the case on its own, or where
    # the reference refuses the module up front, which hides every other rule.
    reached = "refuses-a-pattern-only-when-reached"
    if reached not in touching and all("unread" in o for o in case["outcomes"]):
        touching.append(reached)
    tried: set[tuple[str, ...]] = set()
    for one in touching:
        for two in every:
            pair = tuple(sorted((one, two)))
            if one == two or pair in tried:
                continue
            tried.add(pair)
            hit, new = patched_search(references(pair), case, wanted, many)
            if hit:
                return pair, None
            others += new
    # One result of many, under a departure that touches the case: it is shuffled for longer.
    for name in touching if many else ():
        mir = references((name,))
        for pick in range(SHUFFLES + 1, DEPARTED_SHUFFLES + 1):
            if wanted(run(mir, case, pick)[1]):
                return (name,), None
    return None, others


def shuffled(mir: Any, case: dict, got: dict) -> tuple[str, bool]:
    """``found`` when the reference gives the engine's result for some shuffle, ``wide`` when it
    gives so many results that it cannot be looked for, else ``real``; and whether it gives
    several."""
    wanted = None if "lacks" in got else normal(got)
    seen = set()
    for pick in range(1, CONFIRM_SHUFFLES + 1):
        result = run(mir, case, pick)[0]
        if result == wanted:
            return "found", True
        seen.add(result)
        if len(seen) > WIDE:
            return "wide", True
        # One result, whatever is picked: there is nothing to shuffle for.
        if pick == 200 and len(seen) == 1:
            break
    return "real", len(seen) > 1


def verdict_of(references: References, case: dict) -> str:
    """What the reference says of a result that its first runs did not give."""
    got = case["result"]

    def departed(many: bool) -> Any:
        search = lambda: patched(references, case, lambda o: gives(o, got), many)  # noqa: E731
        return (bounded(120, search, case["name"]) or (None, None))[0]

    # The reference itself first, with as many picks as a departure then has, so that a
    # departure is not credited with what some other pick gives.
    if patched_search(references(), case, lambda o: gives(o, got), False)[0]:
        return "found"
    # Then the departures, which take little where one of them is it.
    if by := departed(False):
        return f"departs {'+'.join(by)}"
    verdict, several = shuffled(references(), case, got)
    # A departure and a pick together.
    if verdict == "real" and several and (by := departed(True)):
        return f"departs {'+'.join(by)}"
    return verdict


def explain(references: References, path: str, stop: int) -> None:
    """For each line of *path*, a case and the engine's ``result``, one line: ``departs`` and the
    names of the departures that give the result, ``found``, ``wide`` or ``real``; up to the
    *stop*th that is real."""
    real = 0
    for case in lines_of(path):
        verdict = verdict_of(references, case)
        print(verdict, flush=True)  # noqa: T201
        real += verdict == "real"
        if real >= stop:
            break


def excuses(references: References, path: str) -> None:
    """For each line of *path*, a case with wrong ``results``: how many of them the departures
    give and the reference does not."""
    for case in lines_of(path):
        _, others = bounded(
            60, lambda case=case: patched(references, case, lambda o: False), case["name"]
        ) or (None, [])
        print(  # noqa: T201
            sum(
                any(gives(o, got) for o in others)
                and not any(gives(o, got) for o in case["outcomes"])
                for got in case["results"]
            )
        )


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--reference", required=True)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--cases", type=int, default=100)
    parser.add_argument("--from", dest="first", type=int, default=0, help="the first case's number")
    parser.add_argument("--shuffles", type=int, default=SHUFFLES)
    parser.add_argument("--outcomes", help="a file of cases to run the reference on again")
    parser.add_argument("--explain", help="a file of cases with the engine's result")
    parser.add_argument("--stop", type=int, default=20)
    parser.add_argument("--excuses", help="a file of cases with wrong results")
    parser.add_argument("--effects", help="a file of cases to say what each option of does")
    parser.add_argument("--departures", action="store_true", help="each departure and its cap")
    args = parser.parse_args()
    if args.departures:
        for departure in departures.DEPARTURES:
            print(departure.name, departure.cap)  # noqa: T201
        return 0
    terms.index_kinds()
    references = References(args.reference)
    if args.explain:
        explain(references, args.explain, args.stop)
    elif args.excuses:
        excuses(references, args.excuses)
    elif args.effects:
        cases, looked = list(lines_of(args.effects)), effects.Looked()
        # The shortest first, so that the case kept for a name is a small one.
        for case in sorted(cases, key=lambda c: len(text(c["module"]))):
            found = bounded(
                20, lambda case=case: effects.of(references(), run, case, looked), case["name"]
            )
            case["effects"] = found or []
        for case in cases:
            write(case)
    elif args.outcomes:
        outcomes(references, args.outcomes, args.shuffles)
    else:
        mir = references()
        for number in range(args.first, args.first + args.cases):
            case = answered(mir, build(args.seed, number), args.shuffles)
            if case:
                write(case)
    return 0


if __name__ == "__main__":
    sys.exit(main())
