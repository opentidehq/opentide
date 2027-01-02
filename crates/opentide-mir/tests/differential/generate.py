#!/usr/bin/env python3
"""Generates modules and traces, and runs the specification's reference evaluator on them.

    python3 -I generate.py --reference mir_reference.py --seed 1 --cases 1000 > cases.jsonl
    python3 -I generate.py --reference mir_reference.py --seed 1 --case 17
    python3 -I generate.py --reference mir_reference.py --outcomes cases.jsonl
    python3 -I generate.py --reference mir_reference.py --confirm suspects.jsonl

Standard library only. A seed and a case number give one case, byte for byte.

Each line is a case: ``module``, ``trace``, ``environment`` (every open value, reference and box
answered) and ``outcomes``, every result the reference gives in it. Where the engine may pick, one
run of the reference is one outcome of many: it is run with its first and last pick and with
shuffles, and ``tests/differential.rs`` wants each of the engine's results among them. A result that
is not found there goes back through ``--confirm``, which shuffles thousands of times before it
calls it a difference.

A result keeps what JSON would lose: ``{"$real": bits}``, ``{"$time": ns}``, ``{"$duration": ns}``
and ``{"$ip": text}``.
"""

from __future__ import annotations

import argparse
import copy
import importlib.util
import inspect
import json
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
import terms  # noqa: E402
import values  # noqa: E402
from plans import Plans  # noqa: E402

# `evaluate` refuses roots, logarithms and angles (`Lacks::Function`): flip when they land
# (opentidehq/opentide#5234), and generate the fixed set again.
REAL_FUNCTIONS = False

SHARED = random.Random()
FIRST_SHUFFLES = 6
SHUFFLES = 80
# A case with one result after the first runs rarely has another.
ONE_RESULT_SHUFFLES = 200
# A case with more results than this leaves the engine's picks more orders than shuffles find:
# 6! orders are 720.
WIDE = 750


class TooLong(Exception):
    """The reference did not finish."""


def load(path: str) -> Any:
    """The reference, with its picks made by one generator that each run of it goes on with."""
    sys.path.append(str(Path(path).resolve().parent))
    spec = importlib.util.spec_from_file_location("mir_reference", path)
    mir = importlib.util.module_from_spec(spec)
    sys.modules["mir_reference"] = mir
    spec.loader.exec_module(mir)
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

    mir.Run.node_group, mir.Run.node_apply = node_group, node_apply
    # Python 3.14 reads hour 24 as the next day, and earlier ones as no time, which is RFC 3339.
    instant = mir.instant
    mir.instant = lambda of: (
        mir.MISSING if isinstance(of, str) and of[11:13] == "24" else instant(of)
    )
    mir.Run.node_rows = lambda run, node, outer: node["rows"]
    # "An evaluator MUST refuse any other" answer than one of the values an `any` takes: the reference
    # asks the schema, with `jsonschema`. Every answer made here is one of them.
    mir.refuse_answers = lambda *_: None
    # The same `evaluate`, but its results keep their types.
    plain = inspect.unwrap(mir.evaluate)
    mir.typed_evaluate = mir.bounded(
        types.FunctionType(
            plain.__code__,
            {**mir.__dict__, "visible": visible(mir)},
            "evaluate",
            plain.__defaults__,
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
            if not mir.hidden(k) and v is not mir.MISSING
        }

    return of


def text(value: Any) -> str:
    return json.dumps(value, sort_keys=True)


def normal(result: dict) -> str:
    """A result as one text in which what has no order is sorted: rows, alerts, a payload's
    values and the lists named ``bag…``."""
    out = {}
    result = {
        part: renumbered(
            [{**row, "columns": {k: flattened(v) for k, v in row["columns"].items()}} for row in rows]
        )
        for part, rows in result.items()
    }
    for part, rows in result.items():
        said = []
        for row in rows:
            columns = {}
            for name, value in row["columns"].items():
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


def held(of: Any, pick: random.Random) -> None:
    """Some `field` terms of *of* made `held` ones, which name a column the same way. A generator
    of its own picks them, so that nothing else of a case depends on it."""
    if isinstance(of, list):
        for part in of:
            held(part, pick)
    elif isinstance(of, dict):
        if isinstance(of.get("field"), str) and pick.random() < 0.15:
            of["held"] = of.pop("field")
        for key, part in of.items():
            # What a constant holds is no part of a module.
            if key != "const":
                held(part, pick)


def build(seed: int, number: int, real_functions: bool) -> dict:
    """The module, trace and environment of one case."""
    g = values.Gen(seed, number, real_functions)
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
    # A term may stand in two places, and is changed once.
    module = json.loads(json.dumps(module))
    held(module, random.Random(f"held {seed} {number}"))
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


def answered(mir: Any, case: dict, shuffles: int) -> dict | None:
    """A case with its outcomes; ``None`` when the reference takes too long."""

    def stop(*_: object) -> None:
        raise TooLong

    alarm = getattr(signal, "SIGALRM", None)
    if alarm:
        signal.signal(alarm, stop)
        signal.alarm(5)
    try:
        return {**case, "outcomes": explore(mir, case, shuffles)}
    except TooLong:
        print(f"{case['name']}: the reference takes too long", file=sys.stderr)  # noqa: T201
        return None
    finally:
        if alarm:
            signal.alarm(0)


def outcomes(mir: Any, path: str, shuffles: int) -> None:
    """Each case of *path* again, with the outcomes the reference gives it now."""
    with open(path, encoding="utf-8") as lines:
        for line in lines:
            case = json.loads(line)
            case.pop("outcomes", None)
            out = answered(mir, case, shuffles)
            if out:
                write(out)


def write(case: dict) -> None:
    sys.stdout.write(json.dumps(case, separators=(",", ":")) + "\n")


def confirm(mir: Any, path: str, shuffles: int) -> None:
    """For each line of *path*, a case and the engine's ``result``: ``found`` and its name when the
    reference gives the result for some shuffle, ``wide`` and its name when it gives so many
    results that the engine's cannot be looked for."""
    with open(path, encoding="utf-8") as lines:
        for line in lines:
            case = json.loads(line)
            wanted = normal(case["result"])
            seen = set()
            several = len(case["outcomes"]) > 1
            for pick in range(1, (shuffles if several else ONE_RESULT_SHUFFLES) + 1):
                result = run(mir, case, pick)[0]
                if result == wanted:
                    print("found", case["name"])  # noqa: T201
                    break
                seen.add(result)
                if len(seen) > WIDE:
                    print("wide", case["name"])  # noqa: T201
                    break


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--reference", required=True)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--cases", type=int, default=100)
    parser.add_argument("--case", type=int, help="only the case with this number")
    parser.add_argument("--shuffles", type=int, default=SHUFFLES)
    parser.add_argument("--outcomes", help="a file of cases to run the reference on again")
    parser.add_argument("--confirm", help="a file of cases with the engine's result")
    args = parser.parse_args()
    terms.index_kinds(REAL_FUNCTIONS)
    mir = load(args.reference)
    if args.confirm:
        confirm(mir, args.confirm, args.shuffles)
        return 0
    if args.outcomes:
        outcomes(mir, args.outcomes, args.shuffles)
        return 0
    for number in range(args.cases) if args.case is None else [args.case]:
        case = answered(mir, build(args.seed, number, REAL_FUNCTIONS), args.shuffles)
        if case:
            write({**case, "real_functions": REAL_FUNCTIONS})
    return 0


if __name__ == "__main__":
    sys.exit(main())
