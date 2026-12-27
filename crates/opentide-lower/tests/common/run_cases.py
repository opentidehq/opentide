"""Runs lowered cases on the specification's reference evaluator.

    python3 -I run_cases.py mir_reference.py < cases.json

Reads a list of `{"name", "module", "trace", "environment", "ids" or "rows", "any_order"}` and prints one line for
each case whose module does not give what the case says, with every choice of the open values that
the case does not answer. Prints `ran <n>` last, so that a run that stopped early is not taken for one that
found nothing. The same cases run on `opentide_mir::evaluate` (`evaluate.rs`). This goes when no case needs it.

It does not call the reference's own `check`, which needs a package that is not Python's: `opentide-mir`
has checked each module by then, and is proved to accept only a well-formed one.
"""

import importlib.util
import json
import math
import pathlib
import sys


def load(path):
    # `-I` leaves its directory out, and it reads `mir_regex.py` beside it.
    sys.path.append(str(pathlib.Path(path).resolve().parent))
    spec = importlib.util.spec_from_file_location("mir_reference", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules["mir_reference"] = module
    spec.loader.exec_module(module)
    # What an answer to an `any` may be it asks the schema, with a package that is not Python's.
    module.refuse_answers = lambda *_: None
    return module


def key(value):
    return json.dumps(value, sort_keys=True)


def without_order(rows, names):
    """The rows with the lists of these columns sorted: their vendor promises no order."""
    return [{name: sorted(v, key=key) if name in names and isinstance(v, list) else v for name, v in row.items()} for row in rows]


def number(value):
    """A number of a case as a module holds it: a whole one that no `int` holds is a `real`, and a key
    of a group shows a whole `real` as the `int`."""
    if isinstance(value, dict):
        return {name: number(v) for name, v in value.items()}
    if isinstance(value, list):
        return [number(v) for v in value]
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return value
    fits = -(2**63) <= value < 2**63
    return int(value) if fits and value == int(value) else float(value)


def alike(gives, says, close):
    """Whether a value is the one that the case says. A case may write `5.0` where the module gives `5`,
    and not the other way round. `close` lets the last digits of a fraction differ."""
    if isinstance(gives, dict) and isinstance(says, dict):
        return gives.keys() == says.keys() and all(alike(gives[name], says[name], close) for name in gives)
    if isinstance(gives, list) and isinstance(says, list):
        return len(gives) == len(says) and all(alike(*pair, close) for pair in zip(gives, says))
    if key(gives) == key(says):
        return True
    if isinstance(gives, float) and isinstance(says, int) and says == number(says):
        return False
    gives, says = number(gives), number(says)
    if close and {type(gives), type(says)} <= {int, float}:
        return math.isclose(gives, says, rel_tol=1e-15)
    return key(gives) == key(says)


def as_shown(mir, environment):
    """An environment whose boxes are asked of texts: the reference shows an address or a time as its text, and the proved evaluator keeps its type."""
    boxes = {
        name: {**box, "cases": [{**one, "args": mir.shown(mir.read(one["args"]))} for one in box["cases"]]} if "cases" in box else box
        for name, box in environment.get("boxes", {}).items()
    }
    return {**environment, "boxes": boxes} if boxes else environment


def wrong(mir, case):
    module, trace, environment = case["module"], case["trace"], as_shown(mir, case["environment"])
    # The reference gives the double nearest to the exact value of these. A case holds what its vendor's
    # library gives, which may be a few of the last digits away.
    rounded = mir.TRIGONOMETRY | {"sqrt", "log", "exp", "pow"}
    close = any(part.get("call") in rounded or part.get("agg") == "stdev" for part in mir.nodes(module))
    unknown = set(environment) - {"references", "boxes", "open", "pick"}
    ids = {part["id"] for part in mir.nodes(module) if "open" in part and "id" in part}
    unknown |= set(environment.get("open", {})) - ids
    if unknown:
        yield f"its environment answers what nothing asks: {', '.join(sorted(unknown))}"
        return
    ran = 0
    for given in mir.environments(module, environment):
        ran += 1
        said = f"with {key(given['open'])}: " if given["open"] else ""
        try:
            result = mir.evaluate(module, trace, given)
        except mir.NoAnswer as lacks:
            yield f"{said}the evaluator has no answer for {lacks}"
            continue
        stopped = result.get("stopped")
        if case.get("stops"):
            if not stopped:
                yield f"{said}the run was to fail, and did not"
            continue
        if stopped:
            yield f"{said}the run stopped: {stopped}"
            continue
        if case.get("ids") is not None:
            gives, says = [sorted(row["events"]) for row in result["rows"]], [[one] for one in case["ids"]]
        else:
            gives, says = [row["columns"] for row in result["rows"]], case["rows"]
            names = case.get("any_order", [])
            idle = [name for name in names if not any(isinstance(row.get(name), list) for row in says)]
            if idle:
                yield f"it lets the order of {', '.join(idle)} go, where no row has a list"
            gives, says = without_order(gives, names), without_order(says, names)
        gives, says = (sorted(rows, key=lambda row: key(number(row))) for rows in (gives, says))
        if not alike(gives, says, close):
            yield f"{said}gives {key(gives)}, and the case says {key(says)}"
    if not ran:
        yield "it ran in no environment: an open value has no candidate, so the case has to answer it"


def main():
    mir = load(sys.argv[1])
    cases = json.load(sys.stdin)
    for case in cases:
        for problem in wrong(mir, case):
            print(f"{case['name']}: {problem}")
    print(f"ran {len(cases)}")


main()
