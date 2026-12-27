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
    return module


def key(value):
    return json.dumps(value, sort_keys=True)


def without_order(rows, names):
    """The rows with the lists of these columns sorted: their vendor promises no order."""
    return [{name: sorted(v, key=key) if name in names and isinstance(v, list) else v for name, v in row.items()} for row in rows]


def alike(gives, says):
    """Whether two values are the same but for the last digits of their fractions."""
    if isinstance(gives, dict) and isinstance(says, dict):
        return gives.keys() == says.keys() and all(alike(gives[name], says[name]) for name in gives)
    if isinstance(gives, list) and isinstance(says, list):
        return len(gives) == len(says) and all(map(alike, gives, says))
    if isinstance(gives, float) and isinstance(says, float):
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
    # Each system's C library rounds the last digit of these its own way. The cases hold what Linux
    # gives, which is compared digit for digit there.
    rounded = mir.TRIGONOMETRY | {"log", "pow"}
    by_library = sys.platform != "linux" and any(
        part.get("call") in rounded for part in mir.nodes(module)
    )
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
        gives, says = sorted(gives, key=key), sorted(says, key=key)
        if key(gives) != key(says) and not (by_library and alike(gives, says)):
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
