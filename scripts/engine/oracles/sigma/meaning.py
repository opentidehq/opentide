#!/usr/bin/env python3
"""Sigma: what our lowering of a rule means, against what pySigma's backends write for it.

For every rule of SigmaHQ/sigma (the commit oracle.py pins), two comparisons:

1. **The same logs.** The module of the rule (opentide-lower's `sigma`) and the module of the query
   that a pySigma backend with no processing pipeline writes for it (lowered as EQL or ES|QL, both
   measured on Elasticsearch) run on logs made from the rule (logs.py), on the specification's
   reference evaluator. They have to find the same events with some choice of the open values of
   the Sigma profile. A difference has a cause in meaning.toml, shown by repairing it (repairs.py).
2. **The values alone**, with no backend: pySigma's parsed rule, after its modifiers, has the values
   that our module tests for (values.py), on SigmaHQ's rules and on random ones.

It compares two readings of Sigma: evidence about pySigma, not a measurement on a vendor's engine.
A rule that a backend refuses, or whose module has a box on either side, is counted and not run.
pySigma and its backends are LGPL-2.1: test tools, installed in CI, never shipped.

Usage:
    pip install 'pysigma>=2.5,<2.6' pysigma-backend-elasticsearch==2.3.0
    python3 scripts/engine/oracles/sigma/meaning.py --sigma <SigmaHQ/sigma checkout>
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import importlib.util
import itertools
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[4]
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "scripts/ci"))

import repairs  # noqa: E402
from compared import compared  # noqa: E402
from logs import events  # noqa: E402
from oracle import check_pins  # noqa: E402
from sigma.backends.elasticsearch import ESQLBackend  # noqa: E402
from sigma.backends.elasticsearch.elasticsearch_eql import EqlBackend  # noqa: E402
from sigma.collection import SigmaCollection  # noqa: E402
from values import BOXED, differ, random_rules  # noqa: E402

REFERENCE = ROOT / "crates/testdata/conformance/specifications-mir/scripts/mir_reference.py"
#: The random rules whose values are compared, beside SigmaHQ's.
RANDOM = 1500
BACKENDS = {"eql": EqlBackend, "esql": ESQLBackend}


def reference():
    # It reads `mir_regex.py` beside it.
    sys.path.append(str(REFERENCE.parent))
    # Its matcher calls itself for each repetition, and a rule asks for `.{1000,}`.
    sys.setrecursionlimit(20_000)
    spec = importlib.util.spec_from_file_location("mir_reference", REFERENCE)
    module = importlib.util.module_from_spec(spec)
    sys.modules["mir_reference"] = module
    spec.loader.exec_module(module)
    # What an answer to an `any` may be it asks the schema, with a package that is not Python's.
    module.refuse_answers = lambda *_: None
    return module


def convert(path: str) -> dict:
    """The rule's text, pySigma's queries for it and the logs to run them on."""
    text = pathlib.Path(path).read_text(encoding="utf-8")
    out: dict = {"path": path, "source": text, "queries": {}, "refused": {}}
    try:
        collection = SigmaCollection.from_yaml(text)
        conditions = [
            c.parsed for rule in collection.rules for c in rule.detection.parsed_condition
        ]
    except Exception as error:
        out["skipped"] = f"{type(error).__name__}: {error}"
        return out
    # Outside the `try`: a fault of logs.py ends the run, and is not a rule that pySigma refuses.
    out["events"] = events(conditions)
    for name, backend in BACKENDS.items():
        try:
            out["queries"][name] = [
                query.replace(" metadata _id, _index, _version", "")
                for query in backend().convert(SigmaCollection.from_yaml(text))
            ]
        except Exception as error:
            out["refused"][name] = type(error).__name__
    return out


def build() -> pathlib.Path:
    """opentide-lower's `lower` example, where cargo says it is."""
    command = [
        "cargo",
        "build",
        "--locked",
        "-p",
        "opentide-lower",
        "--example",
        "lower",
        "--message-format=json",
    ]
    ran = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True, check=True)
    for line in ran.stdout.splitlines():
        message = json.loads(line)
        if (
            message.get("reason") == "compiler-artifact"
            and message["target"]["name"] == "lower"
            and message["executable"]
        ):
            return pathlib.Path(message["executable"])
    sys.exit("cargo built no `lower` example")


def prepare(
    rules: list[dict], modules: dict, listed: dict
) -> tuple[list[dict], collections.Counter, list[str]]:
    """The rules to run, the count of those that are not and why, and what is wrong already."""
    mir = reference()
    jobs, stats, wrong = [], collections.Counter(), []
    for n, rule in enumerate(rules):
        if "skipped" in rule:
            stats["not run: pySigma does not load"] += 1
            continue
        for name, kind in rule["refused"].items():
            stats[f"not run: {name} backend refuses ({kind})"] += 1
        ours = modules[n, "sigma", ""][0]
        if "refused" in ours:
            wrong.append(f"{rule['path']}: pySigma loads it and we refuse it: {ours['refused']}")
            continue
        if boxes(mir, ours["module"]):
            stats[
                "not run: our module has a box: " + ", ".join(sorted(boxes(mir, ours["module"])))
            ] += 1
            continue
        theirs = {}
        for name in rule["queries"]:
            answers = modules[n, name, ""]
            refused = [a["refused"] for a in answers if "refused" in a]
            if refused:
                wrong.append(f"{rule['path']} ({name}): we refuse pySigma's query: {refused[0]}")
            elif any(boxes(mir, a["module"]) for a in answers):
                stats[f"not run: a box in the {name} query's module"] += 1
            else:
                theirs[name] = {
                    repair: [a["module"] for a in modules[n, name, repair]]
                    for repair in ("", *listed.get(name, []))
                    if (n, name, repair) in modules
                }
        if theirs:
            jobs.append(
                {
                    "path": rule["path"],
                    "ours": ours["module"],
                    "theirs": theirs,
                    "events": rule["events"],
                    "listed": listed,
                }
            )
    return jobs, stats, wrong


def values_of(job: tuple) -> dict:
    """The values of a rule against pySigma's, with no backend."""
    name, text, module = job
    try:
        rules = SigmaCollection.from_yaml(text).rules
        if len(rules) != 1 or rules[0].errors:
            return {"path": name, "kind": "pySigma does not load"}
    except Exception as error:
        return {"path": name, "kind": "pySigma does not load", "says": str(error)}
    # A fault of the comparison itself is no rule that pySigma refuses: it ends the run.
    found = differ(rules[0], module)
    if found is None:
        return {"path": name, "kind": "agrees"}
    if found == BOXED:
        return {"path": name, "kind": "not compared: our module has a box"}
    return {
        "path": name,
        "kind": "differs",
        "theirs_only": found[0],
        "ours_only": found[1],
        "rule": text,
    }


def lower(binary: pathlib.Path, requests: list[dict]) -> list[dict]:
    given = "".join(json.dumps(r) + "\n" for r in requests)
    ran = subprocess.run([str(binary)], input=given, capture_output=True, text=True, check=True)
    return [json.loads(line) for line in ran.stdout.splitlines()]


def one_source(mir, module: dict) -> None:
    """Both sides read the same events, whatever their logs are called."""
    for node in mir.nodes(module):
        if node.get("node") == "source":
            node.pop("names", None)
            node["name"] = "events"


def boxes(mir, module: dict) -> set[str]:
    return {
        part["box"] for part in mir.nodes(module) if "box" in part and part["box"] != "_version"
    }


def trace_of(rule_events: list[dict]) -> dict:
    return {
        "now": "2026-01-02T00:00:00Z",
        "events": [
            {
                "id": str(n),
                "source": "events",
                "time": f"2026-01-01T00:{n // 60:02}:{n % 60:02}Z",
                "fields": fields,
            }
            for n, fields in enumerate(rule_events)
        ],
    }


def found(mir, module: dict, trace: dict, environment: dict) -> frozenset:
    result = mir.evaluate(module, trace, environment)
    if result.get("stopped"):
        raise RuntimeError(result["stopped"])
    return frozenset(event for row in result["rows"] for event in row["events"])


def readings(mir, modules: list[dict], trace: dict):
    """What the queries of one backend find, with each choice of their open values."""
    for given in itertools.product(*(list(mir.environments(m)) for m in modules)):
        yield frozenset().union(
            *(found(mir, m, trace, g) for m, g in zip(modules, given, strict=True))
        )


class Ours:
    """What our module finds with each choice of its open values, found once."""

    def __init__(self, mir, module: dict, trace: dict) -> None:
        self.mir, self.module, self.trace = mir, module, trace
        self.found: list[tuple[dict, frozenset]] = []
        self.environments = mir.environments(module)

    def all(self):
        yield from self.found
        for given in self.environments:
            entry = (given["open"], found(self.mir, self.module, self.trace, given))
            self.found.append(entry)
            yield entry


MIR = None


def closest(ours: Ours, theirs: set) -> tuple:
    """The choice of our open values nearest to what the queries find, and both sets of events."""
    best = None
    for choice, result in ours.all():
        other = min(theirs, key=lambda other: len(result ^ other))
        if best is None or len(result ^ other) < len(best[1] ^ best[2]):
            best = (choice, result, other)
        if result == other:
            break
    return best


def compare(job: dict) -> dict:
    """One rule's module against those of each backend's queries, on the rule's events."""
    global MIR
    mir = MIR = MIR or reference()
    one_source(mir, job["ours"])
    ours = Ours(mir, job["ours"], trace_of(job["events"]))
    out: dict = {"path": job["path"], "backends": {}}
    for name, variants in job["theirs"].items():
        for modules in variants.values():
            for module in modules:
                one_source(mir, module)
        try:
            out["backends"][name] = judge(mir, job, ours, name, variants)
        except (
            mir.NoAnswer,
            mir.BadModule,
            RuntimeError,
            KeyError,
            TypeError,
            ValueError,
        ) as error:
            out["backends"][name] = {"error": f"{type(error).__name__}: {error}"}
    return out


def judge(mir, job: dict, ours: Ours, name: str, variants: dict) -> dict:
    """One backend's queries against the rule, with the fewest repairs that make them agree."""

    def ask(used: tuple) -> tuple:
        modules = variants[next((r for r in used if r != repairs.EVENTS), "")]
        events = job["events"]
        if repairs.EVENTS in used:
            tests = [
                (
                    part["test"]["field"],
                    [v["const"] for v in part.get("values", []) if "const" in v],
                )
                for module in modules
                for part in mir.nodes(module)
                if "test" in part and "field" in part["test"]
            ]
            events = repairs.typed(repairs.types_of(tests), events)
        return closest(ours, set(readings(mir, modules, trace_of(events))))

    choice, result, other = ask(())
    used: tuple = ()
    if result != other:
        # At most one repair of the query's text, with or without that of the events.
        texts = [(r,) for r in variants if r]
        events = [(repairs.EVENTS,)] if repairs.EVENTS in job["listed"].get(name, []) else []
        for attempt in [*events, *texts, *(e + t for e in events for t in texts)]:
            again = ask(attempt)
            if again[1] == again[2]:
                used, (choice, result, other) = attempt, again
                break
    got: dict = {"choice": choice, "found": len(result | other), "repairs": list(used)}
    if result != other:
        got["ours_only"] = [job["events"][int(n)] for n in sorted(result - other, key=int)]
        got["theirs_only"] = [job["events"][int(n)] for n in sorted(other - result, key=int)]
    return got


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").partition("\n")[0])
    parser.add_argument(
        "--sigma", type=pathlib.Path, required=True, help="a checkout of SigmaHQ/sigma"
    )
    parser.add_argument(
        "--lower", type=pathlib.Path, help="opentide-lower's `lower` example, built when left out"
    )
    parser.add_argument("--report", type=pathlib.Path)
    parser.add_argument(
        "--every", type=int, default=1, help="each n-th rule, while working on it: no minimums"
    )
    args = parser.parse_args()
    check_pins(args.sigma)
    listed = repairs.read_list(HERE / "meaning.toml")
    binary = args.lower or build()
    paths = sorted(args.sigma.glob("rules*/**/*.yml"))[:: args.every]
    with concurrent.futures.ProcessPoolExecutor() as pool:
        rules = list(pool.map(convert, map(str, paths), chunksize=8))
        generated = random_rules(RANDOM)
        requests = [
            {"id": [n, "random", ""], "language": "sigma", "source": text}
            for n, text in enumerate(generated)
        ]
        for n, rule in enumerate(rules):
            requests.append({"id": [n, "sigma", ""], "language": "sigma", "source": rule["source"]})
            for name, queries in rule["queries"].items():
                requests += [{"id": [n, name, ""], "language": name, "source": q} for q in queries]
                for repair in listed.get(name, []):
                    edit = repairs.QUERIES.get(repair)
                    if edit and [edit(q) for q in queries] != queries:
                        requests += [
                            {"id": [n, name, repair], "language": name, "source": edit(q)}
                            for q in queries
                        ]
        modules: dict = collections.defaultdict(list)
        for answer in lower(binary, requests):
            modules[tuple(answer["id"])].append(answer)
        jobs, stats, wrong = prepare(rules, modules, listed)
        results = list(pool.map(compare, jobs, chunksize=4))
        texts = [
            (str(p), rule["source"], modules[n, "sigma", ""][0])
            for n, (p, rule) in enumerate(zip(paths, rules, strict=True))
        ]
        texts += [
            (f"random:{n}", text, modules[n, "random", ""][0]) for n, text in enumerate(generated)
        ]
        wrong += [
            f"{name}: we refuse it: {a['refused']}"
            for name, _, a in texts
            if name.startswith("random:") and "refused" in a
        ]
        read = list(
            pool.map(
                values_of, [(p, t, a["module"]) for p, t, a in texts if "module" in a], chunksize=16
            )
        )

    used: set[tuple[str, str]] = set()
    for result in results:
        for name, got in result["backends"].items():
            if "error" in got:
                wrong.append(f"{result['path']} ({name}): {got['error']}")
                continue
            used.update((name, repair) for repair in got["repairs"])
            stats[f"logs: {name} compared"] += 1
            stats[f"logs: {name} compared, and found an event"] += bool(got["found"])
            if "ours_only" in got:
                stats[f"logs: {name} unexplained"] += 1
                sides = " ".join(
                    f"{side} {json.dumps(got[side][0])}"
                    for side in ("ours_only", "theirs_only")
                    if got[side]
                )
                wrong.append(f"{result['path']} ({name}): {sides}")
            elif got["repairs"]:
                stats[f"logs: {name} explained by {'+'.join(got['repairs'])}"] += 1
            else:
                stats[f"logs: {name} agrees"] += 1
    for one in read:
        stats[f"values: {one['kind']}"] += 1
        if one["kind"] == "differs":
            wrong.append(
                f"{one['path']}: values: pySigma's alone {one['theirs_only']}, "
                f"ours alone {one['ours_only']}: {one['rule'][:600]}"
            )

    for key, count in sorted(stats.items()):
        print(f"{count:6}  {key}")
    if args.report:
        args.report.write_text(json.dumps({"stats": stats, "wrong": wrong}), encoding="utf-8")
    for line in wrong:
        print("::error::" + line.replace("\n", "\\n"))
    if args.every == 1:
        wrong += [
            f"meaning.toml: {entry} explains nothing" for entry in repairs.unused(listed, used)
        ]
        for entry in repairs.unused(listed, used):
            print(f"::error::meaning.toml: {entry} explains nothing")
        eql = stats["logs: eql compared"], stats["logs: eql compared, and found an event"]
        esql = stats["logs: esql compared"], stats["logs: esql compared, and found an event"]
        compared("oracle.sigma.meaning.eql", eql[0])
        compared("oracle.sigma.meaning.eql.found", eql[1])
        compared("oracle.sigma.meaning.esql", esql[0])
        compared("oracle.sigma.meaning.esql.found", esql[1])
        compared("oracle.sigma.meaning.values", stats["values: agrees"])
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
