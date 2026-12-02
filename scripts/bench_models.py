"""Throughput of the Tide model classes (`opentide._native.models`): attribute access,
`model_validate`, `model_dump`, `repr`, equality, hashing and pickling, on three models read
from the tide corpus: `DetectionRule_v1_1` (a rule with a Sentinel block), `ObjectMetadata`
and `SentinelConfig` (a platform block).

    uv run python scripts/bench_models.py [--module opentide._native.models] [--json]

Each figure is the best of five runs of the operation in a loop, in nanoseconds per call.
ADR 0018 records the numbers the binding design was chosen on; the same script, run on the
extension before and after a change, gives the before/after figures of a pull request.
"""

# ruff: noqa: B023 -- each lambda is timed inside the iteration that binds it
from __future__ import annotations

import argparse
import copy
import importlib
import json
import pickle
import timeit
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
RULE = ROOT / "tests/fixtures/tide_corpus/current/objects/rules/rule-0001-sentinel-kql.yaml"


def documents() -> dict[str, dict]:
    """The three models' input, from the corpus's Sentinel rule (read as the loader reads it)."""
    text = RULE.read_text(encoding="utf-8")
    rule = json.loads(json.dumps(yaml.safe_load(text), default=str))
    rule["metadata"]["schema"] = "rule::1.1"
    rule["metadata"]["reviewed"] = "2026-02-01"
    rule["metadata"]["author"] = "A. Analyst"
    rule["metadata"]["contributors"] = ["B. Reviewer", "C. Hunter"]
    rule["metadata"]["organisation"] = {
        "uuid": "00000000-0000-4000-8000-000000000001",
        "name": "Org",
    }
    meta = dict(rule["metadata"])
    meta["schema"] = "rule::1.0"
    meta.pop("reviewed")
    return {
        "DetectionRule_v1_1": rule,
        "ObjectMetadata": meta,
        "SentinelConfig": rule["configurations"]["sentinel"],
    }


def best(statement, number: int) -> float:
    """Nanoseconds per call of `statement`, the best of five runs."""
    try:
        runs = timeit.repeat(statement, number=number, repeat=5)
    except Exception:  # an operation a class lacks (a prototype's) is reported as nan
        return float("nan")
    return min(runs) / number * 1e9


def measure(module_name: str) -> dict[str, dict[str, float]]:
    module = importlib.import_module(module_name)
    docs = documents()
    out: dict[str, dict[str, float]] = {}
    for name, doc in docs.items():
        cls = getattr(module, name)
        model = cls.model_validate(doc)
        other = cls.model_validate(doc)
        row: dict[str, float] = {}
        # Attribute access: a scalar, then a nested model (or the whole dict-like value).
        first = cls.__tide_fields__[0][0]
        row["getattr (scalar)"] = best(lambda: getattr(model, first), 200_000)
        nested = {
            "DetectionRule_v1_1": "metadata",
            "ObjectMetadata": "organisation",
            "SentinelConfig": "scheduling",
        }[name]
        row["getattr (nested model)"] = best(lambda: getattr(model, nested), 100_000)
        row["model_validate"] = best(lambda: cls.model_validate(doc), 2_000)
        row["model_dump"] = best(lambda: model.model_dump(), 2_000)
        row["model_dump(by_alias, exclude_none)"] = best(
            lambda: model.model_dump(by_alias=True, exclude_none=True), 2_000
        )
        row["repr"] = best(lambda: repr(model), 2_000)
        row["=="] = best(lambda: model == other, 20_000)
        row["hash"] = best(lambda: hash(model), 5_000)
        row["pickle round trip"] = best(lambda: pickle.loads(pickle.dumps(model)), 1_000)
        row["model_copy(update)"] = best(
            lambda: model.model_copy(update={first: getattr(model, first)}), 1_000
        )
        row["deepcopy"] = best(lambda: copy.deepcopy(model), 1_000)
        out[name] = row
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--module", default="opentide._native.models")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    figures = measure(args.module)
    if args.json:
        print(json.dumps(figures, indent=2))
        return
    operations = list(next(iter(figures.values())))
    width = max(len(op) for op in operations)
    print(f"{'ns per call':<{width}}  " + "  ".join(f"{name:>20}" for name in figures))
    for op in operations:
        print(f"{op:<{width}}  " + "  ".join(f"{figures[name][op]:>20,.0f}" for name in figures))


if __name__ == "__main__":
    main()
