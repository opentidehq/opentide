"""A snapshot of what `opentide._native.models` does with every model fixture, for a before/after
differential across a change to the binding (#2498):

    .venv/bin/python scripts/models_differential.py > before.json   # on the base commit
    .venv/bin/python scripts/models_differential.py > after.json    # on the change
    diff before.json after.json                                      # empty

The input is every Tide object file under `tests/fixtures`, each platform block of each rule on
its own, and every case of the model crate's oracle tables
(`crates/opentide-schema/tests/oracle/{objects,platform,from_node}_cases.toml`). Each is read as the
SDK reads a document: `yaml.safe_load`, then `model_validate`. For a value that validates, the
snapshot holds the class, `model_dump` in the four combinations of `by_alias` and `exclude_none`,
`model_dump_json`, `repr`, `hash`, a pickle round trip, `model_copy`, every attribute by
`getattr`, the rule's properties; for one that does not, `errors()`, `error_count()`, `title` and
the text. The surface of every class (names, fields, identifiers, public attributes) comes first.
"""

from __future__ import annotations

import json
import pickle
import sys
import tomllib
from collections.abc import Callable
from pathlib import Path

import yaml

import opentide._native.models as models

ROOT = Path(__file__).resolve().parent.parent
ORACLE = ROOT / "crates/opentide-schema/tests/oracle"

CLASSES = {
    "rule::1.0": "DetectionRule",
    "rule::1.1": "DetectionRule_v1_1",
    "objective::1.0": "DetectionObjective",
    "threat::1.0": "ThreatVector",
}
BLOCKS = {
    "sentinel": "SentinelConfig",
    "microsoft_defender": "MicrosoftDefenderConfig",
    "splunk": "SplunkConfig",
    "sentinel_one": "SentinelOneConfig",
    "crowdstrike": "CrowdstrikeConfig",
    "harfanglab": "HarfangLabConfig",
    "carbon_black_cloud": "CarbonBlackConfig",
    "elastic": "ElasticConfig",
    "sysdig": "SysdigConfig",
    "bitdefender": "BitdefenderConfig",
    "graylog": "GraylogConfig",
    "exabeam": "ExabeamConfig",
    "google_secops": "GoogleSecopsConfig",
    "datadog": "DatadogConfig",
}
RULE_PROPERTIES = ("platform_statuses", "displayed_severity", "alert_severity")


def plain(value: object) -> object:
    """A value of the model as JSON-able data, models walked by their fields."""
    fields = getattr(type(value), "__tide_fields__", None)
    if fields is not None:
        return {
            "$class": type(value).__name__,
            **{attribute: plain(getattr(value, attribute)) for attribute, _ in fields},
        }
    if isinstance(value, dict):
        return {"$dict": [[plain(key), plain(item)] for key, item in value.items()]}
    if isinstance(value, (list, tuple)):
        return [plain(item) for item in value]
    return value


def surface() -> dict[str, object]:
    """Each class: its names, fields, identifiers and public attributes."""
    out: dict[str, object] = {}
    for name in sorted(dir(models)):
        cls = getattr(models, name)
        if not isinstance(cls, type):
            continue
        out[name] = {
            "module": cls.__module__,
            "qualname": cls.__qualname__,
            "fields": [list(pair) for pair in getattr(cls, "__tide_fields__", ())],
            "identifier": getattr(cls, "__schema_identifier__", None),
            "public": sorted(a for a in dir(cls) if not a.startswith("_")),
            "dunder": sorted(
                a
                for a in dir(cls)
                if a.startswith("__") and a not in dir(object) and a != "__tide_fields__"
            ),
            "frozen": _frozen(cls),
            "doc": cls.__doc__,
            "field_docs": {
                attribute: getattr(getattr(cls, attribute, None), "__doc__", None)
                for attribute, _ in getattr(cls, "__tide_fields__", ())
            },
        }
    return out


def _frozen(cls: type) -> bool | None:
    if not hasattr(cls, "__tide_fields__"):
        return None
    try:
        instance = next(iter(_SAMPLES.get(cls.__name__, [])), None)
    except Exception:
        return None
    if instance is None:
        return None
    attribute = cls.__tide_fields__[0][0]
    try:
        setattr(instance, attribute, getattr(instance, attribute))
    except AttributeError:
        return True
    return False


_SAMPLES: dict[str, list[object]] = {}


def attempt(operation: Callable[[], object]) -> object:
    """The operation's result, or the error it raised, as data."""
    try:
        return operation()
    except Exception as error:
        return {"raises": f"{type(error).__name__}: {error}"}


def snapshot(cls: type, document: object) -> dict[str, object]:
    """What `cls` does with `document`."""
    try:
        model = cls.model_validate(document)  # ty: ignore[unresolved-attribute]
    except models.ValidationError as error:
        return {
            "errors": error.errors(),  # ty: ignore[unresolved-attribute]
            "count": error.error_count(),  # ty: ignore[unresolved-attribute]
            "title": error.title,  # ty: ignore[unresolved-attribute]
            "text": str(error),
        }
    _SAMPLES.setdefault(cls.__name__, []).append(model)
    ops = {
        "class": lambda: type(model).__name__,
        "fields": lambda: plain(model),
        "dump": lambda: model.model_dump(),
        "dump_alias": lambda: model.model_dump(by_alias=True),
        "dump_none": lambda: model.model_dump(exclude_none=True),
        "dump_alias_none": lambda: model.model_dump(by_alias=True, exclude_none=True),
        "json": lambda: model.model_dump_json(by_alias=True, exclude_none=True),
        "json_indent": lambda: model.model_dump_json(indent=2),
        "repr": lambda: repr(model),
        "hash": lambda: hash(model),
        "round_trip": lambda: (
            model == cls.model_validate(model.model_dump(by_alias=True, exclude_none=True))
        ),
        "copy": lambda: model == model.model_copy(),
        "pickle": lambda: pickle.loads(pickle.dumps(model)) == model,
        "schema_keys": lambda: sorted(cls.model_json_schema()),
    }
    out: dict[str, object] = {name: attempt(op) for name, op in ops.items()}
    for name in RULE_PROPERTIES:
        if hasattr(model, name):
            out[name] = plain(getattr(model, name))
    if hasattr(model, "platform_configs"):
        try:
            out["platform_configs"] = plain(model.platform_configs())
        except ValueError as error:
            out["platform_configs"] = f"ValueError: {error}"
    for attribute, serialised in cls.__tide_fields__:  # ty: ignore[unresolved-attribute]
        if serialised != attribute and serialised == "schema":
            out["schema_alias"] = getattr(model, "schema")  # noqa: B009
    return out


def documents() -> list[tuple[str, object]]:
    """Every document of the differential, with the source it came from."""
    found: list[tuple[str, object]] = []
    for path in sorted((ROOT / "tests/fixtures").rglob("*.yaml")):
        found.append((str(path.relative_to(ROOT)), path.read_text(encoding="utf-8")))
    for table in ("objects_cases", "platform_cases", "from_node_cases"):
        cases = tomllib.loads((ORACLE / f"{table}.toml").read_text(encoding="utf-8"))
        for case in cases.get("case", []):
            if "yaml" in case:
                found.append((f"{table}:{case['id']}", case["yaml"]))
    return found


def run() -> dict[str, object]:
    results: dict[str, object] = {"surface": None, "documents": {}}
    out: dict[str, object] = {}
    for source, text in documents():
        try:
            loaded = yaml.safe_load(text)
        except (yaml.YAMLError, ValueError):
            continue
        if not isinstance(loaded, dict):
            continue
        metadata = loaded.get("metadata")
        schema = metadata.get("schema") if isinstance(metadata, dict) else None
        cls_name = CLASSES.get(schema) if isinstance(schema, str) else None
        if cls_name is None:
            continue
        out[source] = snapshot(getattr(models, cls_name), loaded)
        configurations = loaded.get("configurations")
        if isinstance(configurations, dict):
            for key, block in configurations.items():
                block_class = BLOCKS.get(key)
                if block_class is not None and block is not None:
                    out[f"{source}#{key}"] = snapshot(getattr(models, block_class), block)
    results["documents"] = out
    results["surface"] = surface()
    return results


def main() -> None:
    json.dump(run(), sys.stdout, indent=1, sort_keys=True, default=repr, ensure_ascii=False)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main()
