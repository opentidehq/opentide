#!/usr/bin/env python3
"""Generate data/catalogs/kql/asim/asim.toml from an Azure/Azure-Sentinel checkout.

Microsoft Sentinel's Advanced Security Information Model (ASIM) normalizes
sources to schemas (Network Session, DNS, Authentication, ...). Two files in
Azure-Sentinel (MIT) describe it in machine-readable form:

- ASIM/dev/ASimTester/ASimTester.csv: every schema field with its type,
  class (Mandatory, Recommended, Optional, Conditional, Alias) and, for a field
  whose logical type is `Enumerated`, the values the schema allows
  (`ListOfValues`, `|`-separated). Rows of the `Common` schema are the common
  fields every schema has; a schema's own row of a field replaces the common
  one whole, values included, as ASimSchemaTester does.
  A list of one value is kept only for `EventSchema` and `EventType` (a schema
  with one event type is legitimate); elsewhere it is a CSV artefact, the one
  example value of a column the schema leaves open, and is dropped. Today that
  drops `AlertEvent.RegistryValueType` (`Reg_Expand_Sz`) and
  `AuditEvent.ValueType` (`Other`): a query that tests either against another
  value is not wrong. Any new such column is dropped the same way.
- Parsers/ASim*/Parsers/*.yaml: every ASIM parser: its workspace name
  (`ASimNetworkSession`, `imNetworkSession`, `vimNetworkSessionAzureFirewall`),
  its built-in name (`_ASim_NetworkSession`, `_Im_NetworkSession`,
  `_Im_NetworkSession_AzureFirewall`), the schema it normalizes to, its
  filtering parameters (`starttime`, `srcipaddr_has_any_prefix`, ...) and
  the source parsers a unifying parser calls.

The catalog keeps the facts: names, types, classes, enumerated values,
parameters with their type and default, and each schema's documentation link from its parser. Each
column is a `[[schemas.columns]]` sub-table, one key per line.

The columns carry no description: the checkout has no machine-readable one.
ASimTester.csv has none, and the field descriptions live only in the schema
articles' prose tables on Microsoft Learn (MicrosoftDocs/azure-docs, outside
Azure-Sentinel). Hover names a column's schema and class and links the
schema's documentation.

Usage (a sparse checkout is enough):
    git clone --depth 1 --filter=blob:none --sparse https://github.com/Azure/Azure-Sentinel.git
    git -C Azure-Sentinel sparse-checkout set --no-cone \\
        /ASIM/dev/ASimTester/ '/Parsers/ASim*/' /LICENSE
    python scripts/engine/sync_asim_schemas.py --sentinel Azure-Sentinel
    python scripts/engine/sync_asim_schemas.py --sentinel Azure-Sentinel --check
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/catalogs/kql/asim/asim.toml"
TESTER = Path("ASIM/dev/ASimTester/ASimTester.csv")
TYPES = {
    "string": "string",
    "datetime": "datetime",
    "int": "int",
    "long": "long",
    "real": "real",
    "double": "real",
    "bool": "bool",
    "boolean": "bool",
    "dynamic": "dynamic",
    "guid": "guid",
    "timespan": "timespan",
}
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
# The `Common` rows of a field every schema describes by the same placeholder.
PLACEHOLDER = "Placeholder"
# The only columns whose list of one value is a real enumeration.
SINGLE_VALUE_ENUMS = frozenset({"EventSchema", "EventType"})


def enumerated_values(row: dict[str, str]) -> list[str]:
    """The values ASimTester allows a column: only an `Enumerated` logical type has them."""
    if row["LogicalType"].strip() != "Enumerated":
        return []
    values: list[str] = []
    for token in row["ListOfValues"].split("|"):
        token = token.strip()
        if token and token != PLACEHOLDER and token not in values:
            values.append(token)
    if len(values) == 1 and row["ColumnName"].strip() not in SINGLE_VALUE_ENUMS:
        return []
    return values


def kusto_type(raw: str, where: str) -> str:
    kind = raw.strip().lower()
    if kind not in TYPES:
        raise SystemExit(f"{where}: unknown type {raw!r}")
    return TYPES[kind]


def read_schemas(sentinel: Path) -> dict[str, dict]:
    rows: dict[str, dict[str, dict[str, str]]] = {}
    common: dict[str, dict[str, str]] = {}
    with (sentinel / TESTER).open(encoding="utf-8-sig", newline="") as handle:
        for row in csv.DictReader(handle):
            column = row["ColumnName"].strip()
            schema = row["Schema"].strip()
            if not NAME.fullmatch(column) or not schema:
                continue
            entry = {
                "name": column,
                "type": kusto_type(row["ColumnType"], f"{schema}.{column}"),
                "class": row["Class"].strip(),
            }
            values = enumerated_values(row)
            if values:
                entry["values"] = values
            target = common if schema == "Common" else rows.setdefault(schema, {})
            target[column] = entry
    schemas = {}
    for schema, columns in rows.items():
        merged = {**common, **columns}
        schemas[schema] = {"columns": sorted(merged.values(), key=lambda c: c["name"].lower())}
    return schemas


def read_parsers(sentinel: Path, schemas: dict[str, dict]) -> list[dict]:
    parsers: dict[str, dict] = {}

    def add(name: str, schema: str, params: list[dict], unifying: bool) -> None:
        name = name.strip()
        if not NAME.fullmatch(name):
            return
        current = parsers.get(name)
        if current is None or (params and not current["params"]):
            parsers[name] = {
                "name": name,
                "schema": schema,
                "params": params,
                **({"unifying": True} if unifying else {}),
            }

    for path in sorted(sentinel.glob("Parsers/ASim*/Parsers/*.yaml")):
        doc = yaml.safe_load(path.read_text(encoding="utf-8-sig"))
        if not isinstance(doc, dict):
            continue
        schema = str((doc.get("Normalization") or {}).get("Schema") or "").strip()
        if schema not in schemas:
            continue
        for ref in doc.get("References") or []:
            link = str(ref.get("Link") or "")
            if re.search(r"aka\.ms/ASim\w+Doc$", link):
                schemas[schema].setdefault("citation", link)
        params = []
        for param in doc.get("ParserParams") or []:
            if not isinstance(param, dict) or not NAME.fullmatch(str(param.get("Name", ""))):
                continue
            item = {
                "name": str(param["Name"]),
                "type": kusto_type(str(param.get("Type", "")), str(path)),
            }
            if param.get("Default") is not None:
                item["default"] = str(param["Default"])
            params.append(item)
        callees = [str(p).strip() for p in doc.get("Parsers") or []]
        unifying = bool(callees)
        for key in ("ParserName", "EquivalentBuiltInParser"):
            if doc.get(key):
                add(str(doc[key]), schema, params, unifying)
        # A unifying parser names the source parsers it calls.
        for callee in callees:
            add(callee, schema, [], False)
    return sorted(parsers.values(), key=lambda p: p["name"].lower())


def generate(sentinel: Path) -> dict:
    commit = subprocess.run(
        ["git", "-C", str(sentinel), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    schemas = read_schemas(sentinel)
    parsers = read_parsers(sentinel, schemas)
    return {
        "source": (
            "Azure/Azure-Sentinel ASIM/dev/ASimTester/ASimTester.csv and Parsers/ASim*/Parsers"
        ),
        "commit": commit,
        "license": "MIT",
        "generator": "scripts/sync_asim_schemas.py",
        "schemas": dict(sorted(schemas.items())),
        "parsers": parsers,
    }


def toml_string(value: str) -> str:
    # A JSON string is a TOML basic string: same quotes and escapes.
    return json.dumps(value, ensure_ascii=False)


def dump(payload: dict) -> str:
    lines = [
        "# ASIM schemas, their columns (name, type, class) and parsers.",
        f"# Generated by {payload['generator']}; do not edit by hand.",
        f"# {payload['source']}@{payload['commit']} ({payload['license']})",
    ]
    for name, schema in payload["schemas"].items():
        lines += ["", "[[schemas]]", f"name = {toml_string(name)}"]
        if "citation" in schema:
            lines.append(f"citation = {toml_string(schema['citation'])}")
        for column in schema["columns"]:
            lines.append("[[schemas.columns]]")
            for key in ("name", "type", "class"):
                lines.append(f"{key} = {toml_string(column[key])}")
            if column.get("values"):
                values = ", ".join(toml_string(v) for v in column["values"])
                lines.append(f"values = [{values}]")
    for parser in payload["parsers"]:
        lines += ["", "[[parsers]]", f"name = {toml_string(parser['name'])}"]
        lines.append(f"schema = {toml_string(parser['schema'])}")
        if parser.get("unifying"):
            lines.append("unifying = true")
        if parser["params"]:
            params = ", ".join(
                "{ " + ", ".join(f"{k} = {toml_string(v)}" for k, v in p.items()) + " }"
                for p in parser["params"]
            )
            lines.append(f"params = [{params}]")
    return "\n".join(lines) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--sentinel", type=Path, required=True, help="Azure-Sentinel checkout")
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--check", action="store_true", help="fail if the catalog is stale")
    args = parser.parse_args()
    text = dump(generate(args.sentinel.resolve()))
    if args.check:
        current = args.out.read_text(encoding="utf-8") if args.out.exists() else ""
        if current != text:
            print(f"{args.out} is stale; rerun without --check", file=sys.stderr)
            return 1
        return 0
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(text, encoding="utf-8")
    payload = tomllib.loads(text)
    print(f"wrote {args.out}: {len(payload['schemas'])} schemas, {len(payload['parsers'])} parsers")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
