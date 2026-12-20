#!/usr/bin/env python3
"""Generate data/catalogs/kql/defender/schema.toml: every advanced hunting table's columns.

`data/catalogs/kql/defender/tables.toml` lists the advanced hunting tables, the curated
`columns.toml` holds a detection-critical subset with hand-written descriptions, and the Azure
Monitor Logs reference (`azure-monitor/tables.toml`) supplies the columns of the tables that
stream to Sentinel. Twenty-one tables (the Entra sign-in tables, `ExposureGraph*`, `DataSecurity*`,
the TVM and baseline tables, ...) got columns from neither, so the Defender dialect never checked
a column of theirs. This script reads each table's advanced hunting reference page and writes the
facts the engine checks against: for every table of `tables.toml`, each column's name and type.
No description is copied: hover keeps the curated and Azure Monitor descriptions.

Source: the table's page on Microsoft Learn (`/defender-xdr/advanced-hunting-<table>-table`),
the published form of MicrosoftDocs/defender-docs (CC BY 4.0). The source repository is read
through its pages because a page carries the commit it was published from: each `[[tables]]`
row records that `git_commit_id` as `revision`, and the page's own address as `page` (a renamed
table's page redirects to the new name: `AIAgentsInfo` lands on `AgentsInfo`). The columns are
the page's first "Column name / Data type / Description" table.

Types are Kusto's (`data/catalogs/kql/core/types.toml`). The pages also say `boolean`,
`integer` and `nullable bool` (written `bool`, `int`, `bool`), and `enum` and `object`, which
name no Kusto scalar type and are written without a type: such a column is known by name and
its type unchecked.

A page's Log Analytics standard columns (`TenantId`, `TimeGenerated`, ...) are left out: they
belong to the workspace's copy of the table, not to advanced hunting.

The engine merges the file under the Defender dialect only (`rows_model::profile_rows`): a
column the curated file or the Azure Monitor reference already has, in any case, keeps their row
(their description and their type), and the file adds the rest. The file records every type the
page gives; the engine keeps only `datetime` and `bool` on the columns it adds
(`rows_model::trusted_page_type`), the two types the pages never gave wrongly where the service
also types the column. `--report` prints each disagreement with the curated file and the
reference: rerun it after a regeneration before widening that rule.

Regenerating. Learn serves each page's latest revision, so the source is not one pinned commit:
each table records the `revision` (MicrosoftDocs/defender-docs commit) its page was published
from, and that commit's `defender-xdr/advanced-hunting-<table>-table.md` is the source of the
row. A run against the network is repeatable only while no page changes: `--check` without
`--pages` fails as soon as Microsoft edits a table's page, which means "regenerate", not a bug.
To regenerate, run the script (add `--save-pages DIR` to keep what it read), review the diff and
`--report`, and commit `schema.toml`; `--pages DIR --check` then checks the file against exactly
the pages it was written from. The saved pages are not committed (they are Learn's whole HTML).

Usage:
    python scripts/engine/sync_defender_schema.py [--pages DIR] [--save-pages DIR]
        [--check] [--report]

``--pages DIR`` reads ``<Table>.html`` from DIR instead of the network (what ``--save-pages``
wrote), so a run is repeatable byte for byte.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys
import time
import tomllib
import urllib.error
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CATALOG = ROOT / "data" / "catalogs" / "kql"
OUT = CATALOG / "defender" / "schema.toml"
TABLES = CATALOG / "defender" / "tables.toml"
CURATED = CATALOG / "defender" / "columns.toml"
AZURE_MONITOR = CATALOG / "azure-monitor" / "tables.toml"
LEARN = "https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-{slug}-table"

# The pages' spellings of a type to Kusto's. `None`: the page names no Kusto scalar type.
TYPES: dict[str, str | None] = {
    "string": "string",
    "datetime": "datetime",
    "long": "long",
    "int": "int",
    "integer": "int",
    "real": "real",
    "decimal": "decimal",
    "bool": "bool",
    "boolean": "bool",
    "nullable bool": "bool",
    "dynamic": "dynamic",
    "guid": "guid",
    "timespan": "timespan",
    "enum": None,
    "object": None,
}
# The Log Analytics standard columns a few pages list (`EntraIdSignInEvents` ends with TenantId,
# Type, SourceSystem and TimeGenerated): the workspace's copy of the table has them, advanced
# hunting does not, and the engine drops them from the Azure Monitor reference for the Defender
# dialect too (#1885). Same names as `catalog::STANDARD_COLUMNS`.
LOG_ANALYTICS = frozenset(
    {
        "TenantId",
        "TimeGenerated",
        "Type",
        "SourceSystem",
        "_ResourceId",
        "_SubscriptionId",
        "_BilledSize",
        "_IsBillable",
        "_ItemId",
        "_TimeReceived",
    }
)
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
HEADER = ["Column name", "Data type", "Description"]


def strip_tags(cell: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", "", cell)).split())


def parse_page(table: str, text: str) -> dict:
    """The page's columns, its canonical address and the commit it was published from."""
    canonical = re.search(r'<link rel="canonical" href="([^"]+)"', text)
    commit = re.search(r'<meta name="git_commit_id" content="([0-9a-f]{40})"', text)
    if canonical is None or commit is None:
        raise SystemExit(f"{table}: the page has no canonical address or git_commit_id")
    for grid in re.finditer(r"<table>(.*?)</table>", text, re.DOTALL):
        rows = [
            [strip_tags(cell) for cell in re.findall(r"<t[dh]>(.*?)</t[dh]>", row, re.DOTALL)]
            for row in re.findall(r"<tr>(.*?)</tr>", grid.group(1), re.DOTALL)
        ]
        if not rows or rows[0] != HEADER:
            continue
        columns: list[dict[str, str]] = []
        seen: set[str] = set()
        for cells in rows[1:]:
            if len(cells) < 2:
                raise SystemExit(f"{table}: a column row has {len(cells)} cells")
            # A few names carry footnote asterisks and a "(Preview)" tag in the page's cell
            # (`LatestDeliveryLocation*`, `PrivilegedEntraPimRoles (Preview) ***`).
            name = re.sub(r"\s*\(Preview\)", "", cells[0]).rstrip("* ")
            kind = cells[1].lower()
            if not IDENTIFIER.fullmatch(name):
                raise SystemExit(f"{table}: column {name!r} is not an identifier")
            if kind not in TYPES:
                raise SystemExit(f"{table}: column {name} has unknown type {cells[1]!r}")
            if name in LOG_ANALYTICS:
                continue
            if name in seen:
                raise SystemExit(f"{table}: column {name} is listed twice")
            seen.add(name)
            column = {"name": name}
            if TYPES[kind] is not None:
                column["type"] = TYPES[kind]
            columns.append(column)
        if not columns:
            raise SystemExit(f"{table}: the page's column table is empty")
        return {"page": canonical.group(1), "revision": commit.group(1), "columns": columns}
    raise SystemExit(f"{table}: the page has no 'Column name / Data type / Description' table")


def fetch(table: str) -> str:
    url = LEARN.format(slug=table.lower())
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                return response.read().decode("utf-8")
        except (urllib.error.URLError, TimeoutError) as err:
            if attempt == 3:
                raise SystemExit(f"{table}: {url}: {err}") from err
            time.sleep(2 * (attempt + 1))
    raise AssertionError("unreachable")


def table_names() -> list[str]:
    with TABLES.open("rb") as handle:
        return [row["name"] for row in tomllib.load(handle)["tables"]]


def generate(pages: Path | None, save: Path | None) -> dict:
    tables = []
    for name in table_names():
        if pages is not None:
            path = pages / f"{name}.html"
            if not path.is_file():
                raise SystemExit(f"{name}: no page saved at {path}")
            text = path.read_text(encoding="utf-8")
        else:
            text = fetch(name)
        if save is not None:
            save.mkdir(parents=True, exist_ok=True)
            (save / f"{name}.html").write_text(text, encoding="utf-8")
        tables.append({"name": name, **parse_page(name, text)})
    return {"tables": tables}


def toml_string(value: str) -> str:
    # A JSON string is a TOML basic string: same quotes and escapes.
    return json.dumps(value, ensure_ascii=False)


def dump(payload: dict) -> str:
    lines = [
        "# Microsoft Defender advanced hunting tables' columns: names and types, no descriptions.",
        "# Generated by scripts/engine/sync_defender_schema.py; do not edit by hand.",
        "# Source: each table's advanced hunting reference page on Microsoft Learn",
        "# (MicrosoftDocs/defender-docs, CC-BY-4.0, see NOTICE); `revision` is the commit the page",
        "# was published from. A column without `type` has a type the page gives that names no",
        "# Kusto scalar (`enum`, `object`).",
    ]
    for table in payload["tables"]:
        lines += [
            "",
            "[[tables]]",
            f"name = {toml_string(table['name'])}",
            f"page = {toml_string(table['page'])}",
            f"revision = {toml_string(table['revision'])}",
        ]
    for table in payload["tables"]:
        for column in table["columns"]:
            lines.append("")
            lines.append("[[columns]]")
            lines.append(f"table = {toml_string(table['name'])}")
            lines.append(f"name = {toml_string(column['name'])}")
            if "type" in column:
                lines.append(f"type = {toml_string(column['type'])}")
    return "\n".join(lines) + "\n"


def disagreements(payload: dict) -> list[str]:
    """Columns whose type the curated file or the Azure Monitor reference gives differently."""
    ours = {(t["name"], c["name"]): c.get("type") for t in payload["tables"] for c in t["columns"]}
    out = []
    with CURATED.open("rb") as handle:
        for row in tomllib.load(handle)["columns"]:
            mine = ours.get((row["table"], row["name"]))
            if (row["table"], row["name"]) not in ours:
                out.append(f"curated only: {row['table']}.{row['name']} ({row.get('type')})")
            elif mine is not None and row.get("type") not in (None, mine):
                out.append(
                    f"curated {row['table']}.{row['name']}: {row.get('type')} vs page {mine}"
                )
    with AZURE_MONITOR.open("rb") as handle:
        reference = {
            t["name"]: {c["name"]: c["type"] for c in t.get("columns", [])}
            for t in tomllib.load(handle)["tables"]
        }
    for (table, name), mine in sorted(ours.items()):
        theirs = reference.get(table, {}).get(name)
        if mine is not None and theirs is not None and theirs != mine:
            out.append(f"azure-monitor {table}.{name}: {theirs} vs page {mine}")
    for table in payload["tables"]:
        listed = reference.get(table["name"])
        if listed:
            mine = {c["name"] for c in table["columns"]}
            for name in sorted(set(listed) - mine):
                out.append(f"azure-monitor only: {table['name']}.{name}")
    return out


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--pages", type=Path, help="read <Table>.html from this directory")
    parser.add_argument("--save-pages", type=Path, help="write each fetched page here")
    parser.add_argument("--check", action="store_true", help="fail if the file is out of date")
    parser.add_argument("--report", action="store_true", help="print type disagreements")
    args = parser.parse_args()
    payload = generate(args.pages, args.save_pages)
    text = dump(payload)
    if args.report:
        for line in disagreements(payload):
            print(line)
    if args.check:
        if OUT.read_text(encoding="utf-8") != text:
            print(f"{OUT.relative_to(ROOT)} is out of date: rerun {sys.argv[0]}", file=sys.stderr)
            return 1
        return 0
    OUT.write_text(text, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
