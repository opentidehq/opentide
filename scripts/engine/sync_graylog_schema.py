#!/usr/bin/env python3
"""Generate the Graylog Schema field catalogue (data/catalogs/graylog/fields.toml).

Graylog Illuminate normalises log sources to the Graylog Schema
(https://github.com/Graylog2/graylog-schema, CC BY-SA 4.0). The schema is one
CSV of fields per entity under ``source/schema/entities/``, grouped by the
``.rst`` page of each entity; this script keeps the FACTS of those CSVs and
nothing else:

- a field's name and its type (``keyword``, ``long``, ``ip``, ``date`` ...);
- the ``loweronly`` marker (``keyword/loweronly``, ``keyword (normalized:loweronly)``):
  the analyser that lower-cases the value when it is indexed and the query
  string when it is searched;
- the ``text/standard`` marker: the standard analyser, which tokenises;
- the entity (the ``.rst`` page that includes the CSV) and the origin: ``core``
  (the entity's own CSV), ``derived`` (its ``*_derived.csv``, values derived or
  enriched from other sources) or ``vendor`` (``vendor_entities/``).

The ``Example Values`` and ``Notes`` columns are never read, so none of the
schema's prose or examples is copied: the catalogue is names, types and flags,
and the summaries opentide shows are written in the engine.

Expansions, each one the schema's own statement:

- ``X_as_*`` and ``X_geo_*`` rows (``source``, ``destination``, ``host``) stand
  for the sub-fields of ``as.csv`` and ``geo.csv``, whose names start with
  ``...``: ``source_as_number``, ``host_geo_city_name``, ...;
- ``pan_dev_group_level_[1-4]`` is four fields.

A name two CSVs hold (``host_mac``, ``windows_logon_type``) keeps its first row
(core before derived before vendor). A row with no type (``file_company``) is
``unspecified``; ``Keyword``, ``Long``, ``Byte`` are lower-cased and ``int`` is
``integer``. The GIM fields (``gim_event_class``, ``gim_event_category``,
``gim_event_type``, ``gim_event_type_code``, ``gim_tags``, ``gim_version``) are
not in this repository; their names are the constants of Graylog's
``GraylogSchemaFields`` (``GIM_SOURCE``, pinned below) and are listed here with
origin ``gim`` and no type.

Usage::

    python3 scripts/engine/sync_graylog_schema.py --schema <checkout> [--check]

``--schema`` is a checkout of Graylog2/graylog-schema; its commit is read from
``git`` (or ``--commit``) and pinned in the header. ``--check`` regenerates in
memory and exits 1 when the committed file or NOTICE would change.
"""

from __future__ import annotations

import argparse
import csv
import io
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = ROOT / "data" / "catalogs" / "graylog"
FIELDS = OUT_DIR / "fields.toml"
NOTICE = OUT_DIR / "NOTICE"

UPSTREAM = "https://github.com/Graylog2/graylog-schema"
LICENCE = "CC BY-SA 4.0"
ENTITIES = Path("source") / "schema" / "entities"

# The names of Graylog Illuminate's information model, outside the schema repository: the
# `FIELD_ILLUMINATE_GIM_*` constants of GraylogSchemaFields.java in Graylog2/graylog2-server
# (SSPL; names only), at GIM_SOURCE.
GIM_SOURCE = (
    "https://github.com/Graylog2/graylog2-server/blob/068979009a3a7f43ae0b5b8e77f0e30568a42d52/"
    "graylog2-server/src/main/java/org/graylog/schema/GraylogSchemaFields.java"
)
GIM_FIELDS = [
    "gim_event_class",
    "gim_event_category",
    "gim_event_type",
    "gim_event_type_code",
    "gim_tags",
    "gim_version",
]

TYPES = {
    "keyword": "keyword",
    "long": "long",
    "integer": "integer",
    "int": "integer",
    "byte": "byte",
    "ip": "ip",
    "date": "date",
    "text": "text",
}
NAME = re.compile(r"^[a-z][a-z0-9_]*$")
RANK = {"core": 0, "derived": 1, "vendor": 2}


def read_rows(path: Path) -> list[tuple[str, str]]:
    """The (field name, field type) of each row; the other columns are never read."""
    text = path.read_text(encoding="utf-8-sig")
    rows = list(csv.reader(io.StringIO(text, newline=""), skipinitialspace=True))
    header = [h.strip() for h in rows[0]]
    if header[0] != "Field Name" or header[2] != "Field Type":
        raise SystemExit(f"{path}: unexpected header {header}")
    return [(r[0].strip(), r[2].strip()) for r in rows[1:] if r and r[0].strip()]


def parse_type(raw: str) -> tuple[str, bool, bool]:
    """(type, lowercase, analyzed) of a ``Field Type`` cell."""
    low = raw.lower()
    lowercase = "loweronly" in low
    analyzed = low.startswith("text/")
    base = re.split(r"[\s/(]", low, maxsplit=1)[0]
    if not base or base.startswith("*"):
        return "unspecified", lowercase, analyzed
    if base not in TYPES:
        raise SystemExit(f"unknown field type {raw!r}")
    return TYPES[base], lowercase, analyzed


def entity_files(entities: Path) -> list[tuple[str, str, Path]]:
    """(entity, origin, csv) in page order: each ``.rst`` names the CSVs it includes."""
    out: list[tuple[str, str, Path]] = []
    pages = sorted(entities.glob("*.rst")) + sorted((entities / "vendor_entities").glob("*.rst"))
    for page in pages:
        if page.name == "vendor_entities.rst":
            continue
        vendor = page.parent.name == "vendor_entities"
        for name in re.findall(
            r"^\s*:file:\s*(\S+\.csv)\s*$", page.read_text("utf-8"), re.MULTILINE
        ):
            origin = "vendor" if vendor else "derived" if name.endswith("_derived.csv") else "core"
            out.append((page.stem, origin, page.parent / name))
    return out


def collect(schema: Path) -> list[dict[str, object]]:
    entities = schema / ENTITIES
    subtypes = {group: read_rows(entities / f"{group}.csv") for group in ("as", "geo")}
    fields: dict[str, dict[str, object]] = {}
    for entity, origin, path in sorted(entity_files(entities), key=lambda f: RANK[f[1]]):
        if entity in ("as", "geo"):
            continue
        for name, raw_type in read_rows(path):
            # (name, type, entity) of each field the row stands for.
            expanded: list[tuple[str, str, str]]
            if m := re.fullmatch(r"([a-z]+)_(as|geo)_\*", name):
                prefix, group = m.groups()
                expanded = [
                    (prefix + sub.removeprefix("…"), kind, prefix) for sub, kind in subtypes[group]
                ]
            elif m := re.fullmatch(r"(.+)_\[1-(\d)\]", name):
                expanded = [(f"{m[1]}_{i}", raw_type, entity) for i in range(1, int(m[2]) + 1)]
            else:
                expanded = [(name, raw_type, entity)]
            for fname, ftype, fentity in expanded:
                if not NAME.fullmatch(fname):
                    raise SystemExit(f"{path}: unexpected field name {fname!r}")
                if fname in fields:
                    continue
                kind, lowercase, analyzed = parse_type(ftype)
                fields[fname] = {
                    "name": fname,
                    "type": kind,
                    "entity": fentity,
                    "origin": origin,
                    "lowercase": lowercase,
                    "analyzed": analyzed,
                }
    for name in GIM_FIELDS:
        fields[name] = {
            "name": name,
            "type": "unspecified",
            "entity": "gim",
            "origin": "gim",
            "lowercase": False,
            "analyzed": False,
        }
    return list(fields.values())


def render(fields: list[dict[str, object]], commit: str) -> str:
    head = f"""\
# The Graylog Schema's fields (#4134), for the Graylog dialect of
# opentide-lucene: hover, completion and `graylog_schema_field`.
#
# Generated by scripts/engine/sync_graylog_schema.py from
#   {UPSTREAM}
#   commit {commit}
# ({LICENCE}; see NOTICE). Do not edit by hand.
#
# Facts only: field names, field types, and the analyser markers. No example
# value, note or other text of the schema is copied; the summaries opentide
# shows are written in the engine.
#
#   name       the field, as a Graylog message holds it
#   type       the schema's field type, lower-cased (`unspecified` where the
#              schema gives none)
#   entity     the schema's entity page (`source`, `user`, `http`, `windows`)
#   origin     core: the entity's own table; derived: values derived or
#              enriched from other sources; vendor: a vendor entity (`palo`,
#              `windows`); gim: a name of Illuminate's information model
#              outside the schema repository (Graylog2/graylog2-server's
#              GraylogSchemaFields, see NOTICE)
#   lowercase  the `loweronly` analyser: the value is lower-cased when indexed
#              and the query string when searched
#   analyzed   `text/standard`: the standard analyser tokenises the value
"""
    out = [head]
    for f in fields:
        lines = [
            "[[field]]",
            f'name = "{f["name"]}"',
            f'type = "{f["type"]}"',
            f'entity = "{f["entity"]}"',
            f'origin = "{f["origin"]}"',
        ]
        if f["lowercase"]:
            lines.append("lowercase = true")
        if f["analyzed"]:
            lines.append("analyzed = true")
        out.append("\n".join(lines) + "\n")
    return "\n".join(out)


def render_notice(commit: str) -> str:
    gim = "\n".join(f"  {name}" for name in GIM_FIELDS)
    return f"""\
data/catalogs/graylog/fields.toml lists the field names, field types and
analyser markers (`loweronly`, `text/standard`) of the Graylog Schema. They are
facts, read from:

- Graylog Schema, Graylog, Inc., {LICENCE},
  {UPSTREAM} @{commit}
  (source/schema/entities/*.csv, the "Field Name" and "Field Type" columns).

No example value, note or description of the schema is copied: the "Example
Values" and "Notes" columns are never read, and the summaries opentide shows are
written in this repository. Only facts are used, so the catalogue is not an
adaptation of the schema's text. The names of Graylog Illuminate's information
model are listed by name only, as the FIELD_ILLUMINATE_GIM_* constants of
Graylog2/graylog2-server (Graylog, Inc., SSPL) name them, at
  {GIM_SOURCE}:
{gim}

Regenerate with scripts/engine/sync_graylog_schema.py.
"""


def commit_of(schema: Path) -> str:
    try:
        out = subprocess.run(
            ["git", "-C", str(schema), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError) as e:
        raise SystemExit(f"cannot read the commit of {schema}: pass --commit ({e})") from e
    return out.stdout.strip()


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n", 1)[0])
    parser.add_argument(
        "--schema", type=Path, required=True, help="a Graylog2/graylog-schema checkout"
    )
    parser.add_argument("--commit", help="the checkout's commit, when it is not a git repository")
    parser.add_argument("--check", action="store_true", help="exit 1 when a file would change")
    args = parser.parse_args()
    commit = args.commit or commit_of(args.schema)
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise SystemExit(f"not a full commit hash: {commit!r}")
    wanted = {
        FIELDS: render(collect(args.schema), commit),
        NOTICE: render_notice(commit),
    }
    stale = [p for p, text in wanted.items() if not p.exists() or p.read_bytes() != text.encode()]
    if args.check:
        for path in stale:
            print(f"{path.relative_to(ROOT)} is out of date", file=sys.stderr)
        return 1 if stale else 0
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for path, text in wanted.items():
        path.write_bytes(text.encode())
    print(f"wrote {len(stale)} file(s), {wanted[FIELDS].count('[[field]]')} fields @ {commit[:12]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
