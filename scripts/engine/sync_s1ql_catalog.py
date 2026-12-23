#!/usr/bin/env python3
"""Generate data/catalogs/s1ql/, the S1QL 2.0 catalogues, from SentinelOne's PowerQuery references.

S1QL 2.0 (specifications `specs/languages/s1ql-1.0.md`, language id `s1ql`) is the filter
expression of a STAR rule body (profile `rule`): the initial filter of a PowerQuery, with no
pipe. A hunt (profile `search`) is the whole PowerQuery: that filter, then `| command` stages.
SentinelOne publishes the language's references in Sentinel-One/ai-siem
(`plugins/s1-secops-skills/skills/powerquery/references/`, AGPL-3.0). This script reads six of
them as data and writes the six catalogue files of ADR 0013's form:

- ``fields.toml``: the field paths of ``fields-and-schema.md``'s tables (and of ``o365-fields.md``,
  which names none), each with a type and a summary;
- ``values.toml``: the ``event.type`` and ``event.category`` values of ``fields-and-schema.md``'s
  core table;
- ``functions.toml``: the functions and methods of ``functions-reference.md`` and of
  ``commands-reference.md``'s aggregate table, with the arity read from the signatures and a kind:
  ``scalar`` (a filter expression can call it, so a rule body too), ``aggregate``, ``window`` or
  ``array`` (a pipeline only). A name of two kinds (``min``) has one row per kind;
- ``commands.toml``: the pipeline commands, the headings of ``commands-reference.md`` and the
  subject of ``datasource-command.md``;
- ``shortcuts.toml``: the ``#name`` shortcut fields of ``syntax-and-operators.md`` section 3;
- ``operators.toml``: the text operators of its section 2, with the modifiers its examples show.

Only facts leave the references: names, types, values, arities, modifiers. No sentence is copied.
Everything a reader sees beyond a fact (every summary, every field's type, the few fields and
values the four references name only in prose or in a sibling document) is written here, in the
sidecar ``scripts/engine/s1ql_catalog_summaries.toml``. The run fails when the sidecar lacks a
summary for a name the references list, or holds one for a name they no longer list, so an
upstream change is read before the catalogue follows it. An entry of the sidecar that adds a
name (``extra_field``, ``extra_value``, ``extra_function``, ``extra_command``) names the file that
documents it, and the run fails unless that file holds the name.

The source is pinned by commit (``PINNED_COMMIT``): a checkout at another commit fails the run
unless ``--allow-other-commit`` is given, so a catalogue change is a reviewed change of the pin.

Inputs (read as data, never executed):

- ``--ai-siem DIR``: a Sentinel-One/ai-siem checkout.

Usage:
    python -I scripts/engine/sync_s1ql_catalog.py --ai-siem ../sentinel-one/ai-siem [--check]

``--check`` regenerates in memory and exits 1 when a committed file differs.
Standard library only.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tomllib
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data" / "catalogs" / "s1ql"
SIDECAR = Path(__file__).resolve().with_name("s1ql_catalog_summaries.toml")
REPOSITORY = "Sentinel-One/ai-siem"
PINNED_COMMIT = "f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a"
SKILL = "plugins/s1-secops-skills/skills/powerquery"
REFERENCES = f"{SKILL}/references"

#: The types of a field. The references state a few; the sidecar classes every field.
FIELD_TYPES = ("string", "number", "boolean", "timestamp")

#: The fields whose values the catalogue lists, and the shape of the values in the reference's
#: cell: `event.type` values are Title Case words (`Process Creation`, `GET`), `event.category`
#: values are snake case (`named_pipe`).
VALUE_FIELDS = ("event.type", "event.category")
TYPE_VALUE = re.compile(r"^[A-Z][A-Za-z]*(?: [A-Z][A-Za-z]*)*$")
CATEGORY_VALUE = re.compile(r"^[a-z]+(?:_[a-z]+)*$")

#: A field path as the references write it: letters, digits, `.`, `_`, `-` and a colon namespace.
FIELD_PATH = re.compile(r"^[A-Za-z][A-Za-z0-9_.:-]*$")
#: A continuation the table writes after a full path (`.time` after `x.originalEvent.traceId`).
FIELD_TAIL = re.compile(r"^\.[A-Za-z][A-Za-z0-9_]*$")
CALL = re.compile(r"^([a-z][a-z0-9_]*)\((.*)\)$")
BARE_FUNCTION = re.compile(r"^[a-z][a-z0-9_]*$")

#: Sections of functions-reference.md that hold row-level scalar functions, by their number.
FUNCTION_SECTIONS = ("1", "2", "4", "5", "8", "9")

#: What a function reads, which is where a query may call it. `scalar`: one row's values.
#: `aggregate`: the rows of a `group` (or `top`). `window`: the result set or the query's time
#: window. `array`: an array, or a string cut into one. A rule body has the scalar ones only.
#: The rows are written in this order, and in the references' order within a kind.
FUNCTION_KINDS = ("scalar", "aggregate", "window", "array")
#: An aggregate that names a percentile with no parentheses (`p10 p50 p90`).
PERCENTILE = re.compile(r"^p\d+(?: p\d+)*$")

#: `(name, kind)` to the fewest and the most arguments.
Arities = dict[tuple[str, str], tuple[int, int]]


@dataclass(frozen=True)
class Sidecar:
    """The hand-written part of the catalogue, read from the sidecar file."""

    fields: dict[str, str]
    field_types: dict[str, str]
    extra_fields: list[dict[str, str]]
    values: dict[str, dict[str, str]]
    extra_values: list[dict[str, str]]
    functions: dict[tuple[str, str], str]
    function_arity: dict[tuple[str, str], tuple[int, int]]
    window_functions: list[str]
    extra_functions: list[dict[str, str]]
    commands: dict[str, str]
    extra_commands: list[dict[str, str]]
    operators: dict[str, str]
    shortcuts: dict[str, str]


def toml_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def head_commit(source: Path) -> str | None:
    try:
        out = subprocess.run(
            ["git", "-C", str(source), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    return out.stdout.strip()


def read_reference(ai_siem: Path, name: str) -> str:
    return (ai_siem / REFERENCES / name).read_text(encoding="utf-8")


def sections(text: str, level: str = "## ") -> dict[str, str]:
    """The body of each heading of one level, by its heading text."""
    out: dict[str, str] = {}
    title: str | None = None
    body: list[str] = []
    for line in text.splitlines():
        if line.startswith(level) and not line.startswith(level + "#"):
            if title is not None:
                out[title] = "\n".join(body)
            title, body = line[len(level) :].strip(), []
        elif title is not None:
            body.append(line)
    if title is not None:
        out[title] = "\n".join(body)
    return out


def table_rows(body: str) -> list[list[str]]:
    """The cells of each table row of a section (an escaped bar stays in its cell)."""
    rows: list[list[str]] = []
    for line in body.splitlines():
        if not line.startswith("|"):
            continue
        cells = [
            c.replace("\0", "|").strip()
            for c in line.replace("\\|", "\0").strip().strip("|").split("|")
        ]
        if not cells or set(cells[0]) <= {"-", " ", ":"}:
            continue
        rows.append(cells)
    return rows


def spans(cell: str) -> list[str]:
    return re.findall(r"`([^`]+)`", cell)


def unique(names: Iterable[str], what: str) -> list[str]:
    seen: dict[str, None] = {}
    for name in names:
        if name in seen:
            raise SystemExit(f"{what}: {name!r} is listed twice")
        seen[name] = None
    return list(seen)


# --------------------------------------------------------------------------- the references


def read_fields(text: str) -> list[str]:
    """Every field path in the first column of fields-and-schema.md's field tables.

    The shortcut table (`#hash`) is not a field table. A path the same table repeats for another
    context (`endpoint.name` in the Windows table) is one field.
    """
    names: dict[str, None] = {}
    for title, body in sections(text).items():
        if title.startswith("Shortcut fields"):
            continue
        for cells in table_rows(body):
            previous = ""
            for span in spans(cells[0]):
                if FIELD_TAIL.match(span) and previous:
                    name = previous.rsplit(".", 1)[0] + span
                elif FIELD_PATH.match(span):
                    name = span
                else:
                    continue
                previous = name
                names.setdefault(name)
    if not names:
        raise SystemExit("fields-and-schema.md: no field table found")
    return list(names)


def read_values(text: str) -> dict[str, list[str]]:
    """The documented `event.type` and `event.category` values, from the core table's cells."""
    core = sections(text).get("Core event fields")
    if core is None:
        raise SystemExit("fields-and-schema.md: no Core event fields section")
    cells_of: dict[str, str] = {}
    for cells in table_rows(core):
        names = spans(cells[0])
        if len(cells) >= 2 and len(names) == 1 and names[0] in VALUE_FIELDS:
            cells_of[names[0]] = cells[1]
    out: dict[str, list[str]] = {}
    for field in VALUE_FIELDS:
        cell = cells_of.get(field)
        if cell is None:
            raise SystemExit(f"fields-and-schema.md: the core table has no {field} row")
        if field == "event.category":
            # The cell ends with a remark that names a value the telemetry lacks.
            cell = cell.split("There is no", 1)[0]
            shape = CATEGORY_VALUE
        else:
            shape = TYPE_VALUE
        out[field] = unique(
            (s for s in spans(cell) if shape.match(s)),
            f"{field} values",
        )
        if not out[field]:
            raise SystemExit(f"fields-and-schema.md: no {field} values found")
    return out


def arity(args: str) -> tuple[int, int]:
    """The fewest and the most arguments of a signature's argument list.

    ``x, y`` is two; a bracketed part (``ip[, locale]``, ``[ts,] unit``) is optional; a comma
    inside a quoted string (``"lat,lon"``) does not separate; an argument that ends in dots
    (``b[, c ...]``) repeats, so the most is -1.
    """
    variadic = args.rstrip("] ").endswith(("...", "…"))
    required = 0
    optional = 0
    depth = 0
    quote = ""
    item = ""

    def close() -> None:
        nonlocal required, optional, item
        if item.strip():
            if depth:
                optional += 1
            else:
                required += 1
        item = ""

    for ch in args:
        if quote:
            item += ch
            if ch == quote:
                quote = ""
        elif ch in "\"'":
            quote = ch
            item += ch
        elif ch == "[":
            close()
            depth += 1
        elif ch == "]":
            close()
            depth -= 1
        elif ch == ",":
            close()
        else:
            item += ch
    close()
    if depth or quote:
        raise SystemExit(f"unbalanced signature: ({args})")
    return required, -1 if variadic else required + optional


def widen(found: Arities, key: tuple[str, str], bounds: tuple[int, int]) -> None:
    """Add a signature: a function with one row per form takes the widest of them."""
    old = found.get(key)
    if old is not None:
        most = -1 if -1 in (old[1], bounds[1]) else max(old[1], bounds[1])
        bounds = (min(old[0], bounds[0]), most)
    found[key] = bounds


def read_aggregates(functions: str, commands: str) -> Arities:
    """The aggregates of commands-reference.md's table, then those functions-reference.md adds."""
    found: Arities = {}
    group = next((b for t, b in sections(commands).items() if t.startswith("4.")), "")
    table = sections(group, "### ").get("Aggregate function cheat-sheet")
    if table is None:
        raise SystemExit("commands-reference.md: no aggregate table in section 4")
    confirmed = next((ln for ln in functions.splitlines() if ln.startswith("**Confirmed w")), None)
    if confirmed is None:
        raise SystemExit("functions-reference.md: no list of confirmed aggregates")
    listed = [s for cells in table_rows(table) for s in spans(cells[0])]
    for span in [*listed, *spans(confirmed)]:
        call = CALL.match(span)
        if call:
            widen(found, (call.group(1), "aggregate"), arity(call.group(2)))
        elif PERCENTILE.match(span):
            for name in span.split():
                widen(found, (name, "aggregate"), (1, 1))
    return found


def read_windows(functions: str) -> Arities:
    """The functions of section 6's row-level table: `running_*`, `overall_*` and the percentages.

    The table writes the later names of a row without parentheses; they take the argument the
    row's first name (`overall_sum(expr)`) takes.
    """
    found: Arities = {}
    section = next((b for t, b in sections(functions).items() if t.startswith("6.")), "")
    title = next((t for t in sections(section, "### ") if t.startswith("Row-level")), None)
    if title is None:
        raise SystemExit("functions-reference.md: no row-level table in section 6")
    for cells in table_rows(sections(section, "### ")[title]):
        first: tuple[int, int] | None = None
        for span in spans(cells[0]):
            call = CALL.match(span)
            if call:
                bounds = arity(call.group(2))
                first = first or bounds
                widen(found, (call.group(1), "window"), bounds)
            elif BARE_FUNCTION.match(span) and first:
                widen(found, (span, "window"), first)
    return found


def read_arrays(functions: str) -> Arities:
    """The functions and methods of section 7.

    The reference writes `array`, `array_from_json` and `array_to_json` as calls and every other
    one as a method, without the value it is called on. A row counts that value, as the scalar
    rows do (`len(x)` is `x.len()`), so a method has one argument more than its signature.
    """
    found: Arities = {}
    section = next((b for t, b in sections(functions).items() if t.startswith("7.")), None)
    if section is None:
        raise SystemExit("functions-reference.md: no array section")
    parts = sections(section, "### ")
    listed: list[str] = []
    for title in ("Creation / conversion", "Operations (chainable)", "Array-to-primitive"):
        if title not in parts:
            raise SystemExit(f"functions-reference.md: no {title!r} part in section 7")
        listed += [s for cells in table_rows(parts[title]) for s in spans(cells[0])]
        first = next((ln for ln in parts[title].splitlines() if ln.startswith("`")), "")
        listed += spans(first)
    for span in listed:
        call = CALL.match(span)
        if call:
            low, high = arity(call.group(2))
            if not call.group(1).startswith("array"):
                low, high = low + 1, high if high < 0 else high + 1
            widen(found, (call.group(1), "array"), (low, high))
    return found


def read_commands(commands: str, datasource: str) -> list[str]:
    """The commands: section headings that name one or more (`limit` / `nolimit`).

    `datasource` has a page of its own, whose title names it.
    """
    names: list[str] = []
    for title in sections(commands):
        names += [s for s in spans(title) if BARE_FUNCTION.match(s)]
    names += [s for s in spans(datasource.splitlines()[0]) if BARE_FUNCTION.match(s)]
    if "filter" not in names or "datasource" not in names:
        raise SystemExit("commands-reference.md, datasource-command.md: the headings moved")
    return unique(names, "commands")


def read_scalars(text: str) -> dict[str, tuple[int, int]]:
    """The scalar functions of the reference's sections 1, 2, 4, 5, 8 and 9, with their arity.

    Table rows give each signature (a function with optional arguments has one row per form, or
    a bracket); the numeric and JSON sections give them in a sentence; the URL helpers are named
    without signatures and "all expect a string". Section 3 (`format()`) has no signature: the
    sidecar gives its arity.
    """
    found: dict[str, tuple[int, int]] = {}

    def add(name: str, low_high: tuple[int, int]) -> None:
        low, high = low_high
        old = found.get(name)
        found[name] = (low, high) if old is None else (min(old[0], low), max(old[1], high))

    for title, body in sections(text).items():
        number = title.split(".", 1)[0]
        if number not in FUNCTION_SECTIONS:
            continue
        candidates: list[str] = []
        for cells in table_rows(body):
            candidates.extend(spans(cells[0]))
        if number in ("1", "4"):
            first = next((ln for ln in body.splitlines() if ln.startswith("`")), "")
            # Section 4 names one function and then explains it; section 1 lists them all.
            candidates.extend(spans(first)[:1] if number == "4" else spans(first))
        for span in candidates:
            call = CALL.match(span)
            if call:
                add(call.group(1), arity(call.group(2)))
        if number == "5":
            urls = next((ln for ln in body.splitlines() if ln.startswith("`net_url_")), "")
            for span in spans(urls.split(" (", 1)[0].split(").", 1)[0]):
                if BARE_FUNCTION.match(span):
                    add(span, (1, 1))
    if not any(t.startswith("3.") and "format()" in t for t in sections(text)):
        raise SystemExit("functions-reference.md: no format() section")
    return found


def read_shortcuts(text: str) -> list[str]:
    section = next((b for t, b in sections(text).items() if t.endswith("Shortcut fields")), None)
    if section is None:
        raise SystemExit("syntax-and-operators.md: no Shortcut fields section")
    names = [s[1:] for cells in table_rows(section) for s in spans(cells[0]) if s.startswith("#")]
    return unique(names, "shortcut fields")


def read_operators(text: str) -> list[tuple[str, list[str]]]:
    """The text operators (`### \\`contains\\`` headings of section 2) and their modifiers."""
    section = next((b for t, b in sections(text).items() if t.startswith("2.")), None)
    if section is None:
        raise SystemExit("syntax-and-operators.md: no Text operators section")
    out: list[tuple[str, list[str]]] = []
    for title, body in sections(section, "### ").items():
        names = [s for s in spans(title.split(":", 1)[0]) if BARE_FUNCTION.match(s)]
        if not names or not title.startswith("`"):
            continue
        # Modifiers of one heading are shared by its operators (`starts_with` / `ends_with`).
        modifiers: list[str] = []
        for match in re.finditer(rf"\b(?:{'|'.join(names)}):(matchcase|anycase)\b", body):
            if match.group(1) not in modifiers:
                modifiers.append(match.group(1))
        out.extend((name, modifiers) for name in names)
    unique((n for n, _ in out), "operators")
    return out


# --------------------------------------------------------------------------- the sidecar


def read_sidecar(path: Path) -> Sidecar:
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    types: dict[str, str] = {}
    for kind, names in data.get("field_types", {}).items():
        if kind not in FIELD_TYPES:
            raise SystemExit(f"{path.name}: unknown field type {kind!r}")
        for name in names:
            if name in types:
                raise SystemExit(f"{path.name}: {name!r} has two types")
            types[name] = kind
    return Sidecar(
        fields=dict(data.get("fields", {})),
        field_types=types,
        extra_fields=list(data.get("extra_field", [])),
        values={f: dict(v) for f, v in data.get("values", {}).items()},
        extra_values=list(data.get("extra_value", [])),
        functions={
            (name, kind): summary
            for kind, table in data.get("functions", {}).items()
            for name, summary in table.items()
        },
        function_arity={
            (name, kind): (bounds[0], bounds[1])
            for kind, table in data.get("function_arity", {}).items()
            for name, bounds in table.items()
        },
        window_functions=list(data.get("window_functions", {}).get("names", [])),
        extra_functions=list(data.get("extra_function", [])),
        commands=dict(data.get("commands", {})),
        extra_commands=list(data.get("extra_command", [])),
        operators=dict(data.get("operators", {})),
        shortcuts=dict(data.get("shortcuts", {})),
    )


def check_documented(ai_siem: Path, entry: dict[str, str], key: str) -> None:
    """An added name must occur in the file its entry names (a fact, with its source)."""
    source = entry["source"]
    path = ai_siem / source
    if not path.is_file():
        raise SystemExit(f"{entry[key]}: source {source} is not in the checkout")
    if entry[key] not in path.read_text(encoding="utf-8"):
        raise SystemExit(f"{entry[key]}: {source} does not hold it")


def match_summaries(what: str, listed: Iterable[str], written: Iterable[str]) -> None:
    """Every listed name has a summary and every summary names a listed name."""
    listed_set, written_set = set(listed), set(written)
    missing = sorted(listed_set - written_set)
    stale = sorted(written_set - listed_set)
    problems = []
    if missing:
        problems.append(f"no summary for: {', '.join(missing)}")
    if stale:
        problems.append(f"summary for a name the references do not list: {', '.join(stale)}")
    if problems:
        raise SystemExit(f"{SIDECAR.name}, {what}: " + "; ".join(problems))


# --------------------------------------------------------------------------- the rows


def build_fields(ai_siem: Path, side: Sidecar) -> list[tuple[str, str, str]]:
    listed = read_fields(read_reference(ai_siem, "fields-and-schema.md"))
    # o365-fields.md names no field path: it tells the reader to discover them on the tenant.
    # It must stay that way, or its fields need a reading of their own.
    o365 = read_reference(ai_siem, "o365-fields.md")
    if re.search(r"\|\s*`[A-Za-z]+\.[A-Za-z.]+`\s*\|", o365):
        raise SystemExit("o365-fields.md now has a field table: read it into read_fields")
    extra_names = []
    for entry in side.extra_fields:
        check_documented(ai_siem, entry, "name")
        if entry["name"] in listed:
            raise SystemExit(f"{entry['name']}: an extra_field the tables already list")
        extra_names.append(entry["name"])
    names = listed + extra_names
    unique(names, "fields")
    match_summaries(
        "[fields]",
        listed,
        side.fields,
    )
    rows: list[tuple[str, str, str]] = []
    for name in listed:
        rows.append((name, side.field_types.get(name, "string"), side.fields[name]))
    for entry in side.extra_fields:
        kind = entry["type"]
        if kind not in FIELD_TYPES:
            raise SystemExit(f"{entry['name']}: unknown type {kind!r}")
        rows.append((entry["name"], kind, entry["summary"]))
    stale = sorted(set(side.field_types) - set(names))
    if stale:
        raise SystemExit(f"{SIDECAR.name}, [field_types]: not a field: {', '.join(stale)}")
    return rows


def build_values(ai_siem: Path, side: Sidecar) -> list[tuple[str, str, str]]:
    listed = read_values(read_reference(ai_siem, "fields-and-schema.md"))
    extras: dict[str, list[dict[str, str]]] = {f: [] for f in VALUE_FIELDS}
    for entry in side.extra_values:
        if entry["field"] not in extras:
            raise SystemExit(f"{entry['value']}: {entry['field']} has no catalogued values")
        check_documented(ai_siem, entry, "value")
        if entry["value"] in listed[entry["field"]]:
            raise SystemExit(f"{entry['value']}: an extra_value the tables already list")
        extras[entry["field"]].append(entry)
    rows: list[tuple[str, str, str]] = []
    for field in VALUE_FIELDS:
        written = side.values.get(field, {})
        match_summaries(f"[values.{field!r}]", listed[field], written)
        rows.extend((field, value, written[value]) for value in listed[field])
        rows.extend((field, e["value"], e["summary"]) for e in extras[field])
    stale = sorted(set(side.values) - set(VALUE_FIELDS))
    if stale:
        raise SystemExit(f"{SIDECAR.name}, [values]: not a catalogued field: {', '.join(stale)}")
    return rows


def build_functions(ai_siem: Path, side: Sidecar) -> list[tuple[str, str, int, int, str]]:
    functions = read_reference(ai_siem, "functions-reference.md")
    commands = read_reference(ai_siem, "commands-reference.md")
    scalars = read_scalars(functions)
    # A function the sidecar calls a window function is one the reference lists among the time
    # functions but a rule body cannot call: it has no time window.
    for name in side.window_functions:
        if name not in scalars:
            raise SystemExit(f"{SIDECAR.name}, [window_functions]: {name} is not listed")
    found: Arities = {}
    for name, bounds in scalars.items():
        found[name, "window" if name in side.window_functions else "scalar"] = bounds
    found |= read_aggregates(functions, commands)
    found |= read_windows(functions)
    arrays = read_arrays(functions)
    found |= arrays
    # Every array method is a function too, `array_<method>`, with the array as its first
    # argument: SentinelOne's dashboards call `array_map`, `array_slice`, `array_split`, ...
    # The function form has the method's row, its summary included.
    calls = {f"array_{name}": name for name, _ in arrays if not name.startswith("array")}
    for call_name, name in calls.items():
        found[call_name, "array"] = arrays[name, "array"]
    for entry in side.extra_functions:
        check_documented(ai_siem, entry, "name")
        call = CALL.match(entry["signature"])
        key = (entry["name"], entry["kind"])
        if call is None or call.group(1) != entry["name"]:
            raise SystemExit(f"{entry['name']}: `signature` is not a call of it")
        if key in found:
            raise SystemExit(f"{entry['name']}: an extra_function the references' tables list")
        found[key] = arity(call.group(2))
    for key, bounds in side.function_arity.items():
        name, kind = key
        if found.get(key, (0, -1))[1] != -1:
            raise SystemExit(f"{name} ({kind}): [function_arity] overrides a signature with bounds")
        found[key] = bounds
    kinds = {kind for _, kind in (*found, *side.functions)}
    if not kinds <= set(FUNCTION_KINDS):
        raise SystemExit(f"unknown function kinds: {sorted(kinds - set(FUNCTION_KINDS))}")
    match_summaries(
        "[functions]",
        (f"{name} ({kind})" for name, kind in found if name not in calls),
        (f"{name} ({kind})" for name, kind in side.functions),
    )
    return [
        (name, kind, *found[name, kind], side.functions[calls.get(name, name), kind])
        for wanted in FUNCTION_KINDS
        for name, kind in found
        if kind == wanted
    ]


def build_commands(ai_siem: Path, side: Sidecar) -> list[tuple[str, str]]:
    names = read_commands(
        read_reference(ai_siem, "commands-reference.md"),
        read_reference(ai_siem, "datasource-command.md"),
    )
    match_summaries("[commands]", names, side.commands)
    rows = [(name, side.commands[name]) for name in names]
    for entry in side.extra_commands:
        check_documented(ai_siem, entry, "name")
        if entry["name"] in names:
            raise SystemExit(f"{entry['name']}: an extra_command the headings already list")
        rows.append((entry["name"], entry["summary"]))
    return rows


def build_shortcuts(ai_siem: Path, side: Sidecar) -> list[tuple[str, str]]:
    text = read_reference(ai_siem, "syntax-and-operators.md")
    names = read_shortcuts(text)
    # fields-and-schema.md repeats a subset of the table: it must not name another shortcut.
    repeated = sections(read_reference(ai_siem, "fields-and-schema.md"))
    for title, body in repeated.items():
        if title.startswith("Shortcut fields"):
            extra = {s[1:] for c in table_rows(body) for s in spans(c[0]) if s.startswith("#")}
            if not extra <= set(names):
                lacking = ", ".join(sorted(extra - set(names)))
                raise SystemExit(
                    f"fields-and-schema.md names shortcuts the syntax page lacks: {lacking}"
                )
    match_summaries("[shortcuts]", names, side.shortcuts)
    return [(n, side.shortcuts[n]) for n in names]


def build_operators(ai_siem: Path, side: Sidecar) -> list[tuple[str, list[str], str]]:
    found = read_operators(read_reference(ai_siem, "syntax-and-operators.md"))
    match_summaries("[operators]", (n for n, _ in found), side.operators)
    return [(n, mods, side.operators[n]) for n, mods in found]


# --------------------------------------------------------------------------- rendering


def header(commit: str, reference: str, note: str) -> list[str]:
    return [
        "# Generated by scripts/engine/sync_s1ql_catalog.py. Do not edit.",
        f"# Source: {REPOSITORY}@{commit}, {REFERENCES}/{reference}",
        f"# {note}",
        "# Facts only (names, types, values, arities); summaries are written here (SOURCES.md).",
        "",
    ]


def render_fields(rows: list[tuple[str, str, str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "fields-and-schema.md",
        "Fields: the tables of fields-and-schema.md, then fields named only in prose or elsewhere.",
    )
    for name, kind, summary in rows:
        out += [
            "[[field]]",
            f"name = {toml_string(name)}",
            f"type = {toml_string(kind)}",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def render_values(rows: list[tuple[str, str, str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "fields-and-schema.md",
        "Values of event.type and event.category: the core table, then one value found elsewhere.",
    )
    for field, value, summary in rows:
        out += [
            "[[value]]",
            f"field = {toml_string(field)}",
            f"value = {toml_string(value)}",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def render_functions(rows: list[tuple[str, str, int, int, str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "functions-reference.md",
        "Functions by kind: a rule body can call the scalar ones only; -1 is variadic.",
    )
    for name, kind, low, high, summary in rows:
        out += [
            "[[function]]",
            f"name = {toml_string(name)}",
            f"kind = {toml_string(kind)}",
            f"min_args = {low}",
            f"max_args = {high}",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def render_commands(rows: list[tuple[str, str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "commands-reference.md",
        "Pipeline commands: its headings, then what datasource-command.md documents.",
    )
    for name, summary in rows:
        out += [
            "[[command]]",
            f"name = {toml_string(name)}",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def render_shortcuts(rows: list[tuple[str, str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "syntax-and-operators.md",
        "Shortcut fields: section 3's table; a rule body refuses every one.",
    )
    for name, summary in rows:
        out += [
            "[[shortcut]]",
            f"name = {toml_string(name)}",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def render_operators(rows: list[tuple[str, list[str], str]]) -> str:
    out = header(
        PINNED_COMMIT,
        "syntax-and-operators.md",
        "Text operators: section 2's headings and the modifiers its examples show.",
    )
    for name, modifiers, summary in rows:
        out += [
            "[[operator]]",
            f"name = {toml_string(name)}",
            f"modifiers = [{', '.join(toml_string(m) for m in modifiers)}]",
            f"summary = {toml_string(summary)}",
            "",
        ]
    return "\n".join(out).rstrip("\n") + "\n"


def generate(ai_siem: Path, side: Sidecar) -> dict[Path, str]:
    outputs = {
        OUT / "fields.toml": render_fields(build_fields(ai_siem, side)),
        OUT / "values.toml": render_values(build_values(ai_siem, side)),
        OUT / "functions.toml": render_functions(build_functions(ai_siem, side)),
        OUT / "commands.toml": render_commands(build_commands(ai_siem, side)),
        OUT / "shortcuts.toml": render_shortcuts(build_shortcuts(ai_siem, side)),
        OUT / "operators.toml": render_operators(build_operators(ai_siem, side)),
    }
    return outputs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ai-siem", type=Path, required=True, help="a Sentinel-One/ai-siem checkout")
    ap.add_argument("--check", action="store_true", help="compare with the committed files")
    ap.add_argument(
        "--allow-other-commit",
        action="store_true",
        help="read a checkout that is not the pinned commit",
    )
    args = ap.parse_args(argv)
    commit = head_commit(args.ai_siem)
    if commit != PINNED_COMMIT and not args.allow_other_commit:
        print(f"{args.ai_siem} is at {commit}, not the pinned {PINNED_COMMIT}", file=sys.stderr)
        return 2
    outputs = generate(args.ai_siem, read_sidecar(SIDECAR))
    stale = False
    for path, text in outputs.items():
        if args.check:
            current = path.read_text(encoding="utf-8") if path.exists() else ""
            if current != text:
                print(f"{path.relative_to(ROOT)} is out of date", file=sys.stderr)
                stale = True
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")
            rows = sum(1 for line in text.splitlines() if line.startswith("[["))
            print(f"wrote {path.relative_to(ROOT)} ({rows} rows)")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
