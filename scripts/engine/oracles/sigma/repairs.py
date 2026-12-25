"""Why a query that pySigma writes does not find what its rule means (meaning.py, meaning.toml).

Each cause is a repair: of the query's text, or of the events the query reads. A difference is
explained only where the repaired side finds what our module of the rule finds. None of this
needs pySigma.
"""

from __future__ import annotations

import collections
import json
import pathlib
import re
import tomllib

LIST = r'\((?:"(?:[^"\\]|\\.)*"(?:, )?)+\)|"(?:[^"\\]|\\.)*"'
NUMBER = r"-?\d+(?:\.\d+)?"


def empty_like(query: str) -> str:
    """EQL: `: ""` beside a `like` of the empty text, which alone finds it."""

    def also(match: re.Match) -> str:
        if '""' not in re.findall(r'"(?:[^"\\]|\\.)*"', match[2]):
            return match[0]
        return f'({match[0]} or {match[1]} : "")'

    return re.sub(rf"(\??[\w.]+) like~? ({LIST})", also, query)


def cased_fields(query: str) -> str:
    """ES|QL: two fields compared without regard to letter case."""
    query = re.sub(
        r"(CONTAINS|starts_with|ends_with)\((`[^`]+`), ?(`[^`]+`)\)",
        r"\1(to_lower(\2), to_lower(\3))",
        query,
    )
    return re.sub(r"(`[^`]+`)==(`[^`]+`)", r"to_lower(\1)==to_lower(\2)", query)


def one_type(query: str) -> str:
    """A number written as a text, where the query also compares its field with a text."""
    texts = set(re.findall(r'(`[^`]+`|[\w.?]+)\)? ?(?:==|in|like~?|:) ?\(?"', query))
    for name in texts:
        field = re.escape(name)
        query = re.sub(rf"(?<![\w.])({field}) ?== ?({NUMBER})\b", r'\1=="\2"', query)
        query = re.sub(
            rf"(?<![\w.])({field}) in \(((?:{NUMBER}(?:, )?)+)\)",
            lambda m: f"{m[1]} in (" + ", ".join(f'"{n}"' for n in m[2].split(", ")) + ")",
            query,
        )
    return query


def types_of(tests: list[tuple[str, list]]) -> dict[str, set[type]]:
    """What types each field is compared with, of the `(field, constants)` of a module's tests."""
    types: dict[str, set[type]] = collections.defaultdict(set)
    for field, constants in tests:
        # EQL's lowering compares a number both as itself and as its text.
        as_texts = {json.dumps(v) for v in constants if not isinstance(v, str)}
        types[field] |= {type(v) for v in constants if not (isinstance(v, str) and v in as_texts)}
    return types


def typed(types: dict[str, set[type]], events: list[dict]) -> list[dict]:
    """The events as an index holds them: a field has one type, that of what the query compares it
    with, and a text where that is one too."""

    def read(kinds: set, value):
        if isinstance(value, list):
            return [read(kinds, v) for v in value]
        if str in kinds:
            return str(value).lower() if isinstance(value, bool) else str(value)
        if kinds == {bool} and isinstance(value, str) and value.lower() in {"true", "false"}:
            return value.lower() == "true"
        if (
            kinds
            and kinds <= {int, float}
            and isinstance(value, str)
            and re.fullmatch(NUMBER, value)
        ):
            return float(value) if "." in value else int(value)
        return value

    return [
        {name: read(types.get(name, set()), value) for name, value in event.items()}
        for event in events
    ]


#: The repairs of a query's text. `typed` is one of the events instead.
QUERIES = {"empty-like": empty_like, "cased-fields": cased_fields, "one-type": one_type}
EVENTS = "typed"


def read_list(path: pathlib.Path) -> dict[str, list[str]]:
    """meaning.toml: the repairs of each backend."""
    with path.open("rb") as handle:
        entries = tomllib.load(handle)["difference"]
    found: dict[str, list[str]] = collections.defaultdict(list)
    for entry in entries:
        if set(entry) != {"id", "backend", "reason"} or not entry["reason"]:
            raise ValueError(f"{path.name}: an entry has an id, a backend and a reason: {entry}")
        if entry["id"] not in QUERIES and entry["id"] != EVENTS:
            raise ValueError(f"{path.name}: no repair is `{entry['id']}`")
        if entry["id"] in found[entry["backend"]]:
            raise ValueError(f"{path.name}: `{entry['id']}` of {entry['backend']} is there twice")
        found[entry["backend"]].append(entry["id"])
    return dict(found)


def unused(listed: dict[str, list[str]], used: set[tuple[str, str]]) -> list[str]:
    """The entries that explained nothing."""
    return [
        f"{repair} of {backend}"
        for backend, repairs in listed.items()
        for repair in repairs
        if (backend, repair) not in used
    ]
