#!/usr/bin/env python3
"""Reference reading of specs/mir.md: checks a mir::1.0 module and evaluates it on a trace.

    python3 scripts/mir_reference.py check module.json
    python3 scripts/mir_reference.py run module.json trace.json [environment.json]

Traces and environments are those of specs/mir.md#json-form. A trace is one run of the module's
schedule at ``now``, or every run of a streaming rule up to then. When the environment answers no
open value, ``run`` prints the result of every choice of their candidates.

This is written to be read beside the spec, not to be fast. Regular expressions are in
``mir_regex.py``.
"""

from __future__ import annotations

import base64
import binascii
import calendar
import copy
import decimal
import functools
import hashlib
import ipaddress
import itertools
import json
import math
import operator
import random
import re
import sys
import unicodedata
import urllib.parse
from datetime import datetime, timedelta, timezone, tzinfo
from fractions import Fraction
from pathlib import Path
from typing import Any
from zoneinfo import ZoneInfo

import mir_real
import mir_regex

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = ROOT / "schemas" / "mir.1.0.schema.json"
SECOND = 10**9
ORDERS = ("eq", "lt", "le", "gt", "ge")  # the operators on values; all others but `cidr` compare texts
UNITS = {"ns": 1, "us": 10**3, "ms": 10**6, "s": SECOND, "m": 60 * SECOND, "h": 3600 * SECOND, "d": 86400 * SECOND, "w": 604800 * SECOND}


class BadModule(Exception):
    """The module breaks the spec."""


class NoAnswer(Exception):
    """The environment gives no answer for a box, a reference, or an open value without candidates."""


class RunFails(Exception):
    """The run gives no rows: ``past: fail`` or ``on_fail: error``."""


class RuleOff(Exception):
    """The platform turned the rule off."""


# --- Values -------------------------------------------------------------------------------------


class _Missing:
    def __repr__(self) -> str:
        return "missing"


MISSING = _Missing()


class Time(int):
    """Nanoseconds since the epoch, in UTC."""


class Duration(int):
    """Nanoseconds."""


def duration(text: str) -> Duration:
    """Read ``1h30m``."""
    if not re.fullmatch(r"-?([0-9]+(ns|us|ms|s|m|h|d|w))+", text):
        raise BadModule(f"not a duration: {text!r}")
    total = sum(int(n) * UNITS[u] for n, u in re.findall(r"([0-9]+)(ns|us|ms|s|m|h|d|w)", text))
    total = -total if text.startswith("-") else total
    if fitting(total) is MISSING:
        raise BadModule(f"not a duration: {text!r} does not fit 64 bits of nanoseconds")
    return Duration(total)


def instant(text: str | Time) -> Time | _Missing:
    """Read an RFC 3339 time, or ``MISSING``, also past 64 bits of nanoseconds. One already read stays as it is."""
    if isinstance(text, Time):
        return text
    m = re.fullmatch(r"(\d{4}-\d\d-\d\d)[Tt ](\d\d:\d\d:\d\d)(?:\.(\d{1,9}))?([Zz]|[+-](?:[01]\d|2[0-3]):[0-5]\d)", text, re.ASCII)
    if not m:
        return MISSING
    try:
        at = datetime.fromisoformat(f"{m[1]}T{m[2]}{'+00:00' if m[4] in 'Zz' else m[4]}")
    except ValueError:
        return MISSING
    return fitting(Time(calendar.timegm(at.utctimetuple()) * SECOND + int((m[3] or "0").ljust(9, "0"))))


Address = ipaddress.IPv4Address | ipaddress.IPv6Address


def address(text: str) -> Address | _Missing:
    """Read an address, or ``MISSING``: no zone, and no number."""
    try:
        return ipaddress.ip_address(text) if re.fullmatch(r"[0-9A-Fa-f:.]+", text) else MISSING
    except ValueError:
        return MISSING


def network(text: str) -> ipaddress.IPv4Network | ipaddress.IPv6Network | _Missing:
    """Read an address and the length of its prefix, or ``MISSING``. Without a length it is a network of one."""
    start, slash, length = text.partition("/")
    base = address(start)
    if base is MISSING or (slash and not re.fullmatch(r"0|[1-9][0-9]{0,2}", length)):
        return MISSING
    if slash and int(length) > base.max_prefixlen:
        return MISSING
    return ipaddress.ip_network((base, int(length) if slash else base.max_prefixlen), strict=False)


def shown_address(value: Address) -> str:
    """The canonical form of an address: RFC 5952, all of it in hexadecimal."""
    if value.version == 6 and value.ipv4_mapped is not None:
        low = int(value) & 0xFFFFFFFF
        return f"::ffff:{low >> 16:x}:{low & 0xFFFF:x}"
    return str(value)


def clock_of(zone: str) -> tzinfo:
    """A time zone: a name of the IANA database, or a fixed offset (specs/mir.md#traces-rows-and-environments)."""
    if found := re.fullmatch(r"([+-])([01][0-9]|2[0-3]):([0-5][0-9])", zone):
        ahead = timedelta(hours=int(found[2]), minutes=int(found[3]))
        return timezone(-ahead if found[1] == "-" else ahead)
    return ZoneInfo(zone)


def moment(at: Time, zone: str = "UTC") -> datetime:
    """The calendar time of *at*, to the second."""
    utc = datetime(1970, 1, 1, tzinfo=timezone.utc) + timedelta(seconds=at // SECOND)
    return utc.astimezone(clock_of(zone))


def as_text(value: Any) -> str:
    """A value as text (specs/mir.md#values)."""
    if isinstance(value, str):
        return value
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, Time):
        fraction = f"{value % SECOND:09d}".rstrip("0")
        return moment(value).strftime("%Y-%m-%dT%H:%M:%S") + (f".{fraction}" if fraction else "") + "Z"
    if isinstance(value, Duration):
        return shown_duration(value)
    if isinstance(value, (ipaddress.IPv4Address, ipaddress.IPv6Address)):
        return shown_address(value)
    if isinstance(value, float):
        return "0" if value == 0 else canonical_text(value).removesuffix(".0")
    if isinstance(value, (list, dict)):
        return json_of(value)
    return str(value)


def json_of(value: Any) -> str:
    """A value as ``to_json`` writes it: the canonical form of a constant, with names in the order of their code points."""
    return canonical_text(shown(value), order=str)


def shown_duration(value: int) -> str:
    """The shortest spelling of a duration."""
    left, text = abs(value), ""
    for unit in ("d", "h", "m", "s", "ms", "us", "ns"):
        count, left = divmod(left, UNITS[unit])
        text += f"{count}{unit}" if count else ""
    return ("-" if value < 0 else "") + (text or "0s")


def shown(value: Any) -> Any:
    """A value as JSON, for output."""
    if value is MISSING:
        return None
    if isinstance(value, list):
        return [shown(v) for v in value]
    if isinstance(value, dict):
        return {k: shown(v) for k, v in value.items()}
    return value if isinstance(value, (str, bool, float)) or type(value) is int else as_text(value)


def read(value: Any) -> Any:
    """A JSON value of a trace, a constant or an answer. ``{"type", "value"}`` types a value."""
    if value is None:
        return MISSING
    if isinstance(value, dict) and set(value) == {"type", "value"}:
        return typed(value["value"], value["type"])
    if isinstance(value, dict):
        return {k: read(v) for k, v in value.items()}
    return [read(v) for v in value] if isinstance(value, list) else file_number(value)


def plain(value: Any) -> Any:
    """A constant's JSON as it stands: only a trace and an environment type their values."""
    if isinstance(value, dict):
        return {k: plain(v) for k, v in value.items()}
    return MISSING if value is None else [plain(v) for v in value] if isinstance(value, list) else file_number(value)


def file_number(value: Any) -> Any:
    """A value of a file: a whole number in digits that does not fit an ``int`` is a ``real`` (specs/mir.md#values)."""
    return nearest(value) if type(value) is int and fitting(value) is MISSING else value


def fitting(value: Any) -> Any:
    """A result, or ``MISSING`` for a whole number, time or duration that does not fit 64 bits."""
    return MISSING if isinstance(value, int) and not -(2**63) <= value < 2**63 else value


def nearest(value: Fraction | int) -> Any:
    """The double nearest to an exact number, half to even, or ``MISSING`` past the greatest one."""
    try:
        return float(Fraction(value))
    except OverflowError:
        return MISSING


def spelled(value: Any) -> Any:
    """A key or a payload value as it is shown: a whole number that fits an ``int`` is that ``int``."""
    if isinstance(value, list):
        return [spelled(v) for v in value]
    if isinstance(value, dict):
        return {k: spelled(v) for k, v in value.items()}
    if isinstance(value, float) and value.is_integer() and fitting(int(value)) is not MISSING:
        return int(value)
    return value


def sort_of(values: list) -> Any:
    """How to give an exact number computed from these: as an ``int``, a ``real``, a time or a duration; ``MISSING`` for a mix."""
    clocks = {type(v) if isinstance(v, (Time, Duration)) else None for v in values}
    if len(clocks) > 1:
        return MISSING
    return clocks.pop() or (nearest if any(isinstance(v, float) for v in values) else int)


def total(values: list) -> Any:
    """A sum, added exactly and rounded once."""
    give = sort_of(values)
    return MISSING if give in (MISSING, Time) else fitting(give(sum(map(Fraction, values))))


def typed(value: Any, kind: str | None) -> Any:
    """A constant of a type JSON does not have."""
    if kind is None:
        return plain(value)
    out = {"time": instant, "duration": duration, "ip": address, "real": lambda v: v if isinstance(v, float) else nearest(v)}[kind](value)
    if out is MISSING:
        raise BadModule(f"not a {kind}: {value!r}")
    return out


def one_value(value: Any) -> Any:
    """A list of one value is that value."""
    while isinstance(value, list) and len(value) == 1:
        value = value[0]
    return value


def listed(value: Any) -> list:
    """A value as a list."""
    return value if isinstance(value, list) else [value]


def axis(value: Any) -> type | None:
    """What two values have a distance in: numbers, times or durations; ``None`` for a value that has none."""
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    return type(value) if isinstance(value, (Time, Duration)) else float


def distance(a: Any, b: Any, *limits: Any) -> Fraction | None:
    """What lies from *a* to *b* (specs/mir.md#limits): a duration between two times or two durations, a number
    between two numbers. ``None`` where they have none, or where one of the *limits* is of the other kind."""
    of = axis(a)
    if of is None or axis(b) is not of or any(m is not None and isinstance(m, Duration) != (of is not float) for m in limits):
        return None
    return Fraction(b) - Fraction(a)


def passes(a: Any, b: Any, most: Any, stays: bool) -> bool:
    """Whether what lies between *a* and *b* passes the limit *most*: more than it, or as much unless that *stays*.
    Nothing passes where there is no limit, or one that does not measure them."""
    away = None if most is None else distance(a, b, most)
    return away is not None and (abs(away) > most or (abs(away) == most and not stays))


def number(value: Any) -> Any:
    """A value read as a number, or ``MISSING``."""
    if isinstance(value, (int, float)) and not isinstance(value, (bool, Time, Duration)):
        return value
    if isinstance(value, str) and re.fullmatch(r"[+-]?([0-9]+\.?[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?", value):
        if math.isinf(float(value)):
            return MISSING  # past the greatest double
        return file_number(int(value)) if re.fullmatch(r"[+-]?[0-9]+", value) else float(value)
    return MISSING


RANKS = ("missing", "bool", "number", "duration", "time", "ip", "string", "list", "map")


def key(value: Any) -> tuple:
    """A typed, hashable form: equal exactly when two values are the same key, and ordered."""
    value = one_value(value)
    if value is MISSING:
        kind, body = "missing", 0
    elif isinstance(value, bool):
        kind, body = "bool", value
    elif isinstance(value, Time):
        kind, body = "time", int(value)
    elif isinstance(value, Duration):
        kind, body = "duration", int(value)
    elif isinstance(value, (int, float)):
        kind, body = "number", value
    elif isinstance(value, str):
        kind, body = "string", value
    elif isinstance(value, list):
        kind, body = "list", tuple(key(v) for v in value)
    elif isinstance(value, dict):
        kind, body = "map", tuple(sorted((k, key(v)) for k, v in value.items()))
    else:
        kind, body = "ip", (value.version, int(value))
    return (RANKS.index(kind), body)


def ascii_fold(text: str) -> str:
    """Fold A to Z only."""
    return "".join(c.lower() if "A" <= c <= "Z" else c for c in text)


# Simple foldings that Python has no function for: `casefold` gives several characters for these.
FOLDS = {"\u1fd3": "\u0390", "\u1fe3": "\u03b0", "\ufb05": "\ufb06"}


def one_of(c: str, *mapped: str) -> str:
    """The first of some mappings of a character that is one character, or itself."""
    return next((m for m in mapped if len(m) == 1), c)


def simple_fold(text: str) -> str:
    """Fold each character to one character."""
    return "".join(FOLDS.get(c) or one_of(c, c.casefold(), c.lower()) for c in text)


def simple_case(text: str, name: str) -> str:
    """Each character's simple lower or upper case."""
    if name == "lower":
        return "".join("i" if c == "\u0130" else one_of(c, c.lower()) for c in text)
    return "".join(one_of(c, c.upper(), c.title()) for c in text)


# Unicode's White_Space: `str.isspace` and `\s` also take U+001C to U+001F.
BLANKS = "\t\n\v\f\r \x85\xa0\u1680\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008\u2009\u200a\u2028\u2029\u202f\u205f\u3000"


def letter_or_digit(c: str) -> bool:
    """Whether Unicode calls a character a letter or a digit."""
    return unicodedata.category(c)[0] == "L" or unicodedata.category(c) == "Nd"


def stretches(text: str, of: Any) -> list[tuple[int, int]]:
    """Where the longest runs of such characters stand."""
    found, start = [], None
    for i, c in enumerate(text + "\0"):
        inside = i < len(text) and of(c)
        if inside and start is None:
            start = i
        elif not inside and start is not None:
            found.append((start, i))
            start = None
    return found


FOLD = {"exact": str, "ascii": ascii_fold, "simple": simple_fold, "full": str.casefold}
TOKENIZERS: dict[str, Any] = {
    "letters_digits": letter_or_digit,
    "ascii": lambda c: c.isascii() and c.isalnum(),
    "letters_digits_underscore": lambda c: c == "_" or letter_or_digit(c),
    "not_space": lambda c: c not in BLANKS,
    # Near enough for letters of European scripts: Python has no table of word breaks.
    "uax29": r"(?:\w|(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d))+",
}


def cut(text: str, words: Any) -> list[tuple[int, int]]:
    """Where the words of a text stand, by a tokenizer or a pattern of one word."""
    if callable(words):
        return stretches(text, words)
    if words == TOKENIZERS["uax29"]:
        spans = [m.span() for m in re.finditer(words, text)]
        return [(a, b) for a, b in spans if any(map(letter_or_digit, text[a:b]))]
    try:
        tree, groups, _ = mir_regex.read("pcre", words, seen=False)
    except mir_regex.NotRead as why:
        raise BadModule(f"the tokenizer {words!r} is not read: {why}") from why
    return [m[0] for m in mir_regex.matches("pcre", tree, groups, text, alike) if m[0][0] < m[0][1]]


# --- Structure ----------------------------------------------------------------------------------

DROPPED = ("at", "via", "written", "reason")
NAMED = ("plans", "tokenizers", "names")  # objects whose keys are names, which may be any word
DEFAULTS: dict[str, dict[str, Any]] = {
    "source": {"clock": "time", "window": "run"},
    "alerts": {"clock": "time", "window": "run"},
    "expand": {"maps": "one"},
    "hop": {"partial": "keep"},
    "keep": {"ties": "pick", "past": "cut", "per": []},
    "join": {"clash": "left"},
    "sequence": {"in_order": True, "reuse": False},
    "test": {"match": "any", "elements": "any", "negated": False, "case": "exact", "flags": "", "wildcards": "*?"},
    "present": {"empty_list": False},
    "agg": {"skip_missing": True, "empty": "missing", "one": "missing"},
    "step": {"times": 1},
    "box": {"reads": "outside", "same_answer": "never", "rows": "any"},
    "alert": {"trigger": {"op": "gt", "count": 0}},
    "every": {"edges": "[)"},
    "stream": {"edges": "[]"},
    "concat": {"missing": "spread"},
    "capture": {"no_match": "missing"},
    "cast": {"on_fail": "missing", "fraction": "cut"},
}


def nodes(part: Any):
    """Every object of a module, parents first; what a constant holds is no part of it."""
    if isinstance(part, dict):
        yield part
        for key, value in part.items():
            if key != "const":
                yield from nodes(value)
    elif isinstance(part, list):
        for value in part:
            yield from nodes(value)


def kind_of(part: dict) -> str:
    """Which of DEFAULTS an object takes."""
    if "node" in part or "call" in part:
        return part.get("node") or part["call"]
    if "by" in part and "input" in part and "name" in part:
        return "step"
    if "schedule" in part and "unit" in part:
        return "alert"
    return next((k for k in ("test", "present", "agg", "box", "stream") if k in part), "every" if "lookback" in part else "")


def canonical(part: Any) -> Any:
    """The canonical form, before canonical_text writes it."""
    if isinstance(part, list):
        return [canonical(v) for v in part]
    if not isinstance(part, dict):
        return part
    if "const" in part:
        return {k: v for k, v in part.items() if k not in DROPPED}
    kind = kind_of(part)
    defaults = {**DEFAULTS.get(kind, {}), **({"list_key": "whole"} if "node" in part else {})}
    strings = ("prefix", "suffix", "contains", "glob", "regex", "word")
    if kind == "test" and part["op"] in strings:
        del defaults["case"]
    if kind == "agg" and part["agg"] in ("list", "set"):
        defaults["empty"] = "list"
    if kind == "step" and "within" in part:
        del defaults["times"]
    same = lambda a, b: type(a) is type(b) and a == b  # noqa: E731 -- 0 is not False
    fixed = {"empty"} if kind == "agg" else {"example"} if "open" in part else set()

    def under(k: str, v: Any) -> Any:
        if k in fixed:
            return v
        return {name: canonical(p) for name, p in v.items()} if k in NAMED and isinstance(v, dict) else canonical(v)

    form = {k: under(k, v) for k, v in part.items() if k not in DROPPED}
    return {k: v for k, v in form.items() if not (k in defaults and same(v, defaults[k]))}


def utf16(name: str) -> bytes:
    """What RFC 8785 sorts names by."""
    return name.encode("utf-16-be", "surrogatepass")


def canonical_text(part: Any, order: Any = utf16) -> str:
    """A canonical form as one text: RFC 8785, but every number keeps its type and its value (specs/mir.md#json-form)."""
    if isinstance(part, dict):
        members = sorted(part.items(), key=lambda member: order(member[0]))
        return "{" + ",".join(f"{canonical_text(k)}:{canonical_text(v, order)}" for k, v in members) + "}"
    if isinstance(part, list):
        return "[" + ",".join(canonical_text(v, order) for v in part) + "]"
    if not isinstance(part, float):
        return json.dumps(part, ensure_ascii=False)
    if part == 0:
        return "-0.0" if math.copysign(1, part) < 0 else "0.0"
    sign, digits, power = decimal.Decimal(repr(part)).normalize().as_tuple()
    text, point = "".join(map(str, digits)), len(digits) + int(power)
    if not -6 < point <= 21:
        out = f"{text[0]}{'.' if text[1:] else ''}{text[1:]}e{point - 1:+d}"
    elif point <= 0:
        out = f"0.{'0' * -point}{text}"
    else:
        out = f"{text[:point].ljust(point, '0')}.{text[point:] or '0'}"
    return "-" * sign + out


def check(module: Any, what: str = "module") -> list[str]:
    """What is wrong with the structure of a module, a trace or an environment; empty when it is well formed."""
    import jsonschema

    schema = json.loads(SCHEMA.read_text(encoding="utf-8"))
    # A duration that does not fit 64 bits of nanoseconds is refused, which no pattern can say.
    checker = jsonschema.FormatChecker(formats=())  # ours alone
    checker.checks("duration-of-64-bits", raises=BadModule)(lambda text: not isinstance(text, str) or duration(text) is not None)
    for name in ("duration", "length_duration", "positive_duration"):
        schema["$defs"][name]["format"] = "duration-of-64-bits"
    schema = {**schema, "$ref": f"#/$defs/{what}"} if what != "module" else schema
    if what != "module":
        schema = {k: schema[k] for k in ("$schema", "$ref", "$defs")}
    found = [
        f"{'.'.join(map(str, error.absolute_path)) or what}: {error.message[:300]}"
        for error in jsonschema.Draft202012Validator(schema, format_checker=checker).iter_errors(module)
    ]
    if beyond_doubles(module):
        found.append(f"{what}: a number beyond the greatest double")
    elif what == "module" and past_int(module):
        found.append("module: a whole number that does not fit an int")
    if not found and what != "module":
        found = unreadable(module, what)
    if found or what != "module":
        return found
    found = times_beyond(module)
    plans, opened = module["plans"], {}
    for name in module.get("once", []):
        if name not in plans:
            found.append(f"once: no plan {name!r}")
    for name, plan in plans.items():
        for part in nodes(plan):
            if part.get("node") == "ref" and part["plan"] not in plans:
                found.append(f"plans.{name}: no plan {part['plan']!r}")
            wanted = part.get("tokenizer") or []
            if isinstance(wanted, dict):  # an open "any" names none
                wanted = [] if wanted["open"] == "any" else wanted["open"]
            for cut in listed(wanted):
                if cut not in {**TOKENIZERS, **module.get("tokenizers", {})}:
                    found.append(f"plans.{name}: no tokenizer {cut!r}")
            if part.get("node") == "sequence" and may_be(part["pick"], "pending"):
                found += [f"plans.{name}: pending needs {k}: {str(not v).lower()}" for k, v in (("in_order", False), ("reuse", True)) if may_be(part.get(k), v)]
            renames = list(part.get("names", {}).values()) if part.get("node") == "join" else []
            if len(renames) != len(set(renames)):
                found.append(f"plans.{name}: a name twice in names")
            for listing in ("set", "keys", "state", "aggs", "steps"):
                items = part.get(listing) or []
                names = [p[0] for p in items if isinstance(p, list) and len(p) == 2]
                names += [p["name"] for p in items if isinstance(p, dict) and "name" in p]
                if len(names) != len(set(names)):
                    found.append(f"plans.{name}: a name twice in {listing}")
            if part.get("node") == "sequence":
                settled, until = part.get("settled"), [part["until"]] if "until" in part else []
                if len({len(p["by"]) for p in [*part["steps"], *until]}) > 1:
                    found.append(f"plans.{name}: keys of different lengths in by")
                if part["steps"][-1].get("forbid") and settled is None:
                    found.append(f"plans.{name}: a forbidden last step needs settled")
                if may_be(settled, True) and part["within"] is None:
                    found.append(f"plans.{name}: settled: true needs within")
    for rail in (module["alert"] or {}).get("guardrails", []):
        if rail.get("of", "main") not in plans:
            found.append(f"alert.guardrails: no plan {rail['of']!r}")
    for part in nodes(module):
        if "const" in part and "type" in part:
            try:
                typed(part["const"], part["type"])
            except (BadModule, TypeError, ValueError):
                found.append(f"a constant is not of type {part['type']}: {part['const']!r}")
        if "open" in part and "id" in part:
            size = part["open"] if part["open"] == "any" else len(part["open"])
            if opened.setdefault(part["id"], size) != size:
                found.append(f"open value {part['id']!r}: lists of different lengths")
    uses = {name: {p["plan"] for p in nodes(plan) if p.get("node") == "ref"} for name, plan in plans.items()}
    for name in plans:
        seen, front = set(), {name}
        while front:
            front = set().union(*(uses.get(n, set()) for n in front)) - seen
            seen |= front
        if name in seen:
            found.append(f"plans.{name}: refers to itself")
    return found or not_given(module)


def may_be(option: Any, value: Any) -> bool:
    """Whether an option is a value, or has it among the candidates of an open value."""
    listing = isinstance(option, dict) and option["open"] != "any"
    return any(v is value or isinstance(v, str) and v == value for v in (option["open"] if listing else [option]))


def beyond_doubles(part: Any) -> bool:
    """Whether a number that is past the greatest double stands anywhere in a file."""
    if isinstance(part, (dict, list)):
        return any(map(beyond_doubles, part.values() if isinstance(part, dict) else part))
    return isinstance(part, (int, float)) and not abs(part) <= sys.float_info.max


def past_int(part: Any) -> bool:
    """Whether a whole number that does not fit an ``int`` is written anywhere in a file."""
    if isinstance(part, (dict, list)):
        return any(map(past_int, part.values() if isinstance(part, dict) else part))
    return type(part) is int and fitting(part) is MISSING


def as_reals(part: Any) -> Any:
    """A part of an environment for a place in a module: there a whole number past an ``int`` is a ``real``."""
    if isinstance(part, dict):
        return {k: as_reals(v) for k, v in part.items()}
    return [as_reals(v) for v in part] if isinstance(part, list) else file_number(part)


def typed_wrong(part: Any) -> list[str]:
    """The ``{"type", "value"}`` of a trace or an environment that are no value of their type."""
    if isinstance(part, dict) and set(part) == {"type", "value"}:
        try:
            typed(part["value"], part["type"])
        except (BadModule, KeyError, TypeError, ValueError):
            return [f"not a {part['type']}: {part['value']!r}"]
        return []
    if not isinstance(part, (dict, list)):
        return []
    return [f for v in (part.values() if isinstance(part, dict) else part) for f in typed_wrong(v)]


def unreadable(part: dict, what: str) -> list[str]:
    """The times and typed values of a trace or an environment that are none."""
    times = []
    if what == "trace":
        times = [part["now"], *part.get("runs", []), *(e[k] for e in part["events"] for k in ("time", "arrived") if k in e)]
    return [f"{what}: not a time: {t!r}" for t in times if instant(t) is MISSING] + [f"{what}: {f}" for f in typed_wrong(part)]


def times_beyond(module: dict) -> list[str]:
    """The times of a module's schedule that 64 bits of nanoseconds do not hold."""
    schedule = (module["alert"] or {}).get("schedule", {})
    times = [schedule[k] for k in ("begins", "ends") if k in schedule]
    times += [t["start"] + "Z" for t in schedule.get("times", []) if "start" in t]
    return [f"alert.schedule: not a time: {t!r}" for t in times if instant(t) is MISSING]


def put(part: Any, at: dict, value: Any) -> Any:
    """A copy of a module with *value* in the place of *at*."""
    if part is at:
        return value
    if isinstance(part, dict):
        return {k: put(v, at, value) for k, v in part.items()}
    return [put(v, at, value) for v in part] if isinstance(part, list) else part


def refuse_answers(module: dict, environment: dict) -> None:
    """Refuses an answer to an open ``any`` that its key does not take: nothing acts on it."""
    given = environment.get("open", {})
    for part in nodes(module):
        if part.get("open") != "any" or not (part["id"] in given or "example" in part):
            continue
        answer = given.get(part["id"], {"value": part.get("example")})
        if not isinstance(answer, dict) or set(answer) != {"value"}:  # as the number of a candidate, where there is none
            found = ["its answer is written under value, and alone"]
        elif not check(put(module, part, {"const": None})):  # a term takes any value
            found = typed_wrong(answer["value"]) + ["a number beyond the greatest double"] * beyond_doubles(answer["value"])
        elif isinstance(answer["value"], dict) and {"open", "value"} & answer["value"].keys():
            found = ["its answer is not open and says no from"]
        else:
            found = check(put(module, part, as_reals(answer["value"])))
        if found:
            raise NoAnswer(f"open value {part['id']!r} does not take {answer!r}: {found[0]}")


def not_given(module: dict) -> list[str]:
    """The names that terms read where nothing gives them, in a module whose plans end."""
    plans, wants = module["plans"], {}

    def of_plan(name: str) -> set[tuple[str, str]]:
        if name not in wants:
            wants[name] = needs(plans[name])
        return wants[name]

    def needs(part: Any) -> set[tuple[str, str]]:
        """What a part reads and nothing in it gives."""
        if isinstance(part, list):
            return set().union(*map(needs, part)) if part else set()
        if not isinstance(part, dict) or "const" in part:
            return set()
        if part.get("node") == "ref":
            return set() if part["plan"] in module.get("once", []) else of_plan(part["plan"])
        found = {(kind, part[kind]) for kind in ("param", "element") if isinstance(part.get(kind), str)}
        if ("field" in part or "held" in part) and "of" in part:
            found.add(("of", part["of"]))
        steps = part.get("node") == "sequence"
        for key, child in part.items():
            gives: set[tuple[str, str]] = set()
            if (part.get("node") == "apply" and key == "plan") or key == "scalar":
                gives = {("param", name) for name, _ in part.get("params", [])}
            elif part.get("node") == "join" and key == "where":
                gives = {("of", "left"), ("of", "right")}
            elif key in ("where", "do") and "as" in part and ({"some", "every"} & part.keys() or part.get("call") in ("list_map", "list_filter")):
                gives = {("element", part["as"])}
            elif key == "order" and part.get("agg") in ("list", "set"):
                gives = {("element", "value")}
            elif key == "holds" and "box" in part:
                gives = {("param", "answer")}
            if steps and key == "steps":
                for i, step in enumerate(child):
                    found |= needs({k: v for k, v in step.items() if k != "where"})
                    # A where names no forbidden step and not its own; a step that is not forbidden, only earlier ones.
                    others = {("of", s["name"]) for j, s in enumerate(child) if not s.get("forbid") and (j < i or j > i and step.get("forbid"))}
                    found |= needs(step.get("where", {})) - others
            else:
                found |= needs(child) - gives
        return found

    alone = {"main", *module.get("once", []), *(r.get("of", "main") for r in (module["alert"] or {}).get("guardrails", []))}
    found = {f"plans.{plan}: nothing gives {kind} {name!r}" for plan in alone for kind, name in of_plan(plan)}
    return sorted(found | {f"alert: nothing gives {kind} {name!r}" for kind, name in needs(module["alert"])})


# --- Meaning ------------------------------------------------------------------------------------

Row = dict[str, Any]
Tuple = tuple[Row, frozenset]


def kleene_all(values: Any) -> bool | None:
    """False if one is false, else unknown if one is unknown, else true."""
    values = list(values)
    return False if False in values else None if None in values else True


def kleene_any(values: Any) -> bool | None:
    """True if one is true, else unknown if one is unknown, else false."""
    values = list(values)
    return True if True in values else None if None in values else False


def negate(value: bool | None) -> bool | None:
    """Unknown stays unknown."""
    return None if value is None else not value


class Scope:
    """What a term can read: a row, the rows of other sides, parameters and list elements."""

    def __init__(self, row: Row, outer: Scope | None = None, **more: dict) -> None:
        self.row = row
        self.of = {**(outer.of if outer else {}), **more.get("of", {})}
        self.params = {**(outer.params if outer else {}), **more.get("params", {})}
        self.elements = {**(outer.elements if outer else {}), **more.get("elements", {})}


class Run:
    """One run of a module on a trace, in one environment."""

    def __init__(self, module: dict, trace: dict, environment: dict | None = None) -> None:
        """*trace* is what one run sees: a streaming rule has a run for each event (:func:`runs`)."""
        env = environment or {}
        self.module, self.references, self.boxes = module, env.get("references", {}), env.get("boxes", {})
        self.opened, self.pick_by = env.get("open", {}), env.get("pick", "first")
        self.random = random.Random(self.pick_by if isinstance(self.pick_by, int) else 0)
        self.once: dict[str, list[Tuple]] = {}
        self.estimated = False
        self.now = typed(trace["now"], "time")
        self.start: Any = MISSING
        self.end: Any = MISSING
        schedule = module["alert"]["schedule"] if module["alert"] else {}
        self.stream = "stream" in schedule
        self.edges = self.option(schedule.get("edges"), "[]" if self.stream else "[)")
        if schedule:
            snap = self.limit(schedule.get("snap"), 1)
            end = instant(trace.get("from", trace["now"])) - self.limit(schedule.get("delay"), 0)
            back = self.limit(schedule.get("lookback"))
            self.end = Time(end // snap * snap)
            self.start = MISSING if back is None else Time((end - back) // snap * snap)
        self.events: list[Row] = []
        for event in trace["events"]:
            row = there(event.get("fields", {}))
            at = typed(event["time"], "time")
            arrived = typed(event["arrived"], "time") if "arrived" in event else at
            if arrived <= self.now:
                self.events.append({**row, "$time": at, "$arrived": arrived, "$id": event["id"], "$source": event["source"]})

    def reads(self, event: Row) -> bool:
        """Whether a source of the module names an event's."""
        return any(named(event["$source"], names) for names in sources(self.module))

    # Environments

    def choose(self, options: list) -> Any:
        """The engine's pick."""
        if self.pick_by == "first":
            return options[0]
        return options[-1] if self.pick_by == "last" else self.random.choice(options)

    def one_of(self, values: list, like: Any) -> Any:
        """The engine's pick among the values that are the same key as this one, such as `0` and `0.0`."""
        return self.choose([v for v in values if key(v) == key(like)])

    def option(self, value: Any, default: Any = None) -> Any:
        """An option or limit without its wrapping: a set value, or the candidate chosen."""
        if value is None:
            return default
        if isinstance(value, dict) and "open" in value:
            chosen = self.opened.get(value["id"], 0)
            if isinstance(chosen, dict):
                return chosen["value"]
            if value["open"] == "any" and "example" in value:
                return self.option(value["example"])
            if value["open"] == "any":
                raise NoAnswer(f"open value {value['id']!r}")
            return self.option(value["open"][chosen])
        return value["value"] if isinstance(value, dict) and "value" in value else value

    def limit(self, value: Any, default: Any = None) -> Any:
        """A limit, with a duration as a :class:`Duration`."""
        value = self.option(value, default)
        return duration(value) if isinstance(value, str) else value

    def answer(self, box: dict, scope: Scope) -> Any:
        """The environment's answer for a box and its arguments."""
        given = self.boxes.get(box["box"])
        if given is None:
            raise NoAnswer(f"box {box['box']!r}")
        args = [visible(scope.row) if t.get("row") is True else shown(self.term(t, scope)) for t in unnamed(box.get("args", []))]
        told = lambda values: key(read(shown(read(values))))  # noqa: E731 -- as arguments are shown: a typed value by its text
        same = [case["gives"] for case in given.get("cases", []) if told(case["args"]) == told(args) and len(case["args"]) == len(args)]
        if not same and "else" not in given:
            raise NoAnswer(f"box {box['box']!r} for {json.dumps(args, ensure_ascii=False)}")
        return read(same[0] if same else given["else"])

    # Terms

    def term(self, term: dict, scope: Scope) -> Any:
        """The value of a term."""
        if "open" in term:
            example = {"value": term["example"]} if term["open"] == "any" and "example" in term else 0
            chosen = self.opened.get(term["id"], example)
            return read(chosen["value"]) if isinstance(chosen, dict) else self.term(self.option(term), scope)
        if "field" in term:
            return one_value(column(scope.of[term["of"]] if "of" in term else scope.row, term["field"]))
        if "held" in term:
            return column(scope.of[term["of"]] if "of" in term else scope.row, term["held"])
        if "const" in term:
            return typed(term["const"], term.get("type"))
        if "call" in term:
            return self.call(term, scope)
        if "choose" in term:
            for when, then in term["choose"]:
                if self.holds(when, scope):
                    return self.term(then, scope)
            return self.term(term["else"], scope) if "else" in term else MISSING
        if "bool" in term:
            value = self.predicate(term["bool"], scope)
            return MISSING if value is None else value
        if "scalar" in term:
            params = {name: self.term(t, scope) for name, t in term.get("params", [])}
            rows = self.plan(term["scalar"], Scope({}, scope, params=params))
            return one_value(column(self.choose(rows)[0], term["column"])) if rows else MISSING
        if "run" in term:
            return {"now": self.now, "start": self.start, "end": self.end}[term["run"]]
        if "param" in term:
            return scope.params[term["param"]]
        if "element" in term:
            return scope.elements[term["element"]]
        if "row" in term:
            columns = [value for name, value in scope.row.items() if not hidden(name) and value is not MISSING]
            return columns if term["row"] == "columns" else [v for value in columns for v in leaves(value)]
        return self.answer(term, scope)

    def call(self, term: dict, scope: Scope) -> Any:
        """A function of the core table."""
        name = term["call"]
        # A `bin`'s origin is read like an argument, also where the value is missing.
        args = [self.term(a, scope) for a in [*term["args"], *([term["origin"]] if "origin" in term else [])]]
        if name == "coalesce":
            skipped = [MISSING, ""] if self.option(term.get("empty"), False) else [MISSING]
            return next((a for a in args if not any(a is s or (s == "" and a == "") for s in skipped)), MISSING)
        if name == "list":
            return [a for a in args if a is not MISSING]
        if name == "list_concat":
            return [v for a in args if a is not MISSING for v in listed(a) if v is not MISSING]
        if name in ("least", "greatest"):
            args = [v for v in map(one_value, args) if v is not MISSING]
            return MISSING if not args or any(isinstance(a, list) for a in args) else (min if name == "least" else max)(args, key=key)
        if name == "concat" and self.option(term.get("missing"), "spread") != "spread":
            args = [self.option(term["missing"]) if a is MISSING else a for a in args]
        args = args if name in ANY_VALUE else [one_value(a) for a in args]
        if any(a is MISSING for a in args):
            return MISSING
        if name not in ANY_VALUE and any(isinstance(a, list) for a in args) and not (name == "cast" and term["to"] == "list"):
            if term.get("lists") != "each" or any(isinstance(a, list) for a in args[1:]):
                return MISSING
            each = [v for v in map(one_value, args[0]) if v is not MISSING and not isinstance(v, list)]
            values = [fitting(self.function(name, term, [v, *args[1:]], scope)) for v in each]
            return [x for v in values for x in (v if isinstance(v, list) else [v]) if x is not MISSING]
        return fitting(self.function(name, term, args, scope))

    def failed(self, term: dict) -> Any:
        """A conversion that failed."""
        if self.option(term.get("on_fail"), "missing") == "error":
            raise RunFails(term["call"])
        return MISSING

    def function(self, name: str, term: dict, args: list, scope: Scope) -> Any:
        """A core function on values none of which is missing."""
        value = args[0] if args else None
        text = as_text(value) if name in TEXT_FUNCTIONS else ""
        if name in ("lower", "upper"):
            case = self.option(term["case"])
            if case == "ascii":
                return ascii_fold(text) if name == "lower" else re.sub("[a-z]+", lambda m: m[0].upper(), text)
            if case == "simple":
                return simple_case(text, name)
            return text.lower() if name == "lower" else text.upper()
        if name in ("length", "substring", "truncate"):
            unit = self.option(term.get("unit"), "char")
            codec, width = {"byte": ("utf-8", 1), "utf16": ("utf-16-le", 2), "char": ("utf-32-le", 4)}[unit]
            data = text.encode(codec, "surrogatepass")
            size = len(data) // width
            if name == "length":
                return size
            if name == "truncate":
                most = self.limit(term["max"])
                if size > most and self.option(term["past"]) == "missing":
                    return MISSING
                return data[: most * width].decode(codec, "ignore")
            places = [self.argument(a, "whole") for a in args[1:]]
            if MISSING in places:
                return MISSING
            start = max(places[0], 0)
            stop = max(places[0] + places[1], 0) if len(places) > 1 else size
            return data[start * width : stop * width].decode(codec, "ignore")
        if name == "concat":
            return "".join(as_text(a) for a in args)
        if name == "trim":
            trimmed = {"both": text.strip, "start": text.lstrip, "end": text.rstrip}[self.option(term.get("side"), "both")]
            return trimmed(term.get("chars", BLANKS))
        if name == "replace":
            what, new, first = as_text(args[1]), as_text(args[2]), self.option(term.get("first"), False)
            if "dialect" in term:
                found, names = self.matches(what, term, text, True, not first)
                return replaced(text, found, lambda m: filled(new, m, names, text))
            return replaced(text, occurrences(text, what, FOLD[self.option(term.get("case"), "exact")], first), lambda _: new)
        if name == "capture":
            group, every = term.get("group", 0), self.option(term.get("all"), False)
            empty = self.option(term.get("no_match")) == "empty"
            found, names = self.matches(term["pattern"], term, text, True, every)
            if group == "named":
                held = [{k: mir_regex.value(m, n, text) for k, n in names.items()} for m in found]
                values = [{k: v or "" for k, v in groups.items() if v is not None or empty} for groups in held]
                none: Any = dict.fromkeys(names, "")
            else:
                which = names.get(group, -1) if isinstance(group, str) else group
                values = [v for m in found if which >= 0 and (v := mir_regex.value(m, which, text)) is not None]
                none = ""
            if every:
                values = values[: self.limit(term["max"])] if "max" in term else values
                return values or ([] if empty else MISSING)
            return values[0] if values else none if empty else MISSING
        if name == "split":
            separator = as_text(args[1])
            return text.split(separator) if separator else [text]
        if name == "join":
            texts = [one_value(v) for v in [args[1], *listed(value)]]
            if any(v is MISSING or isinstance(v, list) for v in texts):
                return MISSING  # one of them has no text
            return as_text(texts[0]).join(map(as_text, texts[1:]))
        if name == "cast":
            out = fitting(self.cast(value, term["to"], term.get("unit"), self.option(term.get("fraction"), "cut")))
            return self.failed(term) if out is MISSING else out
        if name in ("add", "subtract", "multiply", "divide", "modulo"):
            return self.arithmetic(name, value, args[1], self.option(term.get("result")))
        if name == "reverse":
            return text[::-1]
        if name in ("bit_and", "bit_or", "bit_xor"):
            whole = [self.argument(a, "whole") for a in args]
            return MISSING if MISSING in whole else getattr(operator, name[4:] + "_" * (name != "bit_xor"))(*whole)
        if name in ("abs", "floor", "ceil", "sqrt", "log", "pow", "round", *TRIGONOMETRY):
            return self.maths(name, args, term)
        if name == "bin":
            width, origin = self.limit(term["width"]), args[1] if len(args) > 1 else None
            if isinstance(value, (Time, Duration)):
                origin = 0 if origin is None else self.argument(origin, "time" if isinstance(value, Time) else "duration")
                if not isinstance(width, Duration) or width <= 0 or origin is MISSING:
                    return MISSING
                return type(value)(origin + (value - origin) // width * width)
            value, width = number(value), number(width)  # a width of the other kind than the value is none
            origin = 0 if origin is None else self.argument(origin, "number")
            if MISSING in (value, width, origin) or width <= 0:
                return MISSING
            low = Fraction(origin) + (Fraction(value) - Fraction(origin)) // Fraction(width) * Fraction(width)
            return nearest(low) if any(isinstance(v, float) for v in (value, origin, width)) else int(low)
        if name in ("date_diff", "date_part", "format_time"):
            args = [self.argument(a, "time") for a in args]
            if MISSING in args:
                return MISSING
            value = args[0]
        if name == "date_diff":
            return date_diff(value, args[1], term["unit"], term["count"], self.option(term.get("zone"), "UTC"))
        if name == "date_part":
            at = moment(value, self.option(term.get("zone"), "UTC"))
            special = {"weekday": at.isoweekday(), "yearday": at.timetuple().tm_yday}
            return special.get(term["part"]) or getattr(at, term["part"], 0)
        if name == "format_time":
            return format_time(value, term["format"], self.option(term.get("zone"), "UTC"))
        if name == "parse_time":
            at = parse_time(text, term["format"], self.option(term.get("zone"), "UTC"))
            return self.failed(term) if at is None else at
        if name == "format_number":
            return format_number(self.argument(value, "number"), term)
        if name == "parse_json":
            try:
                numbers = {"parse_int": json_number, "parse_float": json_number, "parse_constant": json_number}
                read = json.loads(text, object_pairs_hook=each_name_once, **numbers)
                json.dumps(read, ensure_ascii=False).encode()  # refuses half of a surrogate pair, which is no character
                return plain(read)
            except ValueError:
                return self.failed(term)
        if name == "to_json":
            return json_of(value)
        if name == "get":
            index = one_value(args[1])  # a whole number is a place, also in the list a map stands for; only a text is a key
            if isinstance(index, float) and index.is_integer():
                index = int(index)
            if isinstance(value, dict) and isinstance(index, str):
                return value.get(index, MISSING)
            values = listed(value)
            if isinstance(index, str):
                return each_of([one_value(v) for v in values], lambda v: v.get(index, MISSING) if isinstance(v, dict) else MISSING)
            return values[index] if type(index) is int and -len(values) <= index < len(values) else MISSING
        if name == "index_of":
            if isinstance(value, str):
                part = one_value(args[1])
                return at if not isinstance(part, list) and (at := value.find(as_text(part))) >= 0 else MISSING
            return next((i for i, v in enumerate(listed(value)) if key(v) == key(args[1])), MISSING)
        if name == "slice":
            values, places = listed(value), [self.argument(a, "whole") for a in args[1:]]
            if MISSING in places:
                return MISSING
            first = max(places[0] + len(values), 0) if places[0] < 0 else places[0]
            return values[first : first + max(places[1], 0) if len(places) > 1 else None]
        if name == "size":
            return len(listed(value))
        if name == "list_distinct":
            first: dict = {}
            for v in listed(value):
                first.setdefault(key(v), v)
            return list(first.values())
        if name == "list_sort":
            return sorted(listed(value), key=key)
        if name == "list_sum":
            values = [v if isinstance(v, (Time, Duration)) else number(v) for v in map(one_value, listed(value))]
            return MISSING if not values or MISSING in values else total(values)
        if name == "list_zip":
            return [list(together) for together in zip(*map(listed, args), strict=False)]
        if name == "type_of":
            if isinstance(value, list):  # also a made list of one: a column that holds one is read as its value
                return "list"
            return RANKS[key(value)[0]].replace("number", "real" if isinstance(value, float) else "int")
        if name == "entries":
            return [{k: v} for k, v in value.items()] if isinstance(value, dict) else MISSING
        if name in ("list_map", "list_filter"):
            scopes = [(v, Scope(scope.row, scope, elements={term["as"]: v})) for v in listed(value)]
            if name == "list_filter":
                return [v for v, inner in scopes if self.holds(term["where"], inner)]
            return [out for _, inner in scopes if (out := self.term(term["do"], inner)) is not MISSING]
        if name == "hash":
            return hashlib.new(term["algorithm"], text.encode()).hexdigest()
        try:
            data = {
                "url_decode": lambda: percent_decoded(text.replace("+", " ") if self.option(term["plus"]) == "space" else text),
                "base64_decode": lambda: base64_decoded(text),
                "hex_decode": lambda: hex_decoded(text),
            }[name]()
            return data.decode(term.get("charset", "utf-8"))
        except (ValueError, binascii.Error):
            return text if self.option(term.get("on_fail")) == "keep" else self.failed(term)

    def argument(self, value: Any, to: str) -> Any:
        """An argument as what its function takes: a ``number``, which a text may write, or a ``whole`` one, ``1.0`` too;
        a ``time`` or a ``duration``, which is read from no text. Anything else is ``MISSING``."""
        if to in ("time", "duration"):
            return value if isinstance(value, Time if to == "time" else Duration) else MISSING
        found = number(value)  # no bool is one
        if to == "number" or found is MISSING:
            return found
        return fitting(int(found)) if found == int(found) else MISSING

    def arithmetic(self, name: str, a: Any, b: Any, result: str | None) -> Any:
        """Numbers, times and durations."""
        clocks = [isinstance(v, (Time, Duration)) for v in (a, b)]
        a, b = (v if c else self.argument(v, "number") for v, c in zip((a, b), clocks, strict=True))
        if a is MISSING or b is MISSING:
            return MISSING
        x, y, give = Fraction(a), Fraction(b), nearest if isinstance(a, float) or isinstance(b, float) else int
        if name in ("add", "subtract"):
            out = x + y if name == "add" else x - y
            if isinstance(a, Time) and isinstance(b, Time):
                return Duration(out) if name == "subtract" else MISSING
            if any(clocks) and not all(clocks) or name == "subtract" and isinstance(b, Time):
                return MISSING
            return Time(out) if isinstance(a, Time) or isinstance(b, Time) else Duration(out) if all(clocks) else give(out)
        if name == "multiply":
            if any(isinstance(v, Time) for v in (a, b)) or all(clocks):
                return MISSING
            return Duration(round(x * y)) if any(clocks) else give(x * y)
        if b == 0 or any(isinstance(v, Time) for v in (a, b)) or clocks[1] and not clocks[0]:
            return MISSING
        whole = math.floor(x / y) if result == "floor" else math.trunc(x / y)
        if name == "modulo":
            return MISSING if clocks[0] != clocks[1] else (Duration if clocks[0] else give)(x - whole * y)
        if clocks[0] and not clocks[1]:
            return Duration(whole if result in ("floor", "truncate") else round(x / y))
        return whole if result in ("floor", "truncate") else nearest(x / y)

    def maths(self, name: str, args: list, term: dict) -> Any:
        """Functions of one or two numbers."""
        value = args[0]
        if isinstance(value, Duration) and name == "abs":
            return Duration(abs(value))
        args = [self.argument(a, "number") for a in args]
        if MISSING in args:
            return MISSING
        value = args[0]
        if name == "round":
            scale = Fraction(10) ** term.get("digits", 0)
            scaled, half = Fraction(value) * scale, self.option(term["half"])
            low = math.floor(scaled)
            up = {"up": True, "away": scaled > 0, "even": low % 2 == 1}[half] if scaled - low == Fraction(1, 2) else scaled - low > Fraction(1, 2)
            out = (low + up) / scale
            return int(out) if term.get("digits", 0) <= 0 else nearest(out)
        if name in ("abs", "floor", "ceil"):
            return {"abs": abs, "floor": math.floor, "ceil": math.ceil}[name](value)
        if name == "pow" and all(isinstance(n, int) for n in args) and args[1] >= 0:
            base, whole = args
            return MISSING if abs(base) > 1 and whole > 63 else base**whole
        exactly = [Fraction(n) for n in args]
        if name == "log":
            exactly.append(Fraction(term["base"]) if "base" in term else None)
        out = getattr(mir_real, "power" if name == "pow" else name)(*exactly, nearest)
        return MISSING if out is None else out

    def cast(self, value: Any, to: str, unit: str | None = None, fraction: str = "cut") -> Any:
        """Convert, or ``MISSING``."""
        value = one_value(value)
        if to == "string":
            return as_text(value)
        if to == "list":
            return listed(value)
        if isinstance(value, list):
            return MISSING
        if to == "map":
            return value if isinstance(value, dict) else MISSING
        if to == "bool":
            return value if isinstance(value, bool) else {"true": True, "false": False}.get(ascii_fold(as_text(value)), MISSING)
        if to == "ip":
            return address(as_text(value))
        clock = isinstance(value, (Time, Duration))
        if to in ("int", "real"):
            if clock and unit is None:
                raise BadModule("cast of a time or duration to a number needs unit")
            read_number = Fraction(int(value), duration(unit)) if clock else int(value) if isinstance(value, bool) else number(value)
            if read_number is MISSING or to == "real":
                return MISSING if read_number is MISSING else float(read_number)
            read_number = Fraction(read_number)  # exact: never through a double
            if fraction == "missing":
                return int(read_number) if read_number.denominator == 1 else MISSING
            away = lambda x: math.floor(abs(x) + Fraction(1, 2)) * (1 if x > 0 else -1)  # noqa: E731
            return {"cut": math.trunc, "floor": math.floor, "round": away}[fraction](read_number)
        kind = Time if to == "time" else Duration
        if clock:
            return value if isinstance(value, kind) else MISSING
        if number(value) is not MISSING and unit is not None:
            return kind(round(Fraction(str(number(value))) * duration(unit)))  # half to even
        if isinstance(value, str):
            if to == "time":
                return instant(value)
            try:
                return duration(value)
            except BadModule:  # no duration, or none that fits
                return MISSING
        if number(value) is not MISSING:
            raise BadModule(f"cast of a number to a {to} needs unit")
        return MISSING

    def matches(self, pattern: str, options: dict, text: str, seen: bool, every: bool, whole: bool = False) -> tuple[list, dict]:
        """The matches of a regular expression, and the numbers of its groups with a name."""
        dialect, case = self.option(options["dialect"]), self.option(options.get("case"), "exact")
        try:
            tree, groups, names = mir_regex.read(dialect, pattern, options.get("flags", ""), case, seen, every)
        except mir_regex.NotRead as why:
            raise BadModule(f"the pattern {pattern!r} is not read: {why}") from why
        found = mir_regex.matches(dialect, tree, groups, text, alike, whole)
        return list(found if every else itertools.islice(found, 1)), names

    def read_patterns(self) -> None:
        """Refuse a pattern that is not read, also one that no row ever reaches (specs/mir.md#regular-expressions)."""
        for part in nodes(self.module):
            if "test" in part and part.get("op") == "regex":
                for pattern in (p for term in part["values"] for p in written(term)):
                    self.matches(pattern, part, "", False, False)
            elif part.get("call") == "capture":
                self.matches(part["pattern"], part, "", True, self.option(part.get("all"), False))
            elif part.get("call") == "replace" and "dialect" in part:
                for pattern in written(part["args"][1]):
                    self.matches(pattern, part, "", True, not self.option(part.get("first"), False))
        for pattern in self.module.get("tokenizers", {}).values():
            cut("", pattern)

    # Predicates

    def holds(self, predicate: dict, scope: Scope) -> bool:
        """Whether a predicate is true: unknown is not."""
        return self.predicate(predicate, scope) is True

    def predicate(self, p: dict, scope: Scope) -> bool | None:
        """True, false or (``None``) unknown."""
        if "open" in p:
            return self.predicate(self.option(p), scope)
        if "all" in p:
            return kleene_all(self.predicate(x, scope) for x in p["all"])
        if "any" in p:
            return kleene_any(self.predicate(x, scope) for x in p["any"])
        if "not" in p:
            return negate(self.predicate(p["not"], scope))
        if "settle" in p:
            return self.holds(p["settle"], scope)
        if "lit" in p:
            return truth(p["lit"])
        if "present" in p:
            value = self.term(p["present"], scope)
            return value is not MISSING and (value != [] or self.option(p.get("empty_list"), False))
        if "truth" in p:
            value = self.term(p["truth"], scope)
            return value if isinstance(value, bool) else None
        if "test" in p:
            return self.test(p, scope)
        join = "some" if "some" in p else "every"
        value = self.term(p[join], scope)
        if value is MISSING:
            return None
        inner = (Scope(scope.row, scope, elements={p["as"]: v}) for v in listed(value))
        return (kleene_any if join == "some" else kleene_all)(self.predicate(p["where"], s) for s in inner)

    def test(self, p: dict, scope: Scope) -> bool | None:
        """A comparison; ``None`` inside means undecided."""
        tested = one_value(self.term(p["test"], scope))
        tested = [one_value(t) for t in tested] if isinstance(tested, list) else tested
        elements = self.option(p.get("elements"), "any")
        values = self.compared([one_value(self.term(v, scope)) for v in p["values"]], elements)
        tested = MISSING if isinstance(tested, list) and tested and elements == "single" else tested
        if tested is MISSING and "both_missing" in p and any(v is MISSING for v in values):
            return truth(self.option(p["both_missing"]))
        match = kleene_any if self.option(p.get("match"), "any") == "any" else kleene_all
        if values and isinstance(tested, list) and elements in ("any", "all"):  # no values: nothing to compare
            gather = kleene_any if elements == "any" else kleene_all
            out = gather(match(self.compare(p, t, v) for v in values) for t in tested) if tested else None
        else:
            out = match(self.compare(p, tested, v) for v in values)
        if out is None:
            return truth(self.option(p["missing"]))
        return not out if self.option(p.get("negated"), False) else out

    def carried(self, term: dict, table: list[Tuple], first: Scope) -> Any:
        """A payload term over an alert's rows: their different values. One that fails is missing: the alert is raised."""

        def read(scope: Scope) -> Any:
            try:
                return self.term(term, scope)
            except (RunFails, RuleOff):
                return MISSING

        values = [read(Scope(row)) for row, _ in table] or [read(first)]
        kept = list({key(v): v for v in values if v is not MISSING}.values())
        return spelled(kept[0] if len(kept) == 1 else kept or MISSING)

    @staticmethod
    def compared(values: list, elements: str) -> list:
        """What a test compares with: a list among its values stands for its elements."""
        if elements == "whole":
            return values
        if elements == "single":
            return [MISSING if isinstance(v, list) and v else v for v in values]
        # An empty list stays: no comparison with it is decided, and it is no missing value.
        return [one_value(x) for v in values for x in ((v or [v]) if isinstance(v, list) else [v])]

    def compare(self, p: dict, a: Any, b: Any) -> bool | None:
        """One value with one other: true, false or undecided."""
        if a is MISSING or b is MISSING or a == [] or b == []:
            return None
        op, as_type = self.option(p["op"]), self.option(p.get("as"))
        fold = FOLD[self.option(p.get("case"), "exact")]
        if op == "cidr":
            one, many = address(as_text(a)), network(as_text(b))
            return None if one is MISSING or many is MISSING else one in many
        if as_type and (isinstance(a, list) or isinstance(b, list)):
            return None  # a list of several has no text, and is no value of another type
        if as_type == "auto":
            numbers = number(a), number(b)
            a, b = numbers if MISSING not in numbers and op in ORDERS else (as_text(a), as_text(b))
        elif as_type:
            if as_type == "number":
                a, b = (int(v) if isinstance(v, bool) else number(v) for v in (a, b))
            else:  # no number converts to a time: `as` has no unit
                a, b = (MISSING if as_type == "time" and number(v) is v else self.cast(v, as_type) for v in (a, b))
            if a is MISSING or b is MISSING:
                return None
        if op in ORDERS:
            left, right = (key(fold(v) if isinstance(v, str) else v) for v in (a, b))
            if op == "eq":
                return left == right
            if left[0] != right[0]:
                return None
            return {"lt": left < right, "le": left <= right, "gt": left > right, "ge": left >= right}[op]
        if not (isinstance(a, str) and isinstance(b, str)):
            return False
        text, value = a, b
        if op == "regex":
            return bool(self.matches(value, p, text, False, False, self.option(p["span"]) == "whole")[0])
        if op == "glob":
            return glob(fold(text), value, fold, self.option(p.get("wildcards"), "*?"))
        text, value = fold(text), fold(value)
        if op == "word":
            words = {**TOKENIZERS, **self.module.get("tokenizers", {})}[self.option(p["tokenizer"])]
            return word(text, value, words, self.option(p["part"]))
        return {"prefix": text.startswith, "suffix": text.endswith, "contains": text.__contains__}[op](value)

    # Plans: a table is a list of (row, the ids of the events behind it)

    def plan(self, node: dict, outer: Scope | None = None) -> list[Tuple]:
        """The table of a node."""
        return getattr(self, "node_" + node["node"])(node, outer)

    def node_source(self, node: dict, outer: Scope | None) -> list[Tuple]:
        window = node.get("window", "run")
        clock = "$" + self.option(node.get("clock"), "time")
        low, high = {"run": (self.start, self.end), "all": (MISSING, MISSING)}.get(window) if isinstance(window, str) else (
            self.term(window["from"], outer or Scope({})),
            self.term(window["to"], outer or Scope({})),
        )
        edges = self.edges if window == "run" else "[)"
        rows = [r for r in self.events if named(r["$source"], listed(node["name"]))]
        rows = [r for r in rows if low is MISSING or r[clock] > low or (r[clock] == low and edges[0] == "[")]
        rows = [r for r in rows if high is MISSING or r[clock] < high or (r[clock] == high and edges[1] == "]")]
        return [(dict(r), frozenset([r["$id"]])) for r in rows]

    def node_alerts(self, node: dict, outer: Scope | None) -> list[Tuple]:
        return self.node_source({**node, "name": f"alerts:{node['rule']}"}, outer)

    def node_reference(self, node: dict, _: Scope | None) -> list[Tuple]:
        if node["name"] not in self.references:
            raise NoAnswer(f"reference table {node['name']!r}")
        return [(there(row), frozenset()) for row in self.references[node["name"]]]

    def node_values(self, node: dict, outer: Scope | None) -> list[Tuple]:
        scope = outer or Scope({})
        return [({c: self.term(t, scope) for c, t in zip(node["columns"], row, strict=True)}, frozenset()) for row in node["rows"]]

    def node_ref(self, node: dict, outer: Scope | None) -> list[Tuple]:
        name = node["plan"]
        if name not in self.module.get("once", []):
            return self.plan(self.module["plans"][name], outer)
        if name not in self.once:
            self.once[name] = self.plan(self.module["plans"][name])
        return self.once[name]

    def node_box(self, node: dict, outer: Scope | None) -> list[Tuple]:
        tables = [self.plan(i, outer) for i in node.get("inputs", [])]
        if node.get("rows") not in ("each", "some"):
            behind = frozenset().union(*(p for table in tables for _, p in table))
            theirs = {name for table in tables for row, _ in table for name, v in row.items() if v is not MISSING}
            given = self.answer(node, outer or Scope({}))
            answer = [] if given is MISSING else listed(given)  # ``null`` is no rows
            return [({k: v for k, v in row.items() if "sets" not in node or k in node["sets"] or k in theirs}, behind) for row in answer]
        out = []
        for row, behind in tables[0]:  # an answer of null leaves the row out, or with ``each`` its columns missing
            gives = self.answer(node, Scope(row, outer))
            if gives is MISSING and node["rows"] == "some":
                continue
            new = dict.fromkeys(node.get("sets", []), MISSING)  # a column of ``sets`` that the answer lacks
            if gives is not MISSING:
                new |= {k: v for k, v in gives.items() if "sets" not in node or k in node["sets"]}
            out.append(({**row, **new}, behind))
        return out

    def node_filter(self, node: dict, outer: Scope | None) -> list[Tuple]:
        return [(r, p) for r, p in self.plan(node["input"], outer) if self.holds(node["where"], Scope(r, outer))]

    def node_map(self, node: dict, outer: Scope | None) -> list[Tuple]:
        out = []
        for row, behind in self.plan(node["input"], outer):
            stay = {k: v for k, v in row.items() if stays(node, k)}
            out.append(({**stay, **{c: self.term(t, Scope(row, outer)) for c, t in node["set"]}}, behind))
        return out

    def node_expand(self, node: dict, outer: Scope | None) -> list[Tuple]:
        out, entries = [], self.option(node.get("maps"), "one") == "entries"
        for row, behind in self.plan(node["input"], outer):
            lists = [column(row, name) for name, _ in node["columns"]]
            lists = [[{k: v} for k, v in x.items()] if isinstance(x, dict) and entries else x for x in lists]
            missing = any(x is MISSING for x in lists)
            lists = [[] if x is MISSING else listed(x) for x in lists]
            size = max(map(len, lists))
            if not size and self.option(node["missing" if missing else "empty"]) == "keep":
                size = 1
            for i in range(size):
                new = {name: one_value(x[i]) if i < len(x) else MISSING for (_, name), x in zip(node["columns"], lists, strict=True)}
                out.append(({**row, **new, **({node["index"]: i} if "index" in node else {})}, behind))
        return out

    def node_hop(self, node: dict, outer: Scope | None) -> list[Tuple]:
        size, step = self.limit(node["size"]), self.limit(node["step"])
        origin = self.term(node["origin"], outer or Scope({})) if "origin" in node else Time(0)
        out = []
        for row, behind in self.plan(node["input"], outer):
            at = self.term(node["time"], Scope(row, outer))
            clocked = isinstance(at, Time) and isinstance(origin, Time)  # else there is no window
            start = origin + (at - origin) // step * step if clocked else MISSING
            while start is not MISSING and start + size > at:
                early = self.start is not MISSING and start < self.start  # past what the run reads, where it has a limit
                late = self.end is not MISSING and start + size > self.end
                if (early or late) and self.option(node.get("partial"), "keep") == "drop":
                    start -= step
                    continue
                names = dict(zip(node["as"], (Time(start), Time(start + size)), strict=True))
                out.append(({**row, **names}, behind))
                start -= step
        return out

    def node_union(self, node: dict, outer: Scope | None) -> list[Tuple]:
        tables = [self.plan(i, outer) for i in node["inputs"]]
        tag = lambda i: {node["tag"]: i} if "tag" in node else {}  # noqa: E731
        return [({**row, **tag(i)}, behind) for i, table in enumerate(tables) for row, behind in table]

    def node_write(self, node: dict, outer: Scope | None) -> list[Tuple]:
        return self.plan(node["input"], outer)

    def keyed(self, node: dict, rows: list[Tuple], terms: list[dict], outer: Scope | None) -> tuple[dict, list[Tuple]]:
        """Rows by key, each with its key's values; and the rows that stand alone."""
        groups: dict[tuple, tuple[list, list[Tuple]]] = {}
        alone = []
        for row, behind in rows:
            for values in self.key_values(node, terms, Scope(row, outer)):
                if values is None:
                    alone.append((row, behind))
                    continue
                groups.setdefault(tuple(map(key, values)), (values, []))[1].append((row, behind))
        return groups, alone

    def key_values(self, node: dict, terms: list[dict], scope: Scope) -> list[list | None]:
        """The keys of a row: none when it is dropped, ``None`` when it stands alone."""
        list_key, missing_key = self.option(node.get("list_key"), "whole"), self.option(node.get("missing_key"), "same")
        columns = []
        for term in terms:
            value = one_value(self.term(term, scope))
            if isinstance(value, list) and list_key == "missing":
                value = MISSING
            several = isinstance(value, list) and list_key in ("each", "every")
            columns.append(([one_value(v) for v in value] or [MISSING]) if several else [value])
        keys = [list(k) for k in itertools.product(*columns)]
        if list_key != "every":
            keys = list({tuple(map(key, k)): k for k in keys}.values())
        if missing_key == "same":
            return keys
        return [None if any(v is MISSING for v in k) else k for k in keys if missing_key == "alone" or all(v is not MISSING for v in k)]

    def sort_key(self, order: list[dict], scope: Scope) -> list[tuple]:
        """What a row is ordered by: comparable lists, in which a missing value is first or last."""
        out = []
        for part in self.option(order):
            value, down = key(self.term(part["by"], scope)), self.option(part["dir"]) == "desc"
            place = 0 if value[0] else -1 if self.option(part["missing"]) == "first" else 1
            out.append((place, Reversed(value) if down else value))
        return out

    def in_turn(self, items: list) -> list:
        """What has no order, as the engine picks."""
        items = items[::-1] if self.pick_by == "last" else list(items)
        if isinstance(self.pick_by, int):
            self.random.shuffle(items)
        return items

    def ordered(self, rows: list[Tuple], order: list[dict], outer: Scope | None, turn: dict[int, int] | None = None) -> list[tuple[list, Tuple]]:
        """Rows in order, ties as *turn* has them by row, or as the engine picks."""
        rows = sorted(rows, key=lambda x: turn[id(x[0])]) if turn else self.in_turn(rows)
        return sorted(((self.sort_key(order, Scope(r, outer)), (r, p)) for r, p in rows), key=lambda x: x[0])

    def node_group(self, node: dict, outer: Scope | None) -> list[Tuple]:
        table = self.plan(node["input"], outer)
        groups, alone = self.keyed(node, table, [t for _, t in node["keys"]], outer)
        # One order of tied rows for the node, by which `first` and `last` break ties; `any`, `list` and `set` pick their own.
        turn = {id(row): i for i, (row, _) in enumerate(self.in_turn(table))}
        tables = list(groups.values())
        tables += [([self.term(t, Scope(r, outer)) for _, t in node["keys"]], [(r, p)]) for r, p in alone]
        if not tables and not node["keys"] and self.option(node["on_empty"]) == "row":
            tables = [([], [])]
        most = self.limit(node.get("max_groups"))
        if most is not None and len(tables) > most:
            tables = tables[-most:] if self.pick_by == "last" else tables[:most]
        out = []
        for values, rows in tables:
            row = {name: spelled(value) for (name, _), value in zip(node["keys"], values, strict=True)}
            row.update((a["name"], self.aggregate(a, rows, outer, turn)) for a in node["aggs"])
            out.append((row, frozenset().union(*(p for _, p in rows))))
        return out

    def aggregate(self, agg: dict, rows: list[Tuple], outer: Scope | None, turn: dict[int, int] | None = None) -> Any:
        """An aggregate over rows. They stand in the order that breaks ties, or *turn* gives it by row."""
        kind = agg["agg"]
        self.estimated = self.estimated or "estimate" in agg
        if "where" in agg:
            rows = [(r, p) for r, p in rows if self.holds(agg["where"], Scope(r, outer))]
        if kind == "count" and "of" not in agg:
            return len(rows)
        if kind in ("first", "last") and turn:
            rows = sorted(rows, key=lambda x: turn[id(x[0])])
        pairs = [(self.term(agg["of"], Scope(r, outer)), r) for r, _ in rows]
        if agg.get("elements") == "each":  # a made list as it is, as a function of lists reads it
            pairs = [(v, r) for value, r in pairs for v in listed(value)]
        pairs = [(one_value(v), r) for v, r in pairs]
        # The order is evaluated for each value, a missing one too, and may fail the run there.
        place = lambda pair: self.sort_key(agg.get("order", []), Scope(pair[1], outer, elements={"value": pair[0]}))  # noqa: E731
        placed = [(place(pair), pair) for pair in pairs]
        if kind in ("first", "last"):
            values = [v for _, (v, _) in sorted(placed, key=lambda x: x[0])]
            values = [v for v in values if v is not MISSING] if agg.get("skip_missing", True) else values
            return values[0 if kind == "first" else -1] if values else MISSING
        placed = [(at, pair) for at, pair in placed if pair[0] is not MISSING]
        if kind in ("list", "set"):
            placed = sorted(self.in_turn(placed), key=lambda x: x[0])
        pairs = [pair for _, pair in placed]
        values = [v for v, _ in pairs]
        once: dict = {}
        for v in values:
            once.setdefault(key(v), v)  # the first of each stands for it, where it stands
        different = list(once.values())
        if kind in ("count", "distinct"):
            return len(values if kind == "count" else different)
        if kind in ("list", "set"):
            values = values if kind == "list" else different
            values = values[: self.limit(agg.get("max"), len(values))]
            return MISSING if not values and agg.get("empty", "list") == "missing" else values
        if kind in ("sum", "avg", "stdev", "variance", "percentile"):
            values = [v if isinstance(v, (Time, Duration)) else number(v) for v in values]
            values = [v for v in values if v is not MISSING]
        if not values:
            return MISSING if agg.get("empty", "missing") == "missing" else read(agg["empty"])
        if kind == "any":
            return self.choose(values)
        if kind in ("min", "max"):
            return self.one_of(values, (min if kind == "min" else max)(values, key=key))
        clock, mixed = type(values[0]) if isinstance(values[0], (Time, Duration)) else None, sort_of(values) is MISSING
        if kind == "sum":
            return total(values)
        if kind == "avg":
            whole = sum(map(Fraction, values))
            return MISSING if mixed else clock(whole // len(values)) if clock else nearest(whole / len(values))
        if kind == "percentile":
            values.sort(key=key)
            part = Fraction(agg["p"]) / 100
            if self.option(agg["method"]) == "nearest":
                return self.one_of(values, values[max(0, math.ceil(part * len(values)) - 1)])
            low = math.floor(at := part * (len(values) - 1))
            below, above = Fraction(values[low]), Fraction(values[min(low + 1, len(values) - 1)])
            between = below + (above - below) * (at - low)
            return MISSING if mixed else clock(round(between)) if clock else nearest(between)
        rest = len(values) - (self.option(agg["over"]) == "sample")
        if rest == 0:
            return MISSING if self.option(agg.get("one"), "missing") == "missing" else 0
        if clock or mixed:
            return MISSING
        exactly = [Fraction(v) for v in values]
        mean = sum(exactly) / len(exactly)
        spread = sum((v - mean) ** 2 for v in exactly) / rest
        return nearest(spread) if kind == "variance" else mir_real.sqrt(spread, nearest)

    def node_window(self, node: dict, outer: Scope | None) -> list[Tuple]:
        table = self.plan(node["input"], outer)
        groups, alone = self.keyed(node, table, node["partition"], outer)
        # One order of tied rows for the node: in its own order, and in that of each `first` and `last`.
        turn = {id(row): i for i, (row, _) in enumerate(self.in_turn(table))}
        out = [({**r, **{a["name"]: MISSING for a in node["aggs"]}}, p) for r, p in alone]
        reset = node.get("reset", {})
        for _, rows in groups.values():
            parts: list[list] = [[]]
            for place, (row, behind) in self.ordered(rows, node["order"], outer, turn):
                scope = Scope(row, outer)
                if "before" in reset and self.holds(reset["before"], scope):
                    parts.append([])
                parts[-1].append((place, (row, behind)))
                if "after" in reset and self.holds(reset["after"], scope):
                    parts.append([])
            for part in parts:
                out += [self.windowed(node, part, i, outer, turn) for i in range(len(part))]
        return out

    def windowed(self, node: dict, part: list, at: int, outer: Scope | None, turn: dict[int, int]) -> Tuple:
        """One row of a window node, with its aggregates."""
        rows, (row, behind) = [r for _, r in part], part[at][1]
        frame, out = self.frame(node["frame"], rows, at, outer), dict(row)
        for agg in node["aggs"]:
            kind = agg["agg"]
            if kind == "row_number":
                value: Any = at + 1
            elif kind == "rank":
                value = 1 + sum(place < part[at][0] for place, _ in part)
            elif kind in ("lag", "lead"):
                there = at + agg.get("offset", 1) * (-1 if kind == "lag" else 1)
                value = one_value(self.term(agg["of"], Scope(rows[there][0], outer))) if 0 <= there < len(rows) else MISSING
            else:
                value = self.aggregate(agg, frame, outer, turn)
            out[agg["name"]] = value
        return out, behind

    def frame(self, frame: Any, rows: list[Tuple], at: int, outer: Scope | None) -> list[Tuple]:
        """The rows a window aggregate reads."""
        if frame == "all":
            return rows
        here = rows[at][0]
        if "rows" in frame:
            low, high = frame["rows"]
            rows = rows[0 if low is None else max(at + low, 0) : len(rows) if high is None else max(at + high + 1, 0)]
        if "span" not in frame:
            return rows
        low, high = (duration(x) if isinstance(x, str) else x for x in frame["span"])
        edges, here = self.option(frame["edges"]), self.term(frame["of"], Scope(here, outer))
        out = []
        for row, behind in rows:
            away = distance(here, self.term(frame["of"], Scope(row, outer)), low, high)
            if away is None:
                continue
            after = low is None or away > low or (away == low and edges[0] == "[")
            if after and (high is None or away < high or (away == high and edges[1] == "]")):
                out.append((row, behind))
        return out

    def node_session(self, node: dict, outer: Scope | None) -> list[Tuple]:
        groups, alone = self.keyed(node, self.plan(node["input"], outer), node["partition"], outer)
        tables = self.in_turn([rows for _, rows in groups.values()] + [[r] for r in alone])
        gap, span, most = (self.limit(node.get(k)) for k in ("max_gap", "max_span", "max_rows"))
        stays, out, session = self.option(node.get("edge")) != "splits", [], 0
        for rows in tables:
            before = first = None
            held, ended = 0, True
            for _, (row, behind) in self.ordered(rows, node["order"], outer):
                scope = Scope(row, outer)
                at = self.term(node["time"], scope)
                far = passes(before, at, gap, stays) or passes(first, at, span, stays)
                if ended or far or held == most or ("starts" in node and self.holds(node["starts"], scope)):
                    session, held, first = session + 1, 0, at
                before, held, ended = at, held + 1, "ends" in node and self.holds(node["ends"], scope)
                out.append(({**row, node["as"]: session, **({node["first"]: first} if "first" in node else {})}, behind))
        return out

    def node_scan(self, node: dict, outer: Scope | None) -> list[Tuple]:
        groups, alone = self.keyed(node, self.plan(node["input"], outer), node["partition"], outer)
        out = []
        for rows in [rows for _, rows in groups.values()] + [[r] for r in alone]:
            state = {name: self.term(t, Scope({}, outer)) for name, t in node["state"]}
            behind: frozenset = frozenset()
            for _, (row, own) in self.ordered(rows, node["order"], outer):
                scope = Scope({**row, **state}, outer)
                step = next((s for s in node["steps"] if self.holds(s["when"], scope)), None)
                if step:
                    state = {**state, **{name: self.term(t, scope) for name, t in step["set"]}}
                    behind |= own
                if self.holds(node["emit"], Scope({**row, **state}, outer)):
                    out.append(({**row, **state}, own | behind))
        return out

    def node_fill(self, node: dict, outer: Scope | None) -> list[Tuple]:
        out, scope = self.plan(node["input"], outer), outer or Scope({})
        some = bool(node["keys"] or (not out and self.option(node["on_empty"]) == "none"))
        held: dict[tuple, tuple[Row, set]] = {} if some else {(): ({}, set())}
        for row, _ in out:
            keys = {k: row.get(k, MISSING) for k in node["keys"]}
            held.setdefault(tuple(map(key, keys.values())), (keys, set()))[1].add(key(row.get(node["axis"], MISSING)))
        start, stop, step = self.term(node["from"], scope), self.term(node["to"], scope), self.limit(node["step"])
        out = list(out)
        if distance(start, stop, step) is None:
            return out  # no grid
        for keys, points in held.values():
            for k in itertools.count():
                exactly = Fraction(start) + k * Fraction(step)
                if exactly >= stop:
                    break
                if isinstance(start, (Time, Duration)):
                    point: Any = type(start)(exactly)
                else:
                    point = nearest(exactly) if float in (type(start), type(step)) else int(exactly)
                if key(point) not in points:
                    row = {**keys, node["axis"]: point}
                    out.append(({**row, **{c: self.term(t, Scope(row, outer)) for c, t in node["set"]}}, frozenset()))
        return out

    def node_keep(self, node: dict, outer: Scope | None) -> list[Tuple]:
        groups, out = self.keyed(node, self.plan(node["input"], outer), node.get("per", []), outer)
        most, past = self.limit(node["n"]), self.option(node.get("past"), "cut")
        for _, rows in groups.values():
            rows = self.ordered(rows, node["order"], outer)
            if len(rows) > most and past != "cut":
                raise RunFails("too many rows") if past == "fail" else RuleOff("too many rows")
            ties = most and self.option(node.get("ties"), "pick") == "all"
            out += [r for i, (place, r) in enumerate(rows) if i < most or (ties and place == rows[most - 1][0])]
        return out

    def node_join(self, node: dict, outer: Scope | None) -> list[Tuple]:
        kind, left, right = node["kind"], self.plan(node["left"], outer), self.plan(node["right"], outer)
        names, clash = node.get("names", {}), self.option(node.get("clash"), "left")
        renamed = [
            merged({k: v for k, v in r.items() if k not in names}, {names[k]: v for k, v in r.items() if k in names})
            for r, _ in right
        ]
        keys = [[self.key_values(node, [on[side] for on in node["on"]], Scope(r, outer)) for r, _ in rows] for side, rows in enumerate((left, right))]
        keys = [[{tuple(map(key, k)) if k is not None else None for k in row} for row in side] for side in keys]
        out, matched = [], set()

        def both(a: Row, b: Row) -> Row:
            return merged(a, b) if clash == "right" else merged(b, a)

        for i, (row, behind) in enumerate(left):
            hits = []
            for j, (other, _) in enumerate(right):
                if (keys[0][i] & keys[1][j]) - {None}:
                    scope = Scope({}, outer, of={"left": row, "right": other})
                    if "where" not in node or self.holds(node["where"], scope):
                        hits.append(j)
            matched.update(hits)
            if kind not in ("semi", "anti"):
                out += [(both(row, renamed[j]), behind | right[j][1]) for j in hits]
            stays = {"semi": bool(hits), "anti": not hits, "left": not hits, "full": not hits}.get(kind, False)
            if stays and keys[0][i]:
                out.append((row, behind))
        if kind in ("right", "full"):
            out += [(renamed[j], right[j][1]) for j in range(len(right)) if j not in matched and keys[1][j]]
        return out

    def node_apply(self, node: dict, outer: Scope | None) -> list[Tuple]:
        rows, most = self.plan(node["input"], outer), self.limit(node.get("max"))
        if most is not None and len(rows) > most:
            if self.option(node["past"]) == "fail":
                raise RunFails("apply reads too many rows")
            rows = rows[-most:] if self.pick_by == "last" else rows[:most]
        out = []
        for row, behind in rows:
            params = {name: self.term(t, Scope(row, outer)) for name, t in node["params"]}
            inner = self.plan(node["plan"], Scope({}, outer, params=params))
            out += [(merged(row, r), behind | p) for r, p in inner]
            if not inner and node["kind"] == "left":
                out.append((row, behind))
        return out

    def node_path(self, node: dict, outer: Scope | None) -> list[Tuple]:
        links, out = self.plan(node["link"], outer), []
        scopes = [Scope(r, outer) for r, _ in links]
        ends = [(self.term(node["from"], s), self.term(node["to"], s)) for s in scopes]
        times = [self.term(node["time"], s) if "time" in node else None for s in scopes]
        least, most, names = self.limit(node["min"]), self.limit(node["max"]), node["as"]

        def follow(chain: list[int]) -> None:
            first, last = links[chain[0]][0], links[chain[-1]][0]
            fits_length = least <= len(chain) and (most is None or len(chain) <= most)
            if fits_length and ("end" not in node or self.holds(node["end"], scopes[chain[-1]])):
                row = {under(names[0], k): v for k, v in first.items()} | {under(names[1], k): v for k, v in last.items()}
                out.append(({**row, names[2]: len(chain)}, frozenset().union(*(links[i][1] for i in chain))))
            if most is not None and len(chain) >= most:
                return
            for j, (start, _) in enumerate(ends):
                there = ends[chain[-1]][1]
                late = "time" not in node or key(times[j]) >= key(times[chain[-1]])
                if j not in chain and start is not MISSING and key(start) == key(there) and late:
                    follow([*chain, j])

        for i, scope in enumerate(scopes):
            if "start" not in node or self.holds(node["start"], scope):
                follow([i])
        return out

    def node_sequence(self, node: dict, outer: Scope | None) -> list[Tuple]:
        return Sequence(self, node, outer).rows()


class Sequence:
    """The occurrences of a ``sequence`` node."""

    def __init__(self, run: Run, node: dict, outer: Scope | None) -> None:
        self.run, self.node, self.outer = run, node, outer
        self.steps = [s for s in node["steps"] for _ in range(max(run.limit(s.get("times"), 1), 1))]
        self.wanted = [i for i, s in enumerate(self.steps) if not s.get("forbid")]
        self.ties, self.in_order = run.option(node["ties"]), run.option(node.get("in_order"), True)
        self.reuse = run.option(node.get("reuse"), False)
        self.within, self.stays = run.limit(node["within"]), run.option(node.get("edge")) == "stays"
        self.loaded = loaded = {id(s): self.load(s) for s in node["steps"]}  # steps alike read one table
        self.tables = [loaded[id(s)] for s in self.steps]
        self.until = self.load(node["until"]) if "until" in node else []
        # One turn for each event, by which the engine breaks ties: the trace's order, or as it picks.
        seen: dict[Any, dict] = {}
        for table in [*loaded.values(), self.until]:
            for e in table:
                seen.setdefault(e["who"], e)
        traced = {e["$id"]: i for i, e in enumerate(run.events)}
        entries = run.in_turn(sorted(seen.values(), key=lambda e: min((traced[i] for i in e["behind"]), default=len(traced))))
        turn = {e["who"]: i for i, e in enumerate(sorted(entries, key=lambda e: e["place"]))}
        # Each tie broken once, for the node and for every step that says `pick`: a row keeps its own place.
        for table in [*loaded.values(), self.until]:
            for entry in table:
                entry["tied"], entry["rank"] = entry["place"], (entry["place"], turn[entry["who"]])
                entry["place"] = entry["rank"] if self.ties == "pick" else entry["place"]

    def load(self, step: dict) -> list[dict]:
        """The rows of a step, with key, time, place in the order and identity."""
        out = []
        for row, behind in self.run.plan(step["input"], self.outer):
            scope = Scope(row, self.outer)
            for values in self.run.key_values(self.node, step["by"], scope):
                order = self.run.option(self.node["order"])
                who = behind or key(row)
                entry = {"row": row, "behind": behind, "who": who, "at": self.run.term(order[0]["by"], scope)}
                entry["key"] = ("alone", who) if values is None else tuple(map(key, values))
                out.append({**entry, "place": self.run.sort_key(order, scope)})
        return out

    def before(self, a: dict, b: dict, ties: str | None = None) -> bool:
        """Whether a comes before b."""
        ties = ties or self.ties
        spot = "rank" if ties == "pick" else "tied"
        return a[spot] < b[spot] or (ties == "together" and a[spot] == b[spot]) or (self.reuse and a["who"] == b["who"])

    def repeats(self, i: int, found: dict[int, dict], entry: dict) -> bool:
        """Whether a step's repeats stay within the step's own ``within``."""
        step = self.steps[i]
        others = [e["at"] for j, e in found.items() if self.steps[j] is step]
        if "within" not in step:
            return True
        most, stays = self.run.limit(step["within"]), self.run.option(step["edge"]) == "stays"
        return not any(passes(at, entry["at"], most, stays) for at in others)

    def near(self, a: dict, b: dict) -> bool:
        """Whether two rows are within ``within``."""
        return not passes(a["at"], b["at"], self.within, self.stays)

    def follows(self, i: int, found: dict[int, dict], entry: dict) -> bool:
        """Whether a row may come after the last one found: in order, and steps alike one way round."""
        if not found:
            return True
        j = next(reversed(found))
        spot = "tied" if self.ties == "apart" else "rank"
        if self.steps[j] is self.steps[i] and not found[j][spot] < entry[spot]:
            return False
        return not self.in_order or self.before(found[j], entry)

    def fits(self, i: int, entry: dict, others: dict[int, dict]) -> bool:
        """Whether a row passes its step's ``where`` beside the rows of other steps."""
        if "where" not in self.steps[i]:
            return True
        of = {self.steps[j]["name"]: e["row"] for j, e in others.items()}
        return self.run.holds(self.steps[i]["where"], Scope(entry["row"], self.outer, of=of))

    def allowed(self, found: dict[int, dict]) -> bool:
        """Whether nothing forbidden lies in what is found so far."""
        entries = list(found.values())
        first, last = min(entries, key=lambda e: e["place"]), max(entries, key=lambda e: e["place"])
        if self.until:
            edges = self.run.option(self.node["until"]["edges"])
            for u in self.until:
                after = first["place"] < u["place"] or (edges[0] == "[" and first["place"] == u["place"])
                early = u["place"] < last["place"] or (edges[1] == "]" and last["place"] == u["place"])
                if u["key"] == first["key"] and after and early:
                    return False
        if self.steps[-1].get("forbid") and self.run.option(self.node.get("settled"), False):
            until = self.run.now if self.run.end is MISSING else self.run.end
            waited = distance(first["at"], until, self.within)
            if waited is None or waited < self.within:
                return False
        for i, step in enumerate(self.steps):
            if step.get("forbid"):
                rows = [e for e in self.tables[i] if self.in_the_way(i, e, found)]
                if any([self.fits(i, e, found) for e in rows]):  # each is asked: a part that fails, fails the run
                    return False
        return True

    def in_the_way(self, i: int, e: dict, found: dict[int, dict]) -> bool:
        """Whether a row of a forbidden step stands in the step's place, under the key of the occurrence."""
        entries = list(found.values())
        if e["key"] != entries[0]["key"] or e["who"] in {x["who"] for x in entries}:
            return False
        ties = self.run.option(self.steps[i].get("ties"), self.ties)
        spot = "rank" if ties == "pick" else "tied"
        if i < self.wanted[0]:  # an end of the occurrence, whichever step its row fills
            first, last = (end(entries, key=lambda x: x[spot]) for end in (min, max))
            return self.before(e, first, ties) and self.near(last, e)
        if i > self.wanted[-1]:
            first, last = (end(entries, key=lambda x: x[spot]) for end in (min, max))
            return self.before(last, e, ties) and self.near(first, e)
        left, right = found[max(j for j in self.wanted if j < i)], found[min(j for j in self.wanted if j > i)]
        return self.before(left, e, ties) and self.before(e, right, ties)

    def every(self) -> list[dict[int, dict]]:
        """All occurrences."""
        out: list[dict[int, dict]] = []

        def extend(found: dict[int, dict], left: list[int]) -> None:
            if not left:
                out.append(found) if self.allowed(found) else None
                return
            i = left[0]
            for e in self.tables[i]:
                others = list(found.values())
                if any(o["key"] != e["key"] or not self.near(o, e) for o in others) or not self.repeats(i, found, e):
                    continue
                if any(o["who"] == e["who"] and not (self.reuse and self.steps[j] is not self.steps[i]) for j, o in found.items()):
                    continue
                if not self.follows(i, found, e):
                    continue
                if self.fits(i, e, found):
                    extend({**found, i: e}, left[1:])

        extend({}, self.wanted)
        return out

    def pending(self) -> list[dict[int, dict]]:
        """What a state machine finds that reads rows once, in order."""
        waiting: dict[tuple, dict[int, dict]] = {}
        rows: dict[Any, dict] = {}
        for step in self.node["steps"]:
            copies: dict[Any, list[dict]] = {}
            for e in self.loaded[id(step)]:
                copies.setdefault((e["who"], e["key"]), []).append(e)
            for its, found in copies.items():  # the engine picks which of one row's copies it reads
                e = self.run.choose(found)
                row = rows.setdefault(its, {"at": e["rank"], "steps": {}})  # read where the first step has it
                row["steps"].update({i: e for i in self.wanted if self.steps[i] is step})
        out = []
        for entry in sorted(rows.values(), key=lambda r: r["at"]):
            for at in range(len(self.wanted) - 1, -1, -1):
                i = self.wanted[at]
                e = entry["steps"].get(i)
                if e is None:
                    continue
                found = waiting.get((e["key"], at - 1), {}) if at else {}
                if at:
                    others = list(found.values())
                    if not others or not all(self.near(o, e) for o in others) or not self.follows(i, found, e):
                        continue
                grown = {**found, i: e}
                if not self.fits(i, e, found) or not self.repeats(i, found, e):
                    continue
                complete = at == len(self.wanted) - 1
                waiting.pop((e["key"], at - 1), None)
                if complete:
                    out += [grown] if self.allowed(grown) else []
                else:
                    waiting[e["key"], at] = grown
        return out

    def rows(self) -> list[Tuple]:
        """One row per occurrence picked."""
        pick = self.run.option(self.node["pick"])
        found = self.pending() if pick == "pending" else self.every()
        if pick == "one":
            by_key: dict[Any, list] = {}
            for o in found:
                by_key.setdefault(next(iter(o.values()))["key"], []).append(o)
            found = [self.run.choose(o) for o in by_key.values()]
        out = []
        for occurrence in found:
            row: Row = {}
            for step in self.node["steps"]:
                entries = [e["row"] for i, e in occurrence.items() if self.steps[i]["name"] == step["name"]]
                for name in {c for r in entries for c in r}:
                    values = [r.get(name, MISSING) for r in entries]
                    row[under(step["name"], name)] = values if len(entries) > 1 else values[0]
            in_order = sorted(occurrence.values(), key=lambda e: e["place"])
            row.update(first=in_order[0]["at"], last=in_order[-1]["at"])
            out.append((row, frozenset().union(*(e["behind"] for e in occurrence.values()))))
        return out


@functools.total_ordering
class Reversed:
    """A sort key in the other direction."""

    def __init__(self, value: Any) -> None:
        self.value = value

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Reversed) and self.value == other.value

    def __lt__(self, other: Reversed) -> bool:
        return other.value < self.value


TEXT_FUNCTIONS = frozenset(
    "lower upper length substring truncate trim replace reverse capture split parse_time parse_json hash url_decode base64_decode hex_decode".split()
)


TRIGONOMETRY = frozenset("sin cos tan asin acos atan atan2 exp".split())
ANY_VALUE = frozenset("coalesce list list_concat list_zip least greatest size index_of slice type_of list_distinct list_sort list_sum list_map list_filter entries get to_json join".split())


MONTHS = "January February March April May June July August September October November December".split()
DAYS = "Monday Tuesday Wednesday Thursday Friday Saturday Sunday".split()
LETTERS = re.compile(r"%(?:%|-[mdHI]|[369]f|[A-Za-z])")
TOGETHER = {"%F": "%Y-%m-%d", "%T": "%H:%M:%S", "%R": "%H:%M", "%D": "%m/%d/%y"}


def format_time(at: Time, layout: str, zone: str) -> str:
    """A time in a format (specs/mir.md#dates-in-a-format)."""
    t = moment(at, zone)
    ahead = int(t.utcoffset().total_seconds())
    yearday, hour = t.timetuple().tm_yday, (t.hour + 11) % 12 + 1
    made = {
        "%Y": f"{t.year:04d}", "%y": f"{t.year % 100:02d}", "%m": f"{t.month:02d}", "%d": f"{t.day:02d}",
        "%H": f"{t.hour:02d}", "%M": f"{t.minute:02d}", "%S": f"{t.second:02d}", "%I": f"{hour:02d}",
        "%-m": str(t.month), "%-d": str(t.day), "%-H": str(t.hour), "%-I": str(hour),
        "%p": "AM" if t.hour < 12 else "PM", "%B": MONTHS[t.month - 1], "%b": MONTHS[t.month - 1][:3],
        "%A": DAYS[t.weekday()], "%a": DAYS[t.weekday()][:3], "%e": f"{t.day:2d}", "%j": f"{yearday:03d}",
        "%u": str(t.isoweekday()), "%w": str(t.isoweekday() % 7), "%%": "%",
        "%U": f"{(yearday + 6 - t.isoweekday() % 7) // 7:02d}", "%W": f"{(yearday + 6 - t.weekday()) // 7:02d}",
        "%z": f"{'-' if ahead < 0 else '+'}{abs(ahead) // 3600:02d}{abs(ahead) // 60 % 60:02d}",
        **{f"%{n}f": f"{at % SECOND:09d}"[:n] for n in (3, 6, 9)},
    }  # fmt: skip
    return LETTERS.sub(lambda m: made[m[0]], re.sub(r"%%|%[FTRD]", lambda m: TOGETHER.get(m[0], m[0]), layout))


def parse_time(text: str, layout: str, zone: str) -> Time | None:
    """The time a text in a format writes, or None (specs/mir.md#dates-in-a-format)."""
    layout = re.sub(r"%%|%[FTRD]", lambda m: TOGETHER.get(m[0], m[0]), layout)
    widths = {"%Y": "4", "%-m": "1,2", "%-d": "1,2", "%-H": "1,2", "%-I": "1,2", "%3f": "3", "%6f": "6", "%9f": "9"}
    parts: dict[str, int] = {}
    place = 0
    for piece in re.findall(r"%(?:%|-[mdHI]|[369]f|[A-Za-z])|[^%]", layout, re.DOTALL):
        letter = piece[-1]
        if piece[0] != "%" or piece == "%%":
            shape = re.escape(letter)
        elif letter in "bB":
            shape = "|".join(m[:3] if letter == "b" else m for m in MONTHS)
        else:
            shape = {"p": "AM|PM", "z": "[+-][0-9]{4}"}.get(letter) or "[0-9]{%s}" % widths.get(piece, "2")
        found = re.compile(shape).match(text, place)
        if found is None:
            return None
        place, read = found.end(), found[0]
        if piece[0] != "%" or piece == "%%":
            continue
        if letter in "bB":
            letter, value = "m", 1 + [m[: len(read)] if letter == "b" else m for m in MONTHS].index(read)
        elif letter == "p":
            value = int(read == "PM")
        elif letter == "z":
            if int(read[1:3]) > 23 or int(read[3:]) > 59:
                return None
            value = (-1 if read[0] == "-" else 1) * (int(read[1:3]) * 60 + int(read[3:]))
        elif letter == "f":
            letter, value = piece, int(read)
        else:
            value = int(read)
        if parts.setdefault(letter, value) != value:
            return None
    if place != len(text):
        return None
    if "y" in parts:
        year = parts["y"] + (1900 if parts["y"] > 68 else 2000)
        if parts.setdefault("Y", year) != year:
            return None
    if not 1 <= parts.get("I", 12) <= 12:
        return None
    hour = parts.get("H", parts.get("I", 12) % 12 + 12 * parts.get("p", 0))
    if ("I" in parts and (hour + 11) % 12 + 1 != parts["I"]) or ("p" in parts and hour // 12 != parts["p"]):
        return None
    fractions = {n: parts[f"%{n}f"] for n in (3, 6, 9) if f"%{n}f" in parts}
    nano = fractions[max(fractions)] * 10 ** (9 - max(fractions)) if fractions else 0
    if any(nano // 10 ** (9 - n) != f for n, f in fractions.items()):
        return None
    try:
        at = datetime(parts.get("Y", 1970), parts.get("m", 1), parts.get("d", 1), hour, parts.get("M", 0), parts.get("S", 0))
        ahead = parts["z"] * 60 if "z" in parts else int(at.replace(tzinfo=clock_of(zone)).utcoffset().total_seconds())
    except (ValueError, OverflowError):
        return None
    made = (calendar.timegm(at.timetuple()) - ahead) * SECOND + nano
    return Time(made) if -(2**63) <= made < 2**63 else None


def base64_decoded(text: str) -> bytes:
    """The bytes of RFC 4648 section 4, whole groups of four characters."""
    if not re.fullmatch(r"(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?", text):
        raise ValueError(text)
    return base64.b64decode(text)


def hex_decoded(text: str) -> bytes:
    """The bytes of pairs of hexadecimal digits, with nothing between them."""
    if not re.fullmatch(r"(?:[0-9A-Fa-f]{2})*", text):
        raise ValueError(text)
    return bytes.fromhex(text)


def percent_decoded(text: str) -> bytes:
    """The bytes of a percent-encoded text."""
    if re.search(r"%(?![0-9A-Fa-f]{2})", text):
        raise ValueError(text)
    return urllib.parse.unquote_to_bytes(text)


def hidden(name: str) -> bool:
    """Whether a column is the module's own: one leading ``$``. A field's own ``$`` is doubled."""
    return name.startswith("$") and not name.startswith("$$")


def under(prefix: str, name: str) -> str:
    """The name of a step's column in the output of a sequence or path."""
    return f"${prefix}.{name[1:]}" if hidden(name) else f"{prefix}.{name}"


def visible(row: Row) -> Row:
    """A row without the module's own columns and missing values, as JSON."""
    return {k: shown(one_value(v)) for k, v in sorted(row.items()) if not hidden(k) and v is not MISSING}


def each_of(values: list, part: Any) -> Any:
    """A part of every element, as one list."""
    found = [x for v in values for x in listed(part(v)) if x is not MISSING]
    return found or MISSING


def there(fields: dict) -> Row:
    """The columns of a stored row: a field that is null is one the row does not have."""
    return {k: v for k, v in ((k, read(v)) for k, v in fields.items()) if v is not MISSING}


def merged(row: Row, wins: Row) -> Row:
    """Two rows as one: where both have a column, *wins* says its value, unless it is missing there."""
    return {**row, **{k: v for k, v in wins.items() if v is not MISSING or k not in row}}


def column(row: Any, name: str) -> Any:
    """A column, or the part of a map that a dotted name reaches."""
    if not isinstance(row, dict):
        return each_of(row, lambda v: column(v, name)) if isinstance(row, list) else MISSING
    if name in row:
        return row[name]
    for i in (i for i in range(len(name) - 1, 0, -1) if name[i] == "."):
        if name[:i] in row:
            return column(row[name[:i]], name[i + 1 :])
    return MISSING


def leaves(value: Any) -> list:
    """Every value inside a value that is no list and no map."""
    if isinstance(value, dict):
        value = list(value.values())
    return [x for v in value for x in leaves(v)] if isinstance(value, list) else [] if value is MISSING else [value]


def unnamed(args: list) -> list:
    """A box's arguments without their names."""
    return [a[1] if isinstance(a, list) else a for a in args]


def json_number(text: str) -> int | float:
    """A number of a JSON text: digits alone that do not fit an ``int`` are a ``real``, and past the greatest double it fails."""
    out = number(text)
    if out is MISSING:  # also NaN and Infinity, which no JSON text holds
        raise ValueError(text)
    return out


def each_name_once(members: list[tuple[str, Any]]) -> dict:
    """An object of a JSON text, which names no key twice."""
    out = dict(members)
    if len(out) != len(members):
        raise ValueError("a name twice")
    return out


def written(term: dict) -> list[str]:
    """The texts a term is written as: a constant's, or those of each candidate of an open value."""
    if "open" in term and term["open"] != "any":
        return [text for candidate in term["open"] for text in written(candidate)]
    return [v for v in listed(term.get("const")) if isinstance(v, str)]


def filled(new: str, found: tuple, names: dict[str, int], text: str) -> str:
    """The new text of a replacement: ``$1`` and ``${name}`` are groups, ``$$`` a dollar sign."""

    def group(m: re.Match) -> str:
        if m[0] == "$$":
            return "$"
        name = m[1] or m[2]
        return mir_regex.value(found, int(name) if name.isdigit() else names.get(name, len(found)), text) or ""

    return re.sub(r"\$\$|\$([0-9])|\$\{(\w+)\}", group, new)


def occurrences(text: str, what: str, fold: Any, first: bool) -> list:
    """Where a text stands in another, from left to right."""
    out, at = [], 0
    while what and at < len(text):
        end = next((k for k in range(at + 1, len(text) + 1) if fold(text[at:k]) == fold(what)), None)
        if end is None:
            at += 1
            continue
        out.append(((at, end),))
        at = end
        if first:
            break
    return out


def replaced(text: str, found: list, new: Any) -> str:
    """A text with something else where each match stands."""
    out, at = "", 0
    for m in found:
        (start, end), *_ = m
        out, at = out + text[at:start] + new(m), end
    return out + text[at:]


@functools.cache
def folds_to() -> dict[str, tuple[str, ...]]:
    """The characters whose simple case folding is one, by it."""
    out: dict[str, tuple[str, ...]] = {}
    for c in map(chr, itertools.chain(range(0xD800), range(0xE000, 0x20000))):
        if (to := simple_fold(c)) != c:
            out[to] = (*out.get(to, (to,)), c)
    return out


def alike(c: str, case: str) -> tuple[str, ...]:
    """The characters that a letter case takes for this one."""
    if case == "exact":
        return (c,)
    if case == "ascii":
        return (c, c.swapcase()) if c.isascii() else (c,)
    folded = simple_fold(c)
    return folds_to().get(folded, (folded,))


def truth(value: Any) -> bool | None:
    """``"unknown"`` as ``None``."""
    return None if value == "unknown" else value


def date_diff(a: Time, b: Time, unit: str, count: str, zone: str) -> int:
    """Whole units passed from a to b, or unit boundaries crossed."""
    small = {"second": "s", "minute": "m", "hour": "h", "day": "d", "week": "w"}
    if count == "elapsed" and unit in small:
        size = UNITS[small[unit]]
        return (b - a) // size if b >= a else -((a - b) // size)
    x, y = moment(a, zone), moment(b, zone)
    if unit in ("month", "year"):
        months = (y.year - x.year) * 12 + y.month - x.month
        if unit == "year" and count == "boundaries":
            return y.year - x.year
        if count == "elapsed":
            rest = lambda t, ns: (t.day, t.hour, t.minute, t.second, ns % SECOND)  # noqa: E731
            months -= months > 0 and rest(y, b) < rest(x, a)
            months += months < 0 and rest(y, b) > rest(x, a)
        return int(months / 12) if unit == "year" else months
    walls = [calendar.timegm(t.timetuple()) for t in (x, y)]
    if unit == "week":  # weeks start on Monday; the epoch was a Thursday
        walls = [w + 3 * 86400 for w in walls]
    size = UNITS[small[unit]] // SECOND
    return walls[1] // size - walls[0] // size


def format_number(value: Any, term: dict) -> Any:
    """Digits in a base, padded to a width, with a fixed number after the point or a separator every three."""
    if value is MISSING:
        return MISSING
    value = 0 if value == 0 else value  # a zero of either sign has no sign
    base = term.get("base", 10)
    if base != 10:
        value = int(value)
        if value < 0 and term.get("negative", "sign") != "sign":
            value += 1 << int(term["negative"].removeprefix("complement_"))
        text = format(value, {2: "b", 8: "o", 16: "x"}[base])
        text = text.upper() if term.get("case") == "upper" else text
    else:
        exactly = decimal.Decimal(value if "decimals" in term else as_text(value))
        text = f"{exactly:.{term['decimals']}f}" if "decimals" in term else f"{exactly:f}"
    whole, _, rest = text.lstrip("-").partition(".")
    whole = f"{int(whole):,}".replace(",", term["separator"]) if term.get("separator") and base == 10 else whole.zfill(term.get("width", 1))
    return ("-" if text.startswith("-") else "") + whole + (f".{rest}" if rest else "")


def fits(name: str, pattern: str) -> bool:
    """Whether a pattern, in which only ``*`` is special and is any text, is the whole name."""
    return re.fullmatch(".*".join(map(re.escape, pattern.split("*"))), name, re.DOTALL) is not None


def stays(node: dict, name: str) -> bool:
    """Whether a ``map`` lets an input column through."""

    def has(side: str) -> bool:
        patterns = () if hidden(name) else node.get(f"{side}_like", ())
        return name in node.get(side, ()) or any(fits(name, p) for p in patterns)

    return has("keep") if "keep" in node or "keep_like" in node else not has("drop")


def named(source: str, names: list[str]) -> bool:
    """Whether one of the names, in which ``*`` is any text, is the source's; a leading ``-`` leaves sources out."""
    return any(fits(source, n) for n in names if n[0] != "-") and not any(fits(source, n[1:]) for n in names if n[0] == "-")


def glob(text: str, pattern: str, fold: Any, wildcards: str) -> bool:
    """The first of *wildcards* is any run, the second one character; ``\\`` escapes."""
    out, i = "", 0
    while i < len(pattern):
        c = pattern[i]
        if c == "\\" and i + 1 < len(pattern) and pattern[i + 1] in "\\" + wildcards:
            i += 1
            out += re.escape(fold(pattern[i]))
        elif c == wildcards[0]:
            out += ".*"
        elif c == wildcards[1:]:
            out += "."
        else:
            out += re.escape(fold(c))
        i += 1
    return bool(re.fullmatch(out, text, re.DOTALL))


def word(text: str, value: str, words: Any, part: str) -> bool:
    """A test on a text cut into words."""
    if part in ("phrase", "all_words"):
        have, want = ([t[a:b] for a, b in cut(t, words)] for t in (text, value))
        if part == "all_words":
            return bool(want) and set(want) <= set(have)
        return bool(want) and any(have[i : i + len(want)] == want for i in range(len(have)))
    spans = cut(text, words)
    inside = {i for a, b in spans for i in range(a + 1, b)}  # places no word may be cut
    alone = cut(value, words)
    at = text.find(value)
    while value and at >= 0:
        end = at + len(value)
        same = part != "whole" or [(a - at, b - at) for a, b in spans if at <= a and b <= end] == alone
        if same and (part == "suffix" or at not in inside) and (part == "prefix" or end not in inside):
            return True
        at = text.find(value, at + 1)
    return False


# --- The alert level ----------------------------------------------------------------------------


class Known:
    """An alert as later runs know it: its rows, the one row its terms read, and what they gave in the run that found it."""

    def __init__(self, run: Run, table: list[Tuple], first: Row) -> None:
        self.table = table
        self.events = frozenset().union(*(p for _, p in table))
        # A table has no order: the engine picks the row, once for all of the alert's terms.
        self.scope = Scope(run.choose([row for row, _ in table]) if table else first)

    def read(self, run: Run, alert: dict) -> None:
        """Its keys. One that fails fails the run, before any part acts."""
        dedup, held, consumes = alert.get("dedup"), alert.get("suppression"), alert.get("consumes")
        values = lambda terms: tuple(key(run.term(t, self.scope)) for t in terms)  # noqa: E731
        self.dedup = None if dedup is None else self.events if dedup.get("by") == "events" else values(dedup.get("by", []))
        self.consumes = None if consumes is None else values(consumes["per"])
        self.held = None  # the keys a suppression knows it by; no key at all when it drops a missing one
        if held and held["what"] == "alert":
            keys = run.key_values(held, held["by"], self.scope)
            self.held = {None if k is None else tuple(map(key, k)) for k in keys}


class History:
    """What the runs of a rule leave for the next."""

    def __init__(self) -> None:
        self.raised: list[tuple[int, Known]] = []  # each alert raised, on its own or in one more past the cap
        self.volume: list[tuple[int, bool]] = []  # each alert a consumer gets, and whether it is that one more
        self.waiting: list[Known] = []
        self.open: dict[tuple, list[int]] = {}  # since when, and when a match last joined it
        self.rows: list[tuple[int, dict[int, int]]] = []  # how many rows each guardrail's plan gave
        self.off = False


def left(run: Run, alert: dict, history: History) -> None:
    """Leaves out the events that an earlier alert consumed: those of its key, up to its last event."""
    if "consumes" not in alert or not history.raised:
        return
    keys = {e["$id"]: tuple(key(run.term(t, Scope(e))) for t in alert["consumes"]["per"]) for e in run.events if run.reads(e)}
    until: dict[tuple, int] = {}
    for _, known in history.raised:
        for last in (e["$time"] for e in run.events if e["$id"] in known.events and run.reads(e)):
            until[known.consumes] = max(last, until.get(known.consumes, last))
    run.events = [e for e in run.events if e["$id"] not in keys or e["$time"] > until.get(keys[e["$id"]], e["$time"] - 1)]


def alerts(module: dict, run: Run, rows: list[Tuple], history: History) -> list[Tuple]:
    """The alerts one run raises, and what it leaves for the next in *history*."""
    alert = module["alert"]
    if alert["unit"] == "row":
        units = [([r], {}) for r in rows]
    elif alert["unit"] == "event":  # the rows that the same events stand behind are one alert
        behind: dict[frozenset, list[Tuple]] = {}
        for row in rows:
            behind.setdefault(frozenset(row[1]), []).append(row)
        units = [(table, {}) for table in behind.values()]
    elif alert["unit"] == "group":
        groups, _ = run.keyed({}, rows, alert["group_by"], None)
        units = [(table, {}) for _, table in groups.values()]
    else:
        units = [(rows, {})]
    trigger = alert.get("trigger", {"op": "gt", "count": 0})
    most = run.limit(trigger["count"])
    compare = {"gt": int.__gt__, "ge": int.__ge__, "lt": int.__lt__, "le": int.__le__, "eq": int.__eq__, "ne": int.__ne__}[trigger["op"]]
    found = [Known(run, table, first) for table, first in units if compare(len(table if alert["unit"] == "group" else rows), most)]
    dedup, held, cap = alert.get("dedup"), alert.get("suppression"), alert.get("cap")
    for one in history.waiting + found:
        one.read(run, alert)
    if dedup or (held and held["what"] == "alert"):
        found = run.in_turn(found)
    now = history.waiting + fresh(run, dedup, history, found) if dedup else history.waiting + found
    if held and held["what"] == "alert":
        now = unheld(run, held, history, now)
    kept, more, history.waiting = capped(run, cap, history, now) if cap else (now, None, [])
    # An alert is raised here, and only here: what is dropped above opens nothing and holds nothing back.
    for one in kept + (more or []):
        if not any(one is known for _, known in history.raised):
            history.raised = [*history.raised, (run.now, one)]
            if dedup and "open_for" in dedup:
                history.open[one.dedup] = [run.now, run.now]
    history.volume = history.volume + [(run.now, False)] * len(kept) + [(run.now, True)] * bool(more)
    out = [(one.table, one.scope) for one in kept] + ([([r for one in more for r in one.table], Scope({}))] if more else [])
    return [({name: run.carried(t, table, scope) for name, t in alert.get("payload", [])}, frozenset().union(*(p for _, p in table))) for table, scope in out]


def fresh(run: Run, dedup: dict, history: History, found: list[Known]) -> list[Known]:
    """The alerts of a run that repeat none: of an earlier run, of those that wait, or of this run."""
    joins = "open_for" in dedup
    last = None if joins else run.limit(dedup["for"])
    out: list[Known] = []
    for one in found:
        again = any(one.dedup == other.dedup for other in history.waiting + out)
        if joins:
            opened = history.open.get(one.dedup)
            longest = run.limit(dedup.get("at_most"))
            if opened and run.now <= opened[1] + run.limit(dedup["open_for"]) and (longest is None or run.now <= opened[0] + longest):
                opened[1], again = run.now, True
        else:
            again = again or any(one.dedup == known.dedup and (last is None or run.now < at + last) for at, known in history.raised)
        if not again:
            out.append(one)
    return out


def unheld(run: Run, held: dict, history: History, now: list[Known]) -> list[Known]:
    """The alerts that a suppression lets through. With no terms it is the whole rule's, and decided for a run."""
    shared = lambda a, b: any(k is not None and k in b.held for k in a.held)  # noqa: E731
    length, out = run.limit(held["for"]), []
    for one in now:
        before = [known for at, known in history.raised if run.now < at + length] + (out if held["by"] else [])
        if one.held and not any(shared(one, other) for other in before):
            out.append(one)
    return out


def capped(run: Run, cap: dict, history: History, now: list[Known]) -> tuple[list[Known], list[Known] | None, list[Known]]:
    """The alerts raised on their own, those raised as one more, and those that wait."""
    most, per = run.limit(cap["n"]), run.limit(cap.get("per"))
    if per:
        most = max(0, most - sum(at // per == run.now // per and not more for at, more in history.volume))
    if len(now) <= most:
        return now, None, []
    past = run.option(cap["past"])
    order = run.ordered([(one.scope.row, i) for i, one in enumerate(now)], cap.get("order", []), None)  # type: ignore[misc]
    now = [now[i] for _, (_, i) in order]
    return now[:most], {"rest": now[most:], "all": now}.get(past), now[most:] if past == "fold" else []


def guarded(module: dict, run: Run, history: History, event: str | None) -> None:
    """Turns the rule off when a guardrail is crossed. A run that *event* starts counts the rows it stands behind."""
    guardrails = module["alert"].get("guardrails", [])

    def count(plan: str) -> int:
        try:
            return sum(event is None or event in p for _, p in run.plan(module["plans"][plan]))
        except (RunFails, RuleOff):
            return 0

    history.rows = [*history.rows, (run.now, {i: count(g["of"]) for i, g in enumerate(guardrails) if "of" in g})]
    for i, g in enumerate(guardrails):
        since = run.now - run.limit(g["per"])
        many = sum(rows[i] for at, rows in history.rows if at > since) if "of" in g else sum(at > since for at, _ in history.volume)
        history.off = history.off or many > run.limit(g["n"])


def runs(module: dict, trace: dict, environment: dict | None = None):
    """What each run sees: a run at each time of the trace and its reruns, or one per event that a streaming rule's sources read, with the event that starts it."""
    arrival = lambda e: instant(e.get("arrived", e["time"]))  # noqa: E731
    if not module["alert"] or "stream" not in module["alert"]["schedule"]:
        if not module["alert"]:
            yield {"now": trace["now"], "events": trace["events"]}, None
            return
        limits = Run(module, {"now": trace["now"], "events": []}, environment)
        later = [0, *(limits.limit(l) for l in module["alert"]["schedule"].get("reruns", []))]
        starts = [instant(t) for t in trace.get("runs", [trace["now"]]) if instant(t) <= instant(trace["now"])]
        for now, start in sorted(((Time(t + l), t) for t in starts for l in later), key=lambda run: run[0]):
            yield {"now": now, "from": start, "events": trace["events"]}, None
        return
    names = sources(module)
    for event in sorted(trace["events"], key=arrival):
        if arrival(event) <= instant(trace["now"]) and any(named(event["source"], n) for n in names):
            yield {"now": event.get("arrived", event["time"]), "events": [e for e in trace["events"] if arrival(e) <= arrival(event)]}, event["id"]


def sources(module: dict) -> list[list[str]]:
    """The names of each source that a module reads. A ``-`` among them leaves out of that node alone."""
    return [listed(n["name"]) if n["node"] == "source" else [f"alerts:{n['rule']}"] for n in nodes(module["plans"]) if n.get("node") in ("source", "alerts")]


def is_active(alert: dict | None, now: Time) -> bool:
    """Whether a run may alert: it is in one of the hours that ``active`` names, if there are any."""
    if not alert or "active" not in alert:
        return True
    for hours in alert["active"]:
        at = moment(now, hours["zone"])
        minute = f"{at:%H:%M}"
        # Hours that end no later than they start go on into the next day, and belong to the day they start on.
        overnight = hours["from"] >= hours["to"]
        begun = at if minute >= hours["from"] else at - timedelta(days=1)
        if not (minute < hours["to"] or minute >= hours["from"] if overnight else hours["from"] <= minute < hours["to"]):
            continue
        last = (begun.date() + timedelta(days=1)).day == 1
        if begun.isoweekday() in hours.get("days", []) or begun.day in hours.get("dates", []) or (last and "last" in hours.get("dates", [])):
            return True
    return False


def bounded(evaluator: Any) -> Any:
    """What nests deeper than Python's stack holds, a value or a part, gives no answer: it is no failed run."""

    @functools.wraps(evaluator)
    def within_stack(*args: Any, **more: Any) -> Any:
        try:
            return evaluator(*args, **more)
        except RecursionError:
            raise NoAnswer("a value or a part nests deeper than this evaluator reads") from None

    return within_stack


@bounded
def evaluate(module: dict, trace: dict, environment: dict | None = None) -> dict:
    """The rows and alerts of the runs of a trace. The module's own columns are not part of a result."""
    refuse_answers(module, environment or {})
    table: list[Tuple] = []
    raised: list[Tuple[Time, Tuple]] = []
    history, alert = History(), module["alert"]
    estimated, stopped = False, None
    Run(module, trace, environment).read_patterns()
    for part, event in runs(module, trace, environment):
        if history.off:
            break
        run = Run(module, part, environment)
        before = copy.copy(history)
        before.open = {k: list(v) for k, v in history.open.items()}
        try:
            if alert:
                left(run, alert, history)
            rows = [(r, p) for r, p in run.plan(module["plans"]["main"]) if event is None or event in p]
            if alert:
                if is_active(alert, run.now):
                    raised += [(run.now, one) for one in alerts(module, run, rows, history)]
                guarded(module, run, history, event)
            table += rows
        except (RunFails, RuleOff) as stop:
            history = before  # a run that fails leaves nothing
            history.off = isinstance(stop, RuleOff)
            stopped = f"{type(stop).__name__}: {stop}"
        estimated = estimated or run.estimated
    order = lambda x: json.dumps(x, sort_keys=True)  # noqa: E731
    out: dict[str, Any] = {name: sorted(({"events": sorted(p), "columns": visible(r)} for r, p in rows), key=order) for name, rows in (("rows", table), ("alerts", [one for _, one in raised]))}
    out["alerts"] = sorted(({"at": shown(at), "events": sorted(p), "columns": visible(r)} for at, (r, p) in raised), key=order)
    return out | ({"estimated": True} if estimated else {}) | ({"stopped": stopped} if stopped else {})


def environments(module: dict, base: dict | None = None):
    """An environment for each choice of the open values that *base* does not answer."""
    given = (base or {}).get("open", {})
    unanswered = {p["id"]: p for p in nodes(module) if "open" in p and "id" in p and p["id"] not in given}
    choices = [[{"value": p["example"]}] if "example" in p else [] if p["open"] == "any" else range(len(p["open"])) for p in unanswered.values()]
    names = [name for name, found in zip(unanswered, choices, strict=True) if found]
    for choice in itertools.product(*filter(None, choices)):
        yield {**(base or {}), "open": given | dict(zip(names, choice, strict=True))}


# --- Readings -----------------------------------------------------------------------------------


def positions(module: dict) -> list[tuple[str, tuple[str, ...]]]:
    """What every filter and step stands under, outermost first, by its path in the module (specs/mir.md#three-readings)."""
    out: list[tuple[str, tuple[str, ...]]] = []
    sides = {"right": {"left": "optional", "full": "branch", "anti": "forbidden"}, "left": {"right": "optional", "full": "branch"}}

    def under(node: dict, name: str) -> tuple[str, ...]:
        """What the input *name* of a node adds."""
        if node["node"] == "join":
            own = sides.get(name, {}).get(node["kind"])
            return (own,) if own else ()
        left_out = (
            node["node"] == "fill"
            or (node["node"] == "apply" and name == "plan" and node["kind"] == "left")
            or (node["node"] == "group" and not node["keys"] and node["on_empty"] != "none")
        )
        return ("optional",) if left_out else ()

    def terms(part: Any, path: str, at: tuple[str, ...]) -> None:
        """The one-row plans inside a node's own terms; its input plans are not its own."""
        if isinstance(part, dict) and "scalar" in part:
            visit(part["scalar"], f"{path}.scalar", (*at, "optional"))
        if isinstance(part, (dict, list)):
            for name, child in part.items() if isinstance(part, dict) else enumerate(part):
                if not (isinstance(child, dict) and "node" in child):
                    terms(child, f"{path}[{name}]" if isinstance(part, list) else f"{path}.{name}", at)

    def visit(node: dict, path: str, at: tuple[str, ...]) -> None:
        terms(node, path, at)
        if node["node"] == "filter":
            out.append((f"{path}.where", at))
        if node["node"] == "ref":
            visit(module["plans"][node["plan"]], f"{path}>plans.{node['plan']}", at)
        for name in ("input", "link", "left", "right", "plan"):
            if isinstance(node.get(name), dict):
                visit(node[name], f"{path}.{name}", at + under(node, name))
        for i, child in enumerate(node.get("inputs", [])):
            if node["node"] == "box":
                own = () if node.get("rows") in ("each", "some") else ("optional",)
            else:
                own = ("branch",) if len(node["inputs"]) > 1 else ()
            visit(child, f"{path}.inputs[{i}]", at + own)
        for i, step in enumerate(node["steps"] if node["node"] == "sequence" else []):
            this = at + (("forbidden",) if step.get("forbid") else ())
            out.append((f"{path}.steps[{i}]", this))
            visit(step["input"], f"{path}.steps[{i}].input", this)
        if "until" in node:
            visit(node["until"]["input"], f"{path}.until.input", (*at, "forbidden"))

    visit(module["plans"]["main"], "plans.main", ())
    return out


def missing_in_place(where: dict, test: dict) -> bool | None:
    """Whether a filter keeps a row whose value for *test*, a part of *where*, is missing; ``None`` when it depends."""

    def holds(part: Any) -> bool:
        return part is test or any(holds(p) for p in (part.values() if isinstance(part, dict) else part if isinstance(part, list) else ()))

    def options(value: Any, default: Any, every: tuple) -> set:
        """What an option may be."""
        if not (isinstance(value, dict) and "open" in value):
            return {default if value is None else value}
        return set(every) if value["open"] == "any" or not value["open"] else set(value["open"])

    def left(p: dict) -> set:
        """What the test may give."""
        unknown = {truth(v) for v in options(p["missing"], None, (True, False, "unknown"))}
        if not p["values"]:
            matches, negated = options(p.get("match"), "any", ("any", "all")), options(p.get("negated"), False, (True, False))
            return {(m == "all") != n for m in matches for n in negated}
        if "both_missing" not in p:
            return unknown
        both = {truth(v) for v in options(p["both_missing"], None, (True, False, "unknown"))}
        constants = [one_value(typed(v["const"], v.get("type"))) for v in p["values"] if "const" in v]
        maybe = set() if len(constants) == len(p["values"]) else both
        out = set()
        for elements in options(p.get("elements"), "any", ("any", "all", "single", "whole")):
            certain = any(v is MISSING for v in Run.compared(constants, elements))  # then `missing` is never asked
            out |= both if certain else unknown | maybe
        return out

    def may(p: dict, here: bool = True) -> set:
        """What a predicate may give, where the value is missing or, not *here*, in another element."""
        if p is test and here:
            return left(p)
        for name, join in (("all", kleene_all), ("any", kleene_any)):
            if name in p:
                return {join(said) for said in itertools.product(*(may(one, here) for one in p[name]))}
        if "not" in p:
            return {negate(v) for v in may(p["not"], here)}
        if "settle" in p:
            return {bool(v) for v in may(p["settle"], here)}
        if "lit" in p:
            return {truth(p["lit"])}
        if "present" in p:
            return {True, False}
        for name, join in (("some", kleene_any), ("every", kleene_all)):
            if name in p:
                marked, others = here and holds(p["where"]), may(p["where"], here=False)
                said = may(p["where"]) if marked else {None, join(())}
                for _ in range(3):
                    said |= {join((one, other)) for one in said for other in others}
                return said
        if isinstance(p.get("open"), list) and p["open"]:
            return set().union(*(may(one, here) for one in p["open"]))
        return {True, False, None}

    if "all" in where:
        where = next(p for p in where["all"] if holds(p))
    said = may(where)
    return True if said == {True} else None if True in said else False


def main(argv: list[str]) -> int:
    """Check or run a module."""
    if len(argv) < 2 or argv[0] not in ("check", "run"):
        print(__doc__)
        return 2
    module = json.loads(Path(argv[1]).read_text(encoding="utf-8"))
    files = [json.loads(Path(p).read_text(encoding="utf-8")) for p in argv[2:4]]
    found = check(module) + [f for part, what in zip(files, ("trace", "environment"), strict=False) for f in check(part, what)]
    for problem in found:
        print(problem)
    if found or argv[0] == "check":
        print("well formed" if not found else f"{len(found)} problem(s)")
        return 1 if found else 0
    trace, base = (*files, {})[:2]
    for environment in environments(module, base):
        try:
            result: Any = evaluate(module, trace, environment)
        except NoAnswer as missing:
            result = {"no answer": f"{missing} (an environment file answers a box, a table or an open value)"}
        print(json.dumps({"open": environment.get("open", {}), **result}, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
