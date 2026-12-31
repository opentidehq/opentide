"""Terms, predicates and every function of the text, over the columns a plan has."""

from __future__ import annotations

import json
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Any

from values import NETWORKS, TIMES, WORDS, Gen

DIALECTS = ["re2", "pcre", "java", "lucene", "rust", "oniguruma"]
CASES = ["exact", "ascii", "simple", "full"]
ZONES = [
    "UTC",
    "Europe/Paris",
    "America/New_York",
    "+05:30",
    "-08:00",
    "Australia/Lord_Howe",
    "Asia/Kolkata",
]
# Patterns that all the dialects but `lucene` read, and what group 1 and 2 hold.
PATTERNS = [
    "a",
    "a+b",
    "a*",
    "x{0,3}?",
    "^a.c$",
    "[a-c]{2}",
    "[^a-c]",
    "\\d+",
    "\\w+@\\w+",
    "(a|ab)(c)?",
    "\\bfoo\\b",
    ".*cmd.*",
    "(?i)abc",
    "(?i)s",
    "\\s+",
    "é+",
    "^$",
    "$",
    "^",
    "a|b|",
    ".+",
    "(x*)(a)?y",
    "(a)(b)?",
    "[[:alpha:]]+x",
    "\\p{Lu}+",
    "\\pL\\pN",
    "(?:ab)+?",
    "a.b",
    "(?s)a.b",
    "(?m)^x$",
    "[\\w.-]+",
    "(\\d{1,3})\\.(\\d+)",
    "\\W+",
    "k+",
    "ß",
    "[K]",
]
NAMED = [
    "(?<first>a)(?<rest>b*)",
    "(?<user>\\w+)@(?<host>\\w+)",
    "(?<first>x)?y",
    "(?<d>\\d+)\\D*(?<e>\\d+)?",
]
LUCENE = [
    "a.*",
    "<1-100>",
    "[a-z]+@.*",
    "(a|b)+",
    "a?b{1,2}",
    "\\d+",
    "\\w*",
    ".*cmd.*",
    "~(a.*)b",
    "a.*&.*b",
    '"a*b"',
    "@",
    "#",
    "()|a",
    "[^a]",
    "^a$",
]
TOKENIZER = {"mine": "[A-Za-z0-9_-]+", "dots": "[^. ]*"}
TOKENIZERS = [
    "letters_digits",
    "ascii",
    "letters_digits_underscore",
    "not_space",
    "uax29",
    "mine",
    "dots",
]


@dataclass(frozen=True)
class Scope:
    """What a term can read, and what kind each thing holds mostly."""

    columns: dict[str, str]
    sides: dict[str, dict[str, str]] = field(default_factory=dict)
    params: dict[str, str] = field(default_factory=dict)
    elements: dict[str, str] = field(default_factory=dict)
    # A rule's alone: `run` terms, and plans a `scalar` may read.
    runs: bool = False
    scalar: Callable[[Scope, int], dict] | None = None

    def with_element(self, name: str, kind: str) -> Scope:
        return replace(self, elements={**self.elements, name: kind})


FITS = {
    "any": None,
    "int": {"int"},
    "num": {"int", "num"},
    "str": {"str", "key"},
    "key": {"key", "str"},
    "bool": {"bool"},
    "list": {"list"},
    "map": {"map"},
    "time": {"time"},
    "dur": {"dur"},
    "ip": {"ip"},
    "net": {"net"},
}


def column_of(g: Gen, columns: dict[str, str], kind: str) -> str | None:
    fits = FITS[kind]
    some = [n for n, k in columns.items() if fits is None or k in fits]
    if not some and columns and g.chance(0.5):
        some = list(columns)
    return g.pick(some) if some else None


def constant(g: Gen, kind: str) -> dict:
    """A constant of a kind, typed as a module types those JSON does not have."""
    if kind == "any":
        kind = g.pick(["int", "num", "str", "bool", "list", "map", "time", "dur", "ip"])
    if kind == "time" and g.chance(0.6):
        return {"const": g.pick(TIMES[:7]), "type": "time"}
    if kind == "dur" and g.chance(0.6):
        return {"const": g.pick(["0s", "1s", "5m", "1h30m", "25h", "-1s500ms"]), "type": "duration"}
    if kind == "ip" and g.chance(0.5):
        return {
            "const": g.pick(["10.0.0.1", "::ffff:10.0.0.1", "fe80::1", "2001:db8::1"]),
            "type": "ip",
        }
    if kind == "num" and g.chance(0.2):
        return {"const": g.pick([1.5, 2, 0.1, 9007199254740993, -0.0, 1e300]), "type": "real"}
    if kind == "net":
        return {"const": g.pick(NETWORKS)}
    value = g.of_kind(kind)
    if g.chance(0.04):
        value = None
    return {"const": value}


def leaf(g: Gen, scope: Scope, kind: str) -> dict:
    """A column, a constant, or a value passed in."""
    for names, key, p in ((scope.elements, "element", 0.5), (scope.params, "param", 0.5)):
        if names and g.chance(p):
            return {key: g.pick(list(names))}
    if scope.sides and g.chance(0.7):
        side = g.pick(list(scope.sides))
        name = column_of(g, scope.sides[side], kind)
        if name:
            return {"field": name, "of": side}
    if g.chance(0.68):
        name = column_of(g, scope.columns, kind)
        if name:
            # A dotted name reads into a map.
            if scope.columns[name] == "map" and g.chance(0.4):
                return {"field": f"{name}.{g.pick(['a', 'b', 'a.b', 'c'])}"}
            return {"field": name}
    return constant(g, kind)


def made(of: dict, kind: str) -> dict:
    """*of* cast to a kind, where the reference raises on a value of another (the text does not
    say what these give, and there is nothing to compare with)."""
    return {"call": "cast", "args": [of], "to": kind, "unit": "1s"}


def boxed(g: Gen, scope: Scope, kind: str, depth: int) -> dict:
    """A box where a call stands, with the environment's answer for it."""
    name = g.fresh("box")
    args = [term(g, scope, "any", depth) for _ in range(g.pick([0, 1, 1, 2]))]
    out: dict = {"box": name, "why": g.pick(["closed", "unresolved", "unsupported", "dynamic"])}
    if args:
        named = g.chance(0.3)
        out["args"] = [[f"n{i}", a] if named else a for i, a in enumerate(args)]
    if g.chance(0.2):
        out["reads"] = g.pick(["args", "outside"])
    if g.chance(0.2):
        out["same_answer"] = g.pick(["always", "run", "never"])
    if g.chance(0.2):
        out["on_failure"] = g.pick(["missing", "drop", "fail"])
    value = g.of_kind(kind)
    answer: dict = {"else": value}
    # An argument that is a constant is one that a case can name.
    if args and all(set(a) == {"const"} for a in args) and g.chance(0.6):
        answer = {"cases": [{"args": [a["const"] for a in args], "gives": value}]}
        if g.chance(0.5):
            answer["else"] = g.of_kind(kind)
    # A box may say what is true of every answer of it.
    if value is not None and "else" in answer and "cases" not in answer and g.chance(0.3):
        said = {"param": "answer"}
        out["holds"] = {"present": said, "empty_list": True}
    g.answer("boxes", name, answer)
    return out


def term(g: Gen, scope: Scope, kind: str, depth: int) -> dict:
    """A term that mostly gives a value of this kind."""
    if depth <= 0 or g.chance(0.45):
        return leaf(g, scope, kind)
    other = g.weighted(
        [
            (30, "call"),
            (3, "choose"),
            (2, "bool"),
            (1, "open"),
            (1, "scalar"),
            (1, "run"),
            (1, "row"),
            (1, "box"),
        ]
    )
    if other == "box":
        return boxed(g, scope, kind, depth - 1)
    if other == "choose":
        arms = [
            [predicate(g, scope, depth - 1), term(g, scope, kind, depth - 1)]
            for _ in range(g.pick([1, 1, 2]))
        ]
        out = {"choose": arms}
        if g.chance(0.6):
            out["else"] = term(g, scope, kind, depth - 1)
        return out
    if other == "bool" and kind in ("bool", "any"):
        return {"bool": predicate(g, scope, depth - 1)}
    if other == "open":
        one = leaf(g, scope, kind)
        if g.chance(0.3):
            value = g.of_kind(kind)
            return g.any_open({"const": value}, value)
        return g.opened([one, leaf(g, scope, kind)])
    if other == "scalar" and scope.scalar:
        return scope.scalar(scope, depth - 1)
    if other == "run" and scope.runs and kind in ("time", "any"):
        return {"run": g.pick(["now", "start", "end"])}
    if other == "row" and kind in ("int", "num", "any"):
        # The text gives the values of a row no order, so only their number goes into a value.
        return {"call": "size", "args": [{"row": "values"}]}
    name = g.pick(OF_KIND.get(kind) or list(FUNCTIONS))
    return call(g, scope, name, depth - 1)


def call(g: Gen, scope: Scope, name: str, depth: int) -> dict:
    """A call of this function, its arguments mostly of the kinds it wants."""

    def a(kind: str, stray: float = 0.12) -> dict:
        return term(g, scope, "any" if g.chance(stray) else kind, depth)

    out: dict[str, Any] = {"call": name}
    args, options = FUNCTIONS[name][1](g, scope, a, depth)
    out["args"] = args
    out.update(options)
    if name not in ANY_VALUE and g.chance(0.08):
        out["lists"] = "each"
    return out


def pattern(g: Gen, dialect: str, groups: bool = False) -> str:
    if dialect == "lucene":
        return g.pick(LUCENE)
    # Oniguruma has no `s` among its flags: the reference refuses the pattern when it gets to it,
    # and the engine before, which makes a difference where nothing does.
    every = PATTERNS + NAMED * 3 if groups else PATTERNS + NAMED
    # `[:alpha:]` is read in `re2`, `pcre` and `rust` alone, and the reference reads it in all.
    return g.pick(
        [
            p
            for p in every
            if (dialect != "oniguruma" or "(?s)" not in p)
            and (dialect in ("re2", "pcre", "rust") or "[:" not in p)
        ]
    )


def regex_options(g: Gen, dialect: str) -> dict:
    out: dict[str, Any] = {
        "dialect": g.option(
            dialect, [d for d in DIALECTS if d != "lucene"], 0.03 if dialect != "lucene" else 0.0
        )
    }
    if g.chance(0.2):
        out["flags"] = (
            "s"
            if dialect == "lucene"
            else g.pick(["s", "m", "sm"] + ([] if dialect == "re2" else ["x", "xs"]))
        )
    return out


def folding(g: Gen, cases: list[str] = CASES) -> Any:
    return g.option(g.pick(cases), cases)


def one_of(g: Gen, out: dict, key: str, values: list, p: float = 0.5) -> None:
    """An option that may be left out."""
    if g.chance(p):
        out[key] = g.option(g.pick(values), values)


def _plain(*kinds: str, **options: list) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        out: dict[str, Any] = {}
        for key, values in options.items():
            one_of(g, out, key, values)
        return [a(k) for k in kinds], out

    return build


def _many(kind: str, low: int = 1, high: int = 3, **options: list) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        args, out = _plain(**options)(g, scope, a, depth)
        return args + [a(kind) for _ in range(g.pick(list(range(low, high + 1))))], out

    return build


def _case(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    return [a("str")], {"case": folding(g, ["ascii", "simple", "full"])}


def _measured(start: bool) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        args = [a("str")]
        if start:
            args.append(small(g, a))
            if g.chance(0.6):
                args.append(small(g, a))
        out: dict[str, Any] = {}
        one_of(g, out, "unit", ["byte", "utf16", "char"], 1.0)
        return args, out

    return build


def small(g: Gen, a: Callable) -> dict:
    """A place or a count: a whole number."""
    if g.chance(0.8):
        return {"const": g.pick([0, 1, 2, 3, 5, -1, -2, 100])}
    return made(a("int"), "int")


def _truncate(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out = {
        "max": g.limit(g.pick([0, 1, 2, 3, 5]), 4),
        "past": g.option(g.pick(["cut", "missing"]), ["cut", "missing"]),
    }
    one_of(g, out, "unit", ["byte", "utf16", "char"], 1.0)
    return [a("str")], out


def _replace(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {}
    if g.chance(0.6):
        dialect = g.pick(DIALECTS)
        out = regex_options(g, dialect)
        what = {"const": pattern(g, dialect, True)}
        new = {
            "const": g.pick(
                [
                    "",
                    "-",
                    "<$1>",
                    "$2$1",
                    "$$",
                    "$$1",
                    "${first}|",
                    "${user}",
                    "$9",
                    "é",
                    "$",
                    "\\1",
                    "${nope}",
                ]
            )
        }
        if dialect == "oniguruma" or g.chance(0.4):
            out["first"] = True if dialect == "oniguruma" else g.option(True, [False])
    else:
        what = (
            a("str")
            if g.chance(0.3)
            else {
                "const": g.pick(
                    ["a", "A", "", "b", "ss", "é", " ", "ß", "s", "k", "a.b", "😀", "\\"]
                )
            }
        )
        new = a("str") if g.chance(0.2) else {"const": g.pick(["", "-", "$1", "aa"])}
        one_of(g, out, "first", [True, False], 0.4)
    one_of(g, out, "case", ["exact", "ascii", "simple"], 0.4)
    return [a("str"), what, new], out


def _capture(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    dialect = g.pick(DIALECTS)
    out = regex_options(g, dialect)
    out["pattern"] = pattern(g, dialect, True)
    one_of(g, out, "case", ["exact", "ascii", "simple"], 1.0)
    one_of(g, out, "no_match", ["missing", "empty"], 0.4)
    if dialect != "lucene" and g.chance(0.8):
        out["group"] = g.pick([0, 1, 2, "named", "first", "rest", "user", "nope", 7])
    if g.chance(0.35) and not (dialect == "oniguruma" and out.get("group") != "named"):
        out["all"] = True
        if g.chance(0.5):
            out["max"] = g.limit(g.pick([0, 1, 2]), 3)
    return [a("str")], out


def _cast(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    to = g.pick(["string", "int", "real", "bool", "time", "duration", "ip", "list", "map"])
    kind = g.pick(
        {
            "string": ["any"],
            "int": ["num", "str", "bool", "time", "dur"],
            "real": ["num", "str", "dur"],
            "bool": ["str", "bool", "int"],
            "time": ["str", "num", "time"],
            "duration": ["str", "num", "dur"],
            "ip": ["ip", "str"],
            "list": ["any"],
            "map": ["map", "any"],
        }[to]
    )
    out: dict[str, Any] = {"to": to}
    one_of(g, out, "on_fail", ["missing", "error"], 0.2)
    # A number and a time or duration need their unit; where neither is one, it is not read.
    if to in ("int", "real", "time", "duration"):
        out["unit"] = g.pick(["1s", "1ms", "1ns", "1m", "1d"])
    if to == "int":
        one_of(g, out, "fraction", ["cut", "floor", "round", "missing"], 0.6)
    return [a(kind)], out


def _arithmetic(*results: str) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        kinds = g.weighted(
            [
                (8, ("num", "num")),
                (2, ("int", "int")),
                (1, ("time", "dur")),
                (1, ("time", "time")),
                (1, ("dur", "dur")),
                (1, ("dur", "num")),
                (1, ("num", "dur")),
                (1, ("str", "num")),
            ]
        )
        out: dict[str, Any] = {}
        if results:
            one_of(g, out, "result", list(results), 1.0)
        return [a(k) for k in kinds], out

    return build


def _round(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {"half": g.option(g.pick(["away", "even", "up"]), ["away", "even", "up"])}
    if g.chance(0.6):
        out["digits"] = g.pick([-2, -1, 0, 1, 2, 5, 20])
    return [a("num")], out


def _pow(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    if g.chance(0.4):
        return [a("num"), a("num")], {}
    # A whole power of a whole number needs no root: both constants, so that none is another.
    return [
        {"const": g.pick([-3, -2, -1, 0, 1, 2, 3, 10, 2**31])},
        {"const": g.pick([0, 1, 2, 3, 10, 62, 63, 64])},
    ], {}


def _coalesce(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {}
    one_of(g, out, "empty", [True, False], 0.5)
    return [a("any") for _ in range(g.pick([1, 2, 3]))], out


def _bin(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    kind = g.pick(["num", "num", "time", "dur"])
    if kind == "num":
        width: Any = g.pick([1, 2, 10, 0.5, 0.1, 3])
        origin = {"const": g.pick([0, 1, -1, 0.25])}
    else:
        width = g.pick(["1s", "5m", "1h", "90s", "1d"])
        origin = (
            {"const": g.pick(TIMES[:4]), "type": "time"}
            if kind == "time"
            else {"const": "1s", "type": "duration"}
        )
    out: dict[str, Any] = {"width": g.limit(width, "7m" if kind != "num" else 7)}
    if g.chance(0.4):
        out["origin"] = origin
    of = a(kind)
    return [made(of, {"num": "real", "time": "time", "dur": "duration"}[kind])], out


def _zoned(out: dict, g: Gen) -> dict:
    if g.chance(0.5):
        out["zone"] = g.option(g.pick(ZONES), ZONES)
    return out


def _date_diff(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    units = ["second", "minute", "hour", "day", "week", "month", "year"]
    out = {"unit": g.pick(units), "count": g.pick(["elapsed", "boundaries"])}
    return [made(a("time"), "time"), made(a("time"), "time")], _zoned(out, g)


def _date_part(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out = {
        "part": g.pick(["year", "month", "day", "hour", "minute", "second", "weekday", "yearday"])
    }
    return [made(a("time"), "time")], _zoned(out, g)


FORMATS = [
    "%Y-%m-%dT%H:%M:%S%z",
    "%F %T",
    "%R",
    "%D",
    "%e %b %y",
    "%A %a %B %j",
    "%u %w %U %W",
    "%I:%M %p",
    "%-d/%-m/%Y %-H:%-I",
    "%3f|%6f|%9f",
    "100%% %S",
    "%Y%m%d",
    "plain",
]
PARSED = [
    ("%Y-%m-%d %H:%M:%S", "2026-03-29 02:30:00"),
    ("%F %T", "2026-10-25 02:30:00"),
    ("%F", "2026-01-31"),
    ("%F", "2026-02-30"),
    ("%-d/%-m/%y", "1/2/68"),
    ("%y", "69"),
    ("%I %p", "12 AM"),
    ("%I", "12"),
    ("%p", "PM"),
    ("%b %d", "Jan 01"),
    ("%d %B %Y %R", "05 March 2026 23:59"),
    ("%F %H %I %p", "2026-01-01 13 01 PM"),
    ("%F %z", "2026-01-01 +0530"),
    ("%F %z", "2026-01-01 +2400"),
    ("%3f", "123"),
    ("%3f %6f", "123 123456"),
    ("%3f %6f", "123 124000"),
    ("%Y %y", "2026 26"),
    ("%Y %y", "2026 27"),
    ("%H:%M", "24:00"),
    ("%-H%M", "123"),
    ("x%%y", "x%y"),
    ("%S", "60"),
    ("%m", "1"),
    ("%b", "jan"),
    ("%Y", "1600"),
    ("%Y", "9999"),
    ("%T", "1:02:03"),
]


def _format_time(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    return [made(a("time"), "time")], _zoned({"format": g.pick(FORMATS)}, g)


def _parse_time(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    layout, text = g.pick(PARSED)
    # `parse_time` takes not every letter `format_time` writes.
    if g.chance(0.2):
        layout = g.pick(["%Y-%m-%dT%H:%M:%S%z", "%F %T", "%R", "%I:%M %p", "%-d/%-m/%Y"])
    out: dict[str, Any] = {"format": layout}
    one_of(g, out, "on_fail", ["missing", "error"], 0.2)
    arg = a("str") if g.chance(0.15) else {"const": text}
    return [arg], _zoned(out, g)


def _format_number(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {}
    # None of these may be open.
    if g.chance(0.6):
        out["base"] = g.pick([2, 8, 10, 16])
    if g.chance(0.4):
        out["width"] = g.pick([1, 5, 20])
    if g.chance(0.4):
        out["decimals"] = g.pick([0, 1, 2, 10])
    # A `width` beside a `separator` is refused, and a complement in base 10.
    if g.chance(0.3) and "width" not in out:
        out["separator"] = g.pick([",", " ", "'"])
    if g.chance(0.3):
        out["case"] = g.pick(["upper", "lower"])
    if g.chance(0.4):
        kinds = ["sign", "complement_32", "complement_64"]
        out["negative"] = g.pick(kinds if out.get("base", 10) != 10 else kinds[:1])
    return [a("num")], out


def _coded(extra: Callable) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        out: dict[str, Any] = extra(g)
        fails = ["missing", "error"] + (["keep"] if "plus" in out else [])
        one_of(g, out, "on_fail", fails, 0.4)
        if g.chance(0.4):
            out["charset"] = g.pick(["UTF-8", "UTF-16LE", "UTF-16BE", "ISO-8859-1"])
        codes = [
            "a+b%20c",
            "%41%zz",
            "%C3%A9",
            "%ff%fe",
            "%",
            "a%2",
            "100%25+",
            "aGVsbG8=",
            "aGVsbG8",
            "YQBiAA==",
            "//79/A==",
            "w6k=",
            "2D3cAA==",
            "AGEAYg==",
            "68656c6c6f",
            "C3A9",
            "c3 a9",
            "fffe6100",
            "d800",
            "EDA080",
            "",
            "é",
        ]
        arg = a("str") if g.chance(0.25) else {"const": g.pick(codes)}
        return [arg], out

    return build


def _list_map(filtering: bool) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        name = g.fresh("e")
        inner = scope.with_element(name, "any")
        if filtering:
            return [a("list")], {"as": name, "where": predicate(g, inner, min(depth, 2))}
        return [a("list")], {"as": name, "do": term(g, inner, "any", min(depth, 2))}

    return build


def _get(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    of = a(g.pick(["map", "list"]))
    at = (
        {"const": g.pick(["a", "b", "k", "v", "z", "a.b", 0, 1, -1, -3, 9])}
        if g.chance(0.85)
        # A `bool` is no list's index, and the reference takes it for one.
        else made(a("key"), g.pick(["string", "int"]))
    )
    return [of, at], {}


def _slice(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    args = [a("list"), small(g, a)]
    if g.chance(0.6):
        args.append(small(g, a))
    return args, {}


def _split(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    by = a("str") if g.chance(0.2) else {"const": g.pick([" ", ",", "a", "\\", "ab", ".", "é"])}
    return [a("str"), by], {}


def _join(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    return [a("list"), {"const": g.pick(["", ",", "-", "é"])}], {}


def _concat(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {}
    one_of(g, out, "missing", ["spread", "", "-"], 0.4)
    return [a("str", 0.4) for _ in range(g.pick([1, 2, 3]))], out


def _trim(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    out: dict[str, Any] = {}
    if g.chance(0.4):
        out["chars"] = g.pick([" ", "a", "ab", "é\t", "\\"])
    one_of(g, out, "side", ["both", "start", "end"], 0.5)
    return [a("str")], out


def _on_fail(kind: str) -> Callable:
    def build(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
        out: dict[str, Any] = {}
        one_of(g, out, "on_fail", ["missing", "error"], 0.3)
        return [a(kind)], out

    return build


def _hash(g: Gen, scope: Scope, a: Callable, depth: int) -> tuple[list, dict]:
    return [a("str")], {"algorithm": g.pick(["md5", "sha1", "sha256", "sha512"])}


# The kinds each function gives, and its arguments and options.
FUNCTIONS: dict[str, tuple[tuple[str, ...], Callable]] = {
    "lower": (("str",), _case),
    "upper": (("str",), _case),
    "length": (("int", "num"), _measured(False)),
    "substring": (("str",), _measured(True)),
    "concat": (("str",), _concat),
    "trim": (("str",), _trim),
    "replace": (("str",), _replace),
    "capture": (("str", "list", "map"), _capture),
    "split": (("list",), _split),
    "join": (("str",), _join),
    "reverse": (("str",), _plain("str")),
    "truncate": (("str",), _truncate),
    "cast": (("str", "int", "num", "bool", "time", "dur", "ip", "list", "map"), _cast),
    "add": (("num", "int", "time", "dur"), _arithmetic()),
    "subtract": (("num", "int", "time", "dur"), _arithmetic()),
    "multiply": (("num", "int", "dur"), _arithmetic()),
    "divide": (("num", "int", "dur"), _arithmetic("real", "truncate", "floor")),
    "modulo": (("num", "int", "dur"), _arithmetic("truncate", "floor")),
    "abs": (("num", "int", "dur"), _plain("num")),
    "floor": (("num", "int"), _plain("num")),
    "ceil": (("num", "int"), _plain("num")),
    "pow": (("num", "int"), _pow),
    "bit_and": (("int", "num"), _plain("int", "int")),
    "bit_or": (("int", "num"), _plain("int", "int")),
    "bit_xor": (("int", "num"), _plain("int", "int")),
    "round": (("num", "int"), _round),
    "least": (("num", "str"), _many("any")),
    "greatest": (("num", "str"), _many("any")),
    "coalesce": (("str", "num", "bool", "list"), _coalesce),
    "bin": (("num", "time", "dur"), _bin),
    "date_diff": (("int", "num"), _date_diff),
    "date_part": (("int", "num"), _date_part),
    "format_time": (("str",), _format_time),
    "parse_time": (("time",), _parse_time),
    "format_number": (("str",), _format_number),
    "parse_json": (("map", "list"), _on_fail("str")),
    "to_json": (("str",), _plain("any")),
    "get": (("num", "str", "map", "list"), _get),
    "list": (("list",), _many("any", 0)),
    "size": (("int", "num"), _plain("list")),
    "list_distinct": (("list",), _plain("list")),
    "list_sort": (("list",), _plain("list")),
    "list_sum": (("num",), _plain("list")),
    "list_concat": (("list",), _many("list")),
    "list_zip": (("list",), _many("list", 2)),
    "entries": (("list",), _plain("map")),
    "type_of": (("str",), _plain("any")),
    "index_of": (
        ("int", "num"),
        lambda g, scope, a, depth: (
            [a(g.pick(["list", "str"])), a(g.pick(["str", "int", "any"]))],
            {},
        ),
    ),
    "slice": (("list",), _slice),
    "list_map": (("list",), _list_map(False)),
    "list_filter": (("list",), _list_map(True)),
    "url_decode": (
        ("str",),
        _coded(lambda g: {"plus": g.option(g.pick(["keep", "space"]), ["keep", "space"])}),
    ),
    "base64_decode": (("str",), _coded(lambda g: {})),
    "hex_decode": (("str",), _coded(lambda g: {})),
    "hash": (("str",), _hash),
    # Roots, logarithms and angles.
    **{
        name: (("num",), _plain("num"))
        for name in ("sqrt", "exp", "sin", "cos", "tan", "asin", "acos", "atan")
    },
    "atan2": (("num",), _plain("num", "num")),
    "log": (
        ("num",),
        lambda g, scope, a, depth: ([a("num")], {"base": g.pick([2, 10])} if g.chance(0.5) else {}),
    ),
}
# Those that read a list as it is.
ANY_VALUE = frozenset(
    [
        "coalesce",
        "list",
        "list_concat",
        "list_zip",
        "least",
        "greatest",
        "size",
        "index_of",
        "slice",
        "type_of",
        "list_distinct",
        "list_sort",
        "list_sum",
        "list_map",
        "list_filter",
        "entries",
        "get",
        "to_json",
        "join",
    ]
)
OF_KIND: dict[str, list[str]] = {}


def index_kinds() -> None:
    """The functions of each kind."""
    OF_KIND.clear()
    for name, (kinds, _) in FUNCTIONS.items():
        for kind in kinds:
            OF_KIND.setdefault(kind, []).append(name)


def timely(of: dict) -> dict:
    """A term that `"as": "time"` can read: a number as a time has no unit, so where a term may
    give one it is cast first."""
    field = of.get("field") in ("t", "s", "$time")
    text = field or isinstance(of.get("const"), str)
    return of if text else made(of, "time")


OPS = [
    "eq",
    "lt",
    "le",
    "gt",
    "ge",
    "prefix",
    "suffix",
    "contains",
    "glob",
    "regex",
    "word",
    "cidr",
]
TEXT_OPS = ("prefix", "suffix", "contains", "glob", "regex", "word")


def test(g: Gen, scope: Scope, depth: int) -> dict:
    """A comparison of one value with others."""
    op = g.weighted(
        [
            (8, "eq"),
            (3, g.pick(["lt", "le", "gt", "ge"])),
            (8, g.pick(list(TEXT_OPS))),
            (1, "cidr"),
            (3, "regex"),
            (3, "word"),
        ]
    )
    kind = (
        "str"
        if op in TEXT_OPS
        else "ip"
        if op == "cidr"
        else g.pick(["any", "num", "int", "str", "time", "dur", "bool", "list", "ip"])
    )
    if g.chance(0.12):
        kind = "any"
    elif kind == "str" and g.chance(0.2):
        kind = "list"
    out: dict[str, Any] = {"test": term(g, scope, kind, depth)}
    case = None
    values: list[dict] = []
    many = g.weighted([(1, 0), (10, 1), (3, 2), (1, 3)])
    if op == "cidr":
        values = [
            constant(g, "net") if g.chance(0.85) else term(g, scope, "any", depth)
            for _ in range(many)
        ]
        kind = "ip"
    elif op == "regex":
        dialect = g.pick(DIALECTS)
        out.update(regex_options(g, dialect))
        values = [{"const": pattern(g, dialect)} for _ in range(max(many, 1) if many else 0)]
        out["span"] = g.option(g.pick(["whole", "part"]), ["whole", "part"])
        case = folding(g, ["exact", "ascii", "simple"])
    elif op == "glob":
        globs = [
            "*",
            "a*",
            "*b*",
            "?",
            "a?c",
            "*admin*",
            "*.exe",
            "a\\*b",
            "\\?",
            "%",
            "a%",
            "_",
            "a_c",
            "*é*",
            "[ab]",
            "a.c",
            "",
            "**x",
            "*ss*",
            "k*",
        ]
        values = [
            {"const": g.pick(globs)} if g.chance(0.8) else term(g, scope, "str", depth)
            for _ in range(many)
        ]
        one_of(g, out, "wildcards", ["*?", "*", "%_"])
        case = folding(g)
    elif op == "word":
        values = [
            {"const": g.pick(WORDS)} if g.chance(0.7) else term(g, scope, "str", depth)
            for _ in range(many)
        ]
        out["tokenizer"] = g.option(g.pick(TOKENIZERS), TOKENIZERS)
        parts = ["whole", "prefix", "suffix", "phrase", "all_words"]
        out["part"] = g.option(g.pick(parts), parts)
        case = folding(g)
    else:
        if op in TEXT_OPS:
            values = [
                {"const": g.pick(["", "a", "A", "ab", "c", "é", "ß", "s", "K", "cmd", "7", " "])}
                if g.chance(0.7)
                else term(g, scope, "str", depth)
                for _ in range(many)
            ]
            case = folding(g)
        else:
            values = [
                constant(g, kind) if g.chance(0.6) else term(g, scope, kind, depth)
                for _ in range(many)
            ]
            if g.chance(0.25):
                case = folding(g)
    if g.chance(0.02) and op != "cidr":
        # A search that names no field: "a list of every value in the row's columns".
        out["test"] = {"row": "values"}
        kind = "list"
    if values and g.chance(0.04):
        values[0] = {"const": g.of_kind("list")}
    # An operator is never open: the schema lists its words alone.
    out["op"] = op
    out["values"] = values
    if case is not None:
        out["case"] = case
    if g.chance(0.2) and op != "cidr":
        # A number as a time, and a time or duration as a number, have no unit.
        converts = {
            "num": ["number", "auto", "string", "bool"],
            "int": ["number", "auto", "string"],
            "str": ["string", "auto", "number", "time"],
            "bool": ["bool", "string"],
            "time": ["time", "string"],
            "ip": ["ip", "string"],
        }.get(kind, ["string", "auto", "bool", "ip"])
        to = g.pick(converts)
        out["as"] = g.option(to, converts)
        if to == "time" or '"time"' in json.dumps(out["as"]):
            out["test"] = timely(out["test"])
            out["values"] = [timely(v) for v in values]
    one_of(g, out, "match", ["any", "all"], 0.3)
    # Compared as one value, the row's values would show their order.
    how = ["any", "all"] if out["test"] == {"row": "values"} else ["any", "all", "single", "whole"]
    one_of(g, out, "elements", how, 0.4 if kind == "list" else 0.15)
    one_of(g, out, "negated", [True, False], 0.3)
    out["missing"] = g.option(g.pick([True, False, "unknown"]), [True, False, "unknown"])
    if g.chance(0.12):
        out["both_missing"] = g.option(g.pick([True, False, "unknown"]), [True, False, "unknown"])
    return out


def predicate(g: Gen, scope: Scope, depth: int) -> dict:
    """A three-valued test on a row."""
    if depth <= 0:
        return test(g, scope, 0)
    kind = g.weighted(
        [
            (12, "test"),
            (2, "all"),
            (2, "any"),
            (2, "not"),
            (1, "settle"),
            (1, "lit"),
            (2, "present"),
            (1, "truth"),
            (2, "some"),
            (1, "open"),
        ]
    )
    if kind == "test":
        return test(g, scope, depth - 1)
    if kind in ("all", "any"):
        return {kind: [predicate(g, scope, depth - 1) for _ in range(g.pick([0, 1, 2, 2, 3]))]}
    if kind in ("not", "settle"):
        return {kind: predicate(g, scope, depth - 1)}
    if kind == "lit":
        return {"lit": g.pick([True, False, "unknown"])}
    if kind == "present":
        out: dict[str, Any] = {"present": term(g, scope, "any", depth - 1)}
        one_of(g, out, "empty_list", [True, False], 0.4)
        return out
    if kind == "truth":
        return {"truth": term(g, scope, "bool", depth - 1)}
    if kind == "some":
        name = g.fresh("e")
        inner = scope.with_element(name, "any")
        return {
            g.pick(["some", "every"]): term(g, scope, "list", depth - 1),
            "as": name,
            "where": predicate(g, inner, depth - 1),
        }
    return g.opened([predicate(g, scope, depth - 1), predicate(g, scope, depth - 1)])
