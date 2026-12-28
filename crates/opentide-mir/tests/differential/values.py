"""The values, events and traces that generated modules run on.

Everything comes from a :class:`Gen`, which holds the seeded generator: one seed and case number
give one case, whatever ran before.
"""

from __future__ import annotations

import random
from typing import Any

SECOND = 10**9
INTS = [0, 1, 2, 3, 4, 5, 7, 10, -1, -7, 100, 2**31, 2**53, 2**53 + 1, 2**62, 2**63 - 1, -(2**63)]
SMALL = [0, 1, 2, 3, 4]
REALS = [
    0.0,
    -0.0,
    0.5,
    1.5,
    2.5,
    -2.5,
    1.0,
    3.0,
    0.1,
    0.2,
    0.3,
    100.25,
    1e300,
    -1e300,
    1e-300,
    9007199254740992.0,
    1.7976931348623157e308,
    5e-324,
    1e21,
    1e-7,
    123456.789,
    -1234567.875,
]
NUMERALS = [
    "007",
    "1.5",
    "-3",
    "+4",
    "1e3",
    "1e999",
    " 5",
    "5 ",
    ".5",
    "5.",
    "0x10",
    "1_000",
    "NaN",
    "Infinity",
    "9223372036854775807",
    "9223372036854775808",
    "-0",
    "1.0",
    "010",
    "1e-400",
]
TIMES = [
    "2026-01-01T00:10:00Z",
    "2026-01-01t00:10:00z",
    "2026-01-01 00:10:00+01:00",
    "2026-01-01T00:59:59.999999999Z",
    "2026-03-29T01:30:00Z",
    "2026-10-25T00:30:00Z",
    "2026-10-25T01:30:00Z",
    "1969-12-31T23:59:59.5Z",
    "2024-02-29T12:00:00-08:00",
    "2026-02-30T00:00:00Z",
    "2026-01-01T00:00:60Z",
    "2026-01-01T24:00:00Z",
    "2026-12-31T23:30:00Z",
    "1970-01-01T00:00:00Z",
    "2262-05-01T00:00:00Z",
    "1600-01-01T00:00:00Z",
]
DURATIONS = [
    "0s",
    "1s",
    "90s",
    "5m",
    "1h",
    "1h30m",
    "-1s500ms",
    "25h",
    "8d",
    "2w",
    "1500ms",
    "1ns",
    "60m",
    "1.5h",
    "5 m",
    "1us",
]
ADDRESSES = [
    "10.0.0.1",
    "10.1.2.3",
    "192.168.1.200",
    "::ffff:10.0.0.1",
    "::ffff:a00:1",
    "fe80::1",
    "FE80::1",
    "2001:db8::1",
    "10.0.0.01",
    "10.0.0.256",
    "fe80::1%eth0",
    "::",
    "1.2.3",
    "2001:0db8:0000:0000:0000:0000:0000:0001",
]
NETWORKS = [
    "10.0.0.0/8",
    "10.0.0.1/32",
    "10.1.0.0/16",
    "0.0.0.0/0",
    "fe80::/10",
    "::/0",
    "2001:db8::/32",
    "10.0.0.1",
    "10.0.0.0/33",
    "::ffff:0:0/96",
]
WORDS = [
    "",
    "a",
    "b",
    "A",
    "ab",
    "abc",
    "ABC",
    "aBc",
    "x y",
    "true",
    "False",
    "é",
    "É",
    "e\u0301",
    "ß",
    "SS",
    "ſ",  # noqa: RUF001 -- a letter that folds to `s`
    "s",
    "K",
    "\u212a",
    "İ",
    "i",
    "ǅ",
    "ǆ",
    "ﬁ",
    "Σίσυφος",
    "ΣΟΣ",
    "ὈΔΟΣ",
    "👍x",
    "𐐨",
    "a\u00a0b",
    "a\u001cb",
    "a\u2028b",
    "a\nb",
    "a\r\nb",
    "  pad  ",
    "\tpad\n",
    "C:\\Windows\\cmd.exe",
    "#EXT#",
    "user@example.com",
    "admin",
    "Administrator",
    "can't 3.14 1,000",
    "foo_bar-baz",
    "½ Ⅷ x",
    "٤٢ abc",
    "*",
    "?",
    "a*b",
    "a%b",
    "a_b",
    "\\*",
    "%41%zz",
    "a+b%20c",
    "aGVsbG8=",
    "aGVsbG8",
    "68656c6c6f",
    "zz",
    '{"a":1}',
    "[1,2]",
    "null",
    '"q"',
    '{"a":{"b":[1.5,null]}}',
    "cmd.exe /c whoami",
    "hello world",
    "aaa",
    "xxabyy",
]
LISTS: list[Any] = [
    [],
    [1],
    ["a"],
    [1, 2],
    [2, 1, 2],
    ["a", "b", "a"],
    [1, 1.0],
    [1.0, 1],
    [0.1, 0.2, 0.3],
    [1, "a", True],
    [[1, 2], [3]],
    [None, 1],
    ["1", 1],
    ["A", "a"],
    [2**63 - 1, 1],
    [1e300, -1e300, 1.0],
    ["x", "y", "z"],
    [{"a": 1}, {"a": 2}, {"b": 3}],
    [{"k": "x", "v": 1}],
    ["10.0.0.1", "10.0.0.2"],
    [True, False],
    ["5", "007"],
    [3, 1.5, "b", "a"],
]
MAPS: list[Any] = [
    {},
    {"a": 1},
    {"a": {"b": "x"}},
    {"a": {"b": 3}, "a.b": 2},
    {"a": [1, 2], "b": None},
    {"a": [{"b": 1}, {"b": 2}, {"c": 3}]},
    {"y": 1.5, "z": "é"},
    {"a": 1.0, "b": True},
]
KEYS = ["x", "y", "z"]


class Gen:
    """The seeded generator of one case."""

    def __init__(self, seed: int, case: int, real_functions: bool) -> None:
        self.r = random.Random(f"{seed}/{case}")
        self.real_functions = real_functions
        self.numbers = 0
        self.environment: dict[str, Any] = {}

    def chance(self, p: float) -> bool:
        return self.r.random() < p

    def pick(self, options: list) -> Any:
        return options[self.r.randrange(len(options))]

    def weighted(self, options: list[tuple[int, Any]]) -> Any:
        total = sum(w for w, _ in options)
        at = self.r.randrange(total)
        for w, one in options:
            if at < w:
                return one
            at -= w
        raise AssertionError

    def fresh(self, prefix: str) -> str:
        self.numbers += 1
        return f"{prefix}{self.numbers}"

    def answer(self, what: str, name: str, value: Any) -> None:
        self.environment.setdefault(what, {})[name] = value

    # Open values

    def opened(self, candidates: list) -> dict:
        """An open value of these candidates, with the environment's answer for it."""
        name = self.fresh("test:o")
        self.answer("open", name, self.r.randrange(len(candidates)))
        return {"open": candidates, "id": name, "reason": "generated"}

    def any_open(self, value: Any, answered: Any = None) -> dict:
        """An open value with no known candidate, and the environment's answer for it."""
        name = self.fresh("test:any")
        out = {"open": "any", "id": name, "reason": "generated"}
        # With an example or without, the case answers it: without an answer an
        # evaluator may say that it has none, or run with the example.
        if self.chance(0.4):
            out["example"] = value
        self.answer("open", name, {"value": value if answered is None else answered})
        return out

    def option(self, value: Any, every: list, p: float = 0.03, listed: bool = False) -> Any:
        """A value of an option, now and then left open between it and another.

        ``listed``: where it is open, a module MUST list its candidates.
        """
        if not self.chance(p):
            return value
        if not listed and self.chance(0.3):
            return self.any_open(value)
        other = [o for o in every if o != value] or [value]
        candidates = [value, self.pick(other)]
        self.r.shuffle(candidates)
        return self.opened(candidates)

    def limit(self, value: Any, other: Any, p: float = 0.05) -> Any:
        """A limit, now and then open, or saying who set it."""
        if self.chance(p):
            return self.opened([value, other])
        if self.chance(0.05):
            return {"value": value, "from": self.pick(["rule", "default", "engine"])}
        return value

    # Values, as a trace writes them

    def number(self) -> Any:
        return self.weighted([(6, self.pick(SMALL)), (2, self.pick(INTS)), (3, self.pick(REALS))])

    def text(self) -> str:
        return self.weighted(
            [
                (8, self.pick(WORDS)),
                (1, self.pick(NUMERALS)),
                (1, self.pick(TIMES + DURATIONS + ADDRESSES)),
            ]
        )

    def of_kind(self, kind: str) -> Any:
        """A JSON value of a kind, as a constant or a field holds it."""
        if kind == "int":
            return self.weighted([(5, self.pick(SMALL)), (1, self.pick(INTS))])
        if kind == "num":
            return self.number()
        if kind == "str":
            return self.text()
        if kind == "key":
            return self.pick(KEYS)
        if kind == "bool":
            return self.chance(0.5)
        if kind == "list":
            return self.pick(LISTS)
        if kind == "map":
            return self.pick(MAPS)
        if kind == "time":
            return self.pick(TIMES)
        if kind == "dur":
            return self.pick(DURATIONS)
        if kind == "ip":
            return self.pick(ADDRESSES)
        if kind == "net":
            return self.pick(NETWORKS)
        return self.of_kind(
            self.pick(["int", "num", "str", "bool", "list", "map", "time", "dur", "ip"])
        )

    def typed_value(self) -> dict:
        """A value of a type JSON does not have, as a trace or an answer types it."""
        kind = self.pick(["time", "duration", "ip", "real"])
        value = {
            "time": self.pick(TIMES[:7]),
            "duration": self.pick(["1s", "5m", "1h30m", "0s"]),
            "ip": self.pick(ADDRESSES[:4]),
            "real": self.pick([1.5, 2, 0.0]),
        }[kind]
        return {"type": kind, "value": value}

    def field_value(self, kind: str) -> Any:
        """A field of an event: of its column's kind, mostly."""
        if self.chance(0.08):
            return self.of_kind("any")
        if self.chance(0.04):
            return self.typed_value()
        return self.of_kind(kind)


# The columns of an event, and what each holds mostly.
FIELDS = {
    "u": "key",
    "v": "key",
    "n": "int",
    "x": "any",
    "s": "str",
    "l": "list",
    "m": "map",
    "t": "time",
    "d": "dur",
    "ip": "ip",
    "b": "bool",
    "big": "num",
}
PRESENT = {
    "u": 0.85,
    "v": 0.6,
    "n": 0.9,
    "x": 0.5,
    "s": 0.8,
    "l": 0.6,
    "m": 0.4,
    "t": 0.6,
    "d": 0.5,
    "ip": 0.6,
    "b": 0.5,
    "big": 0.6,
}


def clock(minute: int, second: int = 0) -> str:
    """A time on the day of the runs."""
    return f"2026-01-01T{minute // 60:02}:{minute % 60:02}:{second:02}Z"


def events(g: Gen, many: int) -> list[dict]:
    """Events of the first hour, some of them at one time and some that arrive late."""
    out = []
    minutes = sorted(g.pick(range(60)) for _ in range(many))
    for i, minute in enumerate(minutes):
        fields = {
            name: g.field_value(kind) for name, kind in FIELDS.items() if g.chance(PRESENT[name])
        }
        source = g.weighted([(12, "events"), (2, "other"), (1, "alerts:r"), (1, "events_old")])
        event = {
            "id": f"e{i}",
            "source": source,
            "time": clock(minute, g.pick([0, 0, 0, 30])),
            "fields": fields,
        }
        if g.chance(0.08):
            event["arrived"] = clock(min(minute + g.pick([1, 5, 20]), 70))
        out.append(event)
    return out


def trace(g: Gen) -> dict:
    many = g.weighted([(1, 0), (2, 1), (3, 2), (8, 3), (8, 4), (8, 5), (6, 6), (4, 7), (3, 8)])
    return {"now": clock(60), "events": events(g, many)}


def references(g: Gen, name: str) -> None:
    """The rows of a reference table."""
    rows = []
    for _ in range(g.weighted([(1, 0), (3, 1), (4, 2), (3, 3), (1, 5)])):
        row = {"u": g.of_kind("key"), "r": g.of_kind("int")}
        if g.chance(0.5):
            row["s"] = g.text()
        if g.chance(0.3):
            row["v"] = g.pick([None, "x", "y", ["x", "y"]])
        rows.append(row)
    g.answer("references", name, rows)
