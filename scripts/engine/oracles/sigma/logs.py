"""The logs a Sigma rule is run on (meaning.py).

They are made from pySigma's parsed condition, not from our lowering: an event that meets each way
to meet the condition, and for each of those the events that differ from it in one test, lack a
field, write a text in the other letter case or with text around it, or hold a list. Then, for each
test of the condition, an event that is found because of that test alone and one that is not, so
that no value, no field and no part under a `not` can go missing without a difference.
"""

from __future__ import annotations

import ipaddress
import itertools
import json
import random
import re

from sigma.conditions import (
    ConditionAND,
    ConditionFieldEqualsValueExpression,
    ConditionNOT,
    ConditionOR,
    ConditionValueExpression,
)
from sigma.types import (
    SigmaBool,
    SigmaCIDRExpression,
    SigmaCompareExpression,
    SigmaExists,
    SigmaExpansion,
    SigmaFieldReference,
    SigmaNull,
    SigmaNumber,
    SigmaRegularExpression,
    SigmaString,
    SpecialChars,
)

#: A field that is not there.
ABSENT = None
#: The most ways to meet one condition, and the most events made of them for one rule.
BRANCHES = 8
EVENTS = 100
#: The most events for the tests one by one. A longer list is a sample of its tests.
DECIDING = 300
#: A value that no rule looks for.
OTHER = "zzz_nomatch"
#: The field that a keyword is put in.
KEYWORD_FIELD = "Message"


def sample_regex(pattern: str) -> str:
    """A text that the expression is likely to find: the first way through it."""
    try:
        import re._parser as parser  # type: ignore[import-not-found]
    except ImportError:  # Python 3.10
        import sre_parse as parser
    pattern = re.sub(r"\(\?<?[=!][^()]*\)", "", pattern)

    def chars(node) -> str:
        out = []
        for op, arg in node:
            name = str(op)
            if name == "LITERAL":
                out.append(chr(arg))
            elif name == "NOT_LITERAL":
                out.append("a" if arg != ord("a") else "b")
            elif name == "IN":
                out.append(member(arg))
            elif name == "ANY":
                out.append("x")
            elif name == "BRANCH":
                out.append(chars(arg[1][0]))
            elif name == "SUBPATTERN":
                out.append(chars(arg[-1]))
            elif name in {"MAX_REPEAT", "MIN_REPEAT", "POSSESSIVE_REPEAT"}:
                out.append(chars(arg[2]) * max(arg[0], min(arg[1], 1)))
            elif name == "ATOMIC_GROUP":
                out.append(chars(arg))
        return "".join(out)

    def member(items) -> str:
        negated = str(items[0][0]) == "NEGATE"
        tried = "a1 _-.\\/Zz9\t\"'x"
        for op, arg in items:
            name = str(op)
            if negated or name == "NEGATE":
                continue
            if name == "LITERAL":
                return chr(arg)
            if name == "RANGE":
                return chr(arg[0])
            if name == "CATEGORY":
                return {"CATEGORY_DIGIT": "1", "CATEGORY_SPACE": " ", "CATEGORY_WORD": "a"}.get(
                    str(arg), "a"
                )
        banned = {arg for op, arg in items if str(op) == "LITERAL"}
        return next((c for c in tried if ord(c) not in banned), "a")

    try:
        return chars(parser.parse(pattern))
    except (re.error, RecursionError, ValueError):
        return pattern


def text_of(value: SigmaString, many: str = "x") -> str:
    out = []
    for part in value.s:
        if isinstance(part, str):
            out.append(part)
        elif part == SpecialChars.WILDCARD_MULTI:
            out.append(many)
        elif part == SpecialChars.WILDCARD_SINGLE:
            out.append("y")
    return "".join(out)


def meets(values: list) -> object:
    """One value of a field that meets every test on it, as far as texts can be joined."""
    texts, first, last, other = [], [], [], []
    for value in values:
        if isinstance(value, SigmaExpansion):
            value = value.values[0]
        if isinstance(value, SigmaString):
            text = text_of(value)
            opens = bool(value.s) and value.s[0] == SpecialChars.WILDCARD_MULTI
            closes = bool(value.s) and value.s[-1] == SpecialChars.WILDCARD_MULTI
            body = text[1 if opens else 0 : len(text) - 1 if closes else len(text)]
            if opens and closes:
                texts.append(body)
            elif closes:
                first.append(body)
            elif opens:
                last.append(body)
            else:
                other.append(body)
        elif isinstance(value, SigmaRegularExpression):
            texts.append(sample_regex(str(value.regexp)))
        elif isinstance(value, SigmaNumber):
            other.append(
                int(value.number) if value.number == int(value.number) else float(value.number)
            )
        elif isinstance(value, SigmaBool):
            other.append(str(value.boolean).lower())
        elif isinstance(value, SigmaCIDRExpression):
            network = ipaddress.ip_network(str(value.cidr), strict=False)
            other.append(str(network[min(1, network.num_addresses - 1)]))
        elif isinstance(value, SigmaCompareExpression):
            step = {"LT": -1, "LTE": 0, "GT": 1, "GTE": 0}[value.op.name]
            number = value.number.number
            other.append(int(number) + step if number == int(number) else float(number) + step)
        elif isinstance(value, SigmaNull):
            return ABSENT
        elif isinstance(value, SigmaExists):
            if not value.exists:
                return ABSENT
            other.append("x")
    if other:
        return other[0]
    return (
        " ".join(first + texts + last)
        if len(first) + len(texts) + len(last) != 1
        else (first + texts + last)[0]
    )


def leaves(node) -> list:
    if isinstance(node, (ConditionAND, ConditionOR, ConditionNOT)):
        return [leaf for child in node.args for leaf in leaves(child)]
    return [node]


def ways(node, want: bool) -> list[list[tuple]]:
    """Ways to make the condition *want*: each a list of (leaf, whether it has to hold)."""
    if isinstance(node, ConditionNOT):
        return ways(node.args[0], not want)
    if isinstance(node, (ConditionAND, ConditionOR)):
        parts = [ways(child, want) for child in node.args]
        if isinstance(node, ConditionOR) == want:
            # One child is enough.
            out = [
                way for group in itertools.zip_longest(*parts) for way in group if way is not None
            ]
            return out[:BRANCHES]
        longest = max((len(p) for p in parts), default=1)
        return [
            [literal for part in parts for literal in part[n % len(part)]]
            for n in range(min(longest, BRANCHES))
        ]
    return [[(node, want)]]


def deciding(node, want: bool) -> list[list[tuple]]:
    """For each test of the condition, a way to make it *want* that this test decides: with the
    other answer of the test, the condition has the other answer too."""
    if isinstance(node, ConditionNOT):
        return deciding(node.args[0], not want)
    if isinstance(node, (ConditionAND, ConditionOR)):
        # What leaves the answer to the others: true in an `and`, false in an `or`.
        aside = [ways(child, isinstance(node, ConditionAND))[0] for child in node.args]
        return [
            [*way, *(literal for m, part in enumerate(aside) if m != n for literal in part)]
            for n, child in enumerate(node.args)
            for way in deciding(child, want)
        ]
    return [[(node, want)]]


def field_of(leaf) -> str:
    return leaf.field if isinstance(leaf, ConditionFieldEqualsValueExpression) else KEYWORD_FIELD


def event_of(way: list[tuple], names: set[str]) -> dict:
    wanted: dict[str, list] = {}
    for leaf, holds in way:
        if holds:
            wanted.setdefault(field_of(leaf), []).append(leaf.value)
    event = dict.fromkeys(names, OTHER)
    for name, values in wanted.items():
        event[name] = meets(values)
    for name, values in wanted.items():
        for value in values:
            if isinstance(value, SigmaFieldReference):
                event.setdefault(value.field, OTHER)
                event[name] = "ref" + ("x" if value.ends_with or value.starts_with else "")
                event[value.field] = "ref"
    return {name: value for name, value in event.items() if value is not ABSENT}


def variants(way: list[tuple], base: dict, names: set[str]):
    yield base
    # One test turned the other way.
    for n, (leaf, holds) in enumerate(way):
        rest = [literal for m, literal in enumerate(way) if m != n]
        name = field_of(leaf)
        if holds:
            event = event_of(rest, names)
            if all(field_of(other) != name or not h for other, h in rest):
                event[name] = OTHER
            yield event
        else:
            yield event_of([*rest, (leaf, True)], names)
    for name, value in base.items():
        yield {k: v for k, v in base.items() if k != name}
        if isinstance(value, str):
            yield base | {name: value.swapcase()}
            # Text around it, which tells a whole value from its start, its end and a part.
            yield base | {name: f"q {value}"}
            yield base | {name: f"{value} q"}
            yield base | {name: [value, OTHER]}
            yield base | {name: [OTHER, value]}
            yield base | {name: ""}
        else:
            yield base | {name: str(value)}
            yield base | {name: [value, 0]}


def events(conditions: list) -> list[dict]:
    """The events of a rule, whose parsed conditions these are."""
    names: set[str] = set()
    for condition in conditions:
        for leaf in leaves(condition):
            names.add(field_of(leaf))
            value = getattr(leaf, "value", None)
            if isinstance(value, SigmaFieldReference):
                names.add(value.field)
    groups = []
    for condition in conditions:
        for way in ways(condition, True):
            groups.append(variants(way, event_of(way, names), names))
    seen: dict[str, dict] = {}
    for event in itertools.chain(
        [{}], (e for row in itertools.zip_longest(*groups) for e in row if e is not None)
    ):
        seen.setdefault(json.dumps(event, sort_keys=True), event)
        if len(seen) == EVENTS:
            break
    for event in decided(conditions, names):
        seen.setdefault(json.dumps(event, sort_keys=True), event)
    return list(seen.values())


def decided(conditions: list, names: set[str]) -> list[dict]:
    """The events of [`deciding`], with text around the value that decides."""
    found = []
    for condition in conditions:
        for want in (True, False):
            for way in deciding(condition, want):
                event = event_of(way, names)
                found.append(event)
                # The test that decides stands first.
                name = field_of(way[0][0])
                value = event.get(name)
                if isinstance(value, str) and value not in {"", OTHER}:
                    found += [event | {name: f"q {value}"}, event | {name: f"{value} q"}]
                elif isinstance(value, int) and value > 0:
                    # A longer number that ends in it.
                    found.append(event | {name: int(f"1{value}")})
    if len(found) > DECIDING:
        found = random.Random(7).sample(found, DECIDING)
    return found


__all__ = ["ConditionValueExpression", "events"]
