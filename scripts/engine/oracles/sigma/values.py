"""The values of a rule as each side reads them (meaning.py): no backend in between.

pySigma's parsed rule, after its modifiers, and the constants of the module we lower the same rule
to, each as a set of (kind, text). The two have to be the same set. Random rules add the modifiers
and characters that SigmaHQ's rules do not use.
"""

from __future__ import annotations

import json
import random
import re

from sigma.rule import SigmaDetection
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

#: The open values whose first candidate is what pySigma does.
AS_PYSIGMA = {
    "sigma:windash",
    "sigma:fieldref",
    "sigma:conversion",
    "sigma:keywords",
    "sigma:null",
    "sigma:empty",
}

ALPHABET = ["a", "B", "é", "-", "/", "\\", "*", "?", "\\*", "\\\\", " ", "x1", "–", "%", "_", "."]
#: Pieces that make a regular expression however they follow one another.
EXPRESSION = ["a", "B", "é", "a*", ".", "\\\\", "\\*", "x1", "-", "/", " ", "_", "%", "(x)"]
#: The modifiers of one entry of a random rule.
CHAINS = [
    chain.split("|") if chain else []
    for chain in (
        "",
        "contains",
        "startswith",
        "endswith",
        "windash",
        "windash|contains",
        "windash|base64offset|contains",
        "windash|base64",
        "base64",
        "base64offset|contains",
        "utf16le|base64",
        "wide|base64offset|contains",
        "utf16be|base64offset",
        "utf16|base64",
        "wide",
        "utf16be|contains",
        "contains|all",
        "cased|endswith",
        "neq",
        "re",
        "re|i",
        "re|startswith",
        "re|i|m|contains",
        "fieldref",
        "fieldref|startswith",
        "expand",
        "utf16le|contains|all",
        "windash|startswith|all",
        "base64offset",
        "exists",
        "gt",
        "windash|utf16le|base64offset|contains",
    )
]


def random_rules(count: int, seed: int = 7) -> list[str]:
    """Rules of one entry each, the same for the same seed. JSON is YAML."""
    rng = random.Random(seed)

    def value(chain: list[str]):
        if chain == ["exists"]:
            return rng.random() < 0.5
        if chain == ["gt"]:
            return rng.choice([1, 2.5, -3])
        if "re" in chain:
            return "".join(rng.choice(EXPRESSION) for _ in range(rng.randint(1, 7)))
        if not chain and rng.random() < 0.2:
            return rng.choice([1, None, True, "", 2.5])
        return "".join(rng.choice(ALPHABET) for _ in range(rng.randint(1, 7)))

    rules = []
    for _ in range(count):
        chain = rng.choice(CHAINS)
        values = [value(chain) for _ in range(rng.randint(1, 3))]
        entry = values[0] if len(values) == 1 and "all" not in chain else values
        detection = {"s": {"|".join(["f", *chain]): entry}, "condition": "s"}
        rules.append(
            json.dumps(
                {"title": "t", "logsource": {"product": "t"}, "detection": detection},
                ensure_ascii=False,
            )
        )
    return rules


def escaped(text: str) -> str:
    return text.replace("\\", "\\\\").replace("*", "\\*").replace("?", "\\?")


def pattern(value: SigmaString) -> str:
    """A text with its wildcards, no `*` next to another."""
    out = ""
    for part in value.s:
        if isinstance(part, str):
            out += escaped(part)
        elif part == SpecialChars.WILDCARD_MULTI:
            if not out.endswith("*") or out.endswith("\\*"):
                out += "*"
        else:
            out += "?"
    return out


def squeezed(glob: str) -> str:
    return re.sub(r"(\\.)|\*+", lambda m: m[1] or "*", glob)


def trimmed(glob: str) -> str:
    """A keyword without the `*` at its ends: it is searched for anywhere with them or without."""
    glob = glob.removeprefix("*")
    end = re.search(r"(\\*)\*$", glob)
    return glob[:-1] if end and len(end[1]) % 2 == 0 else glob


def bare(expression: str) -> str:
    """A regular expression without its leading flags and a `.*` at its ends."""
    expression = re.sub(r"^(\(\?[imsx]+\))+", "", expression)
    expression = expression.removeprefix(".*")
    end = re.search(r"(\\*)\.\*$", expression)
    return expression[:-2] if end and len(end[1]) % 2 == 0 else expression


def theirs(rule) -> set[tuple]:
    """pySigma's values, after its modifiers."""
    got: set[tuple] = set()

    def value(of) -> None:
        if isinstance(of, SigmaExpansion):
            for one in of.values:
                value(one)
        elif isinstance(of, SigmaString):
            got.add(("s", pattern(of)))
        elif isinstance(of, SigmaNumber):
            got.add(("s", escaped(str(of.number))))
        elif isinstance(of, SigmaBool):
            got.add(("s", str(of.boolean).lower()))
        elif isinstance(of, SigmaRegularExpression):
            got.add(("re", bare(str(of.regexp))))
        elif isinstance(of, SigmaCompareExpression):
            got.add((of.op.name.lower(), str(of.number)))
        elif isinstance(of, SigmaNull):
            got.add(("null",))
        elif isinstance(of, SigmaFieldReference):
            # pySigma keeps the backslash before a wildcard in the name of the field.
            got.add(("field", re.sub(r"\\([*?])", r"\1", of.field), of.starts_with, of.ends_with))
        elif isinstance(of, SigmaExists):
            got.add(("exists",))
        elif isinstance(of, SigmaCIDRExpression):
            got.add(("cidr", str(of.cidr)))
        else:
            got.add(("?", type(of).__name__))

    def detection(of) -> None:
        for item in of.detection_items:
            if isinstance(item, SigmaDetection):
                detection(item)
            elif item.field is None:
                before = set(got)
                for one in item.value:
                    value(one)
                new = got - before
                got.difference_update(new)
                got.update((kind[0], trimmed(kind[1])) if kind[0] == "s" else kind for kind in new)
            else:
                for one in item.value:
                    value(one)

    for one in rule.detection.detections.values():
        detection(one)
    return got


def ours(module: dict) -> set[tuple]:
    """The constants of our module, each with what its test does with it."""
    got: set[tuple] = set()

    def walk(part) -> None:
        if isinstance(part, list):
            for one in part:
                walk(one)
            return
        if not isinstance(part, dict):
            return
        if "open" in part and part.get("id") in AS_PYSIGMA:
            walk(part["open"][0])
        elif "box" in part:
            got.add(("box", part["box"]))
        elif "not" in part and "present" in part["not"]:
            got.add(("absent",))
        elif "present" in part:
            got.add(("present",))
        elif "test" in part:
            for value in part["values"]:
                test(part, value)
        else:
            for one in part.values():
                walk(one)

    def test(part: dict, value: dict) -> None:
        op = part["op"]
        if "field" in value:
            got.add(
                (
                    "field",
                    value["field"],
                    op in {"prefix", "contains"},
                    op in {"suffix", "contains"},
                )
            )
            return
        const = value["const"]
        text = str(const).lower() if isinstance(const, bool) else str(const)
        if "row" in part["test"]:
            got.add(("s", trimmed(squeezed(text)) if op == "glob" else escaped(text)))
        elif op == "eq":
            got.add(("s", escaped(text)))
        elif op == "prefix":
            got.add(("s", escaped(text) + "*"))
        elif op == "suffix":
            got.add(("s", "*" + escaped(text)))
        elif op == "contains":
            got.add(("s", "*" + escaped(text) + "*"))
        elif op == "glob":
            got.add(("s", squeezed(text)))
        elif op == "regex":
            if text.startswith("\\A(?:"):
                text = text[5:].removesuffix("\\z").removesuffix(")").removesuffix("\n")
            elif text.startswith("(?:") and text.endswith(")\\z"):
                text = text[3:-3]
            got.add(("re", bare(text)))
        elif op == "cidr":
            got.add(("cidr", text))
        else:
            got.add(({"le": "lte", "ge": "gte"}.get(op, op), text))

    walk(module["plans"])
    return got


#: A module with a box is not compared.
BOXED = "boxed"


def differ(rule, module: dict) -> tuple[list, list] | str | None:
    """What only pySigma has and what only we have, `None` where they are the same, or `BOXED`."""
    mine, other = ours(module), theirs(rule)
    exists = ("exists",) in other
    other.discard(("exists",))
    if exists:
        mine -= {("absent",), ("present",)}
    else:
        mine = {("null",) if one == ("absent",) else one for one in mine}
    if any(one[0] == "box" for one in mine):
        return BOXED
    if mine == other:
        return None
    return sorted(other - mine, key=str), sorted(mine - other, key=str)
