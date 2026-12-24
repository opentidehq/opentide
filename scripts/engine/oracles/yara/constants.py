"""Constant conditions, ours against YARA-X's (#4760).

`oracle.py` compares whole files by whether they compile. The engine also says of a
comparison of constants that it is always true or always false, so it has to fold
them as YARA-X does. From a fixed seed, this writes comparisons of integer
expressions (up to three operators deep) and `and`/`or`/`not` of them, and holds
the engine to YARA-X on each:

- it reports an error exactly when YARA-X refuses the condition;
- each expression it calls always true matches an empty scan in YARA-X, and each
  it calls always false does not.

Percentages (`n% of them`) and ranges (`in (a..b)`), written or computed, are among
the conditions, so their bounds are held by the first of the two.

Saying nothing is no disagreement, so the share of plain comparisons it decides is
held to `DECIDED_SHARE`. Floats are left out: the engine does not fold them.

The value each expression is compared with is mostly the one computed here, or one
next to it, so that a wrongly folded value changes the verdict. That computation
only chooses the conditions: every verdict is YARA-X's.
"""

from __future__ import annotations

import pathlib
import random
import tempfile
from collections.abc import Callable

SEED = 4760
COMPARISONS = 3000
COMBINED = 1000
PERCENTAGES = 500
RANGES = 500
#: Of the plain comparisons YARA-X compiles, the least share the engine must call
#: always true or always false: 87% with the default seed. The rest hold a
#: division by zero, or compare an unsigned value above `i64::MAX`.
DECIDED_SHARE = 0.8

LOW, HIGH = -(2**63), 2**63 - 1

#: `(text, value)`. A literal above `HIGH` is YARA-X's unsigned integer.
LITERALS = [
    ("0", 0),
    ("1", 1),
    ("2", 2),
    ("7", 7),
    ("8", 8),
    ("63", 63),
    ("64", 64),
    ("65", 65),
    ("-1", -1),
    ("-8", -8),
    ("0x10", 16),
    ("0xff", 255),
    ("0x7FFFFFFFFFFFFFFF", HIGH),
    ("0xFFFFFFFFFFFFFFFF", 2**64 - 1),
    ("9223372036854775807", HIGH),
    ("-9223372036854775807", -HIGH),
    ("-9223372036854775808", LOW),
    ("1KB", 1024),
    ("3MB", 3 * 1024 * 1024),
    ("0KB", 0),
]
ARITHMETIC = ["+", "-", "*", "\\", "%", "&", "|", "^", "<<", ">>"]
COMPARE: dict[str, Callable[[int, int], bool]] = {
    "==": int.__eq__,
    "!=": int.__ne__,
    "<": int.__lt__,
    ">": int.__gt__,
    "<=": int.__le__,
    ">=": int.__ge__,
}


def apply(op: str, a: int, b: int) -> int | None:
    """`a op b`, or `None` where this does not say."""
    if op in ("\\", "%"):
        if b == 0:
            return None
        quotient = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
        value = quotient if op == "\\" else a - b * quotient
    elif op in ("<<", ">>"):
        if b < 0:
            return None
        if b >= 64:
            return 0
        value = a >> b if op == ">>" else (((a << b) - LOW) % 2**64) + LOW
    else:
        value = {
            "+": a + b,
            "-": a - b,
            "*": a * b,
            "&": a & b,
            "|": a | b,
            "^": a ^ b,
        }[op]
    return value if LOW <= value <= HIGH else None


def integer(rng: random.Random, depth: int) -> tuple[str, int | None]:
    if depth == 0 or rng.random() < 0.2:
        return rng.choice(LITERALS)
    kind = rng.random()
    if kind < 0.15:
        op = rng.choice("-~")
        text, value = integer(rng, depth - 1)
        if value is not None:
            value = -value if op == "-" else ~value
        return f"{op}({text})", value
    op = rng.choice(ARITHMETIC)
    left, a = integer(rng, depth - 1)
    if op in ("<<", ">>") and rng.random() < 0.7:
        b = rng.choice([0, 1, 63, 64, 65])
        right = str(b)
    else:
        right, b = integer(rng, depth - 1)
    value = None if a is None or b is None else apply(op, a, b)
    return f"(({left}) {op} ({right}))", value


def comparison(rng: random.Random) -> str:
    left, value = integer(rng, 3)
    kind = rng.random()
    if value is not None and LOW < value < HIGH and kind < 0.8:
        right = str(value + (0 if kind < 0.6 else rng.choice([-1, 1])))
    elif kind < 0.9:
        right = rng.choice(LITERALS)[0]
    else:
        right = integer(rng, 2)[0]
    return f"{left} {rng.choice(list(COMPARE))} {right}"


def combined(rng: random.Random, plain: list[str], depth: int) -> str:
    if depth == 0 or rng.random() < 0.3:
        return rng.choice(plain)
    if rng.random() < 0.2:
        return f"not ({combined(rng, plain, depth - 1)})"
    op = rng.choice(["and", "or"])
    return f"({combined(rng, plain, depth - 1)}) {op} ({combined(rng, plain, depth - 1)})"


def percentage(rng: random.Random) -> str:
    """`n% of ($a, $b)`, `n` mostly computed, often next to a bound of 0 to 100."""
    if rng.random() < 0.6:
        target = rng.choice([-1, 0, 1, 50, 99, 100, 101])
        text, value = integer(rng, 2)
        if value is None or abs(value) > 2**32:
            text, value = "0", 0
        text = f"(({text}) + ({target - value}))"
    else:
        text = f"({integer(rng, 2)[0]})"
    return f"{text}% of them"


def range_(rng: random.Random) -> str:
    """`any of them in (a..b)`, a bound constant, often next to 0, or known only at a scan."""

    def bound() -> str:
        if rng.random() < 0.3:
            return "filesize"
        text, value = integer(rng, 1)
        if value is None or abs(value) > 2**32 or rng.random() < 0.3:
            return f"({text})"
        return f"(({text}) + ({rng.choice([-1, 0, 1, 10]) - value}))"

    return f"any of them in ({bound()}..{bound()})"


def rule(i: int, condition: str) -> str:
    strings = 'strings: $a = "abc" $b = "abd" ' if "of them" in condition else ""
    return f"rule r{i} {{ {strings}condition: {condition} }}"


def theirs(conditions: list[str]) -> list[bool | None]:
    """Per condition: whether YARA-X matches an empty scan, `None` if it refuses it."""
    import yara_x

    verdicts: list[bool | None] = []
    for start in range(0, len(conditions), 500):
        compiler = yara_x.Compiler()
        compiled = []
        for i, condition in enumerate(conditions[start : start + 500]):
            try:
                compiler.add_source(rule(i, condition))
                compiled.append(True)
            except yara_x.CompileError:
                compiled.append(False)
        matched = {r.identifier for r in yara_x.Scanner(compiler.build()).scan(b"").matching_rules}
        verdicts += [f"r{i}" in matched if ok else None for i, ok in enumerate(compiled)]
    return verdicts


def check(analyze: Callable[[pathlib.Path], list[dict]], seed: int = SEED) -> tuple[str, list[str]]:
    """A summary line and the failures. `analyze` gives the engine's diagnostics of a file."""
    rng = random.Random(seed)
    plain = [comparison(rng) for _ in range(COMPARISONS)]
    conditions = plain + [combined(rng, plain, 2) for _ in range(COMBINED)]
    conditions += [percentage(rng) for _ in range(PERCENTAGES)]
    conditions += [range_(rng) for _ in range(RANGES)]
    lines = [rule(i, c) for i, c in enumerate(conditions)]
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / "constants.yar"
        path.write_text("\n".join(lines) + "\n", encoding="ascii")
        found = analyze(path)

    errors: set[int] = set()
    said: list[tuple[int, str, bool]] = []  # (rule, expression, always)
    for d in found:
        start, end = d["range"]["start"], d["range"]["end"]
        line = start["line"]
        if d["severity"] == "error":
            errors.add(line)
        for word, always in (("always true", True), ("always false", False)):
            if word in d["message"]:
                text = lines[line][start["character"] : end["character"]]
                said.append((line, text, always))

    failures: list[str] = []
    verdicts = theirs(conditions)
    for i, (condition, verdict) in enumerate(zip(conditions, verdicts, strict=True)):
        if (verdict is None) != (i in errors):
            failures.append(
                f"constant `{condition}`: YARA-X {'error' if verdict is None else 'compiles'}, "
                f"engine {'error' if i in errors else 'no error'}"
            )
    expressions = list(dict.fromkeys(text for _, text, _ in said))
    values = dict(zip(expressions, theirs(expressions), strict=True))
    for line, text, always in said:
        # A refused condition is compared above.
        if verdicts[line] is not None and values[text] is not always:
            failures.append(
                f"constant `{text}`: the engine says always {str(always).lower()}, "
                f"YARA-X says {values[text]}"
            )

    whole = {line for line, text, _ in said if text == conditions[line]}
    compiled = [i for i in range(COMPARISONS) if verdicts[i] is not None]
    decided = sum(i in whole for i in compiled)
    share = decided / max(len(compiled), 1)
    if share < DECIDED_SHARE:
        low = f"{share:.0%} of the comparisons, under {DECIDED_SHARE:.0%}"
        failures.append(f"constants: the engine decided only {low}")
    matching = sum(verdicts[i] is True for i in compiled)
    summary = (
        f"{len(conditions)} constant conditions (seed {seed}), "
        f"{sum(v is None for v in verdicts)} refused by YARA-X, "
        f"{decided}/{len(compiled)} comparisons decided ({matching} true), "
        f"{len(said)} verdicts checked"
    )
    return summary, failures
