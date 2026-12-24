#!/usr/bin/env python3
"""Lucene's regexps against ours (crates/opentide-lucene/src/regexp.rs), body by body.

The bodies are the ones below, which name each construct once, and many written by a
generator from a fixed seed: from the grammar (most are valid, some too complex) and
from its characters alone (most are not). Lucene 10 (Elasticsearch 9.x) and 9 (8.19)
give each a verdict (RegexpOracle.java), and `tests/regexp_oracle.rs`, which is ignored
without a verdict file, compares ours with it: a disagreement fails.

    scripts/engine/oracles/elastic/regexp.py [--bodies N] [--seed N]

Needs java and cargo. CI: `scripts/engine/ci-oracle.sh regexp` (oracle.yml).
"""

from __future__ import annotations

import argparse
import os
import pathlib
import random
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import oracle  # noqa: E402  (the pinned jars)
from compared import compared  # noqa: E402  (oracle.py puts scripts/ci on the path)

#: The stack `OPENTIDE_LUCENE_REGEXP_STACK` names, and its Lucene.
JARS = {"9": "lucene-core.jar", "8": "lucene-core-9.jar"}

NAMED = r"""
a|b
a||b
()
(ab
ab)
[a-z]
[^a-z]
[z-a]
[]
[a
[\d\s]
[a-\d]
[^\w]
\d+\s*\w?
\D\S\W
\b
\n
\\
\
a{3}
a{3,}
a{3,5}
a{5,3}
a{,3}
a{
a{3
a**
a+?
*
+a
?
.*
@
#
""
"a.b"
"a
<1-100>
<100-1>
<01-10>
<1-
<name>
~a
~(ab.*)
~
a&b
a&.*b
&
(?i)abc
(?:ab)
^abc$
é+
😀{2}
[😀-😎]
(a|b)*a(a|b){12}
(.*a.{14})
((a+)+)+b
.{1,300}
[ab]{1,2000}
(((((((((a)))))))))
""".strip("\n").split("\n")

LITERALS = [*"abcxyz019 _-/:,", "é", "😀"]
CLASSES = ["\\d", "\\w", "\\s", "\\D", "\\W", "\\S"]
ESCAPES = ["\\.", "\\\\", "\\-", "\\*", "\\(", "\\[", "\\/", "\\n", "\\b", "\\q"]
NOISE = [*'ab019|&~.*+?{},()[]^-"<>@#\\ $', "\\d", "é", "(?i)"]


def written(rng: random.Random, depth: int) -> str:
    """One body of the grammar, at most `depth` operators deep."""
    if depth == 0:
        return rng.choice(
            [
                rng.choice(LITERALS),
                "".join(rng.choices(LITERALS, k=rng.randint(1, 6))),
                rng.choice(CLASSES),
                rng.choice(ESCAPES[:7]) if rng.random() < 0.9 else rng.choice(ESCAPES),
                ".",
                rng.choice(["@", "#", '"a.b"', f"<{rng.randint(0, 40)}-{rng.randint(0, 400)}>"]),
                char_class(rng),
            ]
        )
    inner = [written(rng, depth - 1) for _ in range(rng.randint(1, 3))]
    kind = rng.random()
    if kind < 0.35:
        return "".join(inner)
    if kind < 0.55:
        return "(" + "|".join(inner) + ")"
    if kind < 0.75:
        return f"({inner[0]}){rng.choice('*+?')}"
    if kind < 0.90:
        low, more = rng.randint(0, 6), rng.choice([0, 1, 5, 30])
        bound = rng.choice([f"{{{low}}}", f"{{{low},}}", f"{{{low},{low + more}}}"])
        return f"({inner[0]}){bound}"
    if kind < 0.95:
        return f"~({inner[0]})"
    return "(" + "&".join(inner) + ")"


def char_class(rng: random.Random) -> str:
    parts = []
    for _ in range(rng.randint(1, 4)):
        low, high = sorted(rng.choices("abcdefxyz0123456789", k=2))
        parts.append(rng.choice([low, f"{low}-{high}", rng.choice(CLASSES)]))
    return f"[{rng.choice(['', '^'])}{''.join(parts)}]"


def bodies(count: int, seed: int) -> list[str]:
    """`NAMED` and `count` more, each once, the same for the same seed."""
    rng = random.Random(seed)
    found = dict.fromkeys(["", *NAMED])
    while len(found) < len(NAMED) + 1 + count:
        if rng.random() < 0.75:
            body = written(rng, rng.randint(0, 4))
        else:
            body = "".join(rng.choices(NOISE, k=rng.randint(1, 12)))
        found[body] = None
    return list(found)


def escaped(body: str) -> str:
    return body.replace("\\", "\\\\").replace("\t", "\\t").replace("\n", "\\n").replace("\r", "\\r")


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--bodies", type=int, help="how many to generate (default: 20,000)")
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    lines = "".join(escaped(body) + "\n" for body in bodies(args.bodies or 20_000, args.seed))
    status = 0
    for stack, jar in JARS.items():
        run = subprocess.run(
            ["java", "-cp", str(oracle.fetch(jar)), str(HERE / "RegexpOracle.java")],
            input=lines,
            stdout=subprocess.PIPE,
            encoding="utf-8",
            check=True,
        )
        if run.stdout.count("\n") != lines.count("\n"):
            sys.exit(f"{jar}: {run.stdout.count(chr(10))} verdicts of {lines.count(chr(10))}")
        with tempfile.TemporaryDirectory() as tmp:
            verdicts = pathlib.Path(tmp) / "verdicts.tsv"
            verdicts.write_text(run.stdout, encoding="utf-8")
            print(f"{jar} (Elasticsearch {stack}.x): {lines.count(chr(10))} bodies", flush=True)
            test = subprocess.run(
                [
                    *("cargo", "test", "--locked", "-p", "opentide-lucene"),
                    *("--test", "regexp_oracle", "--", "--ignored", "--nocapture"),
                ],
                cwd=oracle.ROOT,
                env={
                    **os.environ,
                    "OPENTIDE_LUCENE_REGEXP_VERDICTS": str(verdicts),
                    "OPENTIDE_LUCENE_REGEXP_STACK": stack,
                },
                stdout=subprocess.PIPE,
                encoding="utf-8",
                check=False,
            )
            print(test.stdout, flush=True)
            status = status or test.returncode
            if test.returncode == 0 and "test result: ok. 1 passed" not in test.stdout:
                sys.exit(f"{jar}: the comparison did not run")
        # A run of `--bodies` few, by hand, is not held to the minimum.
        if args.bodies is None:
            compared("oracle.regexp", run.stdout.count("\n"))
    return status


if __name__ == "__main__":
    sys.exit(main())
