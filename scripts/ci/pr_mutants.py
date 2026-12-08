"""A pull request that changes Rust code says how strong its tests are.

The `mutants` skill (section 6) asks every pull request that adds or changes
Rust logic to run cargo-mutants on its own diff before review, and to give the
counts in its description. The nightly then files only what slipped through.
None of the four pull requests behind the issues the nightly filed on
2026-12-08 (#3240 to #3243) had run it, so CI checks for the line.

The line, anywhere in the description:

    cargo mutants --in-diff: 41 caught, 0 missed, 3 unviable
    cargo mutants --in-diff (-F 'assist'): 12 caught, 0 missed
    cargo mutants --in-diff: 40 caught, 2 missed (equivalent: both arms write the same text)
    cargo mutants --in-diff: not needed: a move, proven with scripts/ast_equivalence.py

A missed mutant gets a test, or the word `equivalent` with the reason on the
line (and, for one the nightly would file again, an `exclude_re` in
`.cargo/mutants.toml`). `not needed` takes a reason of 10 characters or more: a
change to tests only, a move or rename proven with `ast_equivalence.py`, or
comments and docs.

Only Rust that cargo-mutants mutates counts: code under `crates/`, `xtask/` and
`bindings/`, outside test files (`tests/`, `benches/`, `examples/`, a `tests.rs`)
and the generated code `.cargo/mutants.toml` excludes.

Usage (the `mutants-line` step of ci.yml's `changes` job sets the environment)::

    python scripts/ci/pr_mutants.py [--report]

Environment: ``BASE_SHA``, ``HEAD_SHA`` and ``PR_BODY``. When the line is
missing or does not hold, prints the reason as a workflow error and exits 1.
With ``--report`` it exits 0 and appends ``verdict=missing`` (else
``verdict=ok``) to ``GITHUB_OUTPUT``, for `gate` to fail on: the `changes`
job, which every other job needs, must not fail on it. A step there costs a
pull request no job of its own.

The standard library only.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass

#: The folders whose Rust cargo-mutants mutates.
ROOTS = ("crates/", "xtask/", "bindings/")

#: Rust that is never mutated: tests, benches, examples, and the generated code
#: `.cargo/mutants.toml` excludes.
NOT_MUTATED = re.compile(
    r"(^|/)(tests|benches|examples|generated)/"
    r"|(^|/)tests\.rs$"
    r"|^bindings/python/src/models/generated\.rs$"
)

#: The line: `cargo mutants --in-diff`, an optional parenthesis (the `-F` it was
#: narrowed with), a colon, then the verdict.
LINE = re.compile(r"cargo mutants --in-diff\s*(?:\([^)]*\))?\s*:\s*(?P<verdict>.+)", re.IGNORECASE)

COUNTS = re.compile(r"(?P<caught>\d+)\s+caught\s*,\s*(?P<missed>\d+)\s+missed", re.IGNORECASE)
NOT_NEEDED = re.compile(r"^not needed\s*[:—-]\s*(?P<reason>.*)$", re.IGNORECASE)
EQUIVALENT = re.compile(r"equivalent\s*[:—-]\s*(?P<reason>.{10,})", re.IGNORECASE)

#: The fewest characters a reason has.
MIN_REASON = 10


@dataclass(frozen=True)
class Verdict:
    """Whether the description holds, and why not."""

    ok: bool
    message: str


def mutated(paths: Iterable[str]) -> list[str]:
    """The paths among `paths` that hold Rust cargo-mutants mutates."""
    return sorted(
        path
        for path in paths
        if path.endswith(".rs") and path.startswith(ROOTS) and not NOT_MUTATED.search(path)
    )


def judge(body: str, files: Sequence[str]) -> Verdict:
    """Whether `body` answers for the Rust in `files` (the mutated ones)."""
    if not files:
        return Verdict(True, "No Rust that cargo-mutants mutates changed.")
    lines = [match for match in map(LINE.search, body.splitlines()) if match]
    if not lines:
        return Verdict(
            False,
            f"{len(files)} Rust file(s) changed ({', '.join(files[:3])}"
            f"{', ...' if len(files) > 3 else ''}) and the description has no "
            "`cargo mutants --in-diff: N caught, 0 missed` line (the mutants skill, "
            "section 6). Run it on the diff, add the line, then push again: a re-run "
            "of CI reads the description of the run's event.",
        )
    for match in lines:
        verdict = match.group("verdict").strip().strip("`").strip()
        not_needed = NOT_NEEDED.match(verdict)
        if not_needed:
            reason = not_needed.group("reason").strip()
            if len(reason) >= MIN_REASON:
                return Verdict(True, f"Not needed: {reason}")
            return Verdict(
                False, f"`not needed` needs a reason of {MIN_REASON} characters or more."
            )
        counts = COUNTS.search(verdict)
        if not counts:
            continue
        caught, missed = int(counts.group("caught")), int(counts.group("missed"))
        if missed == 0:
            return Verdict(True, f"{caught} caught, 0 missed.")
        if EQUIVALENT.search(verdict):
            return Verdict(True, f"{caught} caught, {missed} missed, each equivalent.")
        return Verdict(
            False,
            f"{missed} mutant(s) missed: each needs a test, or `equivalent: <reason>` "
            "on the line (and an `exclude_re` for one the nightly would file again).",
        )
    return Verdict(
        False,
        "The `cargo mutants --in-diff` line has neither `N caught, M missed` nor "
        "`not needed: <reason>`.",
    )


def changed_files(base: str, head: str, run: Callable[..., str]) -> list[str]:
    """The files `head` changed since its merge base with `base`."""
    output = run("git", "diff", "--name-only", "--diff-filter=AMR", f"{base}...{head}")
    return [line for line in output.splitlines() if line]


def git(*args: str) -> str:
    """Run git and return its standard output."""
    return subprocess.run(list(args), check=True, capture_output=True, text=True).stdout


def main(argv: Sequence[str], run: Callable[..., str] = git) -> int:
    """Judge the pull request; with ``--report``, write the verdict and exit 0."""
    files = mutated(changed_files(os.environ["BASE_SHA"], os.environ["HEAD_SHA"], run))
    verdict = judge(os.environ.get("PR_BODY") or "", files)
    print(verdict.message if verdict.ok else f"::error::{verdict.message}")
    if "--report" not in argv:
        return 0 if verdict.ok else 1
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as file:
            file.write(f"verdict={'ok' if verdict.ok else 'missing'}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
