"""A pull request that changes Rust code says how strong its tests are.

The `mutants` skill (section 6) asks every pull request that adds or changes
Rust logic to run cargo-mutants on its own diff before review, and to give the
counts in its description. The nightly then files only what slipped through.
None of the four pull requests behind the issues the nightly filed on
2026-12-08 (#3240 to #3243) had run it, so CI checks for the line.

The line, anywhere in the description:

    cargo mutants --in-diff: 41 caught, 0 missed, 3 unviable
    cargo mutants --in-diff (-F 'assist::values_at'): 12 caught, 0 missed
    `cargo mutants --in-place --in-diff x.diff`: 1 missed, 22 caught, 1 timeouts (equivalent: …)
    cargo mutants --in-diff: 20 mutants tested in 3m: 20 caught
    cargo mutants --in-diff: not needed: a move, proven with scripts/ast_equivalence.py

The counts are cargo-mutants' own summary, pasted as it prints them: in any
order, `missed` 0 when absent, timeouts counted with the caught. At least one
mutant was tested. A missed mutant gets a test, or is removed with the redundant
code it mutates. A mutant the description calls `equivalent`, on the line or
anywhere else, needs an `exclude_re` in `.cargo/mutants.toml` in the same pull
request: the nightly mutates the code again and files every survivor, so a claim
in a description holds nothing (#3354 and #3385 called theirs equivalent and
counted `0 missed`; the next night filed them as #3420 and #3421). `not needed` takes a reason of 10
characters or more: a change to tests only, a move or rename proven with
`ast_equivalence.py`, or comments and docs. A line whose command ran the unit tests
only (`-- --lib`) passes with `0 missed` (its tests are a subset of the package's) and fails
with a miss, which only every test of the package can show.

Only Rust that cargo-mutants mutates counts: code under `crates/`, `xtask/` and
`bindings/`, outside test files (`tests/`, `benches/`, `examples/`, a `tests.rs`)
and the files `.cargo/mutants.toml`'s `exclude_globs` name (the generated code,
the fuzz targets' oracles), read from that file so the two never disagree.

Usage (a step of ci.yml's `gate` job sets the environment)::

    python scripts/ci/pr_mutants.py

Environment: ``REPO`` (``owner/name``), ``PR_NUMBER`` and ``GH_TOKEN``, for
``gh api``: the description and the files are read through the API, not the
event, so that after an edit a re-run of the job reads the new text. Exits 1,
with the reason as a workflow error, when the line is missing or does not hold.

The standard library only (and the runner's `gh`).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tomllib
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path

#: The folders whose Rust cargo-mutants mutates.
ROOTS = ("crates/", "xtask/", "bindings/")

#: Rust that is never mutated: tests, benches, examples, and the generated code
#: `.cargo/mutants.toml` excludes.
NOT_MUTATED = re.compile(
    r"(^|/)(tests|benches|examples|generated)/"
    r"|(^|/)tests\.rs$"
    r"|^bindings/python/src/models/generated\.rs$"
)

#: cargo-mutants' settings, whose `exclude_globs` this check reads.
CONFIG = Path(__file__).resolve().parents[2] / ".cargo" / "mutants.toml"

CAUGHT = re.compile(r"(\d+)\s+caught\b", re.IGNORECASE)
MISSED = re.compile(r"(\d+)\s+missed\b", re.IGNORECASE)
TIMEOUTS = re.compile(r"(\d+)\s+timeouts?\b", re.IGNORECASE)
#: A run of the library's unit tests only (`-- --lib`, the test tool's argument after `--`;
#: "no `--lib`" in a description is not one). Its unit tests are a subset of the package's, so
#: what it catches the nightly catches too, and `0 missed` holds; but it reports as missed what
#: an integration test catches, so a miss or an equivalence from it proves nothing (the mutants
#: skill, section 6).
LIB_ONLY = re.compile(r"(?:^|[\s`'\"])--\s+(?:[^\s:]+\s+)*?--lib\b")
NOT_NEEDED = re.compile(r"^not needed\s*[:—-]\s*(?P<reason>.*)$", re.IGNORECASE)
EQUIVALENT = re.compile(r"equivalent\s*[:—-]\s*(?P<reason>.{10,})", re.IGNORECASE)
#: A mutant called equivalent, anywhere in the description ("equivalents" and
#: "equivalence" are other words).
CLAIM = re.compile(r"\bequivalent\b", re.IGNORECASE)
#: A claim denied: "no equivalent", "not called equivalent", "never equivalent".
DENIED = re.compile(r"\b(?:no|not|never|none|nor|nothing)\b(?:\W+\w+){0,3}?\W+$", re.IGNORECASE)
#: Where an `exclude_re` keeps a mutant out of the nightly.
SETTINGS = ".cargo/mutants.toml"

#: The fewest characters a reason has.
MIN_REASON = 10


@dataclass(frozen=True)
class Verdict:
    """Whether the description holds, and why not."""

    ok: bool
    message: str


def glob_pattern(glob: str) -> re.Pattern[str]:
    """`glob` as cargo-mutants matches it: with a `/`, against the whole path from
    the root (`**` any folders, `*` and `?` within one name); without one, against
    the file's name."""
    pattern = ""
    at = 0
    while at < len(glob):
        if glob.startswith("**/", at):
            pattern += "(?:.*/)?"
            at += 3
        elif glob.startswith("**", at):
            pattern += ".*"
            at += 2
        elif glob[at] == "*":
            pattern += "[^/]*"
            at += 1
        elif glob[at] == "?":
            pattern += "[^/]"
            at += 1
        else:
            pattern += re.escape(glob[at])
            at += 1
    if "/" not in glob:
        pattern = "(?:.*/)?" + pattern
    return re.compile(pattern + r"\Z")


def exclude_globs(config: Path = CONFIG) -> tuple[str, ...]:
    """The `exclude_globs` of cargo-mutants' settings."""
    with config.open("rb") as file:
        return tuple(tomllib.load(file).get("exclude_globs", ()))


def mutated(paths: Iterable[str], globs: Sequence[str] | None = None) -> list[str]:
    """The paths among `paths` that hold Rust cargo-mutants mutates: `globs`
    (`.cargo/mutants.toml`'s `exclude_globs` when not given) excluded."""
    excluded = [glob_pattern(glob) for glob in (exclude_globs() if globs is None else globs)]
    return sorted(
        path
        for path in paths
        if path.endswith(".rs")
        and path.startswith(ROOTS)
        and not NOT_MUTATED.search(path)
        and not any(pattern.match(path) for pattern in excluded)
    )


def verdict_of(line: str) -> str | None:
    """What follows the command on `line`: `cargo mutants`, any flags with
    `--in-diff` among them, then the first colon outside parentheses (a `-F` may
    name a path, `-F 'assist::values_at'`). One pass over the line, so a long
    description costs linear time."""
    split = split_line(line)
    return None if split is None else split[1]


def split_line(line: str) -> tuple[str, str] | None:
    """`line`'s command (from `cargo mutants` to the colon) and its verdict, as
    `verdict_of` reads them."""
    lower = line.lower()
    start = lower.find("cargo mutants")
    if start < 0:
        return None
    depth = 0
    for at in range(start, len(line)):
        char = line[at]
        if char == "(":
            depth += 1
        elif char == ")":
            depth = max(0, depth - 1)
        elif char == ":" and depth == 0:
            if "--in-diff" not in lower[start:at]:
                return None
            return line[start:at], line[at + 1 :].strip().strip("`").strip()
    return None


def claims_equivalent(body: str) -> bool:
    """Whether `body` calls a mutant equivalent, other than to deny it."""
    return any(
        not DENIED.search(line[: match.start()])
        for line in body.splitlines()
        for match in CLAIM.finditer(line)
    )


def judge(body: str, files: Sequence[str], excludes: bool = False) -> Verdict:
    """Whether `body` answers for the Rust in `files` (the mutated ones); `excludes`:
    the pull request changes `.cargo/mutants.toml`."""
    if not files:
        return Verdict(True, "No Rust that cargo-mutants mutates changed.")
    if claims_equivalent(body) and not excludes:
        return Verdict(
            False,
            "The description calls a mutant equivalent, and this pull request adds no "
            f"`exclude_re` to `{SETTINGS}`: the nightly mutates the code again and files it "
            "(#3420, #3421). Remove the redundant code the mutant changes (the mutants skill: "
            "an equivalent mutant is redundant code), or, where it cannot go, add the "
            "`exclude_re` with its reason; then re-run this job.",
        )
    split = [pair for pair in map(split_line, body.splitlines()) if pair is not None]
    lines = [(verdict, LIB_ONLY.search(command) is not None) for command, verdict in split]
    if not lines:
        return Verdict(
            False,
            f"{len(files)} Rust file(s) changed ({', '.join(files[:3])}"
            f"{', ...' if len(files) > 3 else ''}) and the description has no "
            "`cargo mutants --in-diff: N caught, 0 missed` line (the mutants skill, "
            "section 6). Run it on the diff, add the line, then re-run this job "
            "(Re-run failed jobs): it reads the description afresh.",
        )
    for verdict, lib_only in lines:
        not_needed = NOT_NEEDED.match(verdict)
        if not_needed:
            reason = not_needed.group("reason").strip()
            if len(reason) >= MIN_REASON:
                return Verdict(True, f"Not needed: {reason}")
            return Verdict(
                False, f"`not needed` needs a reason of {MIN_REASON} characters or more."
            )
        caught, missed, timeouts = (
            sum(int(n) for n in pattern.findall(verdict)) for pattern in (CAUGHT, MISSED, TIMEOUTS)
        )
        if not (CAUGHT.search(verdict) or MISSED.search(verdict)):
            continue
        caught += timeouts
        if caught + missed == 0:
            return Verdict(
                False,
                "The line tested no mutant: run it on the diff (`--in-diff`), or give "
                "`not needed: <reason>`.",
            )
        if missed == 0:
            return Verdict(True, f"{caught} caught, 0 missed.")
        if lib_only:
            return Verdict(
                False,
                f"{missed} mutant(s) missed by a run with `-- --lib`: an integration test may "
                "catch them, so run them again without `--lib` before writing a test or a "
                "verdict for them (the mutants skill, section 6).",
            )
        if EQUIVALENT.search(verdict):
            return Verdict(True, f"{caught} caught, {missed} missed, each equivalent.")
        return Verdict(
            False,
            f"{missed} mutant(s) missed: each needs a test, or `equivalent: <reason>` "
            "on the line (and an `exclude_re` for one the nightly would file again).",
        )
    return Verdict(
        False,
        "The `cargo mutants --in-diff` line has neither `N caught`/`M missed` nor "
        "`not needed: <reason>`.",
    )


def changed_files(repo: str, number: str, run: Callable[..., str]) -> list[str]:
    """The files the pull request adds, modifies or renames (to), page by page."""
    files: list[str] = []
    for page in range(1, 31):  # the API lists 3,000 files at most
        output = run(
            "gh",
            "api",
            f"repos/{repo}/pulls/{number}/files?per_page=100&page={page}",
            "--jq",
            '.[] | "\\(.status)\\t\\(.filename)"',
        )
        rows = [line.split("\t", 1) for line in output.splitlines() if "\t" in line]
        files += [name for status, name in rows if status != "removed"]
        if len(rows) < 100:
            break
    return files


def description(repo: str, number: str, run: Callable[..., str]) -> str:
    """The pull request's description as it is now."""
    return run("gh", "api", f"repos/{repo}/pulls/{number}", "--jq", '.body // ""')


def gh(*args: str) -> str:
    """Run a command (``gh``) and return its standard output."""
    return subprocess.run(list(args), check=True, capture_output=True, text=True).stdout


def main(run: Callable[..., str] = gh) -> int:
    """Judge the pull request ``REPO``#``PR_NUMBER``."""
    repo, number = os.environ["REPO"], os.environ["PR_NUMBER"]
    try:
        changed = changed_files(repo, number, run)
        files = mutated(changed)
        verdict = judge(description(repo, number, run) if files else "", files, SETTINGS in changed)
    except subprocess.CalledProcessError as error:
        detail = (error.stderr or "").strip().splitlines()
        print(
            f"::error::The GitHub API did not answer ({detail[-1] if detail else error}): "
            "nothing was judged. Re-run failed jobs once it does."
        )
        return 1
    if verdict.ok:
        print(verdict.message)
        return 0
    print(f"::error::{verdict.message}")
    return 1


if __name__ == "__main__":
    sys.exit(main())
