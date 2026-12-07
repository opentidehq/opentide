"""The pull request's fuzzing: what a crash it finds means (ci.yml's `fuzz-pr` job, #2766).

`cargo xtask fuzz` (ADR 0020) does the fuzzing, `nightly_fuzz.py` runs a shard of it and
`cargo xtask fuzz select` decides what a pull request fuzzes (#2977); this script reads the
result.

    corpus-run  Sets the step output `corpus-run`: the run of the newest `fuzz-corpus` on the base
              branch ('' when none or unreadable), the seeds the shards start from.
    classify  Reads the shards' triage and fails when a crash is new: not a known class
              (`crates/opentide-fuzz/known.toml`) and not an open `area:fuzzing` issue's.

The standard library only.
"""

from __future__ import annotations

import argparse
import importlib.util
import os
import subprocess
import sys
import tomllib
from collections.abc import Mapping, Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

#: Crash kinds the PR tier reports as a warning and does not fail on: a run that was too slow or
#: too big on a shared 2-core runner is not a fault of the change (the nightly still files them).
WARN_KINDS = frozenset({"timeout", "out-of-memory"})


def _load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, module)
    spec.loader.exec_module(module)
    return module


nightly = _load("nightly_fuzz")


def nightly_corpus_run() -> str:
    """The run of the newest `fuzz-corpus` on the base branch ('' when none or unreadable)."""
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if not repo or not os.environ.get("GH_TOKEN"):
        return ""
    try:
        return nightly.corpus_run(nightly.gh, repo, os.environ.get("BASE_BRANCH", "development"))
    except (subprocess.CalledProcessError, OSError):
        return ""  # the seeds and regressions alone start the run


# --- What a crash means ----------------------------------------------------------------------


def known_classes(path: Path) -> set[tuple[str, str]]:
    """(target, code) of each `[[class]]` of `known.toml`: a failure the harness tolerates."""
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    return {(row["target"], row["code"]) for row in data.get("class", [])}


def classify_crashes(
    crashes: Sequence[Any], classes: set[tuple[str, str]], open_issues: Mapping[str, int]
) -> tuple[list[Any], list[tuple[Any, str]]]:
    """(new crashes, known ones with why): a new one fails the job."""
    new: list[Any] = []
    known: list[tuple[Any, str]] = []
    for crash in crashes:
        if crash.key in open_issues:
            known.append((crash, f"open issue #{open_issues[crash.key]}"))
            continue
        code = next(
            (c for (t, c) in sorted(classes) if t == crash.target and c in crash.message), None
        )
        if code is not None:
            known.append((crash, f"known class `{code}`"))
        else:
            new.append(crash)
    return new, known


def classify_command(args: argparse.Namespace, run_gh: Any = nightly.gh) -> int:
    crashes = nightly.read_triage(args.triage)
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    issues: dict[str, int] = {}
    if crashes and repo:
        try:
            issues = nightly.known_issues(run_gh, repo)
        except (subprocess.CalledProcessError, OSError) as error:
            # Unreadable issues never make a crash known: it counts as new.
            sys.stdout.write(f"::warning::open issues unreadable: {str(error)[:200]}\n")
    new, known = classify_crashes(crashes, known_classes(args.known), issues)
    slow = [c for c in new if c.kind in WARN_KINDS]
    new = [c for c in new if c.kind not in WARN_KINDS]
    lines = [f"### PR fuzzing crashes: {len(new)} new, {len(known)} known\n\n"]
    for crash in slow:
        lines.append(
            f"- warning (`{crash.kind}`, does not fail the PR tier): `{crash.target}`: "
            f"{nightly.title_of(crash)}\n"
        )
        sys.stdout.write(
            f"::warning::fuzz target {crash.target}: {crash.kind} (not a failure here; "
            "the nightly files it)\n"
        )
    for crash, why in known:
        lines.append(f"- known ({why}): `{crash.target}`: {nightly.title_of(crash)}\n")
    for crash in new:
        lines.append(
            f"- **new** `{crash.target}`: {nightly.title_of(crash)}\n\n"
            f"  Replay from a checkout, with the input of the `fuzz-pr-triage-*` artifact "
            f"(`{crash.minimised.name}`): `mkdir -p repro/{crash.target} && cp "
            f"{crash.minimised.name} repro/{crash.target}/input && "
            f"cargo xtask fuzz replay {crash.target} --dir repro`\n"
        )
        sys.stdout.write(
            f"::error::fuzz target {crash.target} crashed: {nightly.title_of(crash)}\n"
        )
    nightly.summarise("".join(lines))
    return 1 if new else 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("corpus-run", help="the newest night's corpus run, as a step output")
    classifying = commands.add_parser("classify", help="fail on a crash that is new")
    classifying.add_argument("--triage", type=Path, required=True)
    classifying.add_argument(
        "--known", type=Path, default=ROOT / "crates" / "opentide-fuzz" / "known.toml"
    )
    args = parser.parse_args(argv)
    if args.command == "corpus-run":
        nightly.write_outputs({"corpus-run": nightly_corpus_run()})
        return 0
    return classify_command(args)


if __name__ == "__main__":
    sys.exit(main())
