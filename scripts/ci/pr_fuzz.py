"""The pull request's fuzzing: what a crash it finds means (ci.yml's `fuzz-pr-*` jobs, #2766).

`cargo xtask fuzz` (ADR 0020) does the fuzzing, `nightly_fuzz.py` runs a shard of it and
`cargo xtask fuzz select` decides what a pull request fuzzes (#2977); this script reads the
result.

    corpus-run  Sets the step outputs `corpus-run` (the run of the newest `fuzz-corpus` on the base
              branch) and `engine-run` (of the nightly's engine binary), each '' when none or
              unreadable.
    classify  Reads the shards' triage and fails when a crash is new: not a known class
              (`crates/opentide-fuzz/known.toml`) and not an open `area:fuzzing` issue's, and
              (with `--baseline`, the nightly's engine binary) not one the base branch's own
              engine crashes on too: the change did not make it, so it is reported, not failed
              on (#2976).

The standard library only.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import tomllib
from collections.abc import Mapping, Sequence
from pathlib import Path
from types import ModuleType
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def _load(name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, HERE / f"{name}.py")
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules.setdefault(name, module)
    spec.loader.exec_module(module)
    return module


nightly = _load("nightly_fuzz")

#: Crash kinds the PR tier reports as a warning and does not fail on: a run that was too slow or
#: too big on a shared 2-core runner is not a fault of the change (the nightly still files them).
WARN_KINDS = frozenset({"timeout", "out-of-memory"})
#: The nightly's engine binary (engine-fuzz.yml uploads it as this artifact; the file is named
#: ENGINE_BINARY): the base branch's own build, which a new crash's input is replayed against.
ENGINE_ARTIFACT = "fuzz-engine"
ENGINE_BINARY = "opentide-fuzz-engine"
#: Seconds one replay may take (the engine's own limit on an input is far lower): a hung
#: replay is a crash of the base branch's engine, as a hang of the input is.
REPLAY_SECONDS = 60
#: What replaying an input on the base branch's engine says.
CRASHES, PASSES, UNUSABLE = "crashes", "passes", "unusable"


def nightly_corpus_run(artifact: str = nightly.CORPUS_ARTIFACT) -> str:
    """The run of the newest `artifact` on the base branch ('' when none or unreadable)."""
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    if not repo or not os.environ.get("GH_TOKEN"):
        return ""
    try:
        return nightly.corpus_run(
            nightly.gh, repo, os.environ.get("BASE_BRANCH", "development"), artifact
        )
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


def replay_verdict(returncode: int, signature_written: bool) -> str:
    """What one `opentide-fuzz-engine probe` run says of an input.

    `probe` exits 0 for an input that passes, 2 when it could not run (an unknown target, an
    unreadable input), and otherwise ends in the failure it found: a signature file (a panic, a
    limit), or only a status (a stack overflow, a signal, an abort). Only a failure the base
    branch's engine really has makes a crash inherited; a run that did not happen proves nothing.
    """
    if signature_written:
        return CRASHES
    if returncode == 0:
        return PASSES
    if returncode == 2:
        return UNUSABLE
    return CRASHES


def replay_on_baseline(
    binary: Path, crash: Any, run: Any = subprocess.run, seconds: float = REPLAY_SECONDS
) -> tuple[str, str]:
    """(verdict, detail): the crash's minimised input run on the base branch's engine."""
    if not crash.minimised.is_file():
        return UNUSABLE, f"no input at {crash.minimised.name}"
    with tempfile.TemporaryDirectory() as scratch:
        sidecar = Path(scratch) / "signature.json"
        try:
            done = run(
                [
                    str(binary),
                    "probe",
                    crash.target,
                    str(crash.minimised),
                    "--sidecar",
                    str(sidecar),
                ],
                check=False,
                capture_output=True,
                text=True,
                timeout=seconds,
            )
        except subprocess.TimeoutExpired:
            return CRASHES, f"no end after {seconds:g} s"
        except OSError as error:
            return UNUSABLE, f"the engine did not start: {error}"
        written = sidecar.is_file()
        verdict = replay_verdict(done.returncode, written)
        if verdict == UNUSABLE:
            tail = (done.stderr or "").strip().splitlines()[-1:] or ["exit status 2"]
            return verdict, tail[0][:200]
        if verdict == PASSES:
            return verdict, "the input passes"
        if written:
            try:
                found = json.loads(sidecar.read_text(encoding="utf-8"))
                message = str(found.get("message", ""))[:160]
                return verdict, f"{found.get('kind', 'failure')}: {message}"
            except (ValueError, OSError, AttributeError):
                pass
        return verdict, f"exit status {done.returncode}"


def split_by_baseline(
    new: Sequence[Any], replay: Any
) -> tuple[list[Any], list[tuple[Any, str]], list[tuple[Any, str]]]:
    """(introduced, inherited, unchecked) of the new crashes, by `replay(crash) -> (verdict, why)`.

    Inherited: the base branch's engine crashes on the input too, so the change did not make it.
    Introduced: it passes there. A replay that could not run leaves the crash introduced (so it
    fails: nothing is excused without proof), and its reason is listed in `unchecked`.
    """
    introduced: list[Any] = []
    inherited: list[tuple[Any, str]] = []
    unchecked: list[tuple[Any, str]] = []
    for crash in new:
        verdict, why = replay(crash)
        if verdict == CRASHES:
            inherited.append((crash, why))
            continue
        introduced.append(crash)
        if verdict == UNUSABLE:
            unchecked.append((crash, why))
    return introduced, inherited, unchecked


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
    inherited: list[tuple[Any, str]] = []
    unchecked: list[tuple[Any, str]] = []
    baseline = getattr(args, "baseline", None)
    if new and baseline is not None and Path(baseline).is_file():
        new, inherited, unchecked = split_by_baseline(
            new, lambda crash: replay_on_baseline(Path(baseline), crash)
        )
    elif new:
        sys.stdout.write("::notice::no nightly engine to replay a new crash on: it fails\n")
    lines = [
        f"### PR fuzzing crashes: {len(new)} new, {len(known)} known, "
        f"{len(inherited)} already on the base branch\n\n"
    ]
    for crash in slow:
        lines.append(
            f"- warning (`{crash.kind}`, does not fail the PR tier): `{crash.target}`: "
            f"{nightly.title_of(crash)}\n"
        )
        sys.stdout.write(
            f"::warning::fuzz target {crash.target}: {crash.kind} (not a failure here; "
            "the nightly files it)\n"
        )
    for crash, why in inherited:
        lines.append(
            f"- reported, not failed on (the base branch's engine crashes on this input too: "
            f"{why}): `{crash.target}`: {nightly.title_of(crash)}\n"
        )
        sys.stdout.write(
            f"::warning::fuzz target {crash.target}: {nightly.title_of(crash)} (the base "
            "branch's engine crashes on this input too; not this change's)\n"
        )
    for crash, why in unchecked:
        lines.append(f"- not replayed on the base branch's engine (`{crash.target}`): {why}\n")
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
    commands.add_parser("corpus-run", help="the newest night's corpus and engine runs")
    classifying = commands.add_parser("classify", help="fail on a crash that is new")
    classifying.add_argument("--triage", type=Path, required=True)
    classifying.add_argument(
        "--known", type=Path, default=ROOT / "crates" / "opentide-fuzz" / "known.toml"
    )
    classifying.add_argument(
        "--baseline",
        type=Path,
        help="the nightly's engine binary: a new crash it also has is reported, not failed on",
    )
    args = parser.parse_args(argv)
    if args.command == "corpus-run":
        nightly.write_outputs(
            {
                "corpus-run": nightly_corpus_run(),
                "engine-run": nightly_corpus_run(ENGINE_ARTIFACT),
            }
        )
        return 0
    return classify_command(args)


if __name__ == "__main__":
    sys.exit(main())
