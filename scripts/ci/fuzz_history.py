"""The bug-history benchmark of the weekly fuzzing (engine-fuzz.yml, #2782).

`crates/opentide-fuzz/history/<issue>.patch` puts one fixed fuzz-class bug back. The
benchmark asks how long the engine takes to find it again.

    run       For one issue: applies its patch in a temporary `git worktree`, removes the
              saved inputs that reproduce the bug (`history/<issue>.inputs`: the engine
              starts from `seeds/` and `regressions/`), builds the engine and runs
              `cargo xtask fuzz run <target>` until the first crash file appears or
              the budget (30 minutes) is spent. Writes `<issue>.json` (found, seconds).
    previous  Names the run whose `fuzz-history` artifact (the `history.json` carried from
              week to week) is the newest kept on the base branch; writes it to GITHUB_OUTPUT.
    report    Adds this week's results to the carried `history.json`, writes the new one,
              prints the times in the summary, and opens one issue for a bug that was not
              found in its budget (capped and deduped like the nightly's crash issues: a
              hidden marker on the last line, one open issue per bug, a comment when it
              happens again).

`history.json` is carried as a workflow artifact, never committed. The standard library
only; the nightly's helpers (`nightly_fuzz.py`) are reused.

Environment: ``GITHUB_REPOSITORY``, ``GH_TOKEN``, ``BASE_BRANCH`` (default ``development``),
``GITHUB_SERVER_URL``, ``GITHUB_RUN_ID``, ``GITHUB_SHA``, ``GITHUB_OUTPUT`` and
``GITHUB_STEP_SUMMARY``.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time
import tomllib
from collections.abc import Callable, Mapping, Sequence
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import nightly_fuzz as nf

#: The artifact that carries `history.json` from week to week.
HISTORY_ARTIFACT = "fuzz-history"
#: The runs `history.json` keeps (a year of weeks).
KEEP_RUNS = 52
#: The minutes a bug has to be found in.
BUDGET_MINUTES = 30.0
#: The seed of every run: the benchmark compares weeks, so the search is the same.
SEED = 1
#: The hidden marker, on an issue's last line, that carries the bug's issue number.
MARKER = re.compile(r"<!-- fuzz-history: (\d+) -->")
#: How long the engine's own shutdown gets after a stop, before the kill.
STOP_GRACE_SECONDS = 30
#: The history folder, from the repository root.
HISTORY = Path("crates/opentide-fuzz/history")

Run = Callable[..., str]


def targets(history: Path) -> dict[str, str]:
    """The target each bug is hunted with (`history/targets.toml`), by issue number."""
    table = tomllib.loads((history / "targets.toml").read_text(encoding="utf-8"))
    return {str(issue): str(target) for issue, target in table.items()}


def inputs_of(history: Path, issue: str) -> list[str]:
    """The saved inputs the patch's bug reproduces with: paths of `history/<issue>.inputs`."""
    lines = (history / f"{issue}.inputs").read_text(encoding="utf-8").splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


# --- One bug -------------------------------------------------------------------


def first_crash(crashes: Path, started: float) -> float | None:
    """Seconds after `started` that the first crash input was written, or None.

    The earliest modification time of a file in `crashes` that is not a `.json` report.
    """
    if not crashes.is_dir():
        return None
    written = [
        entry.stat().st_mtime
        for entry in crashes.iterdir()
        if entry.is_file() and entry.suffix != ".json"
    ]
    return max(0.0, min(written) - started) if written else None


def stop(process: subprocess.Popen[bytes]) -> None:
    """Ends the run and everything it started: SIGTERM to its group, then SIGKILL."""
    if process.poll() is None:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(STOP_GRACE_SECONDS)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()


def hunt(command: Sequence[str], cwd: Path, crashes: Path, budget_seconds: float) -> float | None:
    """Runs `command`; returns the seconds to its first crash file, None if none by the budget.

    `fuzz run` goes on after a crash until its time is up, so the file is watched for and the
    run stopped once it is there.
    """
    started = time.time()
    process = subprocess.Popen(list(command), cwd=cwd, start_new_session=True)
    try:
        while process.poll() is None and time.time() - started < budget_seconds + 120:
            if first_crash(crashes, started) is not None:
                break
            time.sleep(1)
    finally:
        stop(process)
    return first_crash(crashes, started)


def run_one(args: argparse.Namespace) -> int:
    root = Path.cwd()
    history = root / HISTORY
    issue = str(args.issue)
    target = targets(history).get(issue)
    if target is None:
        sys.stdout.write(f"::error::no target for #{issue} in {HISTORY / 'targets.toml'}\n")
        return 2
    scratch = Path(tempfile.mkdtemp(prefix="fuzz-history-"))
    tree = scratch / "workspace"
    try:
        nf.run("git", "worktree", "add", "--detach", str(tree), "HEAD", cwd=root)
        nf.run("git", "apply", str((history / f"{issue}.patch").resolve()), cwd=tree)
        for path in inputs_of(history, issue):
            (tree / path).unlink()
        env_dir = args.target_dir or (scratch / "target")
        os.environ["CARGO_TARGET_DIR"] = str(env_dir)
        os.environ["CARGO_INCREMENTAL"] = "0"
        sys.stdout.write(f"::group::build the engine with #{issue} put back\n")
        built = subprocess.run(nf.xtask("build"), cwd=tree, check=False).returncode
        sys.stdout.write("::endgroup::\n")
        if built != 0:
            sys.stdout.write(f"::error::the engine does not build with #{issue} put back\n")
            return 1
        out = scratch / "out"
        command = nf.xtask(
            "run", target, "--cores", str(args.cores), "--seed", str(SEED),
            "--minutes", f"{args.minutes:g}", "--out", str(out),
        )  # fmt: skip
        sys.stdout.write(f"::group::fuzz {target} for #{issue}\n")
        seconds = hunt(command, tree, out / "crashes", args.minutes * 60)
        sys.stdout.write("::endgroup::\n")
    finally:
        subprocess.run(
            ["git", "worktree", "remove", "--force", str(tree)],
            cwd=root,
            check=False,
            capture_output=True,
        )
        shutil.rmtree(scratch, ignore_errors=True)
    found = seconds is not None and seconds <= args.minutes * 60
    result = {
        "issue": int(issue),
        "target": target,
        "found": found,
        "seconds": round(seconds, 1) if found and seconds is not None else None,
        "budget_minutes": args.minutes,
        "cores": args.cores,
        "seed": SEED,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / f"{issue}.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    sys.stdout.write(f"#{issue} on {target}: {describe(result)}\n")
    return 0


def describe(result: Mapping[str, Any] | None) -> str:
    """`found after 12.3 s`, `not found in 30 min`, or `no result`."""
    if result is None:
        return "no result"
    if result["found"]:
        return f"found after {result['seconds']:.1f} s"
    return f"not found in {result['budget_minutes']:g} min"


# --- The record ----------------------------------------------------------------


def previous(args: argparse.Namespace, run_gh: Run = nf.gh) -> int:
    run_id = nf.corpus_run(
        run_gh,
        os.environ["GITHUB_REPOSITORY"],
        os.environ.get("BASE_BRANCH", "development"),
        HISTORY_ARTIFACT,
    )
    nf.write_outputs({"history-run": run_id})
    return 0


def read_results(folder: Path) -> dict[str, dict[str, Any]]:
    """This week's `<issue>.json` files, by issue number."""
    found: dict[str, dict[str, Any]] = {}
    for path in sorted(folder.glob("*.json")) if folder.is_dir() else []:
        result = json.loads(path.read_text(encoding="utf-8"))
        found[str(result["issue"])] = result
    return found


def read_history(path: Path | None) -> list[dict[str, Any]]:
    """The runs of a carried `history.json`; none for no file or one that is not ours."""
    if path is None or not path.is_file():
        return []
    try:
        runs = json.loads(path.read_text(encoding="utf-8")).get("runs", [])
    except (ValueError, AttributeError):
        sys.stdout.write(f"::warning::{path} is not a history record: starting a new one\n")
        return []
    return [run for run in runs if isinstance(run, dict) and "results" in run]


def times_of(runs: Sequence[Mapping[str, Any]], issue: str) -> list[float]:
    """The seconds the earlier runs took to find `issue`."""
    return [
        float(r["results"][issue]["seconds"])
        for r in runs
        if (r["results"].get(issue) or {}).get("found")
    ]


def table(
    ids: Sequence[str], results: Mapping[str, Any], earlier: Sequence[Mapping[str, Any]]
) -> str:
    """The summary's table: this week's time for each bug, last week's and the median so far."""
    rows = []
    for issue in ids:
        now = results.get(issue)
        last = earlier[-1]["results"].get(issue) if earlier else None
        times = times_of(earlier, issue)
        median = f"{statistics.median(times):.1f} s" if times else "-"
        rows.append(
            f"| #{issue} | {(now or last or {}).get('target', '-')} | {describe(now)} "
            f"| {describe(last) if last else '-'} | {median} |\n"
        )
    head = "| Bug | Target | This week | Last week | Median of earlier weeks |\n"
    return head + "|---|---|---|---|---|\n" + "".join(rows)


def render_issue(result: Mapping[str, Any], run_url: str) -> tuple[str, str]:
    """The title and the body of the issue for a bug the engine did not find."""
    issue, target = result["issue"], result["target"]
    minutes = f"{result['budget_minutes']:g}"
    title = f"fuzz(history): the engine did not find #{issue} on {target} in {minutes} minutes"
    body = f"""The weekly bug-history benchmark put the fixed bug #{issue} back
(`crates/opentide-fuzz/history/{issue}.patch`) and fuzzed `{target}` on {result["cores"]} cores
with seed {result["seed"]}: no crash in {result["budget_minutes"]:g} minutes.

Run: {run_url}

Either the engine lost the ability to find this class of bug (a regression of the
generators, the dictionary, the mutations or the instrumentation: compare with the weeks
before in the run's `fuzz-history` artifact), or the patch no longer puts the bug back
(`cargo test -p opentide-fuzz --test bug_history`). Check the first before widening the
budget.

Part of {nf.EPIC}.

<!-- fuzz-history: {issue} -->
"""
    return title, body


def report(args: argparse.Namespace, run_gh: Run = nf.gh) -> int:
    repo = os.environ.get("GITHUB_REPOSITORY", "")
    server = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    run_url = f"{server}/{repo}/actions/runs/{run_id}"
    ids = sorted(targets(args.history), key=int)
    results = read_results(args.results)
    earlier = read_history(args.previous)
    # Only a full budget is a measurement: a shorter manual run is shown in the summary and
    # is neither recorded nor filed.
    full = {i: r for i, r in results.items() if float(r["budget_minutes"]) >= BUDGET_MINUTES}
    runs = list(earlier)
    if full:
        runs.append(
            {
                "date": datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "run": run_id,
                "sha": os.environ.get("GITHUB_SHA", ""),
                "results": full,
            }
        )
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "history.json").write_text(
        json.dumps({"runs": runs[-KEEP_RUNS:]}, indent=2) + "\n", encoding="utf-8"
    )
    lines = [f"### Fuzz bug history: {len(results)} of {len(ids)} bugs ran\n\n"]
    if len(full) < len(results):
        lines.append(
            f"A budget under {BUDGET_MINUTES:g} minutes is shown here only: it is not recorded "
            "in `history.json` and opens no issue.\n\n"
        )
    lines.append(table(ids, results, earlier) + "\n")
    # A bug whose job produced no result did not run: that is a failed job, not a finding.
    lines += [f"- #{issue}: no result (its job failed)\n" for issue in ids if issue not in results]
    lost = [r for r in full.values() if not r["found"]]
    filing = bool(args.file_issues) and not args.dry_run
    known = nf.known_issues(run_gh, repo, MARKER) if filing or args.known else {}
    failures = 0
    for result in lost:
        issue = str(result["issue"])
        title, body = render_issue(result, run_url)
        if issue in known:
            if filing:
                try:
                    nf.comment_on(run_gh, repo, known[issue], f"Not found again in {run_url}.")
                except subprocess.CalledProcessError as error:
                    failures += 1
                    sys.stdout.write(f"::error::commenting on #{known[issue]}: {error}\n")
            lines.append(f"- not found: #{issue}, known (#{known[issue]})\n")
        elif filing:
            try:
                nf.ensure_labels(run_gh, repo)
                lines.append(f"- filed {nf.file_issue(run_gh, repo, title, body)}: {title}\n")
            except subprocess.CalledProcessError as error:
                failures += 1
                sys.stdout.write(f"::error::filing {title}: {str(error.stderr or error)[:300]}\n")
                lines.append(f"- could not file: {title}\n")
        else:
            lines.append(f"- would file: {title}\n")
            if args.dry_run:
                sys.stdout.write(f"\n===== {title}\n{body}\n")
    nf.summarise("".join(lines))
    return 1 if failures else 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)
    running = commands.add_parser("run", help="hunt one fixed bug")
    running.add_argument("--issue", required=True)
    running.add_argument("--minutes", type=float, default=BUDGET_MINUTES)
    running.add_argument("--cores", type=int, default=4)
    running.add_argument("--out", type=Path, default=Path("fuzz-history-result"))
    running.add_argument("--target-dir", type=Path, help="the copy's Cargo target directory")
    commands.add_parser("previous", help="the run of the last history.json")
    reporting = commands.add_parser("report", help="the record, the summary and the issues")
    reporting.add_argument("--results", type=Path, required=True)
    reporting.add_argument("--previous", type=Path, help="the carried history.json")
    reporting.add_argument("--history", type=Path, default=HISTORY)
    reporting.add_argument("--out", type=Path, default=Path("fuzz-history"))
    reporting.add_argument("--file-issues", action="store_true")
    reporting.add_argument("--dry-run", action="store_true", help="print the issues, file none")
    reporting.add_argument("--known", action="store_true", help="read open issues even so")
    args = parser.parse_args(argv)
    if args.command == "run":
        return run_one(args)
    if args.command == "previous":
        return previous(args)
    return report(args)


if __name__ == "__main__":
    sys.exit(main())
