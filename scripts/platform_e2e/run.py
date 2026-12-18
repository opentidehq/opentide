"""Run the nightly platform lifecycle against one or more container targets.

    python3 -I scripts/platform_e2e/run.py --target elastic-9.5 [--target ...]
    python3 -I scripts/platform_e2e/run.py --target graylog            # a group
    python3 -I scripts/platform_e2e/run.py --list
    E2E_START_CONTAINERS=1 python3 -I scripts/platform_e2e/run.py --target splunk-10.6 \\
        --report e2e.json --bulk-rules 200 --cycles 3

Environment: ``OPENTIDE_BIN`` (the binary under test), ``OPENTIDE_E2E_REQUIRED=1`` (a target whose
prerequisites are missing fails the run instead of being skipped), ``E2E_START_CONTAINERS=1`` (the
target starts and stops its own container), ``E2E_BULK_RULES`` and ``E2E_CYCLES`` (the defaults of
``--bulk-rules`` and ``--cycles``). ``README.md`` has the rest.

Exit status: 0 every step of every target passed, was skipped or is a listed known failure; 1 a
step failed, a listed known failure passed (the entry is stale), a target could not be attached, or
a target was skipped under ``OPENTIDE_E2E_REQUIRED=1``; 2 a usage error.
"""

from __future__ import annotations

import argparse
import contextlib
import dataclasses
import datetime
import json
import os
import shutil
import sys
import tempfile
import time
import traceback
from pathlib import Path
from typing import Any

# `python3 -I` leaves the script's directory off sys.path: add it last, the standard library wins.
sys.path.append(str(Path(__file__).resolve().parent))

import harness
import lifecycle
import targets


def log(message: str) -> None:
    """Progress goes to stderr: stdout stays free."""
    print(message, file=sys.stderr, flush=True)


def binary() -> tuple[str | None, str]:
    """The binary under test and, when there is none, why."""
    path = os.environ.get("OPENTIDE_BIN") or shutil.which("opentide")
    if not path:
        return None, "OPENTIDE_BIN is not set and no `opentide` is on PATH"
    if not (os.path.isfile(path) and os.access(path, os.X_OK)):
        return None, f"OPENTIDE_BIN={path} is not an executable file"
    return os.path.abspath(path), ""


def run_target(
    target: harness.Target, exe: str, options: lifecycle.Options, keep: bool
) -> dict[str, Any]:
    """One target's report: its status, its steps."""
    report: dict[str, Any] = {"target": target.name, "description": target.description}
    reason = target.prerequisites()
    if reason:
        report.update(status="skipped", reason=reason, steps=[])
        log(f"[{target.name}] skipped: {reason}")
        return report
    started = time.monotonic()
    work = Path(tempfile.mkdtemp(prefix=f"e2e-{target.name}-"))
    # A fresh prefix per run: every rule's name carries it, and cleanup deletes by it.
    options = dataclasses.replace(options, prefix=f"e2e{os.urandom(3).hex()}")
    context = harness.AttachContext(workdir=work, rules=options.rules, log=log)
    steps: list[lifecycle.StepResult] = []
    session: harness.Session | None = None
    error: str | None = None
    cleanup_error: str | None = None
    try:
        try:
            with context.stack, target.attach(context) as session:
                log(f"[{target.name}] attached; prefix {options.prefix}")
                report["notes"] = session.notes()
                workspace = harness.Workspace(work / "workspace", session.platform)
                runner = harness.Opentide(exe, workspace, session.env, work / "home")
                cycle = lifecycle.Lifecycle(
                    session, runner, workspace, options, log, target.known_failures, work
                )
                try:
                    steps = cycle.run_all()
                finally:
                    cleanup_error = _cleanup(session, options.prefix)
        except Exception:
            error = traceback.format_exc(limit=8)
            log(f"[{target.name}] could not run:\n{error}")
        cleanup = lifecycle.StepResult(
            name="cleanup",
            status=lifecycle.FAILED
            if cleanup_error
            else (lifecycle.PASSED if session else lifecycle.SKIPPED),
            reason="" if session else "the tenant was never attached",
            failures=[cleanup_error] if cleanup_error else [],
            checks=1 if session else 0,
        )
        steps.append(cleanup)
        log(f"[{target.name}] step cleanup: {cleanup.status}")
    finally:
        if keep:
            log(f"[{target.name}] workspace kept at {work}")
        else:
            shutil.rmtree(work, ignore_errors=True)
    failed = [s for s in steps if s.status in lifecycle.FAILING]
    report["seconds"] = round(time.monotonic() - started, 2)
    report["prefix"] = options.prefix
    report["steps"] = [s.report() for s in steps]
    if error:
        report.update(status="failed", error=error)
    else:
        report["status"] = lifecycle.FAILED if failed else lifecycle.PASSED
    counts: dict[str, int] = {}
    for step in steps:
        counts[step.status] = counts.get(step.status, 0) + 1
    report["summary"] = counts
    log(f"[{target.name}] {report['status']} {counts}")
    return report


def _cleanup(session: harness.Session, prefix: str) -> str | None:
    """Delete everything the run made and prove it: the error text, ``None`` when clean."""
    try:
        session.cleanup(prefix)
        left = session.count(prefix)
    except Exception:
        return "cleanup raised:\n" + traceback.format_exc(limit=6)
    if left:
        return f"cleanup left {left} rule(s) named {prefix!r} on the tenant"
    return None


def _headline(failure: str) -> str:
    """One line for a failure: its first line, or the last of an exception's traceback."""
    lines = [line for line in failure.splitlines() if line.strip()]
    if lines and lines[0].startswith("exception:"):
        return "exception: " + lines[-1].strip()[:240]
    return (lines[0] if lines else failure)[:300]


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--target",
        action="append",
        default=[],
        help="a target or a group of targets (containers, elastic, splunk, graylog) to run "
        "(repeatable); `all` runs every registered target",
    )
    parser.add_argument(
        "--list", action="store_true", help="list the targets and whether each can run here"
    )
    parser.add_argument("--report", metavar="FILE", help="write the JSON report here")
    parser.add_argument(
        "--rules", type=int, default=6, help="rules of the main lifecycle (default 6, at least 5)"
    )
    parser.add_argument(
        "--bulk-rules",
        type=int,
        default=int(os.environ.get("E2E_BULK_RULES") or 0),
        help="rules of the bulk stress: created, read back, updated and deleted (default "
        "$E2E_BULK_RULES, else 10 more than max_changed_rules; the nightly runs 200)",
    )
    parser.add_argument(
        "--cycles",
        type=int,
        default=int(os.environ.get("E2E_CYCLES") or 3),
        help="how many times the `cycles` step repeats update, redeploy and drift "
        "(default $E2E_CYCLES, else 3; 0 skips it)",
    )
    parser.add_argument(
        "--step",
        action="append",
        default=[],
        help="run only this step and the steps it needs (repeatable; default every step)",
    )
    parser.add_argument(
        "--keep-workspace", action="store_true", help="keep each run's temporary workspace"
    )
    args = parser.parse_args(argv)

    registry = targets.registry()
    if args.list:
        for name, target in sorted(registry.items()):
            reason = target.prerequisites()
            print(
                f"{name}\t{'ready' if reason is None else 'skipped: ' + reason}"
                f"\t{','.join(targets.groups_of(target))}\t{target.description}"
            )
        return 0
    if not args.target:
        parser.error("name a target with --target (or --list)")
    names, unknown = targets.expand(args.target, registry)
    if unknown:
        parser.error(
            f"unknown target(s) or group(s) {', '.join(unknown)}; targets: "
            f"{', '.join(sorted(registry))}; groups: {', '.join(targets.groups(registry))}"
        )
    if not names:
        log(f"no target in {', '.join(args.target)}: nothing to run")
    if args.rules < 5:
        parser.error(
            "--rules must be at least 5: each step of the lifecycle needs a rule of its own"
        )

    required = os.environ.get("OPENTIDE_E2E_REQUIRED") == "1"
    exe, why = binary()
    bulk = max(args.bulk_rules or lifecycle.BULK_LIMIT + 10, args.rules)
    options = lifecycle.Options(
        rules=args.rules,
        bulk_rules=bulk,
        cycles=max(args.cycles, 0),
        only=tuple(args.step),
    )
    reports: list[dict[str, Any]] = []
    for name in dict.fromkeys(names):
        target = registry[name]
        if exe is None:
            reports.append({"target": name, "status": "skipped", "reason": why, "steps": []})
            log(f"[{name}] skipped: {why}")
            continue
        reports.append(run_target(target, exe, options, args.keep_workspace))

    failed = [r for r in reports if r["status"] == lifecycle.FAILED]
    skipped = [r for r in reports if r["status"] == "skipped"]
    document = {
        "schema": "opentide.platform-e2e::1",
        "started": datetime.datetime.now(datetime.UTC).isoformat(timespec="seconds"),
        "opentide_bin": exe,
        "required": required,
        "rules": args.rules,
        "bulk_rules": bulk,
        "cycles": options.cycles,
        "targets": reports,
        "summary": {
            "passed": sum(r["status"] == "passed" for r in reports),
            "failed": len(failed),
            "skipped": len(skipped),
            "known_failures": sum(
                step["status"] == lifecycle.KNOWN_FAILURE
                for r in reports
                for step in r.get("steps", [])
            ),
        },
    }
    if args.report:
        Path(args.report).write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")
        log(f"report written to {args.report}")
    for report in reports:
        print(
            f"{report['target']}: {report['status']}"
            + (f" ({report['reason']})" if report.get("reason") else "")
        )
        for step in report.get("steps", []):
            mark = {
                lifecycle.PASSED: "ok  ",
                lifecycle.FAILED: "FAIL",
                lifecycle.SKIPPED: "skip",
                lifecycle.KNOWN_FAILURE: "known",
                lifecycle.FIXED_KNOWN_FAILURE: "FIXED",
            }[step["status"]]
            tail = step["reason"] if step["status"] != lifecycle.PASSED else ""
            print(f"    {mark} {step['name']} {tail}".rstrip())
            for failure in step.get("failures", []):
                print(f"         - {_headline(failure)}")
    if failed or (required and skipped):
        return 1
    return 0


if __name__ == "__main__":
    with contextlib.suppress(BrokenPipeError):
        sys.exit(main())
