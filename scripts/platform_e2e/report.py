"""Merge the reports of the nightly platform end-to-end jobs into one summary.

    python3 -I scripts/platform_e2e/report.py --reports DIR [--needs needs.json]
        [--markdown issue.md] [--summary summary.md] [--github-output "$GITHUB_OUTPUT"]

``DIR`` holds the ``opentide.platform-e2e::1`` documents ``run.py --report`` wrote (any depth;
other JSON files are ignored). ``needs.json`` is GitHub's ``toJSON(needs)`` of the report job: each
job's ``result``, which is how a job that crashed before it wrote a report still shows.

Two Markdown documents: ``--markdown`` is the body of the tracking issue (one table of targets
and what fails, within GitHub's 65,536 characters) and ``--summary`` the step summary: the same,
then for each target every step with its seconds, the slowest steps, the volume timings of the
bulk and the cycles, and the product versions. A job's own summary is ``--reports`` of its
report alone with ``--summary "$GITHUB_STEP_SUMMARY"``.

The planned targets are the ``plan`` job's ``containers`` output in ``needs.json`` (plan.py's
matrix). A planned target without a readable report is a problem, and so is having no report
at all.

Prints ``failing=true|false`` (and writes it to ``--github-output``): ``true`` when a target
failed or left no readable report, a listed known failure passed (its entry is stale), or a job
failed or was cancelled. Skipped targets and known failures do not make it true. Stdlib only.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

SCHEMA = "opentide.platform-e2e::1"
#: A job result that is not a failure.
FINE = {"success", "skipped"}


def load_reports(directory: Path) -> list[dict[str, Any]]:
    """Every target report under *directory*, tagged with the file it came from."""
    targets: list[dict[str, Any]] = []
    for path in sorted(directory.rglob("*.json")):
        try:
            document = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(document, dict) or document.get("schema") != SCHEMA:
            continue
        for target in document.get("targets", []):
            targets.append({**target, "_file": path.name})
    return targets


def headline(failure: str) -> str:
    """One line of a failed check: its first line, or an exception's last."""
    lines = [line for line in failure.splitlines() if line.strip()]
    if lines and lines[0].startswith("exception:"):
        return "exception: " + lines[-1].strip()[:200]
    return (lines[0] if lines else failure)[:240]


def planned_targets(needs: dict[str, Any]) -> tuple[list[str], list[str]]:
    """The targets the ``plan`` job of *needs* planned, and what is wrong with its list."""
    plan = needs.get("plan")
    if plan is None:
        return [], []
    try:
        names = [row["target"] for row in json.loads(plan["outputs"]["containers"])]
    except (KeyError, TypeError, ValueError):
        return [], ["the plan left no readable list of targets"]
    return names, [] if names else ["the plan named no target"]


def missing_reports(targets: list[dict[str, Any]], needs: dict[str, Any]) -> list[str]:
    """What should have reported and did not, as problem lines."""
    planned, problems = planned_targets(needs)
    reported = {target["target"] for target in targets}
    problems += [f"`{name}` was planned and left no readable report" for name in planned
                 if name not in reported]  # fmt: skip
    if not targets:
        problems.append("no report from any target: nothing was checked")
    return problems


def analyse(
    targets: list[dict[str, Any]], needs: dict[str, Any]
) -> tuple[list[str], list[str], list[str]]:
    """The problems (what fails the night), the known failures and the skipped targets, as lines."""
    problems: list[str] = []
    known: list[str] = []
    skipped: list[str] = []
    for target in targets:
        name = target["target"]
        if target["status"] == "skipped":
            skipped.append(f"`{name}`: {target.get('reason', '')}")
            continue
        if target.get("error"):
            problems.append(f"`{name}` could not run: `{headline(target['error'])}`")
        elif not target.get("steps"):
            problems.append(f"`{name}` reported no step: nothing was checked")
        for step in target.get("steps", []):
            status = step["status"]
            if status == "failed":
                first = headline(step["failures"][0]) if step.get("failures") else ""
                more = len(step.get("failures", [])) - 1
                problems.append(
                    f"`{name}` step `{step['name']}` failed: {first}"
                    + (f" (and {more} more)" if more > 0 else "")
                )
            elif status == "fixed_known_failure":
                problems.append(f"`{name}` step `{step['name']}`: {step['reason']}")
            elif status == "known_failure":
                known.append(f"`{name}` step `{step['name']}`: {step['reason']}")
    problems += missing_reports(targets, needs)
    for job, result in sorted(needs.items()):
        state = result.get("result") if isinstance(result, dict) else str(result)
        if state not in FINE:
            problems.append(f"job `{job}` finished `{state}`")
    return problems, known, skipped


def render(
    targets: list[dict[str, Any]],
    problems: list[str],
    known: list[str],
    skipped: list[str],
    context: str,
) -> str:
    """The Markdown summary."""
    out = [f"Nightly platform end-to-end: {'FAILING' if problems else 'passing'}", ""]
    if context:
        out += [context, ""]
    out += ["| Target | Result | Steps | Seconds |", "|---|---|---|---|"]
    for target in sorted(targets, key=lambda t: t["target"]):
        counts = target.get("summary") or {}
        steps = ", ".join(f"{count} {status}" for status, count in sorted(counts.items()))
        out.append(
            f"| `{target['target']}` | {target['status']} | {steps or '-'} "
            f"| {target.get('seconds', '-')} |"
        )
    for title, lines in (
        ("Failing", problems),
        ("Known failures (a product defect found by this tier)", known),
        ("Skipped targets", skipped),
    ):
        if lines:
            out += ["", f"### {title}", ""] + [f"- {line}" for line in lines]
    return "\n".join(out) + "\n"


#: The issue's body is cut here, well inside GitHub's limit of 65,536 characters.
ISSUE_LIMIT = 60000


def cell(text: object) -> str:
    """*text* as a Markdown table cell."""
    return str(text).replace("|", "\\|").replace("\n", " ")


def seconds(value: object) -> str:
    """Seconds for a table: ``12.3``, or ``-`` where there is none."""
    return f"{float(value):.1f}" if isinstance(value, int | float) else "-"


def step_table(target: dict[str, Any]) -> list[str]:
    """The target's steps: status, seconds, checks and commands, the failures under the table."""
    rows = ["| Step | Result | Seconds | Checks | Commands |", "|---|---|--:|--:|--:|"]
    for step in target.get("steps", []):
        reason = step.get("reason") or ""
        status = step["status"] + (
            f" ({cell(reason[:60])})" if reason and step["status"] == "skipped" else ""
        )
        rows.append(
            f"| `{step['name']}` | {status} | {seconds(step.get('seconds'))} "
            f"| {step.get('checks', 0)} | {len(step.get('commands', []))} |"
        )
    return rows


def slowest(target: dict[str, Any], limit: int = 5) -> list[str]:
    """The *limit* slowest steps of *target*, as ``name seconds`` pairs."""
    steps = [s for s in target.get("steps", []) if isinstance(s.get("seconds"), int | float)]
    steps.sort(key=lambda s: s["seconds"], reverse=True)
    return [f"`{s['name']}` {seconds(s['seconds'])} s" for s in steps[:limit]]


def timing_rows(target: dict[str, Any]) -> list[str]:
    """The volume timings the steps recorded (``details.timings``), as table rows."""
    rows: list[str] = []
    for step in target.get("steps", []):
        timings = (step.get("details") or {}).get("timings") or {}
        for label, fact in timings.items():
            took = fact.get("seconds")
            count = fact.get("rules")
            rate = f"{count / took:.1f}" if count and took else "-"
            rows.append(
                f"| `{step['name']}` | {cell(label)} | {seconds(took)} | {count or '-'} | {rate} |"
            )
    return (
        ["| Step | Phase | Seconds | Rules | Rules/s |", "|---|---|--:|--:|--:|", *rows]
        if rows
        else []
    )


def render_summary(
    targets: list[dict[str, Any]],
    problems: list[str],
    known: list[str],
    skipped: list[str],
    context: str,
) -> str:
    """The step summary: :func:`render`, then each target's steps, timings and notes."""
    out = [render(targets, problems, known, skipped, context).rstrip("\n")]
    for target in sorted(targets, key=lambda t: t["target"]):
        if not target.get("steps"):
            continue
        out += ["", f"## `{target['target']}`", ""]
        notes = target.get("notes") or {}
        if notes:
            out += [", ".join(f"{k}: `{cell(v)}`" for k, v in notes.items() if v), ""]
        if target.get("seconds") is not None:
            out += [
                f"{seconds(target.get('seconds'))} s in all. Slowest: "
                + ", ".join(slowest(target)),
                "",
            ]
        out += step_table(target)
        timings = timing_rows(target)
        if timings:
            out += ["", "Volume and repetition:", "", *timings]
        for step in target["steps"]:
            if step["status"] in ("failed", "known_failure", "fixed_known_failure"):
                out += [
                    "",
                    f"<details><summary><code>{step['name']}</code> {step['status']}</summary>",
                    "",
                ]
                out += [f"- {cell(headline(f))}" for f in step.get("failures", [])[:12]]
                out += ["", "</details>"]
    return "\n".join(out) + "\n"


def fit(text: str, limit: int = ISSUE_LIMIT) -> str:
    """*text* cut to *limit* characters, with a line saying so."""
    if len(text) <= limit:
        return text
    return text[:limit].rsplit("\n", 1)[0] + "\n\n_The rest is in the run's summary._\n"


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--needs", type=Path, help="toJSON(needs) of the report job")
    parser.add_argument("--markdown", type=Path, help="write the issue's body here")
    parser.add_argument("--summary", type=Path, help="write the full step summary here")
    parser.add_argument("--context", default="", help="a line for the top of the summary")
    parser.add_argument("--github-output", type=Path, help="append failing=<bool> here")
    args = parser.parse_args(argv)
    targets = load_reports(args.reports) if args.reports.is_dir() else []
    needs: dict[str, Any] = {}
    if args.needs:
        needs = json.loads(args.needs.read_text(encoding="utf-8"))
    problems, known, skipped = analyse(targets, needs)
    text = render(targets, problems, known, skipped, args.context)
    if args.markdown:
        args.markdown.write_text(fit(text), encoding="utf-8")
    full = render_summary(targets, problems, known, skipped, args.context)
    if args.summary:
        with args.summary.open("a", encoding="utf-8") as handle:
            handle.write(full)
    sys.stdout.write(full)
    failing = "true" if problems else "false"
    print(f"failing={failing}")
    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as handle:
            handle.write(f"failing={failing}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
