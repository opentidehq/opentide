"""Merge the reports of the nightly platform end-to-end jobs into one summary.

    python3 -I scripts/platform_e2e/report.py --reports DIR [--needs needs.json]
        [--markdown summary.md] [--github-output "$GITHUB_OUTPUT"]

``DIR`` holds the ``opentide.platform-e2e::1`` documents ``run.py --report`` wrote (any depth;
other JSON files are ignored). ``needs.json`` is GitHub's ``toJSON(needs)`` of the report job: each
job's ``result``, which is how a job that left no report (Falco's, or one that crashed before it
wrote one) still shows. The Markdown is the body of the tracking issue and the step summary.

Prints ``failing=true|false`` (and writes it to ``--github-output``): ``true`` when a target
failed, a listed known failure passed (its entry is stale), or a job failed or was cancelled.
Skipped targets (a real tenant whose secrets are not set) and known failures do not make it true.
Stdlib only.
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


def main(argv: list[str] | None = None) -> int:
    """The command line."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--needs", type=Path, help="toJSON(needs) of the report job")
    parser.add_argument("--markdown", type=Path, help="write the summary here")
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
        args.markdown.write_text(text, encoding="utf-8")
    sys.stdout.write(text)
    failing = "true" if problems else "false"
    print(f"failing={failing}")
    if args.github_output:
        with args.github_output.open("a", encoding="utf-8") as handle:
            handle.write(f"failing={failing}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
