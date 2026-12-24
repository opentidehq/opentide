"""Take a change of opentidehq/specifications into opentide: one pull request, kept current.

The job of specifications.yml, which a merge on the specifications' `main` starts. In a
checkout of `development`, with the specifications' `main` beside it, it runs
`cargo xtask vocab sync` (the bundled vocabularies and schema pins, and the lockfile that
records the commit CI compares with) and `cargo xtask spec-fields` (the platform models
against the specs).

- Something differs: the branch ``chore/specifications`` takes the synced files, and its pull
  request lists the specifications' commits and the field descriptions left to change. CI on it
  says what else the change needs (a snapshot, a model).
- Nothing differs: the pull request is closed, if one is open. A sync made by hand made it old.
- Someone pushed to the branch: it is theirs to finish, so only the description changes.

It never merges, and compares the whole state each time, so a start that was lost is made up
for by the next one.

Usage: ``python3 scripts/ci/specifications_sync.py --specifications DIR --xtask PATH``, with
``GH_TOKEN`` for gh and git (`contents: write`, `pull-requests: write`).

The standard library only.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

SOURCE = "opentidehq/specifications"
BASE = "development"
BRANCH = "chore/specifications"
LOCK = Path("data/specifications.lock.json")
#: What a sync writes, but for the lockfile, which names a new commit every time.
BUNDLE = ("src/opentide/data/vocabulary", "src/opentide/data/pins")
#: What opentide reads of the specifications.
READ = ("vocabularies", "schemas/pins", "specs/platforms")
BOT = ("github-actions[bot]", "41898282+github-actions[bot]@users.noreply.github.com")
#: The commits listed, and the characters of `spec-fields` quoted: a description has a limit.
COMMITS, QUOTED = 50, 20_000


def run(*args: str, cwd: Path | None = None) -> str:
    """Run a command that must pass, and return its standard output."""
    return subprocess.run(args, check=True, stdout=subprocess.PIPE, text=True, cwd=cwd).stdout


def fields_that_differ(xtask: Path) -> str:
    """What `spec-fields` reports, or nothing. It exits 2 when it could not compare."""
    done = subprocess.run([str(xtask), "spec-fields"], check=False, capture_output=True, text=True)
    print(done.stdout + done.stderr)
    if done.returncode not in (0, 1):
        raise SystemExit(f"xtask spec-fields could not compare (exit {done.returncode})")
    return (done.stdout + done.stderr).strip() if done.returncode else ""


def commits_since(specifications: Path, recorded: str) -> list[str]:
    """The commits on what opentide reads since the recorded one, their pull requests linked."""
    subjects = run(
        "git", "log", "--first-parent", "--format=%s (%h)", f"{recorded}..HEAD", "--", *READ,
        cwd=specifications,
    ).splitlines()  # fmt: skip
    # `#12` alone would link to opentide's issue 12.
    return [re.sub(r"(?<![\w/])#(\d+)", rf"{SOURCE}#\1", subject) for subject in subjects]


def describe(at: str, commits: Sequence[str], fields: str) -> str:
    lines = [
        f"opentide takes what changed on [{SOURCE}](https://github.com/{SOURCE})' `main`, "
        f"up to {at}: `cargo xtask vocab sync`.",
        "",
        *(f"- {commit}" for commit in commits[:COMMITS]),
    ]
    if len(commits) > COMMITS:
        lines.append(f"- and {len(commits) - COMMITS} more")
    if fields:
        lines += [
            "",
            "**Left to do:** change these field descriptions in the models, on this branch. "
            "`cargo xtask spec-fields` says:",
            "",
            "```",
            fields[-QUOTED:],
            "```",
        ]
    lines += [
        "",
        "The next merge there updates this pull request, until someone else pushes to its branch.",
    ]
    return "\n".join(lines) + "\n"


def someone_pushed() -> bool:
    """Whether the branch of the open pull request holds a commit that is not this job's."""
    run("git", "fetch", "--quiet", "origin", f"+{BRANCH}:refs/remotes/origin/{BRANCH}")
    authors = run("git", "log", "--format=%ae", f"HEAD..origin/{BRANCH}").splitlines()
    return any(author != BOT[1] for author in authors)


def push(title: str, *, exists: bool) -> None:
    """Commit the synced files on the branch, over what this job left there."""
    name, email = BOT
    run("git", "checkout", "--quiet", "-B", BRANCH)
    run("git", "add", "--", *BUNDLE, str(LOCK))
    run(
        "git", "-c", f"user.name={name}", "-c", f"user.email={email}",
        "commit", "--quiet", "-m", title,
    )  # fmt: skip
    # Read a moment ago: a push made since then is refused, not lost. A branch no open pull
    # request has is what a closed one left behind.
    lease = f"--force-with-lease={BRANCH}:origin/{BRANCH}" if exists else "--force"
    run("git", "push", "--quiet", lease, "origin", BRANCH)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--specifications", type=Path, required=True, help="their main")
    parser.add_argument("--xtask", type=Path, required=True, help="the built xtask")
    args = parser.parse_args(argv)

    recorded = json.loads(LOCK.read_text(encoding="utf-8"))["specifications_git_sha"]
    print(run(str(args.xtask), "vocab", "sync"))
    fields = fields_that_differ(args.xtask)
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    at = lock.get("specifications_tag") or lock["specifications_git_sha"][:12]

    listed = run("gh", "pr", "list", "--head", BRANCH, "--state", "open", "--json", "number")
    number = next((str(pull["number"]) for pull in json.loads(listed)), None)
    if not fields and not run("git", "status", "--porcelain", "--", *BUNDLE):
        print(f"development has what the specifications say at {at}")
        if number is not None:
            comment = f"`{BASE}` has what the specifications say at {at}."
            run("gh", "pr", "close", number, "--comment", comment)
        return 0

    title = f"chore(specs): take the specifications at {at}"
    body = describe(at, commits_since(args.specifications, recorded), fields)
    if number is not None and someone_pushed():
        print(f"::notice::someone pushed to {BRANCH}: only the description changes")
    else:
        push(title, exists=number is not None)
    if number is None:
        run(
            "gh", "pr", "create", "--base", BASE, "--head", BRANCH,
            "--title", title, "--body", body,
        )  # fmt: skip
    else:
        run("gh", "pr", "edit", number, "--title", title, "--body", body)
    return 0


if __name__ == "__main__":
    sys.exit(main())
