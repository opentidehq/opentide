---
name: issues
description: File, type and track issues in every opentidehq repository - the three issue types (Bug, Feature, Task) and which one applies, GitHub's own issue status (Draft, Backlog, Todo, In progress, In review, Done) and the moment each change is due, what a pull request does to the status and what it leaves to you, epics, and the REST commands. Use when filing an issue, starting, pausing or finishing work on one, opening or merging a pull request for one, or tidying the open issues.
---

# Issues: type and status

Every issue has a **type** and a **status**. Both are GitHub's own fields: not labels, and not a
column of a project board. Whoever works on an issue sets them, in the same step as the work that
changes them. Milestones, assignees and the claim comment are in
[`orchestration`](../orchestration/SKILL.md) section 9.

## 1. The type

Set it when you file the issue. The organisation has three:

| Type | For | Examples |
|------|-----|----------|
| **Bug** | Something we ship, or our CI, does the wrong thing | A wrong answer, a query read differently from the vendor, a fuzzing finding, a failed nightly, a spec that contradicts itself |
| **Feature** | Something new for users | A platform, a language, a lint, a command, a new file format |
| **Task** | All other work | Proofs, coverage, CI, docs, refactors, publishing, a mutation report, a bug in someone else's rules |

- Judge by the work, not by the labels: `type:feat` on a proof does not make it a Feature.
- An epic takes the type of what it delivers. There is no Epic type; the `epic` label says so.
- A vendor's form we refuse by mistake is a Bug. One we never claimed to support is a Feature.

## 2. The status

| Status | It is true when | Set it when |
|--------|-----------------|-------------|
| **Draft** | The issue itself is not settled: a decision or an RFC comes first | You file it |
| **Backlog** | Booked and not started, or blocked before it started. The default | You file it, or release it with nothing done |
| **Todo** | Next in line, and nothing blocks it | It is planned for the release being built |
| **In progress** | Someone works on it, a draft pull request is open for it, or part of it is merged. Paused work stays here | You claim it |
| **In review** | Nothing is left to write: every pull request left for it waits for review or merge. One that is a draft only because a release holds it counts | The last pull request is ready |
| **Done**, **Not planned**, **Duplicate** | The issue is closed | Closing sets it |

- **A merge moves an issue only through `Closes #N`**, which closes it as Done. After a pull request
  that says "Part of #N", set the status yourself.
- **Back to In progress** when a review asks for more than small changes.
- **An epic** is In progress from its first started sub-issue, and closes when all are closed.
- **A blocked issue has no status of its own.** It keeps the one it has; the claim comment and
  GitHub's "blocked by" say on what it waits.
- **The status and the claim comment agree.** Change both, or neither.

## 3. Commands

The names are exact, their case included. Issue statuses are a GitHub preview: where one cannot be
set, GitHub ignores it without an error, so read the answer.

```bash
R=repos/opentidehq/opentide; N=1234; SHOW='[.state, .type.name, .status.name] | join(" | ")'

# file one
gh api "$R/issues" -f title="…" -F body=@/tmp/body.md -F milestone=4 \
  -f type=Bug -f status=Todo --jq '"#\(.number) " + ('"$SHOW"')'
# move it
gh api -X PATCH "$R/issues/$N" -f status="In progress" --jq "$SHOW"
# close it, when no pull request does
gh api -X PATCH "$R/issues/$N" -f state=closed -f state_reason=completed --jq "$SHOW"   # or not_planned
# what has no type: must print nothing (a repository past 100 open issues and pull requests has more pages)
gh api "$R/issues?state=open&per_page=100&page=1" \
  --jq '.[] | select(.pull_request | not) | select(.type == null) | "#\(.number) \(.title)"'
```

**A status can open or close an issue**: Done, Not planned and Duplicate close it, and any other
status opens a closed one. Read the state before you change many at once.

The issues that CI files get their type with their milestone, in `book_issues` of
`scripts/ci/run_report.py`.
