---
name: orchestration
description: Run several agent sessions on opentide at once without making them wait on each other - branches per PR rather than per session, the merge steward's loop (update, merge, notify the owner), changelog fragments, review tiers chosen by what a change touches, environment prerequisites set up front, how blocked sessions surface, when to re-plan, briefs that carry their precedent, and claiming an issue before working on it. Use when picking up an issue, when starting, steering or reviewing multi-session work, or when work feels sequential.
---

# Orchestration - parallel sessions, one quality bar

The quality bar does not change with the number of sessions: every fix still has a regression
test that fails without it ([`review-checklist`](../review-checklist/SKILL.md)); an engine change
still proves its output unchanged with a differential, or, when it means to change output, shows
the reviewed snapshot changes; performance work still brings its numbers. What this skill removes
is the waiting **between** those steps: sessions idle on merges they were not told about, fixes
queued behind each other on one branch, every queued PR conflicting on a shared file (the changelog, once; now fragments).

## 1. Branches belong to PRs, not to sessions

- A session may open as many branches as it has independent PRs: `<type>/<slug>` per PR, each cut
  from the current base. Never give a worker a single fixed push branch: its independent fixes
  then queue behind each other's CI and review.
- Stack only when the second PR needs the first's code; otherwise branch both from the base.
- Prepare the next PR locally while the current one is in CI or review.

## 2. The merge steward's loop

One session merges; owners never wait on it silently.

1. Take PRs in priority order: blockers of other PRs first, then the oldest green and reviewed PR.
   **With the merge queue on** (`.github/AGENTS.md`, "The merge queue"), queue each with **Merge
   when ready** in that order and skip step 2: the queue builds every PR on top of those ahead of
   it and runs `PR gate` there, so none is updated by hand. Steps 4 to 6 still apply.
2. When a green, reviewed PR's only gap is newer base commits with no conflict, update it with
   GitHub's "Update branch" **merge** option (never "Update with rebase", which force-pushes),
   and only when the owner's session is idle or has said it is not pushing. Tell the owner to
   `git pull` before their next push. Update one PR at a time; updating every PR after
   each merge only wastes gate runs.
3. Merge with the base's method: the repository's setting on `development`. Pin the head SHA so a late push is never merged unreviewed.
4. **After every merge, message the owner of every PR or branch waiting on it**: "merged #N
   (sha); you're unblocked". An owner never discovers a merge by polling.
5. A conflict or a red gate after an update goes back to the owner with the failing check.
6. "Closes #N" does not fire on a non-default base (a stacked PR's branch, a `train/*`). Close an
   issue by hand only when the merged PR's body says it fixes the issue in full: reason
   "completed", and a comment naming the PR, its merge commit and the base. A partial fix gets a
   progress comment and the issue stays open.

## 3. Changelog fragments

[`release-notes`](../release-notes/SKILL.md) decides what gets an entry: refactors get none. A PR
with a user-visible change adds its entry as a **fragment**, one file named for the change:
`changelog.d/<issue>-<slug>.<category>.md`, and `crates/changelog.d/…` for the engine's notes
([`changelog.d/README.md`](../../../changelog.d/README.md)). Two PRs never edit the same file, so
the changelog never conflicts, in whatever order they merge, and no PR is updated for it. The
release's notes PR folds the fragments into `## [Unreleased]` in the fixed order of the parts and
deletes them ([`release-management`](../release-management/SKILL.md), Step 1;
`scripts/build/changelog.py fold`), and the release guard refuses a release with fragments left.

- Brief every worker: "changelog: a fragment, never `CHANGELOG.md`". A PR that edits
  `## [Unreleased]` by hand is a review finding, and is what conflicts.
- A series that should read as **one** entry (a run of performance PRs, say) still defers: a
  tracking issue lists the series, each PR body says "changelog: deferred to #<issue>" and adds no
  fragment, and that issue is a sub-issue of the release's tracking issue, so the release cannot
  close before the consolidated PR (one fragment, written to `release-notes`) has merged.
- Fixes and features that change user-visible behaviour keep their own fragment in their own PR.

## 4. Review chosen by what a change touches

Self-review is the exception, for prose only; when in doubt, take the independent review.

| Change | Review |
|---|---|
| Only prose: `docs/` pages, skills other than this one, the steward skill and `review-checklist`, and code comments | The author's own adversarial pass against [`review-checklist`](../review-checklist/SKILL.md), noted in the PR body |
| Everything else, whatever its size: any code, test, fixture, snapshot, corpus, catalog, budget, ledger or oracle exception; the workspace and tool configuration (`Cargo.toml`, `Cargo.lock`, `clippy.toml`, `rustfmt.toml`, `pyproject.toml`, `.config/`); `.github/` and `scripts/`; the CLI, MCP or SDK surface; a change to this skill, the steward skill or `review-checklist` | An independent adversarial review, posted on the PR, before merge |
| Performance work | Row 2 plus the numbers: instructions and allocations from `cargo xtask throughput`, wall time at one thread and at the default thread count, a work-count test that fails on the old path, and a byte-identical differential against the base commit |

Run the review while CI runs, not after it.

## 5. Environment before work

Set these up before the first session starts, not when a session hits them:

- **Vendor oracles:** what [`scripts/engine/oracles/README.md`](../../../scripts/engine/oracles/README.md)
  lists for the languages in scope (.NET for Kusto.Language, Java and Maven for Elasticsearch's
  parser, Docker for the live servers).
- **Network:** the hosts the work needs on the environment's allow list, such as
  learn.microsoft.com and www.elastic.co for the vendors' references, and the package
  registries the toolchains fetch from.
- **Disk:** one Cargo target pool per worktree ("Parallel agents" in [`AGENTS.md`](../../../AGENTS.md)),
  sized to the disk; delete pools a finished worktree left.
- **Push permissions:** each session may push its own `<type>/*` branches without a prompt, and
  never `development`. The user sets these; an agent never changes its own
  permission settings.

## 6. Blocked is a message, never a prompt

- A worker that needs a decision messages the orchestrator with the question, the options and its
  recommendation, then continues with whatever does not depend on the answer. It never waits on an
  interactive question nobody is watching.
- The orchestrator answers promptly (by default within its next turn) and decides what it can;
  only decisions that are the user's (product scope, outward actions, publishing) go to the user.
- Workers that share files may agree ownership directly. The owner of the file records the
  agreement in its PR body and tells the orchestrator; a disagreement goes to the orchestrator.
- A session silent with work left (by default for an hour) gets a check, which reads its status
  rather than waiting for the next scheduled round.

## 7. Re-plan when scope grows

Profiling and oracles find real problems, and fixing them before a release is right. When a
finding adds more than two PRs, re-plan instead of queueing them behind one session: split by file
ownership across free sessions, and say what moves the finish line.

## 8. A brief carries its precedent

A worker meets the bar it is shown. A brief that states only what to change gets a change that is
correct and thin. RFC 0021 (Microsoft Defender) was merged in opentidehq/specifications#102 with
its decisions right, and the owner then judged it too thin: it had no complete YAML example and
no field-by-field table of block keys to Graph properties, which the closest platform RFCs carry
(opentidehq/specifications `rfcs/0016-bitdefender-gravityzone-platform.md`, `rfcs/0017-graylog-platform.md`,
`rfcs/0007-elastic-security-platform.md`). The brief had named no precedent, and the review checked only that CI was
green.

- **Name the precedent.** Every brief for a spec, RFC, platform, connector, docs page or skill names
  the two or three closest existing ones by repository and path ("as detailed as
  opentidehq/specifications `rfcs/0017-graylog-platform.md`"), and says to match their sections
  and depth, not only their format. Precedents are uneven (Sysdig's 0014 and Exabeam's 0018 have no
  YAML block); pick the fullest.
- **State the artefacts, not only the decisions.** The target for a platform RFC or spec is what
  the best precedents carry together: the complete and the minimal YAML block, a field table
  (type, required, default, allowed values, the vendor property), the request the connector sends
  for the complete example, the deploy lifecycle per status, the validation codes with examples,
  the upgrade path, alternatives and risks. This list wins over a thinner precedent. Other kinds of
  work list their artefacts the same way.
- **Review against the precedent.** Before merging, put the result beside the precedents the brief
  named: a section they have that applies to this work, and the result lacks, is a finding however
  correct the rest is. CI checks a document's form, not its depth. The comparison is part of
  whichever review section 4 assigns; for work in another repository, part of that repository's
  review.
- **A brief for Rust code states the tests' bar.** "Write the tests to kill mutants: assert exact
  results, take every arm and boundary" ([`mutants`](../mutants/SKILL.md) section 6), with the
  seven habits named, and for a fuzz
  generator `choose!` and its census (habit 6). Workers given only "fix X with a regression test"
  wrote tests that ran the code without checking it: the four pull requests behind #3240 to #3243
  (2026-12-08) had weak tests, and the nightly filed 23 survivors in them the next day. No
  worker runs mutants or fuzzing for its pull request: both are the nightly's (2026-12-12), and
  a session that shards a mutants run across workers holds every merge behind it.
- **Use the repository's own guide.** For opentidehq/specifications that is its `AGENTS.md`, which
  first decides between a spec update (the default: every correction, breaking or not) and an RFC (a
  change that extends the framework); for an RFC, also `.agents/skills/publish-rfc/SKILL.md` and
  `rfcs/0000-template.md`. The brief points to them and never asks for an RFC for a fix. A
  gap found in review goes back into that guide through an issue or PR on that repository, which
  the orchestrator decides on (section 6), not the worker on its own.

## 9. Claim an issue before working on it

Every session posts from the same GitHub account, so nothing on an issue shows that it is taken
unless its owner says so. **Assigned means taken; the claim comment says by whom.** On 2026-12-23,
sessions held 32 of the 47 open issues, and none had an assignee.

- **Pick** only from the open issues with no assignee (the first command below), and read the
  issue's comments first: they say when it waits on a decision or on another PR. Pick a sub-issue,
  not an epic: claiming an epic claims its coordination only, and its unassigned sub-issues stay free.
- **Claim** before the first edit: assign the issue, then post one comment with the state, the
  owning session's title and link, and the PR once there is one. An issue split between sessions
  names each part's owner.
- **Book** every issue on the milestone of the release that will ship it, when you file it and again
  when you claim it: no open issue is without one, and a closed one keeps the release that shipped
  it. A bug goes on the next release unless its fix is too large or too risky for it; a feature goes
  on the release that has room for it, never on one whose scope is closed. An epic is on the release
  of its last sub-issue. When none fits, take the most sensible one and say so in the issue. Move
  the issue when its fix moves. The line `Scope: locked` in a milestone's description closes a
  release: the nightly then books its survivors and other findings on the release after it
  (`scripts/ci/run_report.py`). Other repositories: the specifications' milestones are named for the
  opentide release that implements them (`opentide 2.0.0`), the rest use their own versions.
- **Type and status** are fields of the issue, set as you file, claim and finish it:
  [`issues`](../issues/SKILL.md).
- **Check** after claiming. Assigning is not a lock: if another session holds an older **live**
  claim (not "Released") on the same work, that session keeps it. Delete your comment and leave the
  assignee, which is the same account for both.
- **Queue out loud.** An orchestrator claims the issues it holds for its sessions when it plans
  them, as "Queued", with what each waits on, and leaves the rest unassigned. The session it briefs
  takes over by editing that comment to name itself; it posts no second claim. An issue the user or
  your orchestrator gives you is yours to start even though it is assigned.
- **Keep it true.** Edit the claim comment when the PR opens or the state changes; progress
  comments (section 2, step 6) are separate. States: "In progress", "Queued", "Blocked" (and on
  what), "Merged, waiting to be closed", "Released".
- **Release** what you stop working on: change the state to "Released", say what is done and what is
  left, and remove the assignee. A blocked issue stays assigned only while its owner means to
  resume it.
- **Close a scheduled run's issue when its round is handled.** A "Nightly CI failure" or a "Mutation
  testing report" closes once every failure or survivor it names has its merged fix or its answer.
  Never keep one open to see whether the next night is green: a new failure opens a new issue. What
  is left over gets an issue of its own.
- **A claim that looks dead** (its session is archived or silent, and its PR closed or missing) goes
  to the orchestrator, or to the user when there is none. They check the session and the PR, then
  release or reassign it. A worker never takes it over on its own.

```bash
R=repos/opentidehq/opentide; ME=$(gh api user --jq .login)
gh api "$R/issues?state=open&assignee=none&per_page=100" \
  --jq '.[] | select(.pull_request | not) | "#\(.number) \(.title)"'
gh api "$R/milestones" --jq '.[] | "\(.number) \(.title)"'               # the open releases
gh api "$R/issues?state=open&milestone=none&per_page=100" \
  --jq '.[] | select(.pull_request | not) | "#\(.number) \(.title)"'       # must print nothing

N=1234                 # the issue
CLAIM=/tmp/claim-$N.md # outside the repository, so that it is never committed
gh api -X PATCH "$R/issues/$N" -F milestone=4                            # a milestone's number
gh api "$R/issues/$N/assignees" -f "assignees[]=$ME"
ID=$(gh api "$R/issues/$N/comments" -F body=@"$CLAIM" --jq .id)          # claim; keep the id

gh api -X PATCH "$R/issues/comments/$ID" -F body=@"$CLAIM"               # update
gh api -X DELETE "$R/issues/comments/$ID"                                # yield to an older claim
gh api -X DELETE "$R/issues/$N/assignees" -f "assignees[]=$ME"           # release, after the update
```

```markdown
**In progress.** Owner: agent session [<session title>](<session link>).

PR #<number>, or what comes first while there is none.
```

## Anti-patterns

- One push branch per session, so a session's independent fixes go up one after another.
- Owners idle after the PR they waited on has merged.
- A PR that edits `CHANGELOG.md` directly, so that every queued PR conflicts on it after each merge.
- A full independent review on a docs fix while CI also waits; or, the other way, a small parser
  fix merged on the author's review alone.
- Relaying vendor-oracle runs through another session because a container lacks a toolchain.
- A worker blocked on an interactive question in a session nobody is watching.
- A brief that lists the decisions but no precedent, and a review that checks only that CI is green:
  the result is correct and thinner than everything before it.
- A brief for Rust code that does not ask for the mutants run, and a review that takes the counts
  line on trust.
- An issue filed or worked on without a milestone, so that nobody can tell which release has its fix.
- An issue worked on with no assignee and no claim comment, so that the next session starts it again.
