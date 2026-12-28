---
name: steward
description: Drive an opentide pull request to mergeable — read each CI job's failure, reproduce it locally, fix and push, answer review threads, keep the changelog and docs in step, and know what never to do (skip tests, force-push shared branches, hand-edit uv.lock). Use when babysitting or autofixing a PR, when CI is red, or after review comments arrive.
---

# Steward — driving an opentide PR to green

Trunk is `development`. A PR is done when every check on its **current head** is green, it
merges cleanly into its base, and no review thread waits on you.

## CI jobs and how to reproduce each

| Check | What it runs | Reproduce locally |
|-------|--------------|-------------------|
| **Lint / Python, workflows, skills** | ruff check + format, ty, actionlint, `tests/test_ci`, the skills, the TextMate grammars | `scripts/ci-local.sh --quick`; `uv run pytest tests/test_ci -q --no-cov` |
| **Lint / Rust** (and its variants) | rustfmt, verusfmt, clippy, rustdoc, the shards' anchor, the licence scan; clippy for WebAssembly, Windows and macOS | `scripts/ci-local.sh --quick`; `scripts/ci/cross-check.sh` |
| **Tests / Rust (k/n)** | nextest and doctests of the affected crates; one shard also runs the layer and scope checks, `codegen --check` and the vocabulary drift | `cargo nextest run -p <crate>`; `scripts/ci-local.sh --full` |
| **Tests / Python** | the package and E2E suite on the wheel `Packages / Python wheel` built; the GitLab CI lint of the pipelines `setup` renders | `scripts/ci-local.sh --full` (installs the linters; offline it uses `.cache/gitlab-ci-linters` or `OPENTIDE_GITLAB_CI_LINTERS_MIRROR`, else skips the lint and says so) |
| **CLI Windows smoke** (nightly) | console launcher + promotion keeping CRLF on NTFS | no local equivalent; reason about it (below) |
| **CodeQL** | Python + Actions, `security-extended` | [`codeql`](../codeql/SKILL.md) |
| **Throughput (not required)** | `cargo xtask throughput --check`: no instruction count over 1% above `tests/bench/instructions.toml` on CI's runner (3% on another host), no allocator count over 2 calls and 0.1% above | a count over is a regression: recover it, or, when it is not yours, look for it on the base's last push. A count under is a notice, not a failure, but record the gain in the same PR: the nightly's drift check fails until it is recorded. For a gain, or a rise made on purpose: run `cargo xtask throughput --record` on an ubuntu-24.04 host with valgrind 3.22 (the file's environment line must not change), commit the file, and give the reason in the PR. Never edit the numbers by hand or loosen the band; [`THROUGHPUT.md`](../../../docs/engine/THROUGHPUT.md), "Record the budgets" |

Serial output is easier to read: `PYTEST_WORKERS=0 scripts/ci-local.sh`.

## Reading failures

- **Only on 3.11** — syntax or stdlib newer than 3.11, the floor (PEP 695 generics and
  `type X = ...`, `itertools.batched`, PEP 701 f-strings). The package supports `>=3.11`.
- **Only on Windows** — `\` paths, CRLF (`write_text` without `newline=`), case-insensitive
  names (`Objects` vs `objects`), console encoding.
- **Only under xdist** (the `python` job runs the E2E suite with workers) — run the file; then `PYTEST_WORKERS=0` on the single test. A
  test that passes serially and fails under xdist leaks global state (registry caches,
  `os.environ` flags such as `DEPLOYMENT_ERROR_RAISED`, cwd) — fix the leak, don't pin order.
- **Coverage gate** — the gate reads the 3.14 cell. Test the new lines, and only for one
  that cannot run give the reason ([the rule](../../../docs/internal/test-strength.md#coverage)).
- **Snapshot (syrupy) failures** — update with `--snapshot-update` only when the output
  change is the intended one, and say so in the commit body.
- **ty after a ty bump** — usually a rule rename; see [`uv`](../uv/SKILL.md) "Dependency upgrades".
- **Vocab drift gate** — bundled vocabulary is generated from `opentidehq/specifications`;
  fix it upstream and re-sync with `cargo xtask vocab sync`, never by hand.
- **Changelog fragments** (the docs job's `tests/test_docs/test_changelog_fragments.py`): `uv run
  python scripts/build/changelog.py check` names the file and line; the rules are in
  `changelog.d/README.md`.
- **Fails on `development` too** — not this PR's. Say so once on the PR with the failing
  check and link the fix if one exists; port the fix into this PR when it is small.

"Flake" is not a diagnosis. Re-run once only for an infrastructure death (checkout, install,
runner lost) and treat a second failure as real.

## Never

- Skip, `xfail`, quarantine or loosen a test to get green.
- `git push --no-verify`, empty commits or close/reopen to re-trigger CI.
- Force-push, rebase or amend a branch someone else is working on; merge the base in instead.
- Hand-edit `uv.lock`, generated schemas or bundled vocabulary.
- Bump the package version — releases are tags ([`release-management`](../release-management/SKILL.md)).

## Every push

1. `scripts/ci-local.sh --full` green (it is the pre-push hook; cloud sessions don't install it).
2. The diff passes [`review-checklist`](../review-checklist/SKILL.md), including a regression
   test that fails without the fix.
3. User-visible change → a changelog fragment in `changelog.d/` (`crates/changelog.d/` for the
   engine), never an edit of `CHANGELOG.md` ([`release-notes`](../release-notes/SKILL.md)); run
   `uv run python scripts/build/changelog.py check`; CLI/MCP/SDK surface change →
   `docs/` ([`docs-maintenance`](../docs-maintenance/SKILL.md)).
4. Conventional Commit subject (`fix(scope): …`), body explains the failure a user saw.

## Review threads

Implement small, local asks (renames, a missing test, a nit) and reply with the commit.
Larger design asks on someone else's PR: reply with a proposal and let the author decide.
Resolve threads you addressed. Bot findings are claims — trace a real input to the failure
before building anything for it, and say why when you decline.

## Merge state

A conflict with `development`: merge `origin/development` into the branch, regenerate
`uv.lock` with `uv lock` if it conflicts, re-run `scripts/ci-local.sh`, push. Stacked PRs
(base is another branch) merge in the order the stack comment shows.

A conflict in `CHANGELOG.md` or `crates/CHANGELOG.md` means the PR edited `## [Unreleased]`
directly: take the base's file, and move the PR's entries into fragments (`changelog.d/`,
`crates/changelog.d/`). Fragments never conflict, because each PR owns its file names. A
conflict in `codes::ALL` (`crates/opentide-core/src/lib.rs`) keeps both sides' lines, each in its
language's section; one in `docs/cli/diagnostics.md` or the `explain` list snapshot is regenerated
([`golden`](../golden/SKILL.md), "A new diagnostic code").

With the merge queue on (`.github/AGENTS.md`, "The merge queue"), a green, reviewed PR is queued
with **Merge when ready** and needs no update: the queue builds it on top of the PRs ahead and
runs `PR gate` there. A failed group comes back as a failed check on the PR; fix it as any red
check.

When several sessions feed one base, the steward's loop (update one PR at a time, merge,
message every owner the merge unblocks, close an issue the PR fully fixes) is in
[`orchestration`](../orchestration/SKILL.md).
