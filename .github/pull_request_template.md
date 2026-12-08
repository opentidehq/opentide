## What and why

<!-- The user-visible problem or goal, and the approach. Link the issue. -->

## Verification

- [ ] A regression test fails without this change and passes with it (or: why none applies)
- [ ] `scripts/ci-local.sh --full` passes locally
- [ ] Rust changed: `cargo mutants --in-diff: N caught, 0 missed` (or `not needed: <reason>`), the run on this diff ([`mutants`](../.agents/skills/mutants/SKILL.md) section 6; CI's `mutants-line` checks the line)

## Checklist

- [ ] User-visible change: a changelog fragment, `changelog.d/<issue>-<slug>.<category>.md` (the engine's in `crates/changelog.d/`), with a bold lead ([`changelog.d/README.md`](../changelog.d/README.md), [`release-notes`](../.agents/skills/release-notes/SKILL.md)); `CHANGELOG.md` itself is not edited
- [ ] CLI / MCP / SDK surface change: `docs/` updated
- [ ] No new `# noqa` / `# ty: ignore` without a reason on the same line
- [ ] Checked against [`review-checklist`](../.agents/skills/review-checklist/SKILL.md)
- [ ] Rust: each new or changed function that computes an offset, span, bound, count, ordering, routing decision or round trip checked against the five rules in [`verus`](../.agents/skills/verus/SKILL.md): in scope → proved, or its proof issue linked under #2587; out of scope → the rule it fails
