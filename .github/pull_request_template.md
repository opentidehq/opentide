## What and why

<!-- The user-visible problem or goal, and the approach. Link the issue. -->

## Verification

- [ ] A regression test fails without this change and passes with it (or: why none applies)
- [ ] `scripts/ci-local.sh --full` passes locally

## Checklist

- [ ] User-visible change: a changelog fragment, `changelog.d/<issue>-<slug>.<category>.md` (the engine's in `crates/changelog.d/`), with a bold lead ([`changelog.d/README.md`](../changelog.d/README.md), [`release-notes`](../.agents/skills/release-notes/SKILL.md)); `CHANGELOG.md` itself is not edited
- [ ] CLI / MCP / SDK surface change: `docs/` updated
- [ ] No new `# noqa` / `# ty: ignore` without a reason on the same line
- [ ] Checked against [`review-checklist`](../.agents/skills/review-checklist/SKILL.md)
- [ ] Rust: each new or changed function that decides something is proved, or says above it why not (`cargo xtask verify-scope --base origin/development` names the rest; [`verus`](../.agents/skills/verus/SKILL.md) section 1), and a second reader tested each new "no"
