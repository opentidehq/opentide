# Changelog fragments

A change with something users see adds **one file here** instead of editing `CHANGELOG.md`.
Every pull request used to add its entry at the same spot of that file, so each merge made every
other open pull request conflict (#2028). Two fragments never share a name, so they never conflict.
The release's notes pull request folds them into `## [Unreleased]` and deletes them.

## The file

`changelog.d/<slug>.<category>.md`

- **`<slug>`**: lower-case words and hyphens, led by the issue number: `2028-changelog-fragments`.
  A change in two parts takes two files with the same slug.
- **`<category>`**: the part of the version the entry goes in: `upgrade`, `breaking`, `added`,
  `changed`, `deprecated`, `removed`, `fixed` or `security`
  ([`release-notes`](../.agents/skills/release-notes/SKILL.md) says what goes in each).
- **The text** is what the changelog will hold, written to the same skill: list items that start
  with a bold lead, nested items indented two spaces (three under a numbered `upgrade` step),
  no blank lines, one newline at the end.
  `upgrade` steps are numbered (`1. If you …`); fold counts them again after the steps already
  there.

```markdown
- **`opentide validate` checks Datadog rules** ([#1920](https://github.com/opentidehq/opentide/issues/1920)). Each rule is checked against Datadog's documented limits before it deploys.
  - `datadog_duration`: a duration Datadog refuses
```

A `breaking` fragment on a change to the facade's public API goes with the `semver-breaking`
label on the pull request (`.github/AGENTS.md`): the label lets the semver jobs pass, the fragment
tells users.

The language server's notes (`crates/CHANGELOG.md`) take theirs in
[`crates/changelog.d/`](../crates/changelog.d/README.md).

## Check and fold

```bash
uv run python scripts/build/changelog.py check   # every fragment is well formed (CI runs it)
uv run python scripts/build/changelog.py fold    # the release's notes PR: into ## [Unreleased]
```

`fold` adds each fragment's entries to the end of its part, in the parts' fixed order and in file
name order, and deletes the file. `scripts/build/release.py check` refuses a release while a
fragment is left. Entries already written under `## [Unreleased]` stay where they are.
