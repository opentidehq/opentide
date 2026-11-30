# Changelog fragments for the language server

A change to the engine crates adds **one file here** instead of editing `crates/CHANGELOG.md`.
The rules are those of [`changelog.d/`](../../changelog.d/README.md): the name
`<slug>.<category>.md` (`2028-changelog-fragments.added.md`), the same categories, entries written
to the [`engine-release-notes`](../../.agents/skills/engine-release-notes/SKILL.md) skill, and the
same `scripts/build/changelog.py check` and `fold`.

This changelog groups each part's entries by crate, so a fragment starts with the crate's
heading (`#### `opentide-kql``, a crate the workspace publishes, or `#### Across crates`) and
holds its entries; one file may name several crates. The `upgrade` entries here are plain list
items (`- If you call …`), not numbered steps.

```markdown
#### `opentide-kql`
- **`analyze_query` takes a `QueryPosition`.** Pass `QueryPosition::Search` to check as before ([#1993](https://github.com/opentidehq/opentide/issues/1993)).
  - nested items are indented two spaces
```
