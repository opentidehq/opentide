#### `opentide-s1ql`
- **A `$` on its own in an S1QL query is reported as one** ([#4656](https://github.com/opentidehq/opentide/issues/4656)). `$name` in a rule body, or a `$` apart from its name, was reported as a regex shorthand `$"…"` that is never closed.
- **A `\` at the end of an S1QL query is no longer reported as a string that is never closed** ([#4656](https://github.com/opentidehq/opentide/issues/4656)). It is reported as a backslash with nothing to escape.
