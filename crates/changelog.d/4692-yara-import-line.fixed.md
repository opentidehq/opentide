#### `opentide-yara`
- **Completion after an import on the same line** ([#4692](https://github.com/opentidehq/opentide/issues/4692)): `import "pe" rule a { condition: pe.` offers the members of `pe`, not the modules. Two imports on one line are both read, and one in a comment is not.
