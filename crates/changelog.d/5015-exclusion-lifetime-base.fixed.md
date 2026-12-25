#### `opentide-lsp`
- **`exclusion_lifetime` checks only added or changed entries** ([#5015](https://github.com/opentidehq/opentide/issues/5015)). The server compares each `expires` with the merge base with the default branch and the head commit's date, and `opentide-lsp` does so too. With no base it is a warning on today's date.
