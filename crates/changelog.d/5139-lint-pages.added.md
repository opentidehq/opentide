#### `opentide-lsp`
- **A hover on a lint shows its page** ([#5139](https://github.com/opentidehq/opentide/issues/5139)). `textDocument/hover` on a finding of a lint adds the text `opentide explain` prints, below what it says of the word. `codeDescription.href` of such a finding is the lint's own page, `https://opentide.org/docs/cli/lint-rules/<code>/`.
#### `opentide-schema`
- **The documentation page of each lint** ([#5139](https://github.com/opentidehq/opentide/issues/5139)). `configuration::pages` has `page`, `markdown` and `address` for a code, and `all`.
