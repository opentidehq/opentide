#### `opentide-lsp`
- **HarfangLab rules are checked as deployed.** The server checks the Sigma and YARA text deploy sends, so rules that were skipped or read differently are now checked, among them:
  - numbers and `null` in dates and references
  - a Sigma log source with no category or service
  - a YARA block with no condition
  ([#4757](https://github.com/opentidehq/opentide/issues/4757))
