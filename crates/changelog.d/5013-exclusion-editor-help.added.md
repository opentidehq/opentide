#### `opentide-lsp`
- **Help before `exclusion_adds_alerts`** ([#5013](https://github.com/opentidehq/opentide/issues/5013)). `textDocument/hover` on a rule block's `exclusions` key says which entries the rule takes and where the filter lands; `textDocument/completion` of an entry's `field` offers only the keys on a rule that takes an entry on them alone, and nothing on a rule that takes none.
#### `opentide-workspace`
- **API: `opentide_workspace::exclusions::Reach::limit`** says why a rule's form takes only some entries.
