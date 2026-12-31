#### `opentide-spl`
- **SPL: no truncation warning for a word of the first search** ([#5592](https://github.com/opentidehq/opentide/issues/5592)): with no leading `|`, the first stage is search terms, so `transaction=a` or a leading word `join` no longer raises `spl_subsearch_truncation`. A stage after a `|`, and a command that starts a subsearch, still do.
