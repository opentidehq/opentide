#### `opentide-kuery`
- **The quote rule lets a backslash take a line feed** ([#3204](https://github.com/opentidehq/opentide/issues/3204)). `scan::RULE.unescaped` is empty: `"x\<LF>y"` closes, as Kibana's `QuotedCharacter` reads it, and `lemma_rule` states it.
