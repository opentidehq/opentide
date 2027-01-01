#### `opentide-lower`
- **A YARA-L rule with an entity's type in `match` is evaluated.** With `$g.graph.metadata.entity_type = $t` and `match: $t over 5m`, the filter that leaves out an entity without a type had a key that the module format refuses, so the whole stage was replaced by one whose rows are not known ([#5246](https://github.com/opentidehq/opentide/issues/5246)).
