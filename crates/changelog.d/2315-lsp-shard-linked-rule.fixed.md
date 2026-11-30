#### `opentide-workspace`
- **`Workspace::rule_shard_findings` finds a rule that a link stands for** ([opentide#2315](https://github.com/opentidehq/opentide/issues/2315)). When two paths name one file, the index holds the rule at the link, which was not matched against the file asked for. Known links are looked up, and no file is resolved.
