#### `opentide-workspace`
- **`datadog_rule_reference` follows the rule it names** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): when a rule gets or loses its `datadog` block, `Workspace::invalidate` names the rules that count its signals, so an editor no longer keeps the old finding on them.
