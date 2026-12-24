# datadog_calculated_field_in_rule

A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

Calculated fields are defined in a Log Explorer view; a real-time detection rule evaluates incoming logs, which carry none. Datadog takes the rule, but the clause never matches: `#env:probe` matches no event where `env:probe` does (probes `hash_tag` and `hash_tag_wildcard`, #1918). In a `.datadog` file (profile `search`) `#name` is allowed.

## Example

```datadog
#duration_ms:>500
```

## How to fix

Use the attribute the calculated field is computed from (`@duration:>500000000`), or, for a tag, write it without `#` (`env:prod`).
