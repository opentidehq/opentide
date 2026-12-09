# modifier_legacy_syntax

A platform file's `[[modifiers]]` entry has a `modifications` table, which opentide no longer reads. Nothing in it is applied.

Severity: error. Reported by `opentide validate` (check `configuration`) and the language server. `opentide deploy`, its dry run and `validate query --live` refuse to run on an enabled platform whose file has one.

`modifications` mixed the operation into the value: `"prefix::Staging "`, or `"NONE"` to remove a field. So a value that held `::`, like an ES|QL cast `x::long` or an IPv6 address, was read as an operation, and the word `NONE` could not be written. Each operation is now a table of its own.

## Example

```toml
[[modifiers]]
conditions = { status = ["STAGING"] }
[modifiers.modifications]
alert.severity = "Informational"
alert.title = "prefix::Staging "
template = "NONE"
```

## How to fix

Move each value to the table of its operation. Write the value as it should be sent, with no `prefix::`, `suffix::` or `NONE`:

```toml
[[modifiers]]
conditions = { status = ["STAGING"] }
[modifiers.set]
alert.severity = "Informational"
[modifiers.prefix]
alert.title = "Staging "
[modifiers.unset]
template = true
```

| Was | Now |
|---|---|
| `key = "value"` | `[modifiers.set]` `key = "value"` |
| `key = "prefix::text"` | `[modifiers.prefix]` `key = "text"` |
| `key = "suffix::text"` | `[modifiers.suffix]` `key = "text"` |
| `key = "NONE"` or `"NULL"` | `[modifiers.unset]` `key = true` |
| Splunk `"dispatch.latest_time" = "now"` | `[modifiers.set]` `advanced."dispatch.latest_time" = "now"` |
| Splunk `allowed_actions = ["notable"]`, `false` | `[modifiers.set]` `actions.allowed = ["notable"]`, `[]` |
| A `default = true` modifier's values on Splunk | `[modifiers.fill]`, which sets a field only where the rule leaves it unset |
