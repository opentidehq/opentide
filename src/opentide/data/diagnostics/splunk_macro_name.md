# splunk_macro_name

A `[[macros]]` entry's `name` is not a Splunk macro name.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the `name`. A name matches `^[A-Za-z0-9_-]+$`: no space, no backtick and no argument count. The stanza name, such as `corp_hosts(1)`, is derived from `args`.

## Example

```text
splunk_macro_name: 'corp_hosts(1)' is not a macro name (`[A-Za-z0-9_-]+`): write the arguments in `args`, not the count in the name
```

## How to fix

Write the bare name, and list the arguments in `args`: `name = "corp_hosts"`, `args = ["site"]`.
