# splunk_macro_args

An argument name of a `[[macros]]` entry is not valid, or is given twice.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the argument. Each name of `args` matches `^[A-Za-z0-9_-]+$` and appears once, as Splunk's `macros.conf` requires.

## Example

```text
splunk_macro_args: the argument 'site' of macro 'corp_hosts' is named twice
```

## How to fix

Rename the argument with letters, digits, `_` and `-` only, and give each argument a name of its own.
