# falco_append_condition

An appended condition has to start with `and` or `or`; a new rule's condition must not.

Severity: error. Reported at the place in the condition:

- by the analysis engine in a rule's `append_to_rule` tuning and in a block macro's `condition`: the tuning's condition is appended to the tuned rule's, and a new rule's condition must not start with `and` or `or`. It is an error by `opentide validate` (its `queries` check) and `opentide validate query`, a warning or a note by `opentide lint`; an editor running `opentide lsp start` shows both;
- by `opentide validate` (its `configuration` check) at the `condition` of a `[[macros]]` entry of `platforms/sysdig.toml` with `append = true`: Sysdig joins a name's entries with a single space, base first.

## Example

```text
falco_append_condition: an appended macro's condition starts with `and` or `or`
```

## How to fix

Start an appended condition with `and` or `or`, such as `and proc.pname = make`.
