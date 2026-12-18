# splunk_macro_config

`macros` of `platforms/splunk.toml`, or one of its `[[macros]]` entries, breaks its shape.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the key or entry. An entry holds only `name`, `args`, `definition`, `iseval`, `validation`, `errormsg`, `description`, `app`, `sharing`, `tenants` and `enabled`; `name`, `definition` and `tenants` are set, `definition` is not blank, `tenants` is a non-empty array of strings, `sharing` is `app` or `global` (`private` is refused: a private macro is no one's to deploy), and `errormsg` needs a non-blank `validation`.

## Example

```text
splunk_macro_config: [[macros]] needs `definition`
```

## How to fix

Give the entry the keys it lacks, with the types above; remove a key Splunk macros do not have.
