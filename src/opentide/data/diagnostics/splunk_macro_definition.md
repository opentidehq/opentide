# splunk_macro_definition

A macro's `definition`, or its `validation`, does not parse on its own.

Severity: error. Reported by the analysis engine on the `definition` (or `validation`) of a `[[macros]]` entry of `platforms/splunk.toml`, by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. Each `$arg$` is replaced by the neutral token `opentide_arg`; a plain definition is parsed as the arguments of a `search` command, and an `iseval` definition and a `validation` as an eval expression. A definition that is valid alone but breaks where it is called is `splunk_macro_expansion`, on the rule.

## Example

```text
splunk_macro_definition: the definition of `corp_hosts(1)` does not parse as a search fragment: spl_parse_error: SPL syntax error: unexpected ')'
```

## How to fix

Fix the definition so that it parses alone, such as by balancing its parentheses and quotes.
