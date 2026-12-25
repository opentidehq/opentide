# name_unused

A query names a value with `let`, and nothing after it reads the name. Often the line that used it was commented out or deleted: a threshold, or a filter that was meant to be there.

Severity: info, a note. Reported by `opentide lint` (its `queries` check) and by the editor (`opentide lsp start`, `opentide tui`), in a KQL query of `sentinel` or `microsoft_defender`, at the name. `opentide validate` does not report it: the query runs.

A name is read when a later statement writes it, also as part of another `let`, in a function's body, or as a table's name in a string. A name in a comment is not read. A column of the same name counts as a read, because the two cannot always be told apart. A `view` is also read by a table pattern (`union Up*`) and by `search` and `find`. Nothing is reported in a query that does not parse, or in one that holds definitions only.

## Example

```kusto
let threshold = 2;
Uploads
| summarize Seen = count() by File
// | where Seen > threshold
```

## How to fix

Put back the line that used it, or delete the name:

```kusto
let threshold = 2;
Uploads
| summarize Seen = count() by File
| where Seen > threshold
```

If the name is kept as a note to the reader, set `name_unused = "off"` under `[codes]` in `lint.toml`.
