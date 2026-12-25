---
title: "KQL language design (Sentinel / Defender)"
description: "The runtime model the KQL catalogs and the language server implement for Sentinel and Defender."
---

# KQL language design (Sentinel / Defender)

Context base for the opentide KQL engine. Inventory stays in the sibling
markdown files; this document is the **runtime model** the catalogs and LSP
must implement.

Citations:

- [Kusto query language](https://learn.microsoft.com/kusto/query/)
- [Tabular operators](https://learn.microsoft.com/kusto/query/tabular-operators)
- [Join operator](https://learn.microsoft.com/kusto/query/join-operator)
- [SecurityEvent](https://learn.microsoft.com/azure/azure-monitor/reference/tables/securityevent)
- [SigninLogs](https://learn.microsoft.com/azure/azure-monitor/reference/tables/signinlogs)
- [DeviceProcessEvents](https://learn.microsoft.com/defender-xdr/advanced-hunting-deviceprocessevents-table)
- [DeviceFileEvents](https://learn.microsoft.com/defender-xdr/advanced-hunting-devicefileevents-table)
- [Advanced hunting schema](https://learn.microsoft.com/defender-xdr/advanced-hunting-schema-tables)

## Layers

| Layer | Source of truth | Runtime |
| --- | --- | --- |
| Names (operators, functions, types, plugins, tables) | `data/catalogs/kql/core/*.toml`, `data/catalogs/kql/{sentinel,defender}/tables.toml` | hover / completions / highlight overlay |
| **Columns** | `data/catalogs/kql/{sentinel,defender}/columns.toml` | hover on `EventID`; completions after `\| where` / `project` / `by` |
| **Operator options** | `data/catalogs/kql/core/operator-options.toml` | `join kind=`, `union kind=`, `parse kind=`; signature help |
| Parser | `crates/opentide-kql/src/parser/` and `kql.ungram` (on `opentide-parse`) | parse / injection |
| HighlightSpec | `highlights/spec.toml` | capture names only (no column names) |

Control commands (`.show`, `.create`, …) remain **unsupported** in detections
(`kql_control_command_unsupported`). SQL is out of scope.

## Dialects

A dialect is a product that runs KQL (ADR 0015 §1; `opentide_kql::Dialect`,
chosen by `Dialect::for_platform`). The catalogs tag their rows `profile = "…"`.

| Dialect | When | Time column | Tables |
| --- | --- | --- | --- |
| `sentinel` | `configurations.sentinel.query` or `.kql` default | `TimeGenerated` | Sentinel + streamed Defender tables |
| `defender` | `configurations.microsoft_defender.query` | `Timestamp` | Advanced hunting schema |
| `core` | unit tests / no workspace | none | operators + functions only |

A query may mention a table from the active dialect. Column lookup prefers
tables that appear as identifiers in the current source, then falls back to
any catalog column of that name.

## Column model

Each row in `columns.toml`:

```toml
[[columns]]
table = "SecurityEvent"
profile = "sentinel"
name = "EventID"
type = "int"
docs = "Windows event identifier (e.g. 4688 process creation)."
citation = "https://learn.microsoft.com/azure/azure-monitor/reference/tables/securityevent"
```

Hover on a table name lists a **column digest** (name + type), not just the
table blurb. Hover on a column shows type, table, and docs.

Completions after `| where `, `| project `, `| extend `, `| summarize … by `,
`| distinct `, `| sort by ` offer columns for tables referenced in the query.

## Operator options (signature help)

`join` is the primary option schema:

```
join kind=Kind [hint.strategy=Strategy] RightTable on Keys
join kind=Kind [hint.strategy=Strategy] RightTable where Predicate
```

`Kind` ∈ `inner` `innerunique` `leftouter` `rightouter` `fullouter`
`leftanti` `anti` `rightanti` `leftsemi` `rightsemi`.

Other option-bearing operators (see `operator-options.toml`): `union kind=`,
`parse kind=`, `lookup kind=`, `make-series`, `mv-expand`, `evaluate`,
`summarize`, `distinct`, `sort`, `reduce`, `scan`, and `render`'s chart type
and `with (…)` properties.

The same rows hold the query to Kusto's own rules (`check/options.rs`, #3439),
each checked against the KQL oracle (`scripts/engine/oracles`): a name `join`, `lookup`, `union`,
`parse`, `parse-where` or `scan` does not have, a value an `enum` option does
not take, a `boolean` or `integer` option's value of another kind, an option
given twice in one list, `render`'s chart type and properties, and a join
condition's `$left` and `$right`. Names and values are exact; `ignore_case`
marks the `hint.*` values Kusto compares ignoring case, and `numbers` those
that take a number too. A kind with no check (`assign`, `word`) only offers
its values.

Signature help (`signature_help`) prefers the innermost open `(` call. An
ASIM parser shows its filter parameters. A catalog function uses its
`signature` string, or `{name}(…)` when it has none. An evaluate plugin
uses its `signature` only when one is set. If no call matches, the first
word after the last `|` uses the operator `signature` from `operators.toml`
(`join`, `where`, `parse`, …). The server's trigger characters are `(`,
`,`, `=` and `` ` ``.

`dynamic([...])` is a **type constructor** (HighlightSpec `type`), not a
user function.

Refresh function, operator, and plugin signatures from a checkout of
[MicrosoftDocs/dataexplorer-docs](https://github.com/MicrosoftDocs/dataexplorer-docs)
(`data-explorer/kusto/query`):

```bash
python3 scripts/engine/sync_kql_learn_signatures.py --docs /path/to/dataexplorer-docs
python3 scripts/engine/sync_kql_learn_signatures.py --docs /path/to/dataexplorer-docs --write
```

Without `--write` the script prints repaired, skipped, and suspicious rows
and leaves the TOML files alone. A row whose article cannot be read is
skipped and kept as-is, and a deprecated function is not touched.
`encode_base64` / `decode_base64` are not on the cited Learn page: the
script drops those rows and adds `base64_encodestring` /
`base64_decodestring` when they are missing, instead of copying a neighbor
signature. `column_names_of` and `project-by-names` are added when the
article exists and the catalog row does not.

## Slow-query warnings

`crates/opentide-kql/src/perf.rs` emits **warnings**. The query text is left
as authored. Every message cites
[Kusto query best practices](https://learn.microsoft.com/en-us/kusto/query/best-practices).
The same codes fire on a raw `.kql` file and inside every Tide block
analysed as KQL (the injection table in
[ARCHITECTURE.md](../ARCHITECTURE.md#injection-table)).

The first two rules read each pipeline through the column pass
([columns.md](columns.md)).

| Code | Fires when |
| --- | --- |
| `kql_where_not_first` | The pipeline starts from a table or an ASIM parser (a custom or unknown name counts; a `let` does not), its first operator is not `where` or `filter`, and the first `where` / `filter` in it reads no column an earlier operator makes or the source does not have (one a `join` or `lookup` brought in). The range is that `where` / `filter`. It is reported only where every operator before it keeps the same rows when the filter comes first. An operator that orders the rows or drops some does (`sort`, `project-away`, `search`). One that works on each row alone does for a filter that names no column it makes (`extend`, `project`, `parse`, `mv-expand`, `distinct`); where it may make a column its text does not name, as `lookup`, `mv-apply` and `extend tostring(EventID)` do, only for a filter on columns the engine knows it was given. `summarize` does for a filter that reads plain `by` keys alone: `summarize arg_max(TimeGenerated, *) by Id \| where Status == 'open'` asks whether the last row is open, and with the filter first, for the last open row ([#4891](https://github.com/opentidehq/opentide/issues/4891)). So does a `join` of the default kind `innerunique`, which keeps one left row for each key, for a filter on its keys; one of kind `leftsemi` or `leftanti` does for any, and one of kind `inner` or `leftouter` as `lookup` does. A filter that reads every column (`* has 'x'`, `pack_all()`) is never reported. No other operator lets one pass (`union`, `make-series`, `take`, `top`, `scan`, `evaluate`, `partition`, `as`, a right or full `join`), nor one that calls a function of the rows' order (`prev`, `next`, `row_number`). The subquery of a `fork`, `partition`, `mv-apply` or `facet` that is the first operator after the source is read the same way, for its own first operator. `SecurityEvent \| where … \| extend …` and `SigninLogs \| extend Domain = … \| where Domain == …` are clean. |
| `kql_join_summarize_before_project` | `join` runs before any `project`, `project-keep`, `project-away`, `summarize`, `distinct` or `count`, **and** a `project` comes later. A `join` with no later project is clean, and so is a pipeline that starts from a `let` (or a `union` of `let`s) ending in `project`, `summarize` or `distinct`. `summarize` itself is never flagged: it returns only the columns it names, and projecting before `arg_max(T, *)` would change its result (#109). The code keeps its name. |
| `kql_unscoped_search` | `search` starts a tabular expression (a statement, or one in a `let`, a `join`, a `union` or a function body), has a predicate, and has no `in (Table, …)` list. `search *` uses this code. `search in (SecurityEvent) "error"` and `SecurityEvent \| search "error"` are clean. |
| `kql_wildcard_table` | A `*` table starts a statement (`* \| take 1`), or a `*` is inside `search in (…)`. |
| `kql_unscoped_union` | `union` starts a tabular expression, wherever it is, or follows `\|`, and a `*` appears in its arguments outside parentheses (`union *`). |

Join cardinality and `hint.shufflekey` are omitted: the text does not say
which side is larger.

`kql_render_not_valid` is a warning too, but a separate rule: `render` is not
valid in a detection. The engine does not check Defender's required output
columns ([defender-tables.md](defender-tables.md)) or the Defender NRT bans
(`join`, `union`, `externaldata`, comments):
[IMPLEMENTATION-GAPS.md](IMPLEMENTATION-GAPS.md).

## Highlight overlay

The parser's tree paints operators / tables / functions. The engine then remaps:

- catalog functions / plugins → `function.builtin`
- known columns (when not already keyword/function/type) → `property`
- join/union kinds → `keyword`
- `dynamic` / `datatable` / `timespan` constructors → `type`

## Related

- [IMPLEMENTATION-GAPS.md](IMPLEMENTATION-GAPS.md) — punch list
- [sentinel-tables.md](sentinel-tables.md) / [defender-tables.md](defender-tables.md)
- [operators.md](operators.md)
