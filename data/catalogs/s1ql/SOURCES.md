# S1QL catalogues: sources

`fields.toml`, `values.toml`, `functions.toml`, `commands.toml`, `shortcuts.toml` and
`operators.toml` are written by
[`scripts/engine/sync_s1ql_catalog.py`](../../../scripts/engine/sync_s1ql_catalog.py) (never by
hand; `--check` compares) for the S1QL 2.0 language of `opentide-s1ql`
(`specs/languages/s1ql-1.0.md` in opentidehq/specifications, ADR 0013 for the form of the files).

## What they are read from

SentinelOne's PowerQuery skill in [Sentinel-One/ai-siem](https://github.com/Sentinel-One/ai-siem),
at commit `f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a` (AGPL-3.0). Six reference pages are read:

| Page | Gives |
|---|---|
| [`fields-and-schema.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/fields-and-schema.md) | the field paths of its tables, and the `event.type` and `event.category` values of its core table |
| [`o365-fields.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/o365-fields.md) | no field path: it tells the reader to discover Microsoft 365 fields on the tenant and names only the `unmapped.*` namespace and `message`. The script fails if the page gains a field table |
| [`functions-reference.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/functions-reference.md) | the function and method names and the arity of their signatures |
| [`commands-reference.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/commands-reference.md) | the pipeline commands (its headings) and the aggregates of its table, with their arity |
| [`datasource-command.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/datasource-command.md) | the `datasource` command, and `where` |
| [`syntax-and-operators.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) | the shortcut fields (section 3) and the text operators with their modifiers (section 2) |

A few names are documented only in prose or in a sibling file (`registry.keyPath`, `module.path`,
`tgt.process.cmdline`, the hyphenated `detail-type`, the `Logout` value, the functions `now`,
`timeshift` and `intersect_estimate_distinct`, the command `where`, ...), and the aggregate
`hacklist` only in the dashboards of the same repository. Each is an `extra_field`, `extra_value`,
`extra_function` or `extra_command` of the sidecar and names the file of the same checkout that holds it
(`references/pitfalls.md`, `references/detection-rules.md`, `sdl-solutions/scripts/postmortem/edr_fields.py`); the script fails if
that file does not.

## What is taken, and what is not

**Only facts are taken**: field paths, value spellings, function and command names, their minimum and maximum
number of arguments, shortcut names, operator names and the modifiers they accept. Names, values and
arities are facts about SentinelOne's product and are not copyrightable subject matter.

No prose and no code of the AGPL-3.0 repository is copied or shipped. Every `summary`, and every
field's `type` (the references state a type for hardly any), is written for this repository, in the
sidecar [`scripts/engine/s1ql_catalog_summaries.toml`](../../../scripts/engine/s1ql_catalog_summaries.toml),
which the script merges in. The script refuses a name without a summary and a summary without a name,
so a change upstream is read before the catalogue follows it.

Nothing copyrightable is copied, so there is no `NOTICE` or `LICENSE` file beside these catalogues
and nothing of them is listed in `pyproject.toml`'s `license-files`.

## Choices

- **Functions** have a `kind`, which says where a query may call them:

  | Kind | Reads | Examples |
  |---|---|---|
  | `scalar` | the values of one row | `lower`, `net_private`, `format`, `strftime`, `timebucket` |
  | `aggregate` | the rows of a `group` | `count`, `estimate_distinct`, `pct`, `min_by`, `newest` |
  | `window` | the result set, or the query's time window | `running_sum`, `overall_count`, `querystart`, `now`, `timeshift` |
  | `array` | an array, or a string cut into one | `array_get`, `split`, `expand`, `filter`, `to_string` |

  A rule body can call the `scalar` ones only; the others exist in a pipeline. One row is one
  name and one kind, so `min` has three: the two-argument function, the aggregate and the array
  method. A method's row counts the value it is called on as its first argument
  (`len(x)` is `x.len()`), in every kind. An array method is also a function, `array_<method>`,
  with the array first (`array_map(xs, f)` is `xs.map(f)`): the reference shows `array_get` alone,
  and the dashboards of the repository `array_map`, `array_reduce`, `array_slice`, `array_split`
  and `array_to_string`, so every method has the second row. `format` takes a format string and up to 50 values, so
  its maximum is 51; `intersect_estimate_distinct` has no maximum (`-1`).
  Some percentiles are documented (`p10`, `p50`, `p90`, `p95`, `p99`, `p999`), and only those are
  listed. The field sets `any(...)` and `all(...)` of a filter are syntax, not functions; the
  aggregate `any` is a row.
- **Commands** are the ones a reference has a section or a page for, and `where`, which
  `datasource-command.md` advises against. The commands `pq_lint.py` knows to write to a tenant
  and no reference describes (`deletelookup`, `savedataset`, ...) are not listed.
- **`event.type` values** are the core table's, plus `Logout`. The HTTP methods the table gives as
  examples for URL events (`GET`, `POST`) are listed; the set is open, and an unknown value is never
  an error.
- **Fields** are a vocabulary for hover and completion. Third-party sources carry fields of their
  own, so the engine never reports an unknown field as an error or a warning: only a hint,
  `s1ql_field_near_miss`, for a near miss of a listed one. The OS-source process role
  (`osSrc.process.*`, from `threat-hunter/assets/roles.json` and `mgmt-console-api/references/WORKFLOWS.md`)
  and `src.process.netConnCount` (a sample event of `pipelines/community/transform_ocsf/`) are listed
  so that a real field is never a near miss of its `src` twin or of `netConnInCount`.
