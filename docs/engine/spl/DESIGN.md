---
title: "SPL language design (ES / CIM / ESCU)"
description: "The runtime model of the SPL engine for Splunk ES, CIM and ESCU detections; authored text is never rewritten."
---

# SPL language design (ES / CIM / ESCU)

Context base for the opentide SPL engine. Authored text is never rewritten
with an implicit `| search`. `index=main | head 1` stays `bare_search`.

Citations:

- [Search Reference](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference)
- [tstats](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Tstats)
- [Use search macros](https://docs.splunk.com/Documentation/Splunk/latest/Knowledge/Usesearchmacros)
- [CIM fields](https://docs.splunk.com/Documentation/CIM/latest/User/CIMfields)
- [CIM data models](https://docs.splunk.com/Documentation/CIM/latest/User/Overview)
- [Endpoint](https://docs.splunk.com/Documentation/CIM/latest/User/Endpoint)
- [Search syntax](https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutthesearchlanguage)

## Layers

| Layer | Source of truth | Runtime |
| --- | --- | --- |
| Commands / eval+stats functions | `data/catalogs/spl/commands.toml` | hover / completions / unknown-command |
| **CIM + default fields** | `data/catalogs/spl/fields.toml` | hover / completions after `by` / `where` / `table` |
| **Data models** | `data/catalogs/spl/datamodels.toml` | `from datamodel=`; prefixed fields |
| **Macros** | `data/catalogs/spl/macros.toml` | `` `drop_dm_object_name` `` hover + completion |
| **Command options** | `data/catalogs/spl/command-options.toml` | argument completion and signature help |
| Parser | `crates/opentide-spl/src/lexer.rs`, `src/parser.rs` and `src/parser/`, and `spl.ungram` (on `opentide-parse`) | macros ≠ comments; dotted fields; subsearches |
| HighlightSpec | `highlights/spec.toml` | `macro` capture (added in 0.2.0) |

CrowdStrike is unrelated. Control/app commands (`dbxquery`, …) stay out of v1.

## Macros vs comments (hard rule)

| Syntax | Meaning | Capture |
| --- | --- | --- |
| `` ```comment``` `` | comment (three backticks both sides) | `comment` |
| `` `macro` `` / `` `macro(args)` `` | search macro | `macro` |

Single-backtick pairs are **never** comments. The grammar must not fold
macros into `comment`. The language server does **not** expand macros.

ESCU detections commonly look like:

```spl
| tstats `security_content_summariesonly` count min(_time) as firstTime max(_time) as lastTime
    from datamodel=Endpoint.Processes
    where Processes.process_name IN ("cmd.exe","powershell.exe")
    by Processes.dest, Processes.user, Processes.process_name
| `drop_dm_object_name(Processes)`
| `security_content_ctime(firstTime)`
```

Leading `|` before a generating command (`tstats`, `from`, a generating
macro) is legal authored text.

## CIM data models

`datamodels.toml` maps `Model.Dataset` → field prefix used **before**
`` `drop_dm_object_name(Dataset)` ``:

| `datamodel=` | Prefix | Critical fields |
| --- | --- | --- |
| `Endpoint.Processes` | `Processes.` | `process_name`, `process`, `user`, `dest`, `parent_process_name` |
| `Endpoint.Filesystem` | `Filesystem.` | `file_name`, `file_path`, `dest` |
| `Endpoint.Registry` | `Registry.` | `registry_path`, `registry_value_name`, `dest` |
| `Authentication.Authentication` | `Authentication.` | `user`, `src`, `dest`, `action`, `app` |
| `Network_Traffic.All_Traffic` | `All_Traffic.` | `src`, `dest`, `src_port`, `dest_port`, `action` |
| `Web.Web` | `Web.` | `url`, `http_user_agent`, `src`, `dest` |
| `Intrusion_Detection.IDS_Attacks` | `IDS_Attacks.` | `signature`, `src`, `dest`, `severity` |
| `Malware.Malware_Attacks` | `Malware_Attacks.` | `file_name`, `file_hash`, `dest`, `user` |
| `Change.All_Changes` | `All_Changes.` | `object`, `action`, `status`, `user` |
| `Network_Resolution.DNS` | `DNS.` | `query`, `answer`, `src` |

Hover on `Processes.user` resolves as field `user` on dataset `Processes`
(or unprefixed `user` after the drop macro). Completions after
`from datamodel=` offer model paths; after `by ` in a `tstats` they offer
the prefixed field set for the active datamodel, and after `Prefix.field=`
the values CIM expects. The catalog holds every CIM model, dataset and
field; a near miss of one is `spl_unknown_datamodel` or
`spl_unknown_datamodel_field` ([cim-fields.md](cim-fields.md)).

## `tstats` option schema

```
tstats [summariesonly=] [prestats=] [allow_old_summaries=] [fillnull_value=]
       aggregates
       [from datamodel=Model.Dataset]
       [where predicate]
       [by fields]
```

`summariesonly` is often supplied by `` `security_content_summariesonly` ``
rather than a literal `summariesonly=t`.

## Search-clause forms

Inside `search` / `bare_search` (not only `eval` comparisons):

- `field=value`, quoted strings, bare terms
- `field IN (a, b, c)`
- `TERM(value)` / `CASE(value)`
- boolean `AND` `OR` `NOT`
- subsearch `[ pipeline ]` anywhere a term is allowed (not only `join`)

## Signature help

| Trigger | Label |
| --- | --- |
| Command with rows in `command-options.toml` | one parameter per catalogued argument (`[name=]` or a bare clause) |
| `(` on an eval or stats function | Search Reference `signature`. `stats` / `tstats` / `chart` / `timechart` (and the other aggregate commands) resolve `sum` / `avg` / `min` / `max` as aggregates |
| `` `macro( `` | macro `signature` string |

## Slow and truncated shapes

`crates/opentide-spl/src/perf.rs` emits **warnings** and does not rewrite
the query. The same codes fire on a raw `.spl` file and inside every Tide
block analysed as SPL (the injection table in
[ARCHITECTURE.md](../ARCHITECTURE.md#injection-table)).

Stages come from splitting on `|` outside quotes, comments, macros and
subsearch `[ ]` (`split_segments` in `crates/opentide-spl/src/scan.rs`).
Parentheses do not hide a `|`, as in Splunk. Each `[ ]` subsearch is a
pipeline of its own, checked with the same rules.

`spl_wildcard` and `spl_leading_not` read only the **base search** of each
pipeline (`base_search` in `scan.rs`): the first stage when the pipeline does
not start with `|` and its first word is not a catalogued command other than
`search` (`stats=1` is a field, so it starts a search), or a leading
`| search`. A leading `| tstats` or `| inputlookup` has none. What they flag,
and the `index=` / `sourcetype=` / `source=` / `host=` / `IN` / `TERM()` /
`PREFIX()` / macro constraints that cover a wildcard:
[search-syntax.md](search-syntax.md#wildcards). A constraint inside a
subsearch does not cover the outer base search.

### Truncated shapes

| Code | Fires when |
| --- | --- |
| `spl_subsearch_truncation` | A stage's command word is `join` or `append`, in any case. Message: silent truncation at 50,000 events or 60 seconds ([About subsearches](https://docs.splunk.com/Documentation/Splunk/latest/Search/Aboutsubsearches)). `appendcols` is not flagged. |
| `spl_subsearch_truncation` | A stage's command word is `transaction`. Different limit: events stay in memory until the group closes, and events past `maxopentxn` are dropped ([transaction](https://docs.splunk.com/Documentation/Splunk/latest/SearchReference/Transaction)). The message does not cite the 50,000-event subsearch cap. |

The range is the command word.

## Highlight overlay

After the parser's highlighting:

- catalog functions → `function.builtin`
- catalog commands (including `from` / `by` / `AS`) → `keyword`
- CIM / default fields and `Dataset.field` → `property`
- datamodel paths → `type`
- macros → `macro` (never `comment`)
- `Processes.user` must not paint as `error`

## Related

- [cim-fields.md](cim-fields.md) — field inventory
- [macros.md](macros.md) — ESCU / ES macros
- [IMPLEMENTATION-GAPS.md](IMPLEMENTATION-GAPS.md)
- [search-syntax.md](search-syntax.md)
