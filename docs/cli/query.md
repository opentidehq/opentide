---
title: opentide query
description: Run a read-only query on one, several or all tenants of a platform and get the rows back, from a query you type or from a rule.
---

# opentide query

Runs a read-only query on a platform's tenants and prints the rows. Use it to try a detection against real telemetry without leaving the terminal: the query you are writing, or the query a rule deploys.

```bash
opentide query --platform sentinel 'SecurityEvent | where EventID == 4688 | take 20'
opentide query --platform splunk --rule <rule-uuid> --tenant all --since 7d
opentide query --platform elastic --language eql --index 'logs-*' 'process where process.name == "cmd.exe"'
opentide --json query --platform microsoft_defender --file objects/rules/suspicious-lsass.yaml
```

`opentide validate query --live` checks that a query runs; `opentide query` returns what it finds.

## Arguments and options

| Input | Purpose |
|-------|---------|
| `[QUERY]` | The query, in the platform's language. `-` reads it from stdin |
| `--platform` | Required. `sentinel`, `microsoft_defender`, `splunk`, `sentinel_one`, `crowdstrike`, `harfanglab`, `carbon_black_cloud`, `elastic`, `graylog`, `exabeam`, `google_secops` (a YARA-L search through `udmSearch`; `--rule` is not supported) or `datadog` (a search through Logs Search; `--rule` runs each `queries[].query`). `sysdig` has no query runner, and `bitdefender` has no query runner either: each exits `2` (`usage_invalid_value`) |
| `--tenant` | A configured tenant name (repeatable), or `all`. Default: the only tenant configured |
| `--rule` | Run the query this rule (by UUID) deploys to the platform |
| `--file` | Run the query of the rule in this YAML file, saved or not: a path from the current directory or the repository root |
| `--query-file` | Read the query from this file |
| `--since` | Look back this far from `--to` or now: `15m`, `24h`, `7d`, `PT1H`. Default `24h` |
| `--from`, `--to` | An explicit window: ISO-8601 (a time without an offset is UTC), or a time relative to now as Datadog writes one, `now` or `now-` and a duration as `--since` takes it (`now-7d`, `now-15m`, `now-PT1H`), on every platform. `--since` and `--from` exclude each other. Through 1.2 only ISO-8601 was taken |
| `--limit` | Rows per tenant, 1–5000. Default `100` |
| `--language` | Elastic only: `esql` (default), `eql`, `lucene` or `kuery` |
| `--index` | Elastic index pattern, CrowdStrike repository, Graylog stream alias or Datadog log index (repeatable) |
| `--timeout` | Seconds to wait for an asynchronous search (SentinelOne, Carbon Black, CrowdStrike). Default `120` |
| `--columns` | Comma-separated columns the table shows |
| `--format` | `table` (default), `jsonl` or `csv`. `--json` prints the [envelope](./json-output.md) instead |

Give exactly one query: `QUERY`, `--query-file`, `--rule` or `--file`.

## Tenants

`query` reads the tenants from the workspace: outside one it exits `1` with `workspace_not_found`, as [`new`](./new.md) does. The query runs on the tenants `--tenant` names, in the order the platform file lists them. With no `--tenant`, a platform with one tenant uses it; with several, the command exits `2` and lists them, so a query never reaches a production tenant you did not name. `--tenant all` runs on every tenant. A rule's own `tenants` list and the tenants' `strategies` do not restrict a query.

Each tenant runs independently: one that refuses the query or cannot be reached is reported, and the others still return their rows.

## What runs on each platform

| Platform | API | Language | Window | Limit |
|----------|-----|----------|--------|-------|
| Sentinel | Log Analytics `query_workspace` | KQL | `timespan` | appends `\| take N+1` unless the query ends in `take`/`limit` |
| Defender | Graph `runHuntingQuery` | KQL | `Timespan` interval, at most 30 days | as Sentinel |
| Splunk | one-shot search job (no saved search) | SPL; a query not starting with `\|` gets `search` | `earliest_time`/`latest_time` | `count` |
| SentinelOne | PowerQuery `dv/events/pq`, polled with `pq-ping` | PowerQuery | `fromDate`/`toDate` | appends `\| limit N+1` |
| Carbon Black | process search | Lucene | `time_range` | `rows` |
| CrowdStrike | Next-Gen SIEM query job, stopped on timeout | CQL | `start`/`end` | appends `\| head(limit=N+1)` |
| HarfangLab | telemetry API | a source and `field=value` filters (below) | `@event_create_date`; `first_seen` for `binary` | `limit` |
| Elastic | ES\|QL `_query`, EQL `_eql/search`, Lucene `_search` | `--language` | `@timestamp` range filter | `LIMIT`, `size` |
| Elastic `kuery` | detection rule preview | KQL | the rule's look-back | the rule's `max_signals` |
| Graylog | `POST /api/search/messages`, newest first; `--index` names stream aliases | Lucene (Graylog dialect) | `timerange`, absolute | `limit` |
| Exabeam | Search `POST /search/v2/events`, synchronous | Exabeam Query Language, as the `filter` | `startTime`/`endTime` | `limit`, at most 3,000 |
| Google SecOps | Chronicle `udmSearch`, `queryDialect=YL2` | YARA-L 2.0 | `timeRange.startTime`/`timeRange.endTime` | `limit`, at most 10,000 |
| Datadog | Logs Search `POST /api/v2/logs/events/search`, paged by `meta.page.after`; `--index` names log indexes | Datadog search syntax (`filter.query`) | `filter.from`/`filter.to` | `page.limit`, at most 5,000 a page; `--limit` + 1 in all, over the pages |

One row past `--limit` is requested, so a result knows when more matched: `truncated` is `true` and the table says `more matched; raise --limit`.

**Elastic KQL.** Kibana runs KQL only inside detection rules, so a `kuery` query is previewed as a rule and the rows are the alerts the preview raised, with the alert bookkeeping (`kibana.*`) removed. Each result carries a warning saying so. ES|QL, EQL and Lucene return events directly. EQL and Lucene search `--index`, else the rule's `index` or data view, else the tenant's `setup.index`.

**HarfangLab.** The telemetry API filters one source by fields; it has no query language. A query names the source, then filters the API applies as given:

```text illustrative
processes process_name=powershell.exe agent.hostname=WS01
dns requested_name=example.org
processes pid__gte=1000 commandline__exact=whoami
```

Sources: `processes`, `binary`, `network`, `eventlog`, `dns`, `windows_authentications`, `linux_authentications`, `macos_authentications`. The window is read on `@event_create_date`, and the rows come newest first by it; a binary record has no event date, so `binary` reads the window on `first_seen` and orders by it (`first_seen__gte`, `first_seen__lte`, `ordering=-first_seen`). The window's two bounds, `ordering`, `limit` and `offset` are set from `--since`, `--from`, `--to` and `--limit`, and a query that gives one is refused. A field given twice is refused too, since keeping one value would drop the other: give each field once.

HarfangLab ignores a filter it does not know, a misspelled one included, and answers rows it did not filter. A HarfangLab 6.3.25 tenant also ignores the text lookups `__icontains`, `__contains`, `__startswith`, `__in` and `__regex`, so a query that gives one is refused, naming it, before any search; an exact value, `__exact`, and a range such as `pid__gte` work. Every other filter is checked by name against the `filters.wildcard` list the tenant's answer gives: a filter it names, or an `__exact`, `__gte`, `__lte`, `__gt` or `__lt` lookup on a field it names (`commandline__exact` when it names `commandline`). Any other suffix, a misspelled lookup such as `commandline__icontain` included, counts as unlisted. The list is not every filter the tenant takes (`pid` works and is not in it), so a filter it lacks keeps the rows, and the result carries a warning naming each such filter: check that the rows match. When the answer lists no filters, the warning names every filter given. A `*` in a value is not a wildcard: HarfangLab looks for the character itself, and a query that found no row with one in a value warns, naming the filter. The `filters` shape and the `first_seen` window are confirmed on a HarfangLab 6.3.25 tenant ([#4216](https://github.com/opentidehq/opentide/issues/4216)).

A HarfangLab rule is a Sigma or YARA rule the agents evaluate, so `--rule` refuses it: pass a telemetry query instead.

**CrowdStrike.** The API client needs the `NGSIEM: Read` and `NGSIEM: Write` scopes (deploy's correlation-rule scope is not enough): [CrowdStrike's API reference](https://developer.crowdstrike.com/api-reference/collections/ngsiem/) lists Write for starting and stopping a search job and Read for reading its results. With Read alone the search is refused with a `403` when it starts. A tenant without Falcon Next-Gen SIEM can answer the same `403` with both scopes granted. The query itself changes nothing on the tenant. The repository is `search-all` unless `--index` names another, such as `investigate_view`.

**Defender.** The app registration needs `ThreatHunting.Read.All`.


**Exabeam.** The query is sent as the search `filter`, with `fields: ["*"]`, or the columns a `SELECT` names. The API key needs **Search, Analyze and Export**. Exabeam returns at most 3,000 rows: a larger `--limit` is capped, with a warning. The search is synchronous and has no cancel, so a search that outlives `--timeout` is abandoned by closing the connection. Nothing is saved on the tenant.
## Rules

`--rule` and `--file` send the query `deploy` would send:

- Sentinel, Defender, Splunk, SentinelOne, CrowdStrike, Graylog, Carbon Black Cloud, Exabeam and Datadog: the query with the exclusions that apply to each tenant (the rule's and those of `exclusions.toml`), compiled as deploy compiles them; `sent` shows the result.
- Splunk: the block's `query`, as written, then the exclusions above; deploy appends nothing else to it.
- SentinelOne correlation rules: each sub-query, as its own result labelled `sub-query 1`, `sub-query 2`… The correlation itself is not applied, and each result says so.
- Carbon Black: the lines of a multiline query joined with spaces.
- Elastic: the rule's language (`esql`, `eql`, or `kuery`/`lucene` for the other types) and its index or data view. For `threshold`, `new_terms` and `threat_match` rules only the event query runs, and a rule's `filters` are not applied, nor the exclusions deploy adds to them (an `esql` rule's query holds its exclusions); the result says so in each case; `machine_learning` rules have no query.
- Graylog: the event definition's Lucene query, on the block's `streams` (else the tenant's), each alias resolved through the tenant's `stream_ids`. A block's `aggregation` and `stream_categories` are not applied.
- Exabeam: each sequence's filter, as its own result labelled `sequence 1`, `sequence 2`… when the rule has several. The condition, windows and grouping are not applied, and a result whose sequence has them says so.

`--language` and `--index` override the rule's own.

## Output

Without `--json`, each tenant prints its name, the row count and a table of up to eight columns; `--columns` picks others. Warnings (a partial result, a preview) go to stderr. The outcome line counts the rows:

```text illustrative
lab  2 rows
 host     count
 ──────────────
 ws-01    12
 ws-02    3

✓ 2 rows from 1 splunk tenant
```

`--format jsonl` writes one JSON object per row and `--format csv` one line per row, each with a `_tenant` column (and `_label` for a rule with several queries). Nested values are JSON. Only rows reach stdout; an error goes to stderr.

With `--json`, for a Splunk tenant (sample values):

```json illustrative
{
  "ok": true,
  "status": "completed",
  "message": "2 rows from 1 splunk tenant",
  "platform": "splunk",
  "source": "query",
  "query": "index=main | stats count by host",
  "window": {"from": "2026-10-26T08:00:00.000Z", "to": "2026-10-27T08:00:00.000Z"},
  "limit": 100,
  "tenants": ["lab"],
  "results": [
    {
      "tenant": "lab",
      "status": "ok",
      "columns": [{"name": "host", "type": null}, {"name": "count", "type": null}],
      "rows": [{"host": "ws-01", "count": "12"}, {"host": "ws-02", "count": "3"}],
      "row_count": 2,
      "truncated": false,
      "partial": false,
      "language": "spl",
      "sent": "search index=main | stats count by host",
      "warnings": [],
      "elapsed_ms": 812
    }
  ],
  "row_count": 2
}
```

A failed tenant has `status: "failed"`, `error` and, when the platform gave one, `detail` (the parser's message). `sent` appears when the query sent differs from the one given. `partial` is `true` when rows may be missing because the platform stopped early or could not read everything (a time-out, a failed shard or cluster, an error beside the rows, a warning on the search), and the reason is among the tenant's `warnings`. SentinelOne, HarfangLab and Google SecOps have no such signal that opentide reads: there `false` says only that none was seen. An answer that does not hold the platform's list of results fails the tenant, it is never 0 rows; Google SecOps leaves empty fields out, so its `{}` is 0 rows. For a rule, `rule` replaces `query`: `{uuid, name, queries}`.

## Exit codes

| Code | When |
|------|------|
| `0` | Every tenant answered, rows or none |
| `1` | A tenant refused the query or could not be reached; the others' rows are still printed |
| `2` | The call could not run: no query or two, an unknown rule, tenant or language, a bad window, no tenant configured, a query file or stdin of 4 GiB or more (`4294967295` bytes: the text is too large) |

## Safety

The command reads telemetry and saves no search or rule. Splunk runs a one-shot job. CrowdStrike's job is stopped when the command stops waiting. SentinelOne PowerQuery and Carbon Black process searches have no cancel call: a search that outlives `--timeout` finishes on the tenant and expires there. An Elastic `kuery` query writes its preview alerts to `.preview.alerts-security.alerts-<space>`, as a preview in Kibana does; Kibana cleans that index up itself, and creates it when a preview first raises an alert, so on a Kibana where none has, the query reports `0 rows`. Credentials come from the platform file, as for `deploy`; an unset `$VAR` refuses the tenant before anything is sent. Rows are telemetry: nothing is written to disk unless you redirect stdout.

## Related

- [`opentide validate query`](./validate.md) — check that rule queries run, in CI
- MCP [`run_query`](../mcp/tools.md#run_query) — the same query from an agent
- [`DetectionRule.run_query`](../sdk/models.md#delegation-methods) — the same from Python
