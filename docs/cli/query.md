---
title: opentide query
description: Run a read-only query on your tenants and see the rows.
---

# opentide query

`query` runs a query on a platform's tenants and prints the rows. Use it to try a detection against real telemetry: a query you type, or the one a rule deploys.

## Run a query

```bash
opentide query --platform sentinel 'SecurityEvent | where EventID == 4688 | take 20'
opentide query --platform splunk --rule <rule-uuid> --tenant all --since 7d
opentide query --platform elastic --language eql --index 'logs-*' 'process where process.name == "cmd.exe"'
opentide --json query --platform microsoft_defender --file objects/rules/suspicious-lsass.yaml
```

[`validate query --live`](./validate-query.md) only checks that a query runs. `query` returns what it finds.

## Options

Give exactly one query: the `[QUERY]` argument (`-` reads stdin), `--query-file`, `--rule` or `--file`.

| Option | What it does |
|--------|--------------|
| `--platform` | Required. `sentinel`, `microsoft_defender`, `splunk`, `sentinel_one`, `crowdstrike`, `harfanglab`, `carbon_black_cloud`, `elastic`, `graylog`, `exabeam`, `google_secops` or `datadog`. `sysdig` has no query runner, `bitdefender` has no query runner and `rapid7` has no query runner yet |
| `--tenant <name>` | A configured tenant, repeatable, or `all` |
| `--rule <uuid>` | Run the query this rule deploys |
| `--file <path>` | Run the query of the rule in this file, saved or not |
| `--query-file <path>` | Read the query from a file |
| `--since <time>` | Look back this far: `15m`, `24h`, `7d`, `PT1H`. Default `24h` |
| `--from`, `--to` | An exact window: ISO-8601 (UTC if no offset) or relative, like `now-7d` |
| `--limit <n>` | Rows per tenant, 1 to 5000. Default `100` |
| `--language` | Elastic only: `esql` (default), `eql`, `lucene` or `kuery` |
| `--index` | Elastic index, CrowdStrike repository, Graylog stream or Datadog index. Repeatable |
| `--timeout <s>` | Seconds to wait for a search (SentinelOne, Carbon Black, CrowdStrike). Default `120` |
| `--columns` | Comma-separated columns to show |
| `--format` | `table` (default), `jsonl` or `csv` |

`--since` and `--from` cannot be used together. `--rule` is not supported for Google SecOps or HarfangLab.

### Choose a tenant

With one tenant configured, `query` uses it. With several, you must name one, or pass `--tenant all`. Otherwise it exits `2` and lists them, so you never reach production by accident.

Each tenant runs on its own: if one fails, the others still return rows. A rule's `tenants` list and a tenant's `strategies` do not limit a query.

## Run a rule's query

`--rule` and `--file` send what `deploy` would send, including the tenant's exclusions. `sent` in the JSON shows the result.

| Platform | What runs |
|----------|-----------|
| Splunk | The block's `query`, plus exclusions |
| SentinelOne correlation | Each sub-query as `sub-query 1`, `sub-query 2`. The correlation is not applied |
| Carbon Black | The query's lines joined with spaces |
| Elastic | The rule's language and index or data view |
| Graylog | The query on the block's `streams`, else the tenant's |
| Exabeam | Each sequence's filter, as `sequence 1`, `sequence 2` |
| Datadog | Each `queries[].query` |

`--language` and `--index` override the rule's own.

<details>
<summary>What is left out of a rule's query</summary>

- Elastic `threshold`, `new_terms` and `threat_match` rules run the event query only. `filters` and their exclusions are not applied, and the result says so. `machine_learning` rules have no query.
- Graylog's `aggregation` and `stream_categories` are not applied.
- Exabeam's condition, windows and grouping are not applied, and the result says so.

</details>

## Output

Each tenant shows its name, row count and a table of up to eight columns. Warnings go to stderr. An illustrative run:

```text illustrative
lab  2 rows
 host     count
 ──────────────
 ws-01    12
 ws-02    3

✓ 2 rows from 1 splunk tenant
```

One row more than `--limit` is requested, so a full result says `more matched; raise --limit` (`truncated: true` in JSON).

`--format jsonl` and `csv` write only rows to stdout, with a `_tenant` column, and `_label` for rules with several queries.

<details>
<summary>The JSON result</summary>

Illustrative, for a Splunk tenant:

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

- A failed tenant has `status: "failed"`, `error` and sometimes `detail` (the parser's message).
- `sent` appears when the query sent differs from yours. For a rule, `rule` (`uuid`, `name`, `queries`) replaces `query`.
- `partial: true` means rows may be missing, and `warnings` says why. SentinelOne, HarfangLab and Google SecOps give no such signal.
- An answer without a result list fails the tenant. Google SecOps's `{}` is 0 rows.

</details>

## Exit codes

| Exit | When |
|------|------|
| `0` | Every tenant answered, with or without rows |
| `1` | A tenant refused the query or could not be reached. The others' rows are still printed |
| `2` | The call could not run: no query or two, an unknown rule, tenant or language, a bad window, or no tenant configured |

A query file or stdin of 4 GiB or more also exits `2`.

## What runs on each platform

| Platform | Query language | Notes |
|----------|----------------|-------|
| Sentinel | KQL | Adds `\| take N+1` unless the query ends in `take` or `limit` |
| Defender | KQL | Window at most 30 days. Needs `ThreatHunting.Read.All` |
| Splunk | SPL | A one-off search job. `search` is added unless the query starts with `\|` |
| SentinelOne | PowerQuery | Adds `\| limit N+1` |
| Carbon Black | Lucene | Process search |
| CrowdStrike | CQL | Adds `\| head(limit=N+1)`. See [below](#crowdstrike) |
| HarfangLab | Source and filters | See [below](#harfanglab) |
| Elastic | ES\|QL, EQL, Lucene or KQL | See [below](#elastic-kql) |
| Graylog | Lucene (Graylog) | Newest first. `--index` names stream aliases |
| Exabeam | Exabeam Query Language | At most 3,000 rows. See [below](#exabeam) |
| Google SecOps | YARA-L 2.0 | At most 10,000 rows |
| Datadog | Datadog search syntax | `--index` names log indexes |

### HarfangLab

HarfangLab has no query language. Name a source, then filters that its telemetry API applies as written:

```text illustrative
processes process_name=powershell.exe agent.hostname=WS01
dns requested_name=example.org
processes pid__gte=1000 commandline__exact=whoami
```

Sources are `processes`, `binary`, `network`, `eventlog`, `dns`, `windows_authentications`, `linux_authentications` and `macos_authentications`. HarfangLab rules are Sigma or YARA, so `--rule` is refused.

<Callout type="warn" title="HarfangLab ignores filters it does not know">
A misspelt filter returns unfiltered rows. Read the warnings, and check that the rows match.
</Callout>

- A `*` in a value is not a wildcard.
- `__icontains`, `__contains`, `__startswith`, `__in` and `__regex` are refused. Use an exact value, `__exact`, or a range such as `pid__gte`.
- Give each field once. Set the window with `--since` or `--from`, not with `ordering`, `limit` or `offset`.

<details>
<summary>How filters are checked, and the time window</summary>

A filter is checked against the tenant's list of filters (`filters.wildcard`), including `__exact`, `__gte`, `__lte`, `__gt` and `__lt` on a listed field. The list is not complete, so an unlisted filter keeps the rows with a warning. A `*` that finds nothing warns too.

The window is read on `@event_create_date`, newest first. `binary` has no event date and uses `first_seen`.

</details>

### Elastic KQL

Kibana runs KQL only inside detection rules. So a `kuery` query is previewed as a rule: the rows are the alerts it raised, without `kibana.*` fields, with a warning.

ES|QL, EQL and Lucene return events. EQL and Lucene search `--index`, else the rule's index, else the tenant's `setup.index`.

### CrowdStrike

The API client needs `NGSIEM: Read` and `NGSIEM: Write`. With `Read` only, you get a `403`, as does a tenant without Next-Gen SIEM. The repository is `search-all` unless `--index` names another.

See [CrowdStrike's API reference](https://developer.crowdstrike.com/api-reference/collections/ngsiem/).

### Exabeam

The query is sent as the search `filter`, with all fields, or the columns a `SELECT` names. The API key needs **Search, Analyze and Export**. A larger `--limit` is capped, with a warning.

## What it changes on the tenant

`query` reads telemetry and saves no search or rule. It writes rows to disk only if you redirect them. Credentials come from the platform file, and an unset `$VAR` stops that tenant before anything is sent.

- SentinelOne, Carbon Black and Exabeam searches cannot be cancelled: after `--timeout`, they may finish on the tenant.
- An Elastic `kuery` preview writes alerts to `.preview.alerts-security.alerts-<space>`, which Kibana cleans up. On a Kibana that has no such index yet, it reports `0 rows`.

## Related

- [`opentide validate query`](./validate-query.md): check rule queries in CI
- MCP [`run_query`](../mcp/tools.md#run_query): the same from an agent
- [SDK workspace](../sdk/workspace.md): the same from Python
- [`opentide backtest`](./backtest.md): replay a rule over history
