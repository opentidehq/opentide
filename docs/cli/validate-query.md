---
title: opentide validate query
description: Check your queries offline, or against your tenants with --live.
moved:
  --live: /docs/cli/validate-query/#check-on-your-tenants-with---live
---

# opentide validate query

`validate query` finds queries that a platform would reject. Use it while you write a detection, and in CI before a deploy.

```bash
opentide validate query
opentide validate query --file hunting/lsass.kql
opentide validate query --platform sentinel --live
```

## Offline or live

| | Offline (default) | `--live` |
|---|---|---|
| Needs | Nothing: no tenant, no network | Tenant credentials |
| Checks | Every platform, or `--platform` | One platform (`--platform` is required) |
| Who judges the query | opentide's offline checker | Your tenant |

The offline check is the same one [`opentide validate`](./validate.md#queries) runs, and it also takes a query file.

### Supported platforms

Live query validation works on **eleven platforms**; the offline engine on fourteen, eleven of them the same:

| Platform | `--live` | Offline | Backtest |
|----------|:--------:|:-------:|:--------:|
| `sentinel` (KQL) | ✅ | ✅ | available (replayed) |
| `microsoft_defender` (KQL) | ✅ | ✅ | available (replayed) |
| `elastic` (Kuery, Lucene, EQL, ES\|QL) | ✅ | ✅ | available (native) |
| `splunk` (SPL) | ✅ | ✅ | available (replayed) |
| `sentinel_one` (S1QL) | ✅ | ✅ | available (estimated) |
| `carbon_black_cloud` (Lucene) | ✅ | ✅ | available (estimated) |
| `sysdig` (Falco) | ❌ `supported: false` | ✅ | no |
| `crowdstrike` (CQL) | ❌ `supported: false` | ✅ | available (replayed) |
| `harfanglab` (Sigma, YARA) | ✅ Sigma rules only | ✅ | no |
| `bitdefender` (YARA) | ❌ `supported: false` | ✅ YARA | no |
| `graylog` (Lucene, Graylog dialect) | ✅ | ✅ | available (replayed) |
| `exabeam` (Exabeam Query Language) | ✅ the filter, through Search | ✅ | available (replayed) |
| `google_secops` (YARA-L 2.0) | ✅ `verifyRuleText` | ✅ YARA-L | available (native) |
| `datadog` (Datadog search syntax) | ✅ the whole rule, through `rules/validation` | ✅ | available (estimated) |

A platform without a live check reports `supported: false`. See [Backtest](./backtest.md) for the last column.

## Exit codes

| Exit | Meaning |
|------|---------|
| `0` | Every query passed, or there was nothing to check (`skipped`) |
| `1` | A query was rejected or timed out, or a tenant could not be reached or refused |
| `2` | Wrong flags, no tenant to check on, or queries the tenant could not verify |

## Options

| Flag | What it does | Applies to |
|------|--------------|------------|
| `--platform <id>` | Check one platform. Required with `--live` | both |
| `--live` | Check on the platform's tenants | live |
| `--changed` | Check only the rule files [this run changed](#which-rules-are-checked) | both |
| `--file <path>` | Check one rule file or [query file](#check-a-query-file). Repeatable | both |
| `--uuid <uuid>` | Check one rule. Repeatable | both |
| `--position <where>` | `search` (default) or `rule`: how to read a query file | offline |
| `--queries <mode>` | Report rejected queries as `error` (default) or `warn` | offline |
| `--strict` | Fail on warnings too | offline |
| `--strategy <name>` | Only rules that a `PREVIEW` or `RELEASE` run deploys. Repeatable | live |
| `--wide` | Ignore rule status, except `DISABLEMENT` and `DELETION` | live |
| `--check-timeout <s>` | Seconds each query may wait on the tenant | live |

`--changed` cannot be combined with `--file` or `--uuid`. A flag used in the wrong mode exits `2`, and so does `--queries off`. `--queries` and `--strict` typed before `query` carry over, as in `opentide validate --queries warn query`.

## Query validation

```bash
opentide validate query --platform splunk --changed
opentide validate query --file objects/rules/example.yaml --queries warn
```

A rejected query shows where the problem is. This sample is illustrative:

```text illustrative
error[kql_unknown_operator]: unknown tabular operator 'wher'
   ╭─▶ objects/rules/ci-key-used-outside-ci.yaml:31:9
   │
30 │       | summarize Reads = count() by UserIdentityUserName, SourceIpAddress
31 │       | wher Reads > 3
   │         ━━━━━━━━━━━━━━
   │
   ╰─ help: did you mean "where"?

✗ 1 error in 1 file · 3 queries checked
→ opentide explain kql_unknown_operator · how to fix it
→ opentide validate query · check again
```

`opentide explain <code>` describes each code. A rejected query exits `1` with `failure.code` `issues_found`, unless you pass `--queries warn`. Slow or deprecated styles are [`lint`](./lint.md#queries) findings.

It checks each rule's queries and hunts (`response.procedure.searches[]`), whatever the rule's status or whether the platform is enabled. Hunts for HarfangLab, Sysdig and Bitdefender have no offline check. Your editor shows the same findings as you type: see [`opentide lsp`](./lsp.md).

### Offline: the analysis engine

| Platform | What is checked |
|----------|-----------------|
| `sentinel` | KQL, with Sentinel tables |
| `microsoft_defender` | KQL, with Defender tables and the columns the rule needs |
| `splunk` | SPL, with your search macros expanded |
| `elastic` | ES\|QL, EQL, Kibana KQL or Lucene |
| `sentinel_one` | S1QL 2.0 in rules, PowerQuery in hunts |
| `carbon_black_cloud` | Lucene, Carbon Black dialect |
| `sysdig` | Falco conditions, exceptions, macros and lists |
| `crowdstrike` | CQL |
| `harfanglab` | YARA and Sigma, HarfangLab profiles |
| `bitdefender` | YARA, Bitdefender profile |
| `graylog` | Lucene, Graylog dialect |
| `exabeam` | Exabeam Query Language |
| `google_secops` | YARA-L 2.0 |
| `datadog` | Datadog search syntax |

<details>
<summary>Microsoft, Splunk and Elastic details</summary>

- Defender: entities, actions, custom details and `{{Column}}` placeholders are checked against the query's columns, when they can be worked out. Codes: `microsoft_defender_column_not_in_output` and `microsoft_defender_required_columns`.
- `microsoft_defender_column_type` is a lint warning, and `microsoft_defender_unprojected_output` a lint note.
- Splunk: macros come from `[[macros]]` in `platforms/splunk.toml` or a tenant snapshot, and each definition is checked too. See [Splunk](../usage/platforms/splunk.md).
- Elastic: the block's `type` and `language` choose the language. `KQL("…")` and `QSTR("…")` inside ES|QL are checked too.
- Elastic: ES|QL is checked against the lowest `setup.version` of the block's tenants.
- Elastic hunts use their `language` (`kuery`, `lucene`, `eql` or `esql`). Without a known one they are not checked, and `validate` reports [`search_language`](./diagnostics.md#search_language).

</details>

<details>
<summary>Sysdig, CrowdStrike, SentinelOne and other details</summary>

- Sysdig: Falco default macros and lists are known. With a snapshot from [`opentide sync sysdig`](./sync.md), names are checked against the tenants instead.
- CrowdStrike: rule queries also get the correlation-rule checks (`cql_correlate_aggregate`). Hunts and `.cql` files are plain LogScale.
- CrowdStrike: the check never reads your tenant, so an unknown field, lookup or saved search is not reported. Only near misses of known fields are.
- SentinelOne: `single_event.query` and `sub_queries[].query` are checked. The length and leading `!` checks apply to sub-queries only.
- HarfangLab: YARA means the `yara.signature` or the rule built from the decomposed form, checked as YARA-X 1.x. Syntax only YARA-X has is refused (`yara_x_only_syntax`).
- HarfangLab: a `.yml` or `.yaml` file is Sigma only with `--platform harfanglab`, when it has `detection` and `logsource`, `correlation` or `filter`, and no opentide schema.
- Exabeam: rule sequences refuse `SELECT`, `GROUP-BY` and pipes (`exabeam_advanced_in_rule`). Hunts and `.exabeam` files allow them.
- Datadog: in rules, `*:term` is an error (`datadog_full_text_in_rule`) and `#name` a warning (`datadog_calculated_field_in_rule`).
- Google SecOps: the block's sections are checked as the one rule that deploy builds.

</details>

### Check a query file

A query file holds one query. Its extension names the language: `.kql`, `.spl`, `.esql`, `.eql`, `.kuery`, `.lucene`, `.falco`, `.cql`, `.s1ql`, `.yar`, `.yara`, `.exabeam`, `.yaral`, `.yl2`, `.datadog` or `.sigma`.

```bash
opentide validate query --platform sentinel --file hunting/lsass.kql --position rule
```

- `--platform` picks the dialect, such as Defender's tables or Graylog's Lucene.
- `--position rule` checks the file as that platform's rule query, not as a hunt. It needs `--platform`.
- A missing file, or a language the platform does not use, exits `2`.
- A file that is empty or not UTF-8 fails with exit `1`.

<details>
<summary>What --position rule changes</summary>

| File | Checked as |
|------|------------|
| `.cql` | A Next-Gen SIEM correlation rule |
| `.exabeam` | A sequence filter |
| `.datadog` | A detection rule query |
| `.yaral` | The rule a Google SecOps block assembles |
| `.kql` with `--platform sentinel` | A scheduled analytics rule |

Other languages are checked as a search. An `.s1ql` file is always a rule body. `--position` with `--live`, or without a query file, exits `2`.

</details>

<details>
<summary>Offline results and JSON</summary>

- A passing run ends `✓ 3 queries valid`. With nothing to check, the result is `skipped` (exit `0`).
- An unknown Splunk macro that your tenant may hold is a warning (`splunk_macro_unknown`, `splunk_macro_arity`). It fails only under `--strict`.
- A rule file that is not valid YAML or UTF-8 is a `yaml_parse` error.
- If the checker cannot load, the run fails with `engine_unavailable`.
- `--json` reports `mode` (`offline`), `queries_validated`, `queries`, `diagnostics`, `engine` and `summary`.
- Each `queries` entry has `path`, `platform`, `language`, `field_path`, `line`, `column` and `errors`. Diagnostics use the [diagnostic fields](./validate.md#diagnostic-fields).

</details>

## Check on your tenants with `--live`

```bash
opentide validate query --platform splunk --live --changed
```

Each rule query goes to the tenants a deploy would send it to, with the tenant's exclusions applied. No check saves a search or creates a rule.

| Platform | How the tenant checks it |
|----------|--------------------------|
| `sentinel`, `sentinel_one` | A search for one row over the last minute |
| `microsoft_defender` | The same, and fails output that lacks the columns a detection needs |
| `splunk` | `search/parser`, with macros and lookups. No search job runs |
| `carbon_black_cloud` | `search_validation`. No process search runs |
| `elastic` | A Kibana preview of the compiled rule. See [Elastic](../usage/platforms/elastic.md) |
| `harfanglab` | A dry run of each Sigma rule's create. YARA rules are left out. See [HarfangLab](../usage/platforms/harfanglab.md) |
| `graylog` | Graylog's query check |
| `exabeam` | The filter, through Search |
| `google_secops` | Google's compiler (`verifyRuleText`) |
| `datadog` | The whole rule, through `rules/validation`. See [Datadog](../usage/platforms/datadog.md) |

SentinelOne checks each correlation sub-query on its own. With `--platform datadog`, `.datadog` query files can be sent on their own. Other query files are refused with `--live`.

Google SecOps reports compile errors as `google_secops_compile_error`, warnings as `google_secops_compile_warning`, and a disallowed `run_frequency` as `google_secops_run_frequency_not_allowed`.

### Which rules are checked

By default, every rule file in the rules folder whose status deploys as `PREVIEW`, `RELEASE` or `UNIVERSAL`. Rules being disabled or deleted send nothing. `--wide` also checks `INERT` rules.

| Narrow with | What is checked |
|-------------|-----------------|
| `--changed` | The rule files a deploy of the same run would read |
| `--file`, `--uuid` | The rules you name. One that matches nothing fails with exit `1` |
| `--strategy` | The rules that run deploys, on the tenants that accept it |

`--changed` reads this diff:

| Where you run it | Changed files are |
|------------------|-------------------|
| Pull or merge request | The diff from the merge base |
| Other GitHub Actions, GitLab CI or Azure Pipelines run | The pushed commits |
| Your machine | The last commit |

- On your machine, uncommitted files are left out, with a warning. Commit them or pass `--file`.
- When no changed rule has a block for the platform, the result is `skipped` (exit `0`).
- On a push, `OPENTIDE_PUSH_BASE` names where the diff starts. A wrong value exits `2`. See [CI/CD](../usage/workflows/ci-cd-deploys.md#which-commits-an-azure-push-deploys).
- `--json` reports `scope` as `changed` or `selected`, and lists unmatched targets under `unmatched`.

The [generated pipelines](../usage/workflows/ci-cd.md) pass `--changed`.

### Which tenants are checked

A rule is checked on the tenants that accept the strategy its status maps to. See [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md).

| Rule status | Checked on |
|-------------|------------|
| `DEVELOPMENT` (`PREVIEW`) | Tenants that accept `PREVIEW` |
| `PRODUCTION` (`RELEASE`) | Tenants that accept `RELEASE` |

A `manual` tenant checks only rules that list it under `tenants`. A rule's `tenants` list limits it to those tenants.

| Situation | Result |
|-----------|--------|
| No rules for the platform | `skipped`, exit `0` |
| Your `--strategy` leaves no rule with a tenant | `skipped`, exit `0` |
| Rules exist but reach no configured tenant | `skipped`, exit `2` (`no_tenant_reached`) |

<details>
<summary>Rules that a push is about to promote</summary>

On a CI push that the production deploy will promote, changed rules are checked with their promoted status. That needs `--changed`, a `RELEASE` run and promotion enabled in `deployment.toml`.

With `--debug` or `OPENTIDE_DEBUG=1`, the whole rules folder is promoted for the preview. The `promotion_previewed` log line counts them. Nothing is written.

</details>

A passing run ends `✓ 4 queries valid on 2 tenants`. This `--json` sample is illustrative:

```json illustrative
{
  "platform": "sentinel",
  "mode": "live",
  "status": "passed",
  "message": "4 queries valid on 2 tenants",
  "strategies": ["PREVIEW", "RELEASE"],
  "queries_validated": 4,
  "queries_per_tenant": { "Staging": 2, "Production": 2 },
  "summary": { "queries": 4, "tenants": 2 }
}
```

## When a live check fails

| `failure.code` | What happened | Exit |
|----------------|---------------|:----:|
| `query_rejected` | A tenant refused a query | `1` |
| `query_check_timeout` | Every failed check timed out | `1` |
| `credential_unset` | A credential variable is not set. No query is sent | `1` |
| `tenant_unreachable` | The tenant cannot be reached | `1` |
| `authentication_failed` | The tenant refused the check itself | `1` |
| `yaml_parse` | A rule file is not one YAML mapping. No tenant is asked | `1` |
| `command_failed` | A setup that cannot be used, a cancelled run or a crash | `1` |
| `query_unverified` | Only server errors or rate limits | `2` |
| `no_tenant_reached` | No configured tenant for the rules | `2` |

A run that stops on a tenant still lists the queries it rejected before.

### Rejected queries

The other rules are still checked. Each rejection is logged as `query_rejected`, and `--json` lists it under `rejected`:

- `rule`, `name`, `platform`, `tenant`
- `file` and `line` of the `query` key (`null` when the rule has no file)
- `message`, the platform's own words, also listed in `errors`

In CI, each one is also an annotation on the rule file and a row of the job summary. See [`opentide explain query_rejected`](./diagnostics.md#query_rejected).

<details>
<summary>Sample of a rejected query in JSON</summary>

Illustrative:

```json illustrative
{
  "platform": "splunk",
  "mode": "live",
  "status": "failed",
  "message": "Queries rejected on splunk · 3 checked on 1 tenant",
  "rejected": [
    {
      "rule": "00000000-0000-4000-8046-000000000002",
      "name": "Splunk unknown command rule",
      "tenant": "lab",
      "platform": "splunk",
      "file": "rules/unknown-command.yaml",
      "line": 14,
      "status": "failed",
      "errors": ["Splunk refused the query: Unknown search command 'badcommand'."],
      "warnings": [],
      "message": "Splunk refused the query: Unknown search command 'badcommand'."
    }
  ],
  "failure": { "code": "query_rejected" }
}
```

</details>

### A tenant that cannot be reached

A refused connection, a DNS, TLS or proxy failure or a connect timeout stops the run with exit `1`. Tenants not yet started are not checked. `--json` gives `tenant`, `host`, `message` and `advice`.

If the vendor SDK will not import, reinstall with `pip install --force-reinstall opentide`. A platform with no `[[tenants]]` entry fails and names the file to edit.

### A tenant that refuses the check

A `401` or `403`, a refused sign-in or a missing permission fails the tenant, not the query. Its other rules are not sent, and the next tenant is still checked. Check the credentials in the tenant's configuration file.

`--json` names the `tenant` and `host`, plus `refused_tenants` when there are several. `queries_validated` and `queries_rejected` count the queries that were checked.

Defender needs `ThreatHunting.Read.All`. Elastic also needs the preview privilege.

### A `403` from Log Analytics or Graylog

These two answer `403` both for a whole tenant and for one table or stream. So opentide fails only that query, as `query_rejected`.

If every query is rejected with `403`, the identity lacks access:

- Log Analytics: grant the Log Analytics Reader role on the workspace, or [table-level access](https://learn.microsoft.com/azure/azure-monitor/logs/manage-table-access).
- Graylog: grant read access to the streams the rules name, and the search permission its log names.

### Slow queries and timeouts

Set `max_runtime` under `[queries]` in [`lint.toml`](./lint.md#configuration) to find the queries that cost too much. When Sentinel, Elastic or Datadog's Logs Search says a query ran longer, the run reports [`query_slow_measured`](./diagnostics.md#query_slow_measured). It is in the log, the job summary and the CI annotations, and never changes the exit code. In `--json` each one is an entry of `lints`, with the keys of a [`lint` finding](./lint.md#json-findings) and `tenant`, `run_time_ms` and `max_runtime_ms`.

Each query has `--check-timeout` seconds on the tenant. The default is `OPENTIDE_QUERY_CHECK_TIMEOUT`, else `120`.

A value that is not a positive number exits `2` (`usage_invalid_value`). Sentinel searches stop at 600 seconds at most.

A query with no answer in time fails alone, and the others run. It is listed under `timed_out` with code `query_check_timeout`, logged as `query_check_timed_out`. No answer means one of these:

- The tenant sent nothing back in time.
- A gateway answered `502`, `503` or `504`, or with another page after 30 seconds or more.
- An asynchronous search was still running at the deadline.

Three such queries in a row, or a tenant that answers none, mark the tenant unreachable and stop the run. If the tenant is up and only slow, raise the timeout. See [`opentide explain query_check_timeout`](./diagnostics.md#query_check_timeout).

For Splunk, an HTML page that comes back quickly with another status usually means the tenant's `url` or `port` is wrong.

### Server errors and rate limits

A `5xx`, a `408` or `429` that lasts, or an answer that is not the platform's says nothing about your query. That check is **unverified**: run it again. It is listed under `unverified` and logged as `query_unverified`.

A run whose only failures are unverified exits `2`. A rejected query or timeout wins, and exits `1`. See [`opentide explain query_unverified`](./diagnostics.md#query_unverified).

<details>
<summary>Retries and concurrency</summary>

Read-only checks are retried up to three times on `408`, `429`, `502`, `503` and `504`, honouring `Retry-After`. A `500` and a timeout are not retried. This covers Log Analytics, Defender hunting, the Splunk parser, Carbon Black, Graylog and Elasticsearch searches.

Up to four tenants of a platform are checked at once (one at a time for Elastic and Google SecOps), each one query at a time. Results and log lines follow the configuration's order, so a slow tenant delays those after it.

Log events are `validating_query`, `valid_query`, `query_validation_warning`, `query_rejected`, `query_check_timed_out`, `query_slow_measured` and `tenant_check_refused`.

</details>

## Related

- [`opentide query`](./query.md): run a query and see the rows
- [`opentide validate`](./validate.md)
- [`opentide lint`](./lint.md): query style
- [CI/CD](../usage/workflows/ci-cd.md)
