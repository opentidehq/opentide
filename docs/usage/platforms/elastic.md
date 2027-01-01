---
title: Elastic Security
description: Connect Kibana and Elasticsearch, write a detection rule, and see what opentide checks and deploys.
---

# Elastic Security

A rule with an `elastic` block becomes an Elastic Security detection rule in Kibana. You write its query in ES|QL, EQL, Kibana KQL or Lucene.

| At a glance | Elastic |
|-------------|---------|
| `--platform` | `elastic` |
| Query language | Kuery / Lucene / EQL / ES\|QL |
| Offline check | yes |
| Live check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (native) |
| Exclusions | available (inline) |

opentide supports Kibana 8.19 and 9.x, self-managed, Elastic Cloud Hosted and Serverless.

## Connect a tenant

A tenant is one Kibana space and its Elasticsearch cluster. Create the platform file:

```bash
opentide setup platforms --elastic --yes
```

It writes `.opentide/configurations/platforms/elastic.toml` with commented-out tenants. Fill one in:

```toml title=".opentide/configurations/platforms/elastic.toml"
[[tenants]]
name = "prod"
[tenants.setup]
url = "https://kibana.example.com:5601"
elasticsearch_url = "https://es.example.com:9200"
api_key = "$ELASTIC_API_KEY"
```

A `$NAME` value is read from that environment variable when opentide runs.

A tenant with no `strategies` takes both pull request and production runs. You can add a separate staging tenant: see [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

### Tenant settings

| Key | What it does |
|-----|--------------|
| `url` | Kibana base URL, without `/s/<space>`. Required |
| `elasticsearch_url` | Elasticsearch URL of the same deployment. Required |
| `api_key` | The `encoded` value of an API key, as a variable. Required |
| `space` | Kibana space id. Default `default` |
| `index` | Index patterns for rules that name no index or data view |
| `tags` | Tags added to every rule on this tenant |
| `suppression` | `false` if your licence has no alert suppression (Basic). Default `true` |
| `version` | Lowest stack version the tenant reaches, such as `"8.19"`, `"9.5"` or `"serverless"` |
| `ssl` | TLS verification. Default `true` |

For a proxy, use `opentide --proxy`: a tenant `proxy` key is refused.

Set `version` to catch query syntax your stack is too old for. It is text, so quote it.

### Permissions

Use a dedicated, non-personal API key, because rules run with the privileges of the key that last wrote them.

| Privilege | Needed for |
|-----------|------------|
| Security rules management `All` in the space | `deploy`, `validate query --live` |
| `read` and `view_index_metadata` on the indices your rules query | `deploy`, `validate query --live` |
| `read` on `.preview.alerts-security.alerts-<space>` and `.internal.preview.alerts-security.alerts-<space>-*` | `validate query --live` |

Backtests need more: see [how each platform is measured](../concepts/alert-budgets.md#platforms). Check the key with:

```bash
opentide doctor --live
```

### Import the rules you already have

This command writes the custom rules of one space to `Imported/`:

```bash
opentide generate extract elastic --space default
```

Add `--include-prebuilt` to copy prebuilt rules as custom rules. See [`generate extract elastic`](../../cli/generate.md#generate-extract-elastic).

## Write a rule

Add an `elastic` block to a rule file:

```yaml title="objects/rules/volume-shadow-copies-deleted.yaml"
configurations:
  elastic:
    status: STAGING
    type: query
    query: 'process.name : "vssadmin.exe" and process.args : "delete" and process.args : "shadows"'
    index: [logs-endpoint.events.process-*]
    scheduling:
      interval: 5m
      lookback: 1m
```

```bash
opentide validate --strict
```

### Choose a rule type

`type` and `status` are required. `type` decides the language and which extra block you add:

| `type` | Name in Kibana | Query | Also required |
|--------|----------------|-------|---------------|
| `query` | Custom query | KQL or Lucene | |
| `eql` | Event correlation | EQL | |
| `esql` | ES\|QL | ES\|QL | |
| `threshold` | Threshold | KQL or Lucene | `threshold` |
| `new_terms` | New terms | KQL or Lucene | `new_terms` |
| `threat_match` | Indicator match | KQL or Lucene | `threat` |
| `machine_learning` | Machine learning | none | `machine_learning` |

For `query`, `threshold`, `new_terms` and `threat_match`, `language` is `kuery` (default) or `lucene`. Saved query rules are not supported.

<details>
<summary>Examples of the other rule types</summary>

```yaml
# ES|QL: the FROM clause selects the data, so no index
type: esql
query: |
  FROM logs-*
  | STATS failures = COUNT(*) BY source.ip
  | WHERE failures > 20
```

```yaml
# EQL: a sequence
type: eql
query: |
  sequence by host.id with maxspan=1m
    [process where process.name == "cmd.exe"]
    [network where process.name == "cmd.exe"]
index: [logs-endpoint.events.*]
```

```yaml
# Threshold: suppression takes a duration and no group_by
type: threshold
query: 'event.category : "authentication" and event.outcome : "failure"'
threshold:
  field: [source.ip]
  value: 20
suppression:
  duration: 1h
```

</details>

### Keys you set most

| Key | What it does |
|-----|--------------|
| `index` | A list of index patterns. Falls back to the tenant's `index`, then the space default |
| `data_view_id` | An existing data view, instead of `index` |
| `filters` | Extra query filters |
| `scheduling.interval` | How often the rule runs. Default `5m` |
| `scheduling.lookback` | Extra overlap added to `interval`. Default `1m` |
| `scheduling.max_alerts` | Alerts per run. Kibana's default is 100 |
| `severity` | Defaults to `response.alert_severity`, else `Informational` |
| `risk` | 0 to 100. Defaults from the severity |
| `suppression` | `group_by` (1 to 3 fields) and `duration`. Needs Platinum or a project tier that has it |
| `guide.investigation`, `guide.setup` | Markdown guides |
| `exceptions`, `actions` | Exception lists; notifications and response actions |

<Callout type="warn" title="lookback is not the whole window">
In Sentinel, `lookback` is everything a run reads. In Elastic it is added to `interval`: `5m` and `1m` read six minutes.
</Callout>

Durations are short (`30s`, `5m`, `1h10m`, `14d`) or ISO 8601 (`PT5M`). The [Elastic specification](/docs/specifications/specs/platforms/elastic-1.0/) lists every key, and the severity and risk table.

## What opentide checks

### Offline

`opentide validate` checks the block's shape and parses the query in its language. No tenant is needed. For example, `index` and `data_view_id` together fail with `index_xor_data_view`.

ES|QL is checked against the lowest `version` of the rule's tenants.

### Elastic live validation and deploy

```bash
opentide validate query --platform elastic --live
```

`--live` previews each rule in Kibana and runs the cluster checks below. A preview creates no rule, but writes any alerts to `.preview.alerts-security.alerts-<space>`.

| The tenant answers | Result |
|--------------------|--------|
| Preview errors | The rule fails |
| Preview warnings, such as a missing index | Warnings |
| `400` or another error status | The rule fails |
| `401`, `403` or a missing preview privilege | The tenant fails and its other rules are skipped |

For Lucene queries, Elasticsearch also parses the text, because the Kibana preview accepts broken Lucene. If the indices do not exist yet, you get a warning.

The same cluster checks run before **every deploy** of a rule:

| Check | The rule fails when | Only a warning when |
|-------|---------------------|---------------------|
| ES\|QL, run with `LIMIT 0` | It does not parse, or fails verification against existing data | No index matches `FROM` yet |
| `data_view_id` | The data view cannot be read. opentide never creates one | |
| `suppression.group_by`, threshold and new terms fields | A field is missing or cannot be aggregated | The indices are empty |
| Timestamp fields (`overrides.timestamp`, `eql.timestamp_field`) | The field is not a date | The field is not mapped yet |
| Indicator match mapping fields | A field is not searchable | The field is not mapped yet |
| [Exclusions](../concepts/exclusions.md), on every type but `esql` | Elasticsearch cannot run their filter on one of the rule's indices | The indices are empty or on a remote cluster, or the rule names none |

For ES\|QL, `group_by` fields must be columns of the query. A rule with no index or data view skips the aggregation check, with a warning.

An exclusion on a field an index maps as a date, number, IP address or boolean takes `is` with a value of that type: a number or boolean without quotes, an IPv4 address, or a date without a time. `contains`, `starts_with` and `ends_with` need a keyword field. A disabled rule searches nothing, so the exclusion check waits until a deploy enables it.

A rule that fails is not created or updated, later rules are still checked, and the command exits `1`.

### Advice on settings

`opentide lint`, your editor and `--live` warn about these. They do not fail `validate`.

| Code | Warns when |
|------|------------|
| `lookback_zero` | `lookback` is `0`, so late events are missed |
| `lookback_long` | `lookback` is over `1h` |
| `threshold_lookback` | A threshold rule's `lookback` is over its `interval` |
| `esql_metadata_id` | A non-aggregating ES\|QL query has no `METADATA _id` |
| `risk_band` | An explicit `risk` is outside its severity's range |
| `eql_maxspan_window` | An EQL `maxspan` is over `interval` plus `lookback` |
| `eql_maxspan_lookback` | An EQL `maxspan` is over `lookback` |
| `technique_not_enterprise` | A Mobile or ICS technique is left out |

With `suppression = false` on the tenant, a rule that sets `suppression` warns `suppression_omitted_basic_license`.

## Deploy

```bash
opentide deploy --strategy PREVIEW --platform elastic --dry-run
```

- The Kibana `rule_id` is the rule's `metadata.uuid`, so opentide keeps no [deployment state](../concepts/deployment-state.md) for Elastic.
- A disabling status sets `enabled: false`. A deleting status deletes the rule.
- ATT&CK techniques come from the rule's `techniques` and its objective's. Enterprise ones only.
- Every rule is tagged `opentide`, then the tenant's `tags` and the block's.
- When a pull request closes unmerged, [`deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) removes its staging copy. It needs the rule's `opentide` tag, so keep it.

### What an update keeps

An update replaces the whole rule. A key your block leaves out goes back to Kibana's default.

Kibana's settings for these are kept when the block has no `actions` or `exceptions` table:

- notification and response actions, and the Timeline template (`actions`)
- attached exception lists (`exceptions`)

When your block has one of these tables, it owns those settings. What you remove from the table is removed from Kibana.

[`opentide drift`](../../cli/drift.md) does not report the settings an update keeps.

### Changing a rule's type

Kibana cannot change `type`, so deploy deletes the rule and creates it again. The `rule_id` stays, and the execution history restarts.

On production's rule, a pull request run does not do this. The row is `skipped` with `deployment_state_shard_kept`, and the production run makes the change after the merge.

### Prebuilt rules

Deploy never changes an Elastic prebuilt rule: it reports an error. If it cannot tell whether a rule is prebuilt, it fails with `get_elastic_rule_failed`.

## Backtest

```bash
opentide backtest --platform elastic
```

The result is `native`: Kibana's rule preview replays the rule. Machine learning rules cannot be backtested. See [how each platform is measured](../concepts/alert-budgets.md#platforms).

## Related

- [Exclusions](../concepts/exclusions.md): leave expected matches out of a rule
- [Alert budgets and backtesting](../concepts/alert-budgets.md)
- [Configuration](../configuration.md)
- [Elastic specification](/docs/specifications/specs/platforms/elastic-1.0/)
