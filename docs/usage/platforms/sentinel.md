---
title: Microsoft Sentinel
description: Connect a Sentinel workspace, write an analytics rule, and see what opentide checks and deploys.
---

# Microsoft Sentinel

A rule with a `sentinel` block becomes a Sentinel analytics rule, scheduled or near-real-time (NRT). You write its query in KQL.

| At a glance | Sentinel |
|-------------|----------|
| `--platform` | `sentinel` |
| Query language | KQL |
| Offline check | yes |
| Live check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

A tenant is one Sentinel workspace. Create the platform file:

```bash
opentide setup platforms --sentinel --yes
```

It writes `.opentide/configurations/platforms/sentinel.toml` with a commented-out tenant. Fill one in:

```toml title=".opentide/configurations/platforms/sentinel.toml"
[[tenants]]
name = "prod"
[tenants.setup]
resource_group = "rg-soc"
workspace_name = "soc-sentinel"
workspace_id = "$AZURE_WORKSPACE_ID"
azure_tenant_id = "$AZURE_TENANT_ID"
azure_subscription_id = "$AZURE_SUBSCRIPTION_ID"
azure_client_id = "$AZURE_CLIENT_ID"
azure_client_secret = "$AZURE_CLIENT_SECRET"
```

A `$NAME` value is read from that environment variable when opentide runs.

A tenant with no `strategies` takes both pull request and production runs. You can add a separate staging tenant: see [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

To sign in without a stored secret, set `auth = "oidc"`: see [client secret or OpenID Connect](../configuration.md#microsoft-entra-id-a-client-secret-or-openid-connect).

### Permissions

The credential is an Entra ID app registration. It needs roles on the workspace:

| To run | The app registration needs |
|--------|----------------------------|
| `deploy` | To read, write and delete analytics rules |
| `validate query --live`, `opentide query` | To read the workspace's logs, for example with **Log Analytics Reader** |

Check that the sign-in works:

```bash
opentide doctor --live
```

### Import the rules you already have

This command writes each analytics rule of the workspace to `Imported/` as an opentide rule:

```bash
opentide generate extract sentinel
```

## Write a rule

Add a `sentinel` block to a rule file:

```yaml title="objects/rules/windows-security-log-cleared.yaml"
configurations:
  sentinel:
    status: STAGING
    query: |
      SecurityEvent
      | where EventID == 1102
      | project TimeGenerated, Computer, Account
    scheduling:
      frequency: 1h
      lookback: 1h
    alert: {}
    grouping:
      event: SingleAlert
      alert:
        enabled: false
    entities:
      - entity: Host
        mappings:
          - identifier: FullName
            column: Computer
```

```bash
opentide validate --strict
```

A block needs `query`, `scheduling`, `alert` and `grouping`, even when `alert` is empty.

### Keys you set most

| Key | What it does |
|-----|--------------|
| `query` | The KQL |
| `scheduling.frequency`, `scheduling.lookback` | How often the rule runs and how far back it reads. Required, unless `nrt` is true |
| `scheduling.nrt` | `true` makes a near-real-time rule. `frequency`, `lookback` and `trigger` are then not sent |
| `trigger.operator`, `trigger.threshold` | How many results raise an alert |
| `alert.severity` | Defaults to `response.alert_severity`. `Critical` is sent as `High` |
| `alert.title` | Alert name format |
| `alert.suppression` | `false` (default) or a duration. `true` fails the deploy |
| `alert.create_incident` | Whether an alert opens an incident. Default `true` |
| `alert.techniques` | ATT&CK v18 ids, see [Sentinel techniques](#sentinel-techniques) |
| `alert.custom_details` | Extra alert properties: a list of `key` and `column` |
| `grouping.event` | `SingleAlert` or `AlertPerResult`. Required |
| `grouping.alert.enabled` | Group alerts into one incident. Required. When `true`, set `grouping_lookback` too |
| `entities` | Map result columns to Sentinel entities |

Durations are ISO 8601 (`PT1H`) or short (`30m`, `1h`, `1h10m`, `1d`). The [Sentinel specification](/docs/specifications/specs/platforms/sentinel-1.0/) lists every key.

## What opentide checks

### Offline

`opentide validate` parses the KQL and applies the limits Sentinel enforces. No tenant is needed.

| Code | Fails when |
|------|------------|
| `sentinel_frequency` | `frequency` is under 5 minutes or over 14 days |
| `sentinel_lookback` | `lookback` is outside the same range, or shorter than `frequency` |
| `sentinel_entity_mapping_limit` | There are more than 10 entity mappings, or more than 3 identifiers in one |
| `sentinel_custom_details_limit` | There are more than 20 custom details |
| `kql_rule_search_star` | The query uses `search *` |
| `kql_rule_union_star` | The query uses `union *` |
| `kql_rule_too_long` | The query is over 10,000 characters |
| `sentinel_attack_technique` | `alert.techniques` holds an id that is not in ATT&CK v18 |

- An NRT rule's `frequency` and `lookback` are not checked.
- A hunt query may use `search *` and `union *`. It gets the warnings `kql_unscoped_search` or `kql_unscoped_union`.
- A table name opentide does not know is `kql_unknown_table`: a note until the workspace has a `visibility.toml`, then a warning. `lint` reports it [once for all rules](../../cli/lint.md#undeclared-tables). A likely typo is `kql_table_misspelt`: a warning until you declare your log sources, then an error. To declare your own tables, see [log sources](../configuration.md#the-datasets-a-log-source-fills).

### On the tenant

```bash
opentide validate query --platform sentinel --live
```

Each query runs as a search for one row over the last minute. No rule is created.

A `403` from Log Analytics fails only that query, because it can apply to one table: see [a `403` from Log Analytics](../../cli/validate-query.md#a-403-from-log-analytics-or-graylog).

## Deploy

```bash
opentide deploy --strategy PREVIEW --platform sentinel --dry-run
```

- The analytics rule id is the rule's `metadata.uuid`, so opentide keeps no [deployment state](../concepts/deployment-state.md) for Sentinel.
- The display name and description are the rule's `name` and `description`.
- Deploy reads each rule first and does not write one the workspace already holds as sent.
- An update replaces the whole rule, so changes made to it in the portal are lost.
- A disabling status sets `enabled: false`.
- A deleting status deletes the analytics rule. A rule already gone is reported as `skipped`.
- A pull request and production address the same rule on a tenant that both reach.
- When a pull request closes unmerged, [`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) removes its staging copy.

### Drift

A disabled rule that the workspace does not hold reads `missing` in [`opentide drift`](../../cli/drift.md). Disabling writes the rule with `enabled: false`, which creates it.

### Sentinel techniques

Deploy sends the block's `alert.techniques`. When the block sets none, or an empty list, it sends the techniques of the rule's objective. The two are never merged, and the rule's own `techniques` field is not sent.

`alert.tactics` is sent when you set it. Otherwise the tactics come from the techniques that are sent. Stealth, Defense Impairment and ICS Evasion become `DefenseEvasion`.

A sub-technique is sent in `subTechniques` and its parent in `techniques`. For example, `T1556.009` sends both `T1556` and `T1556.009`.

`alert.techniques` takes ATT&CK v18 ids only, the version Sentinel uses. An id from the objective that Sentinel does not take is changed, with a `technique_newer_than_sentinel_attack` warning:

| Objective's id | What is sent |
|----------------|--------------|
| Newer than v18, replaced v18 ids | Those v18 ids (`T1685.002` as `T1562.008`) |
| Newer sub-technique that replaced none | Its v18 parent (`T1027.018` as `T1027`), or its newer parent's v18 replacement |
| Retired | The ids that replaced it, or nothing |
| Unknown to Sentinel, such as a typo | Nothing |

The warning is in the log and in the dry run's `warnings`. For a newer parent technique, it also lists where its sub-techniques map, so you can name the v18 id in the objective.

If validation rejects an id under the block, see [troubleshooting](../troubleshooting.md#a-technique-fails-only-under-configurationssentinelalerttechniques). `opentide generate extract sentinel` writes sub-techniques into `alert.techniques`, so an imported rule redeploys with the same ids.

<details>
<summary>Read a deployed rule with the Azure API</summary>

Deploy writes with ARM api-version `2025-10-01-preview`, because NRT rules exist only in preview versions. Stable versions do not return `subTechniques`. To see what was sent, `GET` the rule with a preview version.

</details>

## Backtest

```bash
opentide backtest --platform sentinel
```

The result is `replayed`: opentide runs your KQL over past days and applies the trigger and suppression as Sentinel does. See [how each platform is measured](../concepts/alert-budgets.md#platforms).

## Related

- [Exclusions](../concepts/exclusions.md): leave expected matches out of a rule
- [Alert budgets and backtesting](../concepts/alert-budgets.md)
- [Configuration](../configuration.md)
- [Sentinel specification](/docs/specifications/specs/platforms/sentinel-1.0/)
