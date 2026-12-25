---
title: Microsoft Defender
description: Connect a Defender tenant, write a custom detection, and see what opentide checks and deploys.
---

# Microsoft Defender

A rule with a `microsoft_defender` block becomes a Defender XDR custom detection rule. You write its advanced hunting query in KQL.

| At a glance | Microsoft Defender |
|-------------|--------------------|
| `--platform` | `microsoft_defender` |
| Query language | KQL |
| Offline check | yes |
| Live check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

Create the platform file:

```bash
opentide setup platforms --microsoft-defender --yes
```

It writes `.opentide/configurations/platforms/microsoft_defender.toml` with a commented-out tenant. Fill one in:

```toml title=".opentide/configurations/platforms/microsoft_defender.toml"
[[tenants]]
name = "prod"
[tenants.setup]
tenant_id = "$MDE_TENANT_ID"
client_id = "$MDE_CLIENT_ID"
client_secret = "$MDE_CLIENT_SECRET"
```

A `$NAME` value is read from that environment variable when opentide runs. `setup` also takes `ssl` (default `true`). There is no URL to set.

A tenant with no `strategies` takes both pull request and production runs. You can add a separate staging tenant: see [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

To sign in without a stored secret, set `auth = "oidc"`: see [client secret or OpenID Connect](../configuration.md#microsoft-entra-id-a-client-secret-or-openid-connect).

### Permissions

Register one app in Entra ID. Give it these Microsoft Graph **application** permissions, with admin consent:

| Permission | Needed for |
|------------|------------|
| `CustomDetection.ReadWrite.All` | `deploy`, `--prune`, `doctor --live`, `generate extract` |
| `ThreatHunting.Read.All` | `validate query --live`, `opentide query`, `backtest` |

Check that the sign-in works:

```bash
opentide doctor --live
```

### Import the rules you already have

This command writes each custom detection to `Imported/` as an opentide rule, with its techniques:

```bash
opentide generate extract defender
```

A rule opentide deployed keeps its `uuid`, so deploying the file updates the same rule. Any other rule is reported with `defender_import_new_uuid`: deploying its file creates a new rule. [Delete or rename the original](#upgrade-from-rules-under-another-id) first.

## Write a rule

Add a `microsoft_defender` block to a rule file:

```yaml title="objects/rules/powershell-runs-an-encoded-command.yaml"
configurations:
  microsoft_defender:
    status: STAGING
    query: |
      DeviceProcessEvents
      | where FileName in~ ("powershell.exe", "pwsh.exe")
      | where ProcessCommandLine has "-EncodedCommand"
      | project Timestamp, DeviceId, ReportId, DeviceName, ProcessCommandLine
    schedule:
      frequency: 1H
    entities:
      hosts:
        - device_id: DeviceId
          name: DeviceName
```

```bash
opentide validate --strict
```

Defender needs certain columns in the output, such as `Timestamp`, `DeviceId` and `ReportId` for a device table. `validate` checks this.

### Keys you set most

| Key | What it does |
|-----|--------------|
| `query` | The KQL. Required |
| `schedule.frequency` | `NRT`, `<n>H` or `<n>D`, such as `1H`. Required |
| `schedule.lookback` | How far back each run reads, `<n>H` or `<n>D`. Left out, Defender picks it |
| `alert.title`, `alert.description` | Default to the rule's `name` and `description` |
| `alert.severity` | Defaults to `response.alert_severity`, else `Medium`. `Critical` is sent as `high` |
| `alert.recommendation` | Recommended actions text |
| `alert.techniques` | ATT&CK ids, see [Microsoft Defender techniques](#microsoft-defender-techniques) |
| `alert.custom_details` | Map of detail name to result column |
| `alert.grouping` | `alert_per_event` (default) or `single_alert`, one alert per run |
| `entities` | Result columns mapped to hosts, accounts, files, IP addresses and more |
| `actions` | Automated response actions, such as `isolate_devices` or `disable_users` |
| `scope.device_groups` | Device groups the rule applies to. Left out: every device |
| `incident.exclude_from_correlation` | `true`: each alert opens its own incident |

A column name is written exactly as your query outputs it. The [Microsoft Defender specification](/docs/specifications/specs/platforms/microsoft-defender-1.0/) lists every key, entity and action.

<Callout type="warn" title="Actions act on your estate">
Defender runs `actions` on what the rule detects, without asking. Tune the query before you add one.
</Callout>

<details>
<summary>The lookback Defender applies to XDR data</summary>

Microsoft documents a fixed lookback for rules that read Defender XDR data: 30 days at `24H`, 48 hours at `12H`, 12 hours at `3H`, four hours at `1H`. Graph accepts other values, so nothing warns you.

</details>

## What opentide checks

### Offline

`opentide validate` parses the KQL, checks the block, and compares its column names with the query's output. No tenant is needed.

| Code | Fails when |
|------|------------|
| `microsoft_defender_required_columns` | The output lacks a column a custom detection needs |
| `microsoft_defender_column_not_in_output` | The block names a column the query does not return |
| `microsoft_defender_frequency` | `frequency` is not `NRT`, `<n>H` or `<n>D` |
| `microsoft_defender_lookback` | `lookback` is over 30 days, shorter than `frequency`, or set with `NRT` |
| `microsoft_defender_custom_details_limit` | There are more than 20 custom details, or their names pass 4 KB |
| `microsoft_defender_placeholder_limit` | The title or description references more than three `{{Column}}` names |
| `microsoft_defender_entity_identifier` | One entity mapping sets more than four fields |
| `kql_unknown_table` | The query reads a table opentide does not know |

The column checks apply when opentide can work out the query's output. To declare your own tables, see [log sources](../configuration.md#the-datasets-a-log-source-fills).

These findings are advice:

| Code | Says | Reported by |
|------|------|-------------|
| `microsoft_defender_no_entities` | The alert names no device, user or mailbox | `validate` (warning) |
| `microsoft_defender_impacted_asset_identifier` | A host or account mapping may not identify anyone | `validate` (warning) |
| `microsoft_defender_column_type` | A mapped column has a type that holds no identifier | `lint` |
| `microsoft_defender_nrt_query` | An `NRT` query breaks a near-real-time condition | `lint`, editor |
| `microsoft_defender_unprojected_output` | Extra output columns become entity mappings Defender may refuse | `lint` (note) |

### On the tenant

```bash
opentide validate query --platform microsoft_defender --live
```

Each query runs as a search for one row over the last minute. It also fails a query that lacks the required columns.

A `403` fails the whole tenant: the app registration lacks `ThreatHunting.Read.All`.

## Deploy

```bash
opentide deploy --strategy PREVIEW --platform microsoft_defender --dry-run
```

### Microsoft Defender rules

The Defender rule id is `opentide-` followed by the rule's `metadata.uuid` in lowercase. opentide therefore keeps no [deployment state](../concepts/deployment-state.md) for Defender. It uses the Microsoft Graph **beta** custom detection API.

| Status of the rule | What happens |
|--------------------|--------------|
| Deploys | The rule is created or updated. A rule the tenant already holds as sent is `unchanged` |
| Disables | The rule is set to `status: disabled`. If it is not on the tenant, it is `skipped` |
| Deletes, or `--prune` | The rule is deleted. If it is not on the tenant, it is `skipped` |

An update replaces the rule. Entity mappings, actions or a scope added in the portal are removed. The `microsoft_defender_rule_updated` log event lists what differed, in `changed`.

Removing a key from the block resets it on the next update:

- `alert.grouping` goes back to `alert_per_event`.
- `incident.exclude_from_correlation` is switched off.
- Custom details, device groups, entities and actions are emptied.
- `schedule.lookback` goes back to the fixed value Defender applies to the frequency.

No lookback is sent for `NRT`, for a frequency other than `1H`, `3H`, `12H` or `24H`, or for a query on Sentinel data only. The tenant then keeps the old one.

`--prune` only deletes rules opentide deployed. When a pull request closes unmerged, [`deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) removes its staging copy.

#### Drift

A rule that Defender switched off after repeated failures (`autoDisabled`) reads `drifted` in [`opentide drift`](../../cli/drift.md). The next deploy enables it again.

#### When a rule fails

| Code | Meaning and what to do |
|------|------------------------|
| `microsoft_defender_rule_conflict` | Another rule holds the display name, alert title or id. Delete or rename it |
| `microsoft_defender_route_not_found` | A `404` that does not name the rule, such as from a proxy. Nothing is written or deleted |
| `tenant_refused` | Graph refused the request, for example with `403`. The message has Graph's reason |

A disable of a rule the tenant lacks also warns `microsoft_defender_rule_absent`.

#### Dry run with credentials

When the tenant's variables are set, `--dry-run` signs in and reads each rule it would create, update or disable. It never writes.

| The tenant | Rule to deploy | Rule to disable |
|------------|----------------|-----------------|
| Has no such rule | `+ create` | `○ absent` |
| Holds it as sent | `✓ unchanged` | `✓ unchanged` |
| Holds it differently | `~ update` | `- disable` |

An update or disable also lists the paths that would change. In `--json`, the row of `changes` has `outcome` and `changed`. Rules to delete are not read.

If a read fails, the dry run still succeeds. The row keeps its plan with no `outcome`, and `microsoft_defender_rule_unread` says why. Without credentials, no call is made.

#### Upgrade from rules under another id

opentide 1.0.0 deployed under the bare `uuid`, and earlier releases under other ids. Deploy does not touch those rules.

<Callout type="warn" title="The old rule may still run">
Before you deploy, delete each old rule in the Defender portal, or rename both its name and its alert title. Disabling it is not enough.
</Callout>

If you don't, the deploy fails with `microsoft_defender_rule_conflict`. A disable or delete reports the rule as absent while the old one keeps running.

### Microsoft Defender techniques

Deploy sends `alert.techniques`. When the block sets none, or an empty list, it sends the techniques of the rule's objective. The rule's own `techniques` field is not sent.

- Tactics are worked out from the techniques. There is no `alert.tactics` key.
- Stealth and Defense Impairment are sent as `DefenseEvasion`.
- A Mobile, ICS or unknown id is left out, with a `technique_not_enterprise_left_out` warning.

## Backtest

```bash
opentide backtest --platform microsoft_defender
```

The result is `replayed`, or `estimated` when the span to read is longer than Defender's 30 days of data. See [how each platform is measured](../concepts/alert-budgets.md#platforms).

## Related

- [Exclusions](../concepts/exclusions.md): leave expected matches out of a rule
- [Alert budgets and backtesting](../concepts/alert-budgets.md)
- [Configuration](../configuration.md)
- [Microsoft Defender specification](/docs/specifications/specs/platforms/microsoft-defender-1.0/)
