---
title: Datadog Cloud SIEM
description: Connect a Datadog organization, write a Cloud SIEM rule and see what opentide checks and deploys.
moved:
  datadog-live-validation: /docs/usage/platforms/datadog/#on-your-tenant
---

# Datadog Cloud SIEM

A `datadog` block becomes a Cloud SIEM detection rule (`log_detection`), which runs in real time or on a schedule. Its queries use the Datadog search syntax.

| At a glance | Datadog |
|-------------|---------|
| `--platform` id | `datadog` |
| Query language | Datadog search syntax |
| Offline check | yes |
| Live check (`--live`) | yes (`rules/validation`) |
| `opentide query` | yes (Logs Search) |
| Backtest | available (estimated) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --datadog --yes
```

This writes `.opentide/configurations/platforms/datadog.toml` with a commented example. A tenant is one Datadog organization; fill in yours:

```toml title=".opentide/configurations/platforms/datadog.toml"
[platform]
enabled = true

[[tenants]]
name = "datadog-eu"
strategies = ["PREVIEW", "RELEASE"]

[tenants.setup]
site = "datadoghq.eu"
api_key = "$DD_API_KEY"
app_key = "$DD_APP_KEY"

[tenants.setup.notifications]
soc = "@slack-soc-alerts"
```

| Key | What to set |
|-----|-------------|
| `site` | Your Datadog site (list below) |
| `api_url` | Optional. An HTTPS base URL for a new site or a proxy |
| `api_key`, `app_key` | `$NAME` variables. Use a service account's scoped application key |
| `notifications` | Optional. Aliases a rule can name, each mapped to a Datadog `@handle` |
| `tags` | Optional. Tags added to every rule on this tenant |

The sites are `datadoghq.com`, `us3.datadoghq.com`, `us5.datadoghq.com`, `datadoghq.eu`, `ap1.datadoghq.com`, `ap2.datadoghq.com`, `uk1.datadoghq.com`, `ddog-gov.com` and `us2.ddog-gov.com`. Another value without `api_url` fails with `datadog_site`.

The application key needs these scopes:

- `security_monitoring_rules_read`
- `security_monitoring_rules_write`, to deploy and to check rules live
- `logs_read_data`, for `opentide query` and live checks of searches

## Write a rule

This rule raises a signal when a user fails to sign in many times and then succeeds.

```yaml title="objects/rules/okta-brute-force.yaml"
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: STAGING
    queries:
      - name: failed
        query: source:okta @evt.name:user.session.start @evt.outcome:FAILURE
        group_by: ["@usr.email"]
      - name: success
        query: source:okta @evt.name:user.session.start @evt.outcome:SUCCESS
        group_by: ["@usr.email"]
    cases:
      - name: brute force then success
        condition: failed > 10 && success > 0
        severity: high
        notify: [soc]
```

`queries` says what to look at. `cases` says when the matches become a signal. By default, opentide counts events over a 5-minute window.

| Key | What it sets |
|-----|--------------|
| `queries[]` | `query`, `name`, `group_by`, and `from`: `logs` (default), `audit`, `events` or `signals` |
| `queries[]` measure | At most one of `count_distinct`, `sum`, `max` or `new_value`. Without one, events are counted |
| `detection` | `method` (default `threshold`) and `window` (default `5m`) |
| `cases[]` | `name`, `condition`, `severity`, `notify` (aliases or raw `@handles`) |
| `signal` | `group_by`, `keep_alive` (default `1h`), `max_duration` (default `1d`) |
| `message` | The signal's text. Default: built from the rule's description and response |
| `tags` | Your tags, added to the ones opentide derives |
| `schedule` | Run on a schedule: `rrule`, `timezone`, optional `start` |

A case's severity defaults to `response.alert_severity`, else `info`. The [Datadog specification](/docs/specifications/specs/platforms/datadog-1.0/) lists every key.

### Write a condition

A condition compares query names with numbers or with other queries: `exits > enters`. Join comparisons with `&&`, `||` and parentheses. One upper-case `THEN` orders two of them: `failed > 4 THEN success > 0`.

A case name is required when a rule has several cases. Under `threshold` and `anomaly`, every query must appear in some condition.

### Pick a detection method

| `method` | It raises a signal when | Settings |
|----------|-------------------------|----------|
| `threshold` | Counts cross a limit | `window` |
| `new_value` | A value is seen for the first time | `forget_after`, and `learning` or `learning_threshold` |
| `anomaly` | A count is unusual for its history | `learning`, `bucket`, `tolerance` |
| `impossible_travel` | A user moves too fast between places | `learning`, `baseline_user_locations`, `detect_ip_transitions` |
| `third_party` | Another product reports a finding | `signal_title`, `default_severity`, `default_notify` |
| `sequence` | Steps happen in order | `steps` |

<details>
<summary>Rules for each method</summary>

- **`new_value`**: every query names its `new_value` fields, one to five. Cases have no `condition`, and there is no `window`.
- **`anomaly`**: the `window` is always `30m`. A condition compares with a percentile: `0.95`, `0.99`, `0.995` or `0.999`. It is optional.
- **`impossible_travel`**: cases have no `condition`. A query compares the `location` field, `@network.client.geoip` by default.
- **`third_party`**: each query sets only `query` and `group_by`. Each case picks findings with its own `query`.
- **`sequence`**: two to ten `steps`, each with `name`, `condition`, `window` and, after the first, `within`. Case conditions name steps. There is no `window` on `detection`.
- **Calculated fields**: `calculated_fields` (`name`, `expression`) work on scheduled rules only. Queries read them as `#name`.

Durations come from a fixed list: `0`, `1m`, `5m`, `10m`, `15m`, `30m`, `1h`, `2h`, `3h`, `6h`, `12h`, `1d`. `learning` and `forget_after` take other values, listed in the specification.

The built-in `hardcoded` method cannot be created, and Datadog takes no new `signal_correlation` rules. To count other rules' signals, use `from: signals`.

</details>

### Build on other rules

A query with `from: signals` can list other opentide rules by UUID in `rules`. Deploy sends those rules first and filters on the ids Datadog gave them. A rule that is not deployed to the tenant stops this one with `datadog_rule_reference`.

## What opentide checks

### Offline

`opentide validate` checks every query and the whole block. Each problem has a `datadog_*` code and points at its field; `opentide explain <code>` describes it.

A condition that mixes `&&` and `||` without parentheses is a warning (`datadog_condition_mixed`): Datadog does not document which binds first.

A tag (`datadog_tag`) starts with a letter or digit, holds only ASCII letters, digits and `_-:./`, has at most 200 characters and does not end with `:`.

### On your tenant

```bash
opentide validate query --platform datadog --live
```

Each rule is compiled for each tenant and sent to Datadog's rule check, which creates nothing. A refused rule is `datadog_rule_invalid`, with Datadog's reasons. Each `system: datadog` hunt of the rule is then run as a search.

<details>
<summary>Check a search file or a hunt</summary>

```bash
opentide validate query --platform datadog --live --file hunt.datadog
```

A `.datadog` file is run through Logs Search over the last minute. A refused one is `query_rejected`. A `403` or `401` fails the tenant, and the next tenant is still checked.

Only `.datadog` files go to Logs Search. Adding a rule file, another language's file, `--uuid` or `--changed` exits `2` (`usage_error`).

A rule's hunts are checked live only on the tenants its own block reaches. A hunt with no query is not sent.

</details>

## Deploy

| Status strategy | On the tenant |
|-----------------|---------------|
| `PREVIEW` | Enabled, with no notifications, tagged `opentide_strategy:preview` |
| `RELEASE`, `UNIVERSAL` | Enabled, with its notifications |
| `DISABLEMENT` | Disabled |
| `DELETION` | Deleted |

<Callout type="warn" title="Preview rules still create signals">
Datadog cannot run a rule without creating signals, and its notification rules may still route them. Exclude the tag `opentide_strategy:preview` from your notification rules.
</Callout>

- **Checked first.** Every create and update goes through Datadog's rule check, so an invalid rule changes nothing.
- **Unchanged rules stay.** A rule is updated only when something opentide writes differs. If someone changed it meanwhile, you get `datadog_concurrent_modification`; run again.
- **Rule ids.** Commit the [deployment state](../concepts/deployment-state.md). A rule with no id is found by its `opentide_uuid:<uuid>` tag before anything is created.
- **Default rules.** Datadog's built-in rules are never changed or deleted (`datadog_rule_default`).
- **Learning restarts.** Promoting a `new_value` or `impossible_travel` rule from `PREVIEW` may restart its learning period.

### Drift

[`opentide drift`](../../cli/drift.md) compares only what opentide writes. For a disabled rule, that is only whether it is disabled. A rule named in `rules` with no recorded id counts as a difference.

### Take over an existing rule

Write the rule's block, then either add the tag `opentide_uuid:<uuid>` to it in Datadog or record its id in the deployment state. Do this before the first deploy.

If Terraform also manages the rule, remove it from Terraform's state first. Otherwise each tool undoes the other on every run.

## Backtest

The backtest is an estimate from Datadog's log aggregation. A tenant can opt into a Datadog historical job for a native replay, with `native_jobs = true` under `[tenants.backtest]`. See [the limits of each platform](../concepts/alert-budgets.md#platforms).

## Good to know

<details>
<summary>Errors, retries and warnings</summary>

| Code | What happened, and what to do |
|------|-------------------------------|
| `datadog_tenant_unauthorized` | `401` or `403`: check the keys, their scopes and that Cloud SIEM is activated |
| `datadog_notification_alias` | A case names an alias the tenant does not define |
| `datadog_rule_duplicated` | Several rules carry this rule's tag. Keep one |
| `datadog_rule_lookup_failed` | The rules could not be listed. Nothing is created |
| `datadog_rate_limited` | Still limited after three resends, or asked to wait over 120 seconds |
| `datadog_create_confirmed` | A create got no clear answer, but the rule exists. Its id is recorded |
| `datadog_create_unconfirmed` | A create got no clear answer and could not be confirmed. Check in Datadog |
| `datadog_rule_recreated` | The recorded rule was gone, so deploy created it again |
| `datadog_rule_missing` | The rule to disable or delete was already gone |
| `datadog_third_party_cases_kept` | A rule that left `third_party` kept old cases. Deploy it with `DELETION`, then again |
| `datadog_request_failed` | Any other answer, with Datadog's message |

A tenant's rules are deployed four at a time. Results print in plan order.

</details>

<details>
<summary>Exclusions on Datadog</summary>

Datadog compares attribute values with case, and opentide refuses a `match` value that holds a letter (`exclusion_operator_unsupported`). To exclude a user or host name, write it in `raw`, such as `@usr.name:svc_scanner`. See [what each platform compiles](../concepts/exclusions.md#what-each-platform-compiles).

</details>

## Related

- [`opentide query`](../../cli/query.md)
- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [Datadog specification](/docs/specifications/specs/platforms/datadog-1.0/)
