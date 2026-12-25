---
title: Exabeam New-Scale SIEM
description: Connect Exabeam New-Scale, write a correlation rule and see what opentide checks and deploys.
moved:
  exabeam-live-validation: /docs/usage/platforms/exabeam/#on-your-tenant
---

# Exabeam New-Scale SIEM

An `exabeam` block becomes a correlation rule on Exabeam New-Scale. It holds one or more sequences, each a filter in the Exabeam Query Language.

| At a glance | Exabeam |
|-------------|---------|
| `--platform` id | `exabeam` |
| Query language | Exabeam Query Language |
| Offline check | yes |
| Live check (`--live`) | yes (the filter) |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --exabeam --yes
```

This writes `.opentide/configurations/platforms/exabeam.toml` with a commented example; fill in yours:

```toml title=".opentide/configurations/platforms/exabeam.toml"
[platform]
enabled = true

[[tenants]]
name = "exabeam-eu"
strategies = ["PREVIEW", "RELEASE"]

[tenants.setup]
region = "eu"
client_id = "$EXABEAM_CLIENT_ID"
client_secret = "$EXABEAM_CLIENT_SECRET"
```

| Key | What to set |
|-----|-------------|
| `region` | `us-west`, `us-east`, `ca`, `eu`, `sa`, `sg`, `ch`, `jp`, `au` or `uk` |
| `client_id`, `client_secret` | `$NAME` variables holding the API key and its secret |
| `api_url` | Optional. An HTTPS base URL that replaces the region's, such as a gateway |
| `test_mode` | Optional. Run every rule in test mode unless its block says otherwise. Default `false` |

The region is not the console's subdomain: `use1` is `us-east` and `euw6` is `ch`. Calls go to `https://api.<region>.exabeam.cloud`.

The API key needs:

- **Correlation Rules** at Read Write Delete, to deploy
- **Search, Analyze and Export**, for `opentide query` and `--live`

## Write a rule

This rule fires when one address outside `10.0.0.0/8` fails to sign in as more than three users.

```yaml title="objects/rules/failed-logins-from-outside.yaml"
configurations:
  exabeam:
    schema: platform::exabeam::1.0
    status: STAGING
    sequences:
      - query: activity_type:"app-login" AND outcome:"fail" AND NOT src_ip:[10.0.0.0/8]
        group_by: [src_ip]
        threshold:
          function: unique_count
          field: user
          operator: more_than
          value: 3
          within: 30m
```

| Key | What it sets |
|-----|--------------|
| `sequences[]` | Required. `query`, and optional `name`, `threshold`, `group_by` (one to three fields) |
| `correlation` | Required with two or more sequences: `within`, and `group_by` for up to three shared fields |
| `severity` | `none` to `critical`. Default: from `response.alert_severity`, else `medium` |
| `outcome` | `alert` (default), `case` or `none` |
| `suppression` | `for`, and optional `group_by` |
| `email` | `recipients`, `subject`, `attach_csv` |
| `test_mode` | Trigger without any outcome, to try a rule |

The [Exabeam specification](/docs/specifications/specs/platforms/exabeam-1.0/) lists every key, including `delay` and `schedule`.

### Set a threshold

A sequence with no `threshold` fires on every matching event. A threshold has `function`, `operator`, `value` and `within`.

| `function` | `operator` | `value` |
|------------|------------|---------|
| `count`, `unique_count`, `max`, `min`, `sum`, `average` | `more_than`, `less_than` | A number |
| `value` | `in`, `not_in` | A list of strings or numbers |

Every function but `count` needs a `field`. To detect that something did not happen, use `count` `less_than` `1`.

A `group_by` with no threshold does not limit the rule to one alert per value. For that, set `suppression.group_by` to the same fields.

### Combine sequences

Write sequences in the order the events happen. Exabeam checks them one after another and waits a minute between them.

So make `correlation.within` longer than all sequence windows together, plus a minute for each sequence after the first. A sequence with no threshold counts as one minute, and after the first it only sees one minute of events.

## What opentide checks

### Offline

`opentide validate` checks every filter and the whole block. Block problems have `exabeam_*` codes, and `opentide explain <code>` describes each.

- A sequence cannot use Search's `SELECT`, `GROUP-BY` or pipes (`exabeam_advanced_in_rule`).
- A sequence that looks up a context table (`IN "…"`) cannot have a `threshold`.
- The rule name holds at most 128 characters, and two enabled blocks cannot share it.
- Durations are whole numbers with `m`, `h` or `d`; `suppression.for` also takes `w`. `delay` is 7 to 180 minutes.
- A shared rule name is `exabeam_name_duplicate`.
- Warnings: `correlation.within` too short (`exabeam_correlation_window`), or `outcome: none` with no `email` (`exabeam_outcome_silent`).

### On your tenant

```bash
opentide validate query --platform exabeam --live
```

Each sequence's filter runs as a search over the last 15 minutes. Only the filter is checked: Exabeam cannot preview a threshold, correlation or outcome.

## Deploy

| Status strategy | On the tenant |
|-----------------|---------------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | Enabled, with the same content |
| `DISABLEMENT` | Disabled |
| `DELETION` | Deleted |

To keep previews quiet, set `test_mode = true` on a staging tenant. `opentide deploy --dry-run` shows the create request.

<Callout type="warn" title="Console edits are overwritten">
Every update replaces the whole rule, so deploy discards changes made in the Exabeam console.
</Callout>

- **Name clashes.** A create fails with `exabeam_name_conflict` when a rule of that name already exists. Rename one, or delete the old rule.
- **Rule ids.** Commit the [deployment state](../concepts/deployment-state.md).
- **The marker.** The description ends with the ATT&CK ids and a line `opentide: <uuid>`. A rule with no id is found by that line and taken over (`exabeam_rule_adopted`), so keep it.
- **Removed schedules.** Exabeam may keep a schedule you removed (`exabeam_schedule_retained`). Clear it in the console.
- **Auto-disabled rules.** Exabeam stops a rule that matches over 500 times or triggers over 50 times in five minutes (`exabeam_rule_auto_disabled`). [`opentide drift`](../../cli/drift.md) reports it as `drifted`.

## Backtest

The backtest replays the rule with Exabeam Search. It handles a threshold only when it is `count` `more_than` on a single sequence. Other thresholds, such as `unique_count` above, make the rule `unsupported`.

A rule with `outcome: none` or in test mode is not counted. See [the limits of each platform](../concepts/alert-budgets.md#platforms).

## Good to know

<details>
<summary>Errors and rate limits</summary>

| Code | What happened, and what to do |
|------|-------------------------------|
| `exabeam_tenant_unauthorized` | The key is refused, or lacks a permission. The tenant stops |
| `exabeam_tenant_unreachable` | No answer or no token. The tenant stops |
| `exabeam_feature_unavailable` | Your subscription lacks correlation rules |
| `exabeam_request_rejected` | A `400`, with Exabeam's messages and `traceId` |
| `exabeam_rule_duplicated` | Several rules carry the marker. Keep one |
| `exabeam_rule_lookup_failed` | The rules could not be listed in full. Nothing is created |
| `exabeam_create_unconfirmed` | A create got no answer. It is not resent; the next run finds the rule |
| `exabeam_create_no_id` | The create returned no id. Remove that rule in the console |
| `exabeam_rule_recreated` | The recorded rule was gone, so deploy created it again |

opentide stays under Exabeam's 100 requests a minute. It waits out a rate limit of up to five minutes.

`opentide query` returns at most 3,000 rows.

</details>

<details>
<summary>Exclusions on Exabeam</summary>

Strings match without case. `cidr` takes IPv4 only. See [what each platform compiles](../concepts/exclusions.md#what-each-platform-compiles).

</details>

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide query`](../../cli/query.md)
- [Exabeam specification](/docs/specifications/specs/platforms/exabeam-1.0/)
