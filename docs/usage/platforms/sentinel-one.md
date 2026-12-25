---
title: SentinelOne
description: Connect a SentinelOne console, write a STAR rule in S1QL, and deploy it with opentide.
---

# SentinelOne

A `sentinel_one` block becomes a STAR custom detection rule. Its queries are S1QL 2.0: one event query, or a correlation of several.

## At a glance

| Topic | SentinelOne |
|-------|-------------|
| `--platform` | `sentinel_one` |
| Query language | S1QL 2.0 in rules, PowerQuery in hunts |
| Offline query check | yes (S1QL) |
| Live query check (`--live`) | yes |
| `opentide query` | yes (PowerQuery) |
| Backtest | available (estimated) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --sentinel-one --yes
```

This writes `.opentide/configurations/platforms/sentinel_one.toml` with a commented example. Add a tenant for the console you deploy to:

```toml title=".opentide/configurations/platforms/sentinel_one.toml"
[[tenants]]
name = "prod"

[tenants.setup]
ssl = true
url = "https://your-console.sentinelone.net"
account_id = 1234567890
api_token = "$SENTINEL_ONE_API_TOKEN"
```

| Key | What to set |
|-----|-------------|
| `url` | Your management console URL |
| `account_id` | Required. The account the rules belong to |
| `site_id` | Optional. When set, rules are scoped to this site instead of the account |
| `api_token` | A `$NAME` environment variable that holds the token |

The token must be able to list, create, update and delete STAR custom detection rules in that scope. `opentide query` and backtests also need permission to run Deep Visibility queries.

Check the connection with `opentide doctor --live`.

## Write a rule

Add a `sentinel_one` block to a [rule](../concepts/object-model.md):

```yaml title="objects/rules/lsass-dump-comsvcs.yaml"
configurations:
  sentinel_one:
    schema: platform::sentinel_one::1.0
    status: STAGING
    condition:
      type: Single Event
      cool_off: 30m
      single_event:
        query: |
          event.type = 'Process Creation'
          AND tgt.process.name in:anycase ('rundll32.exe')
          AND tgt.process.cmdline contains 'comsvcs'
          AND tgt.process.cmdline contains 'MiniDump'
```

Then run `opentide validate`.

| Key | What to set |
|-----|-------------|
| `condition.type` | Required. `Single Event` or `Correlation`, with the matching object below it |
| `condition.cool_off` | How long before the rule notifies again, such as `30m` or `1h` |
| `details.severity` | Default: from `response.alert_severity` (`Informational` becomes `Low`) |
| `details.name`, `details.description` | Default: the rule's name and description |
| `details.expiration` | Makes the rule temporary until this date. Default: permanent |
| `response.treat_as_threat` | `false`, `Suspicious` or `Malicious` |
| `response.network_quarantine` | `true` or `false` |

Set both `response` keys, or leave `response` out so that the rule takes no action.

<Callout type="warn" title="Quarantine cuts endpoints off">
`network_quarantine: true` disconnects a matching endpoint from the network.
</Callout>

Every key is in the [SentinelOne block specification](/docs/specifications/specs/platforms/sentinel-one-1.0/).

### Correlate several events

```yaml
configurations:
  sentinel_one:
    schema: platform::sentinel_one::1.0
    status: STAGING
    condition:
      type: Correlation
      correlation:
        entity: host
        match_in_order: true
        time_window: 1h
        sub_queries:
          - query: event.type = 'Process Creation' AND tgt.process.name in:anycase ('whoami.exe')
            matches_required: 1
          - query: event.type = 'Process Creation' AND tgt.process.name in:anycase ('nltest.exe')
            matches_required: 1
```

`time_window` takes minutes or hours. Every key shown under `correlation` is required.

## What opentide checks

### Offline

`opentide validate` and `validate query` check each rule query as S1QL 2.0, and `.s1ql` files too. A rule query is one filter expression, with no pipes.

| Problem | Code |
|---------|------|
| An S1QL 1.0 (Deep Visibility) operator. The console accepts it, but it matches nothing | `s1ql_legacy_operator` |
| A correlation sub-query over 8,192 characters | `s1ql_subquery_too_long` |
| A sub-query that starts with `!` | `s1ql_subquery_leading_not` |

Shortcut fields such as `#cmdline` are reported in rules too. Unknown field names are never reported.

Hunts (`system: sentinel_one`) are PowerQuery, so pipes are valid there. They are checked offline only.

### Live

`opentide validate query --platform sentinel_one --live` runs each rule query as a PowerQuery search over the last minute.

A pass does not prove that SentinelOne will accept the rule: correlation limits and rule-type limits are not tested.

To see the rows a query returns, use [`opentide query --platform sentinel_one`](../../cli/query.md) with PowerQuery. With `--rule`, each sub-query of a correlation runs on its own.

## Deploy

Run `opentide deploy --dry-run --strategy PREVIEW` to see each request first. What happens depends on the [strategy](../concepts/statuses-and-strategies.md) your rule's status maps to.

| Strategy | On SentinelOne |
|-------------|----------------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | The rule is created or updated, and `Active` |
| `DISABLEMENT` | The rule is set to `Disabled` |
| `DELETION` | The rule is deleted, then read back to confirm it is gone |

- **Rule ids.** The console assigns them. opentide keeps them in [deployment state](../concepts/deployment-state.md): commit those files.
- **Updates.** Every deploy of a rule writes it again, even when nothing changed.
- **Techniques.** No ATT&CK techniques are sent.
- **No id recorded.** `DISABLEMENT` and `DELETION` then report `external_id_missing`, unless the rule is found as below.

### When a rule already exists on the tenant

Deploy writes `opentide: <uuid>` as the last line of the description. When it has no id for a rule, it looks for that line in the tenant's scope. It never matches by name, and never takes over a rule that belongs to a group.

| What it finds | What happens |
|---------------|--------------|
| No rule | A new rule is created |
| One rule | opentide takes it over and records its id (`sentinel_one_rule_adopted`) |
| Several rules | The rule fails and nothing is written (`sentinel_one_rule_duplicated`) |
| The lookup fails | The rule fails and nothing is written (`sentinel_one_rule_lookup_failed`) |

The lookup fails when the scope holds more than 10,000 rules.

## Backtest

[`opentide backtest`](../../cli/backtest.md) estimates alert counts from Deep Visibility data, which is kept 14 days by default. It cannot measure a correlation whose sub-queries need different match counts. See [Alert budgets](../concepts/alert-budgets.md#platforms).

## Good to know

- An `opentide query` search that outlives `--timeout` still runs to the end on the tenant.
- In [exclusions](../concepts/exclusions.md), `cidr` takes IPv4 only, and a number field needs an unquoted number (`is: 443`).
- [`opentide drift`](../../cli/drift.md) reads SentinelOne rules back, but that read is not yet verified against a tenant.

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide query`](../../cli/query.md)
- [CI/CD](../workflows/ci-cd.md)
