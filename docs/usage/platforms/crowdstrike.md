---
title: CrowdStrike Falcon
description: Connect a Falcon tenant, write a correlation rule in CQL, and deploy it with opentide.
---

# CrowdStrike Falcon

A `crowdstrike` block becomes a Next-Gen SIEM correlation rule in Falcon. Its query is written in CrowdStrike Query Language (CQL), the language of Falcon LogScale.

## At a glance

| Topic | CrowdStrike |
|-------|-------------|
| `--platform` | `crowdstrike` |
| Query language | correlation rule (CQL) |
| Offline query check | yes |
| Live query check (`--live`) | no |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --crowdstrike --yes
```

This writes `.opentide/configurations/platforms/crowdstrike.toml` with a commented example. Add a tenant for the Falcon account you deploy to:

```toml title=".opentide/configurations/platforms/crowdstrike.toml"
[[tenants]]
name = "prod"

[tenants.setup]
ssl = true
# US-1, US-2, EU-1, US-GOV-1 or US-GOV-2
api = "US-1"
customer_id = "$CROWDSTRIKE_CUSTOMER_ID"
client_id = "$CROWDSTRIKE_CLIENT_ID"
client_secret = "$CROWDSTRIKE_CLIENT_SECRET"
```

`$NAME` values are read from environment variables, so no secret is stored in the file. `customer_id` is your CID; a checksum suffix such as `-AB` is dropped.

The API client needs these scopes:

| To | Scope |
|----|-------|
| Deploy, and `opentide doctor --live` | Correlation rules, read and write |
| Run `opentide query` or a backtest | `NGSIEM: Read` and `NGSIEM: Write` |

`NGSIEM: Write` is what lets a search start. With `Read` alone, the search is refused with a `403`. A tenant without Falcon Next-Gen SIEM can give the same `403`.

Check the connection with `opentide doctor --live`.

## Write a rule

Add a `crowdstrike` block to a [rule](../concepts/object-model.md):

```yaml title="objects/rules/encoded-powershell.yaml"
configurations:
  crowdstrike:
    schema: platform::crowdstrike::1.0
    status: STAGING
    details:
      trigger: summary
      outcome: detection
    schedule:
      frequency: 1h
      lookback: 1h
    query: |
      #event_simpleName=ProcessRollup2
      | FileName=/^powershell\.exe$/i
      | CommandLine=/\s-(e|enc|encodedcommand)\s/i
```

Then run `opentide validate`.

A correlation rule names no repository or view, so the query selects its data. Start it with a tag filter such as `#event_simpleName`, `#repo` or `#Vendor`.

| Key | What to set |
|-----|-------------|
| `details.trigger` | Required. `summary` or `verbose` |
| `details.outcome` | Required. `detection` or `incident` |
| `details.severity` | `Informational` to `Critical`. Default: the rule's `response.alert_severity` |
| `details.name`, `details.description` | Default: the rule's name and description |
| `details.tactic`, `details.technique` | One value each. Sent only when you set them |
| `schedule.frequency` | Required. How often the search runs, such as `1h` |
| `schedule.lookback` | Required. How far back each run searches |
| `schedule.start`, `schedule.end` | Optional UTC times, such as `2026-04-15T19:00:00Z` |
| `query` | Required. Sent as written, comments included |

Every key is in the [CrowdStrike block specification](/docs/specifications/specs/platforms/crowdstrike-1.0/).

## What opentide checks

### CrowdStrike: the offline CQL checks

`opentide validate`, `validate query`, `lint`, the editor and MCP `validate_query` parse your CQL without a tenant. They read the block's `query`, hunts with `system: crowdstrike`, and `.cql` files.

| Problem | Code | Level |
|---------|------|-------|
| The query does not parse | `cql_parse_error` | error |
| Unknown or removed function | `cql_unknown_function`, `cql_removed_function` | error |
| Unknown, repeated or missing parameter | `cql_unknown_parameter`, `cql_duplicate_parameter`, `cql_missing_parameter` | error |
| A second unnamed argument, or a value the parameter does not allow | `cql_unnamed_argument`, `cql_parameter_value` | error |
| `<=>` outside `correlate()` | `cql_link_outside_correlate` | error |
| A rule that mixes `correlate()` with another aggregate function | `cql_correlate_aggregate` | error |
| Deprecated function | `cql_deprecated_function` | warning |
| `#event_simpleName` that no Falcon sensor event has | `cql_unknown_event` | warning |

[Diagnostics](../../cli/diagnostics.md) lists every `cql_` code.

Fields, saved searches (`$falcon/...()`), lookup files and repositories live in your tenant, so none is reported as unknown. opentide also cannot tell whether Next-Gen SIEM allows a function in a correlation rule.

A hunt, or a `.cql` file, may combine `correlate()` with other aggregates. To check a file as a rule, run `opentide validate query --platform crowdstrike --file my.cql --position rule`.

### No live check

`opentide validate query --platform crowdstrike --live` reports `supported: false`, sends nothing and exits `1`.

To see how a query behaves on your data, run it. The search is read-only:

```bash
opentide query --platform crowdstrike '#event_simpleName=ProcessRollup2'
```

It searches the last 24 hours of the `search-all` view. `--index` names another repository or view. See [`opentide query`](../../cli/query.md).

## Deploy

Run `opentide deploy --dry-run --strategy PREVIEW` to see each request first. What happens depends on the [strategy](../concepts/statuses-and-strategies.md) your rule's status maps to.

| Strategy | On Falcon |
|-------------|-----------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | The rule is created or updated, and active |
| `DISABLEMENT` | The rule is set inactive |
| `DELETION` | The rule is deleted |

- **Rule ids.** Falcon assigns them. opentide keeps them in [deployment state](../concepts/deployment-state.md): commit those files.
- **Unchanged rules.** opentide reads a rule before an update, and writes only when something differs.
- **Removed values.** Deleting `tactic` or `technique` from the block clears it on the tenant.
- **Schedule end.** Falcon cannot clear `schedule.end`. If you remove it, deploy deletes the rule and creates it with a new id (`crowdstrike_rule_recreated`). If that create fails, deploy again.
- **End in pull requests.** A pull request run on production's rule keeps the end time and warns `deployment_state_shard_kept`.
- **Schedule start.** Removing `schedule.start` changes nothing.
- **Techniques.** The rule's `techniques` and the objective's are never sent.
- **Contributors.** The block's `contributors`, else the rule's author, go into the rule's comment.

### Drift

A removed `schedule.end` that Falcon still holds reads `drifted` until a deploy recreates the rule. A removed `start` is not drift.

### When a rule already exists on the tenant

Deploy writes `opentide: <uuid>` as the last line of the description. When it has no id for a rule, it looks for that line before it creates one. It never matches by name.

| What it finds | What happens |
|---------------|--------------|
| No rule | A new rule is created. For `DISABLEMENT` or `DELETION`, nothing is written (`external_id_missing`) |
| One rule | opentide takes it over and records its id (`crowdstrike_rule_adopted`) |
| Several rules | The rule fails and nothing is written (`crowdstrike_rule_duplicated`) |
| The lookup fails | The rule fails and nothing is written (`crowdstrike_rule_lookup_failed`) |

A recorded rule that someone deleted on the tenant is looked up the same way. The lookup fails on a tenant with more than 10,000 correlation rules.

## Backtest

[`opentide backtest`](../../cli/backtest.md) replays the query with Next-Gen SIEM search jobs, which share your limit of 30 concurrent searches with production. See [Alert budgets](../concepts/alert-budgets.md#platforms).

## Good to know

- Falcon Custom IOA rules are not supported. They are not correlation rules.
- [`opentide drift`](../../cli/drift.md) reads CrowdStrike rules back, but that read is not yet verified against a tenant.
- In [exclusions](../concepts/exclusions.md), `cidr` works only as the single condition of an entry.

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide query`](../../cli/query.md)
- [CI/CD](../workflows/ci-cd.md)
