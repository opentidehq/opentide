---
title: Splunk Enterprise Security
description: Connect a Splunk instance, write a saved search, manage search macros, and see what opentide deploys.
---

# Splunk Enterprise Security

A rule with a `splunk` block becomes a Splunk saved search, written in SPL. With Enterprise Security it can also raise notable events and risk.

| At a glance | Splunk |
|-------------|--------|
| `--platform` | `splunk` |
| Query language | SPL |
| Offline check | yes |
| Live check (`--live`) | yes |
| `opentide query` | yes |
| Backtest | available (replayed) |
| Exclusions | available (inline) |

## Connect a tenant

A tenant is one Splunk instance. Create the platform file:

```bash
opentide setup platforms --splunk --yes
```

It writes `.opentide/configurations/platforms/splunk.toml` with a commented-out tenant. Fill one in:

```toml title=".opentide/configurations/platforms/splunk.toml"
[[tenants]]
name = "prod"
[tenants.setup]
url = "$SPLUNK_URL"
port = "8089"
token = "$SPLUNK_TOKEN"
app = "search"
```

A `$NAME` value is read from that environment variable when opentide runs. `url` is the host name alone: opentide connects to `https://<url>:<port>`.

A tenant with no `strategies` takes both pull request and production runs. You can add a separate staging tenant: see [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

### Tenant settings

| Key | What it does |
|-----|--------------|
| `url`, `port`, `token` | Required. The management port is usually `8089` |
| `app` | The app that holds the saved searches. Default `search` |
| `ssl` | TLS verification. Default `true` |
| `enterprise_security` | `true` or `false` (default), not a variable. Turns on notable, risk and correlation searches |
| `actions_enabled` | The alert actions rules may trigger, such as `["notable"]` |
| `default_actions` | Actions for a rule that configures none |
| `frequency_scheduling` | Which minute a `frequency` runs at: `random` (default), `current` or `custom` |
| `allow_skew`, `schedule_offset` | Adjust each `lookback` for late runs: a percentage, and whole minutes |

The commented example also shows `correlation_searches`. opentide does not read it.

### Permissions

The `token` is a Splunk authentication token. Its user must be able to read, create, edit and delete saved searches in the app. [Search macros](#splunks-search-macros) also need the `admin_all_objects` capability.

Give opentide a dedicated Splunk user. It may delete copies of a rule that its own user owns: see [renamed rules](#splunks-renamed-rules). Splunk also stops running a saved search when the account that created it is removed.

Check that the token works:

```bash
opentide doctor --live
```

## Write a rule

Add a `splunk` block to a rule file:

```yaml title="objects/rules/windows-audit-log-cleared.yaml"
configurations:
  splunk:
    status: STAGING
    query: |
      index=windows EventCode=1102
      | stats count by host, user
    scheduling:
      schedule:
        frequency: 1h
      timerange:
        lookback: 1h
    trigger:
      condition: number of events
      comparator: greater than
      threshold: 0
```

```bash
opentide validate --strict
```

The search is sent as you wrote it. opentide appends only the rule's [exclusions](../concepts/exclusions.md).

### Keys you set most

| Key | What it does |
|-----|--------------|
| `query` | The SPL. Required |
| `scheduling.schedule.frequency` or `cron` | When the search runs. `cron` wins |
| `scheduling.timerange.lookback` | How far back each run reads: `90m`, `24h`, `7d` |
| `scheduling.timerange.earliest`, `latest` | Raw Splunk times. `earliest` wins over `lookback` |
| `trigger.condition`, `comparator`, `threshold` | When results raise an alert |
| `trigger.severity` | Splunk severity 1 to 6, see [severity](#severity) |
| `trigger.type` | `once`, or unset: one alert per run. Any other value: one per result |
| `trigger.throttling` | Suppress repeats by `fields` for a `duration` |
| `actions.notable`, `actions.risk`, `actions.email` | What the alert does. Notable and risk need `enterprise_security` |
| `actions.allowed` | Narrow the tenant's actions for this rule. `[]` allows none |
| `correlation_search` | Force the Enterprise Security correlation search on or off |

A rule triggers the actions of `actions_enabled` that it configures, or else the `default_actions`. The [Splunk specification](/docs/specifications/specs/platforms/splunk-1.0/) lists every key.

### Schedules

`frequency` takes `Nm`, `Nh` or `Nd`, at most `60m`, `24h` or `30d`. It becomes a cron expression.

- A value that does not divide its hour or day, such as `45m` or `5h`, runs unevenly. It warns `splunk_frequency_uneven`.
- A value over the limit is an error, `splunk_frequency`.
- With `random`, the minute comes from the rule's UUID, so it stays the same between deploys.
- With `current`, every deploy rewrites the rule at the current minute.
- Use `cron` for any other schedule, such as weekly.
- With `frequency_scheduling = "custom"`, set `scheduling.schedule.custom_time`, such as `09h15`.
- A `cron_schedule` in [`advanced`](#splunks-advanced-table) is sent instead. Then only a `frequency` that is not `Nm`, `Nh` or `Nd` is reported.

### Severity

Without `trigger.severity`, opentide maps `response.alert_severity`. Splunk Web shows each one level higher:

| `response.alert_severity` | Sent | Splunk Web shows |
|---------------------------|------|------------------|
| `Informational` | 2 | Low |
| `Low` | 3 | Medium |
| `Medium` | 4 | High |
| `High` | 5 | Critical |
| `Critical` | 6 | no name |

To get Splunk's own level, set `trigger.severity`.

### Real-time searches

Set `scheduling.type: Real Time`. The search keeps running and each matching event raises an alert. It holds one search slot while enabled.

`timerange.lookback` is the window it watches, and `schedule` only says when Splunk starts it (every minute if unset). Leave `earliest` and `latest` out: a time that does not start with `rt` stops the rule from ever running (`splunk_real_time_bounds`).

### Splunk's `advanced` table

`advanced` sets any `savedsearches.conf` key that no other field sets, such as a custom alert action's parameters:

```yaml
configurations:
  splunk:
    query: index=main sourcetype=canarytokens
    advanced:
      action.misp_alert_create_event.param.title: "Canary token triggered"
      action.misp_alert_create_event.param.distribution: 0
```

- A `null` value is sent empty, a boolean as `1` or `0`. Lists, tables and blank keys are refused.
- A key that another field also sets takes the `advanced` value.
- Removing a key here does not remove it from Splunk. Clear it there.
- To trigger an action configured here, list it in `actions_enabled`.
- Templates and editor completion leave the table out.

To change a key for one tenant only, use a [modifier](../configuration.md#splunks-modifiers).

### Splunk's search macros

Define your organisation's macros as `[[macros]]` in `splunk.toml`, beside the tenants. `deploy` writes them to Splunk and `validate` expands your rules' calls.

```toml title=".opentide/configurations/platforms/splunk.toml"
[[macros]]
name = "corp_hosts"
args = ["site"]
definition = "host=$site$-*"
description = "The hosts of a site"
sharing = "global"
tenants = ["prod"]
```

| Key | What it is |
|-----|------------|
| `name`, `args` | Name without the argument count, and argument names in order. These give the stanza `corp_hosts(1)` |
| `definition` | The SPL the macro expands to |
| `app` | Default: the tenant's `app` |
| `sharing` | `app` (default) or `global`. `private` is refused |
| `tenants` | The tenants it is defined on |
| `enabled` | Default `true` |

`iseval`, `validation`, `errormsg` and `description` are optional too. A macro is identified by app, name and argument count, so `corp_hosts` and `corp_hosts(1)` differ. Every key is in the [macros specification](/docs/specifications/specs/platforms/splunk-macros-1.0/).

A call in a rule's `query` resolves for each tenant, in this order:

1. Your `[[macros]]`: the app's own, then a global one.
2. The tenant's snapshot, when one is committed. [`opentide sync splunk`](../../cli/sync.md#sync-splunk) writes it.
3. Only without a snapshot: the macros Splunk's own apps ship.

These checks run only when you define a macro or have a snapshot. Otherwise calls are left as written.

<details>
<summary>Macro diagnostic codes</summary>

Problems in the `[[macros]]` entries:

- `splunk_macro_config`, `splunk_macro_tenant`, `splunk_macro_name`, `splunk_macro_args`
- `splunk_macro_duplicate`, `splunk_macro_cycle`
- `splunk_macro_definition`: the definition or `validation` does not parse

Problems with a call in a rule:

| Code | Meaning |
|------|---------|
| `splunk_macro_unknown` | Resolves nowhere. An error with a snapshot, a warning without |
| `splunk_macro_arity` | Wrong number of arguments |
| `splunk_macro_not_deployed` | Defined for other tenants only |
| `splunk_macro_not_visible` | Shared only in another app |
| `splunk_macro_call` | Malformed call |
| `splunk_macro_expansion` | The expanded search has an error |
| `splunk_macro_cycle` | Macros call each other |
| `splunk_macro_depth` | More than 16 levels, 10,000 expanded calls or 1 MiB added |

Your editor shows the same findings, with completion, hover and go to definition: see [Splunk search macros in the editor](../../cli/lsp.md#splunk-search-macros).

</details>

## What opentide checks

### Offline

`opentide validate` parses the SPL with your macros expanded. No tenant is needed.

It also refuses an empty `query`, unknown keys such as `search` or `cron_schedule`, and the [schedule](#schedules) errors above.

### On the tenant

```bash
opentide validate query --platform splunk --live
```

Splunk's own parser checks each query, with macros and lookups. No search job runs. A `401` or `403` fails the whole tenant.

## Deploy

```bash
opentide deploy --strategy PREVIEW --platform splunk --dry-run
```

A disabling status sets `disabled = true`. A deleting status deletes the saved search.

### Splunk's saved search

- Its name is the rule's `name`, with ` - Rule` added for a correlation search.
- Its `search` is your `query`, trimmed, plus exclusions.
- Its `description` is the rule's, plus a last line `opentide rule <uuid>`.
- `alert.managedBy` is empty unless you set it in `advanced`.

On update:

- A setting you remove from the block, such as `scheduling.expires`, goes back to Splunk's default.
- With `notable`, `risk` or `email` on, most parameters you leave out go back to the tenant's `alert_actions` default.
- Settings opentide never sends keep their value.
- A saved search someone disabled by hand is enabled again.

<Callout type="warn" title="Keep the marker line">
The last line `opentide rule <uuid>` is how opentide recognises its saved search. Without it, deploy treats the search as yours and refuses to touch it.
</Callout>

If a saved search of that name exists without the line, the rule fails with `splunk_saved_search_name_taken`. Rename the rule, or rename or delete the saved search. To hand it over to opentide, add the line to its description.

A saved search with another rule's marker is replaced, so two rules can swap names in one push.

### Splunk's renamed rules

A renamed rule, or one that gains or loses ` - Rule`, is written under the new name. Deploy then deletes its earlier copies in the same app.

A copy is deleted only when it has the rule's marker and is owned by `nobody` or by the token's user. Other users' copies and searches shared from other apps are left alone.

A clone made in Splunk Web by the token's own user counts as opentide's, and is deleted.

- The result row lists deleted names under `removed`. The dry run only notes that deletes will happen.
- If a copy cannot be deleted, the rule fails with `splunk_renamed_search_not_deleted`. The next deploy retries.
- A retired rule's saved search and copies are deleted. One under its name that is not the rule's stays (`splunk_saved_search_not_the_rules`).
- For a deleted rule file, run a `RELEASE` deploy with `--prune`: see [deleted rule files](../../cli/deploy-cleanup.md#deleted-rule-files).

<details>
<summary>Renames in pull requests and other runs that cannot save state</summary>

This applies to a CI run without `--persist-state-externally` that is a pull or merge request run, or a push run without `RELEASE`. It deletes no copy that production may own.

**On a tenant that accepts `RELEASE`**, it deletes nothing. The old copy stays with a `deployment_state_shard_kept` warning, and the production run deletes it after the merge.

A name that only this pull request staged is different. It goes to the [inflight record](../../cli/deploy-state.md#pull-request-runs-the-inflight-id-record), and [`deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) deletes it.

**On a `PREVIEW`-only tenant**, the run deletes only the copy it recorded for this change. Other copies stay, with `splunk_renamed_search_kept`. Delete copies no record holds in Splunk.

If another open pull request uses the old name, nothing is renamed. The row is `skipped` with `splunk_renamed_search_kept` until that pull request merges or closes.

</details>

<details>
<summary>Saved searches without the marker line</summary>

A saved search deployed by 0.28.1 or earlier has no marker. So has one whose first deploy, with 1.0.0 to 1.4.1, failed just after creating it.

Deploy refuses them. Add the line to each one you want to keep, or delete it and let deploy create it again.

</details>

### Drift

In [`opentide drift`](../../cli/drift.md):

- A saved search without the rule's marker line reads `missing`.
- A setting set by hand that the next deploy would reset reads `drifted`.
- Search macros are compared too. A macro with no recorded entry is `not_deployed`.
- A macro you removed from the file is `in_sync`, with the note `splunk_macro_retirable`.

### Splunk search macros

`deploy` writes macros to each tenant they are defined on. It writes a macro after the macros it calls, and all macros before the saved searches.

| Run | Macros it writes |
|-----|------------------|
| `--strategy RELEASE`, not narrowed | All of the file's, for each tenant it opens |
| `--uuid`, `--file`, or without `RELEASE` | Only those its rules call, directly or indirectly |

- A rule that calls a macro that failed is not sent (`splunk_macro_failed`).
- A macro that already matches is not written.
- A macro removed from the file is reported `splunk_macro_retirable`. A renamed macro counts as removed.
- A `RELEASE` run that is not narrowed deletes retirable macros with `--retire-definitions`. Without it, nothing is deleted.

Deploy records each macro in `.opentide/states/splunk-macros/<tenant>.json`. Commit that file: see [Splunk macros state](../concepts/deployment-state.md#splunk-macros-state).

An invalid entry, an unreadable state file, or a name the snapshot shows is taken refuses the whole run. Nothing is sent to any platform, even in a dry run.

#### When a macro fails

| Code | Meaning |
|------|---------|
| `splunk_macro_failed` | The write failed, often a `403` for a missing `admin_all_objects` |
| `splunk_macro_name_taken` | Splunk has a macro of this name that opentide did not create. [Adopt it](../concepts/deployment-state.md#splunk-macros-state) in the state file |
| `splunk_macro_unconfirmed` | A create got no answer or a `5xx`. It is not sent again |
| `splunk_macro_changed` | Someone changed the macro since opentide last wrote it |
| `splunk_macro_overwritten` | The macro changed again while opentide wrote it |
| `splunk_macro_recreated` | The tenant had lost the macro, so it was created again |

<details>
<summary>What --retire-definitions checks before it deletes</summary>

It deletes a macro only when all of these hold:

| Condition | Code when it does not |
|-----------|------------------------|
| The tenant has a committed snapshot | `splunk_macro_unverified` |
| No rule of the run failed on the tenant | `splunk_macro_retire_skipped` |
| Splunk allows removing it | `splunk_macro_managed` |
| Nothing calls it: no rule, macro or other object | `splunk_macro_in_use` |

A run that cannot save state leaves production's macro and warns `deployment_state_shard_kept`.

</details>

<details>
<summary>Macros in pull request runs</summary>

A pull or merge request run records the macros it writes in `.opentide/inflight/splunk-macros/<tenant>.json`.

- It creates and updates macros that the state file or this record binds. It logs `splunk_macro_adopted` for the latter.
- A macro neither file names is `splunk_macro_name_taken`. A failed read is `splunk_macro_lookup_failed`. Neither writes anything.
- A run whose CI metadata names no change cannot create one (`deployment_state_unpersisted`).
- A push run without `RELEASE` records nothing, so its next run fails with `splunk_macro_name_taken`.
- Two open pull requests that stage the same macro overwrite each other. The last run wins.

Later runs that can save state, such as production, read the record too. `deploy retire-staging` removes macros of closed pull requests, except those the default branch now defines for production.

</details>

In `--json` and the dry run, each macro has a row with `kind` `splunk_macro`, `app`, `name`, `arity` and `action`. The id is `splunk_macro/<app>/<stanza>`.

## Backtest

```bash
opentide backtest --platform splunk
```

The result is `replayed`, or `estimated` for a real-time search. A backtest can use its own [read-only role](../concepts/alert-budgets.md#splunks-read-only-role); risk-based detections [cannot be backtested](../concepts/alert-budgets.md#what-cannot-be-backtested).

## Related

- [Exclusions](../concepts/exclusions.md): leave expected matches out of a rule
- [Deployment state](../concepts/deployment-state.md)
- [Configuration: Splunk modifiers](../configuration.md#splunks-modifiers)
- [Splunk specification](/docs/specifications/specs/platforms/splunk-1.0/)
