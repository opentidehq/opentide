---
title: opentide exclusions
description: List your exclusions, see the query a tenant will receive, and bring tenants up to date when one expires.
---

# opentide exclusions

An [exclusion](../usage/concepts/exclusions.md) leaves expected matches out of a rule until a date. These commands show which exclusions exist and keep tenants in step when they expire.

## list

```bash
opentide exclusions list
opentide exclusions list --expiring 30d
opentide exclusions list --tenant prod --owner detection-engineering
```

It lists every exclusion from your rules and from [`exclusions.toml`](../usage/configuration.md#exclusions): which rules and platforms it targets, and per tenant whether it applies today. It reads the repository only.

| Option | Keeps |
|--------|-------|
| `--expiring <n>d` | Enabled entries whose last day is within `n` days, today included |
| `--expired` | Entries past `expires`. Not with `--expiring` |
| `--tenant` | Entries that reach this tenant |
| `--rule` | Entries for this rule (uuid or name) |
| `--owner` | Entries of this owner, ignoring case |

`--json` returns an `exclusions` array:

| Key | Meaning |
|-----|---------|
| `name`, `owner`, `reason`, `ticket`, `expires` | As written |
| `source` | `rule` or `workspace` |
| `status` | `active`, `expired` or `disabled` today |
| `tenants` | Tenants the entry names, `null` for every tenant |
| `targets` | `uuid`, `rule`, `platform`, `mode`, `compiles` (with `reason` when false), `tenants` |

Each target tenant has `applies` and `record`: `applied` (the tenant holds this entry), `changed` (other text under its name) or `none`. The record shows the last deploy, so an expired entry can read `applied` until the next one.

## explain

```bash
opentide exclusions explain "Encoded PowerShell" --tenant prod
opentide --json exclusions explain "Encoded PowerShell" --tenant prod --platform sentinel
```

For one rule (uuid or name) on one tenant, it shows the entries that reach it and the query before and after. It uses the same compiler as deploy. `--platform` keeps one platform. See a [worked example](../usage/concepts/exclusions.md).

It also says what an entry can do, before you write one:

| Field | Value | Meaning |
|-------|-------|---------|
| `lands` | `rows` | The filter removes rows the query returns |
| | `events` | It removes events before the rule groups or counts them, so it can also change what is counted |
| | `null` | The block takes no exclusion |
| `takes.kind` | `every` | Any entry |
| | `keys` | Only entries on the listed `fields`, such as the shared keys of an Elastic sequence |
| | `none` | No entry; `reason` says why |

An entry on another field is [`exclusion_adds_alerts`](./diagnostics.md#exclusion_adds_alerts). On a block that takes none it is `exclusion_unsupported`.

| Exit | When |
|------|------|
| `0` | Every entry that applies compiles |
| `1` | One cannot be compiled: the platform has an `error` and `compiled` is `null` |
| `2` | Unknown rule or tenant |

## hygiene

An expiry date changes no file, so nothing redeploys by itself. `hygiene` compares what each tenant holds with what applies today.

```bash
opentide exclusions hygiene
opentide exclusions hygiene --rearm
opentide exclusions hygiene --remove-expired
opentide exclusions hygiene --unused 30d
```

Alone, it only reports, and reads the repository only. A rule on a tenant is **stale** when the recorded exclusions differ from today's: one ended, one is new, or its conditions changed. The [nightly job](../usage/workflows/ci-cd-nightly.md#nightly-exclusions) runs this for you.

| Option | Purpose |
|--------|---------|
| `--rearm` | Deploy every stale rule again. It never creates, deletes or promotes a rule |
| `--allow-bulk` | With `--rearm`, deploy more rules than [`max_changed_rules`](../usage/configuration.md#bulk-changes) allows |
| `--remove-expired` | Delete expired entries from rule files and `exclusions.toml`. Commits nothing |
| `--forget <platform>/<tenant>/<rule uuid>` | Drop [a target no deploy reaches](#a-target-no-deploy-reaches) from the record (repeatable) |
| `--unused <window>` | List [exclusions that removed nothing](#exclusions-that-removed-nothing) over `1d` to `90d` |
| `--format` | `text` (default), `markdown` or `json` |
| `--output` | Write the report to a file |

`--rearm` and `--unused` connect to tenants and need their credentials. Only rules a `RELEASE` deploy reaches, on tenants that accept `RELEASE`, are deployed again. `--allow-bulk` without `--rearm` is a usage error.

<Callout type="info" title="First run after an upgrade">
A rule deployed before opentide 1.6 has no record, so its exclusions read as stale. Run `opentide exclusions hygiene --rearm --allow-bulk` once by hand if `max_changed_rules` refuses the run.
</Callout>

### A target no deploy reaches

A target is `left` when the tenant holds an expired entry but no `RELEASE` deploy reaches it. The rule is now `STAGING`, deleted, or no longer names the tenant.

1. Remove the exclusion on the tenant by hand.
2. On a branch, run `opentide exclusions hygiene --forget "<platform>/<tenant>/<rule uuid>"`, as the report gives it.
3. Commit the change to `.opentide/states/exclusions/` and merge it.

`--forget` changes only the record. It refuses a target a deploy does reach (exit `2`): use `--rearm` for those.

### Exclusions that removed nothing

`--unused 30d` backtests each deployed rule with and without its exclusions. It lists, by owner, those that removed no alert. The details are in [backtest](./backtest.md#what-each-exclusion-removes).

- An exclusion is listed only if it removed nothing on every rule and tenant it applies to.
- One that covers the same alerts as another is left out.
- One that could not be measured is counted under `not_judged`.
- A quiet window proves little: a yearly task removes nothing most months. Ask the owner before you delete.
- It costs one backtest per rule plus one per exclusion, up to `[backtest] timeout`.
- It never changes the status or exit code.

### The report

| Key | Holds |
|-----|-------|
| `targets` | Stale rule, platform and tenant, with `differences` (`added`, `removed`, `changed`) and `result` |
| `expiring`, `over_lifetime`, `expired` | Entries by `owner`: ending within `warn_before`, beyond `max_lifetime`, ended |
| `unused` | With `--unused`: `window`, `owners`, `not_judged` |
| `open_issue` | Whether something needs a person |
| `removed`, `forgotten` | What `--remove-expired` and `--forget` took out |

`result` is `stale` (not deployed), `rearmed`, `failed` (with `error`) or `left`.

### The clean-up branch

The nightly job rewrites the branch `opentide/exclusions-expired` from the default branch on each run. If the branch holds any commit the job did not write, such as your renewal or a merge, it does not push or close the pull request. It comments there, or on the exclusions issue (GitHub and GitLab).

Merge the branch, or delete it so the job writes it again. After a squash merge of your commits, delete it too.

### Exit codes

| Exit | Status | When |
|------|--------|------|
| `0` | `passed` | Nothing is stale, or everything was deployed again |
| `1` | `stale` | Without `--rearm`, something is stale (`exclusions_stale`) |
| `1` | `rearm_failed` | A target is `failed` or `left` (`exclusions_rearm_failed`) |
| `2` | `error` | Usage, configuration or `exclusion_state_unreadable`. Nothing is deployed |

## Related

- [Exclusions](../usage/concepts/exclusions.md)
- [Backtest and nightly jobs](../usage/workflows/ci-cd-nightly.md#nightly-exclusions)
- [Configuration](../usage/configuration.md#exclusions)
- [`opentide backtest`](./backtest.md)
