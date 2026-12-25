---
title: opentide exclusions
description: List and explain the exclusions, deploy again what an expiry changed, and remove the expired ones.
---

# opentide exclusions

`opentide exclusions list` and `explain` show what is written and what a deploy would send; they read the repository only. [`hygiene`](#hygiene) keeps the tenants current.

## list

```bash
opentide exclusions list
opentide exclusions list --expiring 30d
opentide exclusions list --tenant prod --owner detection-engineering
opentide --json exclusions list --rule "Encoded PowerShell"
```

Every entry of the rules' platform blocks and of [`exclusions.toml`](../usage/configuration.md#exclusions), by name, with each rule and platform it targets and, per tenant, whether it applies today and what the [record of applied exclusions](../usage/concepts/deployment-state.md) says the tenant holds.

| Option | Keeps |
|--------|-------|
| `--expiring <n>d` | Enabled entries whose last day is today or within `n` days |
| `--expired` | Entries past their `expires`. Not with `--expiring` |
| `--tenant` | Entries that reach the tenant, with only its rows |
| `--rule` | Entries that target the rule (uuid or name) |
| `--owner` | Entries of the owner (case ignored) |

`--json` holds `exclusions`: `name`, `source` (`rule` or `workspace`), `status` (`active`, `expired` or `disabled` today), `owner`, `reason`, `ticket`, `expires`, `tenants` (the ones the entry names; `null` for every tenant) and `targets`. A target has `uuid`, `rule`, `platform`, `mode`, `compiles` with its `reason` when false, and `tenants`: `tenant`, `applies` and `record` (`applied`: the tenant holds this entry; `changed`: another text under its name; `none`). The record keeps what the last deploy wrote, so an expired entry can still read `applied` until the next one.

## explain

```bash
opentide exclusions explain 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant prod
opentide --json exclusions explain "Encoded PowerShell" --tenant prod --platform sentinel
```

The rule (by uuid, or by name, case ignored) on one tenant: for each of its platforms that sends it there, the entries that reach the tenant (`applied`, `expired` or `disabled`, with the `filter` as written), and each query's `base` and `compiled` text. Modifiers apply first, then the exclusions, with the compiler deploy uses. `--platform` keeps one platform.

Each platform also says, before you write an entry, where its filter lands and which entries the rule takes:

| Field | Value |
|-------|-------|
| `lands` | `rows`: the filter removes rows the query returns. `events`: it takes events away before the rule groups or counts them, so an entry on a field that is not a group key also changes what is counted. `null` for a block that takes no exclusion |
| `takes` | `{"kind": "every"}`: any entry. `{"kind": "keys", "fields": [...]}`: only an entry on these fields (an Elastic sequence or `new_terms` rule), or on these event variables (a Google SecOps rule). `{"kind": "none", "reason": "..."}`: no entry, and why |

An entry that `takes` does not allow is [`exclusion_adds_alerts`](./diagnostics.md#exclusion_adds_alerts), or `exclusion_unsupported` on a block that takes none.

A platform whose entries that apply cannot be compiled has an `error`, the query's `compiled` is `null`, and the command exits `1` (status `issues`). `note` says why a block shows no query. An unknown rule or tenant exits `2`.

## hygiene

[Exclusions](../usage/concepts/exclusions.md) end by date, and a date changes no file. `opentide exclusions hygiene` compares what each tenant holds with the entries that apply today, and the nightly job [`setup ci --exclusions`](../usage/workflows/ci-cd.md#nightly-exclusions) writes runs it.

```bash
opentide exclusions hygiene
opentide exclusions hygiene --rearm
opentide exclusions hygiene --remove-expired
opentide exclusions hygiene --unused 30d
opentide --json exclusions hygiene --rearm --format markdown --output opentide-reports/exclusions.md
```

A (rule, platform, tenant) is **stale** when the record in `.opentide/states/exclusions/` differs from the entries that apply today: a recorded name that no longer applies, an applicable name not recorded, or an entry whose `match`, `raw` or `let` changed. Only rules a `RELEASE` deploy reaches, on tenants that accept `RELEASE`, are deployed again.

| Option | Purpose |
|--------|---------|
| `--rearm` | Deploy every stale target, as the next `RELEASE` deploy would: a narrowed deploy from the checkout's tip. It never creates, deletes or promotes a rule. A rule or tenant it cannot bring up to date is `left` or `failed` |
| `--allow-bulk` | With `--rearm`, deploy more rules than [`max_changed_rules`](../usage/configuration.md) allows. For the first run after an upgrade, when no record exists yet. Without `--rearm` it is a usage error |
| `--remove-expired` | Delete the expired entries from the rule files and from `exclusions.toml`, leaving the rest of each file as written. It commits nothing |
| `--forget <platform>/<tenant>/<rule uuid>` | Drop from the record the expired entries of a target that no `RELEASE` deploy reaches, [once you removed them on the tenant](#a-target-no-deploy-reaches). It changes the record only, never a tenant. Repeatable |
| `--unused <window>` | [List the exclusions that removed nothing](#exclusions-that-removed-nothing) over the last `1d` to `90d`. It backtests every deployed rule, so it reads the tenants and needs their credentials |
| `--format` | `text` (the default), `markdown` or `json`, as `drift` |
| `--output` | Write the report to a file |

Without `--rearm`, `--remove-expired` and `--forget` the command only reports. It reads a tenant only with `--rearm` or `--unused`.

### A target no deploy reaches

A target is `left` when the record holds an expired entry that no `RELEASE` deploy reaches: the rule is now `STAGING` or deleted from the repository, or no longer names the tenant. The job cannot change that tenant, so it reports the target every night. To clear it:

1. Remove the exclusion from the rule on the tenant, by hand.
2. On a branch, run `opentide exclusions hygiene --forget "<platform>/<tenant>/<rule uuid>"`, as the report's line for the target gives it. It drops the expired entries of that target from `.opentide/states/exclusions/<rule uuid>.json`, and removes the file when nothing is left.
3. Commit the record and merge it.

A target a deploy does reach is refused (exit `2`): `--rearm` brings it up to date.

### Exclusions that removed nothing

`--unused 30d` runs [`opentide backtest --all --as-deployed --exclusions`](./backtest.md#what-each-exclusion-removes) over the window and lists, by owner, the exclusions whose rules raise the same alerts without them. Each is a candidate for deletion.

- **An exclusion is listed only when every rule and tenant it applies to says so.** If it removed an alert anywhere, or covers the same alerts as another exclusion, it is left out. If one tenant could not be measured, it is counted in `not_judged` instead.
- **It says what happened in this window.** An exclusion for a yearly task removes nothing in most months. Nothing is deleted: ask the owner, then delete the entry or keep it.
- **It costs one backtest of every rule, and one more for each exclusion.** They stop at `[backtest] timeout`, and what was not reached is not judged. The re-arm runs first and does not wait for them.
- **It changes neither the status nor the exit code.** When the backtest cannot start, a warning says why and the rest of the report is written.

### The report

`targets` lists each stale (rule, platform, tenant) with its `differences` (`added`, `removed`, `changed`) and its `result`: `stale` (not deployed, without `--rearm`), `rearmed`, `failed` (with the `error`) or `left`. `expiring` (entries within `warn_before`), `over_lifetime` (further away than `max_lifetime` allows) and `expired` are grouped by `owner`. With `--unused`, `unused` holds the `window`, the exclusions that removed nothing under `owners`, and the number `not_judged`. `open_issue` says whether anything needs a person, an exclusion that removed nothing included. `removed` lists the entries `--remove-expired` took out, by file, and `forgotten` those `--forget` dropped, by target.

### The clean-up branch

The nightly job writes the branch `opentide/exclusions-expired` again each run, from the default branch's tip. It marks its commits with the trailer `Opentide-Exclusions-Hygiene: clean-up` and its own committer. When the branch holds any other commit (a renewal you made on it, a merge of the default branch, an amended or rebased clean-up commit), the job does not push to it and does not close its pull request: it warns in its log and comments on the pull request, or, with none open, on the exclusions issue (GitHub and GitLab). Merge the branch, or delete it to have the job write it again. A branch kept after a squash merge of your commits counts too: delete it.

### Exit codes

| Exit | Status | When |
|------|--------|------|
| `0` | `passed` | No target is stale, or every one was deployed again |
| `1` | `stale` | Without `--rearm`: at least one target is stale (`exclusions_stale`) |
| `1` | `rearm_failed` | At least one target is `failed` or `left` (`exclusions_rearm_failed`). The report is written |
| `2` | `error` | Usage, configuration, or an unreadable record (`exclusion_state_unreadable`). Nothing is deployed |

A rule deployed before opentide 1.6 has no record, so its exclusions are stale until its next deploy. The first `--rearm` deploys them all, and `max_changed_rules` may refuse it: run `opentide exclusions hygiene --rearm --allow-bulk` once by hand.
