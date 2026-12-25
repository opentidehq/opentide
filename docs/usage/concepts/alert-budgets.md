---
title: Alert budgets and backtesting
description: Find out how many alerts a rule would raise, set a limit, and stop noisy rules at the pull request.
---

# Alert budgets and backtesting

A rule can pass `opentide validate` and still fire 400 times a day. A **backtest** replays the rule over past data and counts the alerts. An **alert budget** is the limit that count has to stay within.

## Try it

Run this on a rule you changed:

```bash
# What would be measured, with no tenant and no credential
opentide backtest --changed --plan
# Measure it on your tenants
opentide backtest --changed
```

By default, opentide reports and fails nothing. One key turns the budget into a gate that fails a pull request:

```toml title=".opentide/configurations/backtest.toml"
[budget]
breach = "error"
```

Every rule on every tenant then gets the default budget: a mean of 5 alerts a day, and at most 25 on any day. A result that cannot be measured fails too.

The command and its options are on [`opentide backtest`](../../cli/backtest.md).

## What a backtest counts

A query that returns 40,000 rows does not raise 40,000 alerts. The platform runs the rule on a schedule, applies a threshold, groups, caps and suppresses repeats.

A backtest reproduces that schedule and alert model, then counts what they raise. It counts alerts, not rows. Every severity counts.

<details>
<summary>What counts as one alert on each platform</summary>

| Platform | A budget counts | Shown, not counted |
|----------|-----------------|--------------------|
| `sentinel` | Alerts, one per run or per result | Incidents |
| `microsoft_defender` | Alerts | |
| `splunk` | Notable events, one per run or per result | Throttled results |
| `elastic` | Alerts | `building_block` rules |
| `google_secops` | Detections, when `alerting` is on | Detections with alerting off |
| `datadog` | Signals | Notifications |
| `crowdstrike` | Detections and incidents | |
| `graylog` | Events of a definition with `alert: true` | Events with `alert: false` |
| `exabeam` | Triggers with outcome `alert` or `case` | Outcome `none`, and `test_mode` |
| `sentinel_one` | Alerts | |
| `carbon_black_cloud` | Alerts | Raw watchlist hits |

</details>

## How a rule is measured

- **Where.** On the tenants a release would deploy it to, with the block as deploy would send it, after [modifiers](../configuration.md#modifiers). A rule still in development is measured the same way. `--as-deployed` measures it where its current status deploys it.
- **When.** Over 14 whole UTC days by default, ending at the last UTC midnight at least an hour ago. Two runs on one day read the same data.
- **What it reads.** The sources the block names (an Elastic `index` or data view, Graylog `streams`), else the tenant's defaults.
- **What it keeps.** Counts, never rows. A backtest writes nothing to a tenant, with one opt-in exception for [Datadog](#what-a-backtest-never-does).

opentide picks the most faithful method the platform and the rule allow:

1. **Native.** The platform's own engine replays the rule.
2. **One query.** A query that only filters is run once over the whole window, and its rows are assigned to runs.
3. **Run by run.** A query that aggregates is sent once for each scheduled run.
4. **Estimate.** A rule with no schedule is searched once, then grouped as the platform would.

Past 200 runs (`max_queries_per_rule`), opentide samples runs and extrapolates, with a 90% interval. The budget is checked against the top of the interval.

## Read a result

### How much to trust a count

| Fidelity | Meaning |
|----------|---------|
| `native` | The platform's own engine replayed the rule |
| `replayed` | opentide ran every run and applied the platform's alert model |
| `estimated` | Anything less: sampled runs, a search standing in for a schedule, data past retention |

All three are checked against the budget. An estimate over budget has its own level, `estimated_breach`, so you can fail on replays and only warn on estimates.

A result can also be a **lower bound**, after a row cap, a timeout or a partial answer. Over budget, it is `over`. Within budget, it is `incomplete`, never a pass.

### Statuses

Each rule on each tenant gets one status: the first that applies. `error` fails the check, `warning` and `info` are reported, and `off` shows only in JSON.

| Status | Meaning | Level |
|--------|---------|-------|
| `skipped` | Nothing to measure (see below) | `off` |
| `unreachable` | The tenant could not be queried | `unmeasured` |
| `unsupported` | No backtest for this [platform or rule](#what-cannot-be-backtested) | `info` |
| `would_deactivate` | The platform would disable the rule for its volume. No exception covers it | `breach`, at least `warning` |
| `excepted` | Over budget, covered by a reviewed exception | `info` |
| `grandfathered` | Over budget, but already over and no worse | at most `warning` |
| `over` | `daily_mean`, `daily_peak` or `max_increase` is exceeded | `breach` or `estimated_breach` |
| `incomplete` | Too little or partial data, such as under 3 days | `unmeasured` |
| `no_data` | The rule's source had no events, so zero proves nothing | at most `warning` |
| `within` | Within budget | `off` |

A rule is `skipped` when it did not change on that tenant (`unchanged`) or is being removed (`retired`). It is also skipped when nothing it raises counts (`not_counted`), such as a Graylog rule with `alert: false`.

<details>
<summary>Lower bounds with a "fewer than" trigger</summary>

A lower bound holds only when more rows can only add alerts: `>`, `>=` or no threshold. With `<`, `<=`, `==` or `!=`, such as `count() < 5`, a cut read can add an alert or remove one.

Such a result is `incomplete` whatever its count. It is never `would_deactivate`, `grandfathered` or `excepted`, and is no base for comparison.

</details>

<details>
<summary>Notes on a result</summary>

Notes add context and never change a count into a lower bound.

| Note | Meaning |
|------|---------|
| `clipped` | The data starts after the window does, so the rate covers fewer days |
| `retention_unknown` | The platform's retention could not be read |
| `retention_limit` | The rule looks back further than the platform keeps data |
| `sampled`, `streaming`, `time_relative_query` | How the count was obtained |
| `self_check_mismatch` | The one-query replay disagreed with itself; the rule was run by run. Report this |
| `state_reset` | A long native replay lost suppression state, so the count may be a little high |
| `exception_pending`, `exception_expired` | An exception is not merged yet, or has ended |
| `config_changed` | The change edits configuration that applies only after merge |
| `job_may_remain` | A [Datadog job](#what-a-backtest-never-does) may still need deleting |

</details>

## Budgets, overrides and exceptions

The policy is one file, `.opentide/configurations/backtest.toml`. [Configuration](../configuration.md#backtest-budget) lists every key, validation code and the resolution order.

A budget has two limits. `daily_mean` is the load on your queue. `daily_peak` catches a rule that is quiet for twelve days and floods on the thirteenth. A result must be strictly over a limit to fail.

### Give some rules another budget

`[[overrides]]` apply from top to bottom. Each sets only the keys it names, and a later one wins. Put broad overrides first and specific ones last.

```toml title=".opentide/configurations/backtest.toml"
[budget]
breach = "error"

[[overrides]]
name = "precise-high"
conditions = { severity = ["High", "Critical"] }
daily_mean = 2
daily_peak = 10

[[overrides]]
name = "informational"
conditions = { severity = ["Informational"] }
breach = "off"
```

Conditions can match `platforms`, `tenants`, `severity`, `status` and `flags`. To see which entry set each limit, run `opentide backtest --plan`.

### Allow one noisy rule, for a while

An exception is a budget for one rule, with a reason, an owner and an end date:

```toml
[[exceptions]]
name = "DET-1432"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 60
daily_peak = 150
reason = "Noisy by design during the Entra ID migration; automated triage closes 95%."
owner = "soc-detection"
expires = 2027-01-15
```

- **Merge it first, on its own.** A pull request is measured with the default branch's budget, so it cannot raise its own limit. The report prints a ready-made exception to merge.
- **It ends.** `expires` is at most 90 days ahead (`max_exception_days`). An expired exception stops applying, and `validate` warns. The build fails only on the next change to that rule.
- **It cannot cover everything.** `would_deactivate` cannot be excepted.

Use `CODEOWNERS` so that the owners of the queue review every exception:

```text illustrative
# .github/CODEOWNERS
/.opentide/configurations/backtest.toml  @example-org/soc-detection
```

### What a pull request is measured with

With `--changed`, the whole `.opentide/configurations/` folder is read from the base commit: budgets, exceptions, tenants, modifiers and exclusions. A pull request cannot loosen its own check.

The effect of a configuration change on alert volume therefore shows only after merge. Such results carry the note `config_changed`. The rule's severity, status and flags are read from the change itself.

<details>
<summary>When there is no base to read</summary>

On a branch's first push or a root commit, your checkout's configuration applies, and the report says so. A base with no configuration folder defines no tenants, so nothing is measured. A link or submodule committed in the base's folder is refused with exit `2`.

</details>

## Turn on the gate without blocking everyone

Your catalog probably has noisy rules already. Two things keep them from blocking unrelated work:

- **Unchanged rules are skipped.** If a tenant would receive the same block and query as before, nothing is sent. Editing a description or a tag costs nothing.
- **Noisy rules are grandfathered.** A changed rule that was already over budget passes if its mean and peak are no higher than before. Set `grandfather = false` to require the budget from every rule you touch.

`max_increase` also limits how many alerts a day a change may add.

<details>
<summary>When a base does not count</summary>

A base grandfathers nothing when it was not measured, covers under 3 days, or is a lower bound. `max_increase` is not checked for a new rule or a base with no counts. It does use a base that is a lower bound under `>` or `>=`, because the rise can only be overstated.

</details>

### Adopt it in six steps

<Steps>
<Step>

### Report only

Run `opentide setup ci`, which adds a backtest step on pull requests ([nightly and backtest jobs](../workflows/ci-cd-nightly.md#backtest-on-pull-requests)). Give each tenant a [read-only credential](../configuration.md#a-read-only-credential-for-backtests).

</Step>
<Step>

### Read a week of reports

Look at which rules are `over` and by how much. Fix `unreachable` tenants now, because they fail once the gate is on. Check the fidelity on the platforms you care about.

</Step>
<Step>

### Measure the backlog

`--all` compares nothing with a base, so every rule over budget shows as `over`:

```bash
opentide backtest --all --plan
opentide backtest --all --platform sentinel --format markdown --output backtest-debt.md
```

</Step>
<Step>

### Set a budget your team can triage

Start from 5 a day and 25 at peak. Add overrides for severities and tenants that differ. Set `breach = "off"` for what you do not triage.

</Step>
<Step>

### Turn it on, one platform at a time

First check the platform's [calibration](#when-to-trust-the-number). Then turn on the gate with an override:

```toml
[[overrides]]
name = "gate-sentinel"
conditions = { platforms = ["sentinel"] }
breach = "error"
```

</Step>
<Step>

### Tune the noisy rules

`--samples` shows the entities that raised the most alerts:

```bash
opentide backtest --uuid <uuid> --tenant <tenant> --samples 5
```

Give a rule that is noisy by design an exception, not everyone a bigger budget.

</Step>
</Steps>

`opentide deploy` never reads `backtest.toml`. You can still deploy an emergency detection.

## When to trust the number

A backtest is a measurement, and it can be wrong:

- **The past is not the future.** A new attack, log source or migration changes the rate.
- **Late data.** Platforms that ingest slowly read low.
- **Lookups and watchlists** are read as they are today, not as they were.
- **Hidden platform state.** Where the platform cannot replay a rule, suppression and cool-offs follow vendor documentation. `--plan` lists what is unverified.
- **Retention.** A lookback longer than the platform's retention gives an `estimated` result.

For rules that are already deployed, `opentide backtest --calibrate` compares the backtest with the alerts the platform really raised. Only Elastic supports it today. See [calibration](../../cli/backtest.md#calibration).

Turn `breach = "error"` on for a platform once calibration shows:

- a median error of 10% or less,
- and a 90th percentile of 25% or less,
- over at least 20 rules.

Until then, keep estimates as warnings with `estimated_breach = "warning"`.

## What a backtest never does

- It creates, changes or removes no rule, alert, event, job or notification on a tenant.
- It never calls an endpoint that raises real alerts, such as a Google SecOps retrohunt.
- It never prints rows, secrets or a platform's answer. Entity names appear only with `--samples`, in the table and JSON.
- It limits its queries so that your own hunting is not starved.

<Callout type="warn" title="Datadog native jobs are a write">
A tenant with `native_jobs = true` in `[tenants.backtest]` runs a Datadog historical job, which needs a credential that can write. The backtest deletes every job it creates. If it cannot confirm that, the result says `job_may_remain` and standard error names the job: delete it.
</Callout>

Without a `[tenants.backtest]` table, a backtest signs in with the tenant's deploy credential. Give each tenant a [read-only one](../configuration.md#a-read-only-credential-for-backtests).

## Platforms

A cell marked (unverified) or (not recorded) comes from vendor documentation and is not yet confirmed on a tenant.

| Platform | Fidelity | Method | Main limit | Least privilege |
|----------|----------|--------|------------|-----------------|
| `sentinel` | `replayed` | Log Analytics queries | 200 requests per 30 s, 500,000 records and 10 minutes per query | Read the workspace data (not recorded) |
| `microsoft_defender` | `replayed`, or `estimated` past retention | Advanced hunting | 30 days of retention, 100,000 rows, a query-time quota | `ThreatHunting.Read.All` |
| `splunk` | `replayed`; `estimated` for `Real Time` | Search jobs | Search concurrency of the role | A [read-only role](#splunks-read-only-role) |
| `elastic` | `native` | Rule preview | 60 s per preview call, so long windows are split | See [Elastic privileges](#elastic-privileges) |
| `google_secops` | `native` | Test rule, which stores nothing | 14 days and 10,000 detections a call, 3 calls a minute | Legacy test-run permission (name not recorded) and UDM search |
| `datadog` | `estimated`; `native` with `native_jobs` | Log aggregation, or a historical job | One-minute resolution; the jobs API is beta | `logs_read_data`, `logs_read_config` |
| `crowdstrike` | `replayed` | Next-Gen SIEM query jobs | 168-hour lookback (not recorded), 30 searches shared with production | `NGSIEM: Read` and `Write` |
| `graylog` | `replayed` | Search API | Cluster load | `streams:read` on the streams; no write permissions |
| `exabeam` | `replayed` | Search API | 100 requests a minute, 31 days of search | Search events (not recorded) |
| `sentinel_one` | `estimated` | PowerQuery, then correlation and cool-off | 14 days of data by default | Run Deep Visibility queries |
| `carbon_black_cloud` | `estimated` | Process search | 30 days of events, 1,000 requests per 5 minutes | `org.search.events` READ (unverified) |

Sentinel also allows only 5 concurrent queries.

<details>
<summary>How each alert model counts</summary>

- **Sentinel:** the trigger per run, at most 150 alerts for `AlertPerResult` (30 near-real-time, unverified). Overlapping lookbacks raise duplicates.
- **Microsoft Defender:** one alert per result, or per run for `single_alert`.
- **Splunk:** the trigger and throttling of the saved search, including keys from the block's `advanced` table.
- **Elastic:** Elastic's own thresholds, new terms, sequences, suppression and deduplication.
- **Datadog:** matches per window and group, then one open signal for `keep_alive` up to `max_duration`. `new_value` and `sequence` are estimated.
- **SentinelOne:** one alert per event, or correlation per entity, then the cool-off.
- **Carbon Black Cloud:** alerts grouped by `threat_id` (unverified).

</details>

### Elastic privileges

A native replay needs the Kibana Security feature and `read` on the rule's indices. It also needs `create_index`, `write` and `read` on `.preview.alerts-security.alerts-<space>`. And it needs `read` on `.internal.preview.alerts-security.alerts-<space>-*`.

`--calibrate` also needs `read` on `.alerts-security.alerts-<space>`.

<details>
<summary>When Elastic refuses the preview</summary>

A credential refused the preview (`403`), or without the preview indices, falls back to replaying the query. That needs `read` and `view_index_metadata` on the indices.

- Run once over the window: Lucene, EQL event queries without pipes, and ES|QL `FROM` queries that only filter and reshape.
- Run by run: EQL sequences and pipes, and ES|QL that aggregates, sorts, limits or reads the clock.
- `unsupported`: Kibana KQL, and Lucene or EQL rules with `filters` or exclusions.

</details>

### Splunk's read-only role

Put the role's token in `[tenants.backtest]` as `token = "$SPLUNK_RO_TOKEN"`. The role needs:

| Grant | Why |
|-------|-----|
| `search` | Run search jobs |
| `rest_properties_get`, `dispatch_rest_to_indexers` | Read index retention from every server |
| `srchIndexesAllowed` | The indexes your rules read; others look empty (`no_data`) |
| `srchIndexesDefault` | The indexes a search without `index=` reads |

It needs no write capability. Without `dispatch_rest_to_indexers`, retention is unknown, so days before the data starts count as quiet.

### What cannot be backtested

These are `unsupported`, with a reason, and never count as within budget.

| What | Why |
|------|-----|
| `harfanglab`, `sysdig` | No stored history of what rules match |
| `bitdefender` | Raw events need a paid add-on; YARA scans files |
| Platform plugins | The plugin API has no backtest hook |
| Splunk risk detections | Built on other rules' alerts |
| Splunk `advanced` with `dispatch.index_earliest` or `index_latest`, or a disabled search | A replay cannot reproduce it |
| Datadog `from: signals`, `third_party` | Built on other findings |
| Datadog `anomaly`, `impossible_travel`; Elastic `machine_learning` | They depend on a learned baseline |
| Exabeam thresholds other than `count` `more_than` on one sequence | Cannot be counted without over-counting |
| SentinelOne correlations with different match counts per sub-query | The model holds one count |
| Graylog `stream_categories` | The search API does not take categories |
| Graylog conditions other than one whole-number `count()` comparison | The replay cannot judge them |
| Graylog, no `group_by`, a condition true at zero matches (`count() < 5`) | Unknown whether Graylog raises an event |
| Google SecOps rules the test rule cannot run | No search can stand in |
| Elastic rules whose data view has runtime fields, or is refused | Only when the preview cannot run |

A Splunk rule that reads as risk-based but cannot be resolved is `splunk_risk_unresolved`. Budgets on the sum of several rules, and incident counts, are not available.

## Schedules, time zones and clock changes

A rule in UTC is not affected by any of this. A schedule with a time zone is read on that zone's clock, using time-zone data that ships with opentide.

<details>
<summary>What happens at a clock change</summary>

A schedule that fires several times a day never loses a run. No vendor documents its scheduler at a clock change, so these rules are unverified, and `--plan` says so.

- **Several times a day** (a cron hour of `*`, `0-23` or `*/2`; hourly or finer recurrences without `BYHOUR`): a repeated hour fires twice, a skipped hour not at all.
- **At fixed hours** (a single hour, a list, a partial range, or `BYHOUR`): a repeated time fires once. A skipped time moves later by the gap.
- **No minute or second set:** a recurrence takes it from `schedule.start`, else from the run's anchor.
- **`INTERVAL` above 1** on hourly or finer recurrences is `unsupported` across a change. Use `INTERVAL=1` or a cron schedule.

A Splunk cron expression is read in UTC (unverified). A `frequency` of `45m` is the cron `*/45 * * * *`.

A Datadog recurrence with `MONTHLY`, `YEARLY`, `COUNT`, `BYMONTH`, `BYMONTHDAY`, `BYSETPOS`, `1MO`-style days or similar keys is `unsupported`, and the result names the part.

</details>

## Related

- [`opentide backtest`](../../cli/backtest.md)
- [Backtest budget configuration](../configuration.md#backtest-budget)
- [Backtest on pull requests](../workflows/ci-cd-nightly.md#backtest-on-pull-requests)
- [Backtest specification](https://github.com/opentidehq/specifications/blob/main/specs/backtest.md)
