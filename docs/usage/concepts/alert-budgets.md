---
title: Alert budgets and backtesting
description: Why a rule that passes validate can still flood a SOC, how opentide counts the alerts a rule would raise, how an alert budget and its exceptions work, how to adopt the gate on a catalogue that already has noisy rules, and when to trust the number.
---

# Alert budgets and backtesting

A rule can be valid, correct and still unusable: it fires four hundred times a day. `opentide validate` checks that a rule is well formed and that its query parses. It cannot tell you how many alerts the rule will put in front of an analyst. **A backtest** replays the rule over a past window and counts them. **An alert budget** is the limit a rule has to stay within, and the gate that fails a pull request when it does not.

## Alerts, not rows

A query that returns 40,000 rows does not raise 40,000 alerts. The platform runs the rule on a schedule, compares the result count with a threshold, groups, caps, deduplicates across runs and suppresses repeats, and only then raises alerts. A rule that reads the same hour twice can raise the same alert twice (Sentinel does), or not (Elastic deduplicates by document).

So a backtest does not count rows. It reproduces the platform's **schedule** (how often the rule runs and what each run reads) and its **alert model** (what a run's results turn into), and counts what that raises. What counts as an alert differs by platform, because the SOC's queue differs:

| Platform | A budget counts | Reported beside, not counted |
|----------|-----------------|------------------------------|
| `sentinel` | Alerts, one per run or per result | Incidents |
| `microsoft_defender` | Alerts | |
| `splunk` | Notable events (findings), one per run or per result | Throttled results |
| `elastic` | Alerts | `building_block` rules |
| `google_secops` | Detections, when the block's `alerting` is on | Detections with alerting off |
| `datadog` | Signals | Notifications |
| `crowdstrike` | Detections and incidents | |
| `graylog` | Events of a definition with `alert: true` | Events of `alert: false` definitions |
| `exabeam` | Triggers whose outcome is `alert` or `case` | `outcome = none`; anything under `test_mode` |
| `sentinel_one` | Alerts | |
| `carbon_black_cloud` | Alerts | Raw watchlist hits |

Every severity counts. A team that does not triage informational alerts gives them their own override with `breach = "off"` ([below](#budgets-overrides-and-exceptions)).

## How a rule is measured

- **Where.** On the tenants the rule's release would deploy it to, with the block exactly as deploy would send it after the tenant's [modifiers](./platforms.md). The budget protects the production queue, and a rule in `DEVELOPMENT` is on its way there. `--as-deployed` asks the other question: where and as the rule's current status deploys it.
- **Over what.** A window of whole UTC days, 14 by default. It ends at the last UTC midnight at least an hour ago, so the last day's late data has landed. Because the window is whole days, two runs on one day read the same data, and a re-run of a reviewed pull request gives the same answer.
- **Never a write.** A backtest uses only search, preview and test endpoints. It creates no rule, alert, event or notification on a tenant. The one exception is Datadog's historical job, which a tenant must opt into ([Safety](#what-a-backtest-never-does)).
- **Where it reads.** A rule that names its own sources in its block (an Elastic `index` or data view, Graylog `streams`) is read from those, as deploy sends them (Graylog's `streams` may be one name or a list), and from the tenant's defaults when it names none. A rule that names no source in its block still gets its data-presence count: for Elastic and Graylog it is taken over the tenant's default source, so that a rule that is quiet can be told from a source with no data; a tenant that sets no default leaves the count unanswered, and an ES|QL rule, which names its source in its `FROM`, never asks.
- **The cache.** A measurement is kept in `.opentide/cache/backtest/`, one file per compiled rule, alert model, tenant and window, so a re-run of the same rule on the same UTC day sends no query. The folder is git-ignored. A file that cannot be read is a miss, and a cache that cannot be written loses the cache, never the run. Delete the folder to measure again. There is no cache of a platform's data retention: it is read once for each tenant in a run, and only when a rule has to be measured.
- **Counts, never rows.** A report says how many alerts a rule raised each day, never which events raised them.

The planner picks the most faithful way the platform and the rule allow:

1. **Native.** The vendor's own engine replays the rule and opentide reads back the alerts: Elastic's rule preview, Google SecOps's test rule, Datadog's historical job.
2. **Replay, folded.** For a query that only filters and projects, one query over the whole window returns every matching row's time, and opentide assigns the rows to runs. One query instead of thousands.
3. **Replay, run by run.** A query that aggregates is sent once per run, each with its own window and its own idea of "now".
4. **Estimate.** For a rule with no runs (SentinelOne, Carbon Black): one search over the window, then the platform's grouping and cool-off applied afterwards.

Past `max_queries_per_rule` runs (200 by default) the planner samples runs and extrapolates each day, with a 90% interval. The budget is then checked against the upper end of the interval.

## Schedules, time zones and clock changes

A run time is a real instant, and its window is absolute, whatever the zone. A schedule is read on the clock of its zone: a Datadog `schedule.rrule` in `schedule.timezone`, a Graylog cron expression in `schedule.timezone` (UTC when it names none). A Splunk rule runs on the cron expression a deploy sends, and a `frequency` is one too: `45m` is `*/45 * * * *`, which runs at `:00` and `:45` of every hour, 48 times a day. The expression is read in UTC, which Splunk does not state (unverified, and the plan says so). The zone's rules come from the IANA time-zone database that opentide embeds, never from the machine it runs on, so a run's time does not depend on the host's tzdata.

Most rules never notice a clock change. Where a zone's clock does change, one principle decides it: a schedule that fires several times a day never loses a run to the change.

- **A schedule that fires several times a day fires at every real instant whose local time matches.** That is a cron whose hour field is `*` or selects all 24 hours (`0-23`), or has a step that selects more than one hour (`*/2`, `0/2`, `0-23/2`), and an `HOURLY`, `MINUTELY` or `SECONDLY` recurrence without `BYHOUR`. A repeated hour fires twice; a skipped hour fires never.
- **Every other schedule is fixed to a local hour and fires once.** That is a cron hour that is one value, a list, or a range short of all 24 hours (`1-3`, `0,12`), a step that selects one hour (`2/24`), and `BYHOUR` on any frequency. A repeated time fires at its first occurrence. A skipped time moves later by the length of the gap: one hour in most zones, 30 minutes at Lord Howe.
- **An unset minute or second comes from the start.** An `HOURLY` recurrence without `BYMINUTE` or `BYSECOND`, or a `MINUTELY` one without `BYSECOND`, takes the missing field from `schedule.start`'s local clock, as RFC 5545 takes it from `DTSTART`, and no run's local time is before the start's. With no `schedule.start`, the series starts at the run's anchor, so that `--phases` moves it (unverified: Datadog does not say where an unset start is).
- **`INTERVAL` over 1 on a sub-daily recurrence is `unsupported` across a change.** An `HOURLY`, `MINUTELY` or `SECONDLY` recurrence with `INTERVAL` above 1 counts its steps in local time, which no arithmetic on instants reproduces. Where the zone changes its offset between the day before `schedule.start` and the end of the window, the rule is `unsupported` on that tenant, and the result names the schedule, the zone and the first change (for example "an HOURLY recurrence with INTERVAL=2 cannot place its runs across the zone's clock change on that date, when the clock goes forward; use INTERVAL=1 or a cron schedule"). Nothing is sent to the tenant. `INTERVAL=1` and every cron are modelled.

No vendor documents what its scheduler does at a clock change (Splunk's `cron_schedule`, Graylog's Quartz, Datadog's `rrule`), so every one of these rules is **unverified**, and `--plan` says so for a zone other than UTC. The fixed-hour reading is RFC 5545's rule for a start time; RFC 5545 itself would drop a recurrence instance that falls in the gap, so a schedule fixed to a skipped hour is the one place a count can differ from a platform that drops it. A rule in UTC never meets any of this.

A Datadog recurrence the backtest does not read is never guessed. `MONTHLY` and `YEARLY`, `COUNT`, `BYMONTH`, `BYMONTHDAY`, `BYYEARDAY`, `BYWEEKNO`, `BYSETPOS`, an ordinal `BYDAY` (`1MO`) and any other key are named, and the rule is reported `unsupported` with the part named, at level `info`, rather than approximated. Every other schedule the backtest does not model is `unsupported` the same way.

## Fidelity: how much to trust a count

Every result says how it was obtained.

| Fidelity | In plain words |
|----------|----------------|
| `native` | The platform's own engine replayed the rule. The alert model is the vendor's. |
| `replayed` | opentide ran every run of the rule and applied the platform's alert model itself. |
| `estimated` | Anything less: a sample of runs, a rule with no runs approximated by a search, a span past the platform's retention, or time functions that could not be rebased. The result's notes say which. |

All three are checked against the budget. An over-budget `estimated` result has its own level, `estimated_breach`, so a team can fail the build on replays and only warn on estimates, and gate the estimates too once calibration supports it.

A result can also be a **lower bound**: a row cap was hit, a call timed out, the platform answered partially, or a query quota ran out. More data can only add alerts. A lower bound already over budget is `over`. One that looks within budget is `incomplete`: it is never reported as passing.

That holds while a run's trigger can only be met by more rows: `>`, `>=`, or no threshold. Under a `<`, `<=`, `==` or `!=` trigger (a Sentinel `LessThan`, a Splunk `less than`, a Graylog `count() < 5`), a cut read can add an alert as well as drop one, so its count is no bound at all. The result is `incomplete` whatever the count, over budget or not; it still lists the reason in `lower_bound`, no report writes "at least" or `≥` for it, and `--plan` says so under the rule. Such a result is never `would_deactivate` (a guardrail crossed on a count that is no bound is no evidence), never `grandfathered`, never `excepted`, and is not the base of `max_increase` or of grandfathering.

## What a result says

Each rule on each tenant gets one status, the first that applies. Each status has a level: `off`, `info`, `warning` or `error`, ordered like `validate`'s severities. `error` fails the check; `warning` and `info` are reported; `off` is listed only in `--format json`.

| Status | Meaning | Level |
|--------|---------|-------|
| `skipped` | Nothing to measure: the rule is byte-identical on the base and the head (`unchanged`), or the change retires it (`retired`): the rule's file is deleted, the change drops a platform's block, or a block's `tenants` list no longer names a tenant it reached; or all the rule's output is what a budget does not count (`not_counted`: a Graylog definition with `alert: false`, an Elastic `building_block` rule, a Google SecOps rule with alerting off, an Exabeam rule whose outcome is `none` or that runs in test mode). Each such tenant is listed as `skipped`, never left out of the report. No query is sent. | `off` |
| `unreachable` | The tenant could not be queried: a credential is unset or refused, the network, the platform. | `unmeasured` |
| `unsupported` | The platform, this type of rule, or this schedule has no backtest. See [what cannot be backtested](#what-cannot-be-backtested). | `info` |
| `would_deactivate` | The platform would have disabled the rule: a volume guardrail was crossed. It cannot be excepted. | `breach` (`estimated_breach` for an estimate), but at least `warning` |
| `excepted` | Over budget, but a reviewed exception applies and covers it. | `info` |
| `grandfathered` | Over budget, but already over on the base branch and no worse. | as `over`, at most `warning` |
| `over` | A limit is breached: `daily_mean`, `daily_peak` or `max_increase`. | `breach` (`estimated_breach` for an estimate) |
| `incomplete` | A lower bound within budget, a cut read under a `<`, `<=`, `==` or `!=` trigger (whatever its count), or fewer than 3 days of data. | `unmeasured` |
| `no_data` | The rule's source had no events in the window, so zero proves nothing. | `warning`, or `breach` when that is lower |
| `within` | Within budget. | `off` |

Two statuses are worth reading twice. `no_data` exists because "zero alerts" means quiet only when the source had data: every result also counts the source's events over the window, before the detection logic. And `unsupported` and `no_data` never fail a build, because there is nothing to count; the report says so rather than passing silently.

Notes say what else a reader should know and never make a count a lower bound: `clipped` (the data starts after the window does, so the rate is over fewer days), `retention_unknown` (the platform's retention was asked for and could not be read, so the window is not clipped: the rate is over the days asked for and a day before the data begins counts as a quiet day), `sampled`, `streaming`, `retention_limit`, `time_relative_query`, `self_check_mismatch` (a folded replay disagreed with its own check and the rule was measured run by run instead: a bug to report), `state_reset` (a chunked native backtest lost suppression state at a boundary, so the count may be a little high), `exception_pending`, `exception_expired`, `config_changed` and `job_may_remain` (a Datadog historical job could not be confirmed deleted: [safety](#what-a-backtest-never-does)).

## Budgets, overrides and exceptions

The policy lives in one file, `.opentide/configurations/backtest.toml`. Every key has a default, so the file states only what differs. [Configuration](../configuration.md#backtest-budget) lists every key and the validation codes; this page is about how they work together.

The bundled default measures and reports and fails nothing: with it, no result is at level `error`. Turning the whole gate on is one key:

```toml
[budget]
breach = "error"
```

With it, every rule on every tenant gets the bundled budget, a mean of 5 alerts a day and no more than 25 on any one day, and a result that could not be measured reliably fails too.

Two limits, because they catch different things: `daily_mean` is the load on the queue, and `daily_peak` catches the rule that is quiet for twelve days and floods on the thirteenth, which a mean hides. A result is over a limit only when it is *strictly* greater: a mean of exactly 5 is within.

### Which budget applies

Each rule on each tenant gets one budget, resolved top to bottom, the way `.gitattributes` and `.editorconfig` are read:

1. Start from `[budget]`.
2. Apply every `[[overrides]]` entry whose `conditions` match, **in file order**. Each sets only the keys it names; when two matching entries set the same key, the later wins.
3. Apply the rule's exception for that tenant, if it has one that has not expired.
4. Resolve `unmeasured` and `estimated_breach`, when no step set them, to the resulting `breach`.

```toml
[budget]
breach = "error"

[[overrides]]
name = "precise-high"
conditions = { severity = ["High", "Critical"] }
daily_mean = 2
daily_peak = 10

[[overrides]]
name = "emea-splunk"            # after precise-high: this tenant's limits win for every severity
conditions = { platforms = ["splunk"], tenants = ["splunk-soc-emea"] }
daily_mean = 10
daily_peak = 40

[[overrides]]
name = "informational"          # last: not triaged, so never gated, whatever matched above
conditions = { severity = ["Informational"] }
breach = "off"
```

A High-severity Splunk rule on `splunk-soc-emea` gets a mean of 10 and a peak of 40, because `emea-splunk` comes after `precise-high`. Put `precise-high` last to make severity win instead. Put broad overrides first and specific ones last, and put the override that switches a class of rules off last, so that no later entry can turn it back on.

Every result records where each key came from (`[budget]`, `override <name>`, `exception <name>`, or `as breach`), so a reader never has to work out which entry won. `opentide backtest --plan` prints it without a tenant:

```text illustrative
Rare parent of rundll32 on splunk-soc-emea
  daily_mean        10       override emea-splunk  (precise-high set 2, overridden)
  daily_peak        40       override emea-splunk
  max_increase      not set
  breach            error    [budget]
  unmeasured        error    as breach
  estimated_breach  error    as breach
```

An override's `conditions` can match on `platforms`, `tenants`, `severity` (exact case), `status` and `flags`. There is no condition for one rule: a budget for one rule is an exception, because it needs a reason, an owner and an end.

### Exceptions

Some rules are noisy by design: a rule that feeds an automated triage, a migration that raises a one-off flood. An exception is a budget for one rule, on some tenants or all, with a reason, an owner and an expiry:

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

Three properties keep exceptions honest.

- **It lands first, in its own pull request.** In CI, budgets and exceptions are read from the trusted configuration, the default branch's copy, before any credential is used. A pull request cannot raise its own budget: a rule over budget whose exception the same pull request adds stays `over`, with the note `exception_pending`. The report prints the exception to merge first, filled in from the measurement with 20% headroom, rounded up, with the name, the reason and the owner left as `TODO`. Merge it through a pull request that `CODEOWNERS` routes to the budget's owners, then re-run the rule's check.
- **It ends.** `expires` is at most `max_exception_days` (90 by default) from the day `validate` checks it. An expired exception simply stops applying, the rule goes back to the budget it would have without it, and `validate` warns. Trunk never turns red on a date: only the next pull request that changes the rule, and only if the rule is still over budget, fails.
- **It has limits.** `would_deactivate` cannot be excepted. Two exceptions for one rule that both list a tenant (or both list none) are an error.

A `CODEOWNERS` rule is what turns "someone can add an exception" into "the people who own the SOC's queue review it":

```text illustrative
# .github/CODEOWNERS
/.opentide/configurations/backtest.toml  @example-org/soc-detection
```

### Which configuration a pull request is measured with

A pull request cannot loosen the budget it is measured against, and it cannot change the tenants either. With `--changed`, the whole `.opentide/configurations/` folder (the budget, the exceptions, the platform files with their tenants, modifiers and exclusions) is read from the base commit through git, not from the checkout. A pull request that edits a tenant's modifiers or routing is therefore measured with the base's, so the change's own effect on volume is not measured until it merges, and every result of such a pull request carries the note `config_changed`. A symlink in the folder is a changed entry, never followed, and a link or a submodule committed in the base's folder is refused with exit `2`. With no base to read (a branch's first push, a root commit) the checkout's configuration applies and the report says so; a base without a configuration folder defines no tenants, so nothing is measured, and the report says that too. The severity, status and flags of a rule are the rule's own and are read from the head.

### Grandfathering and unchanged rules

A catalogue that turns the gate on already has noisy rules. Two things keep that from blocking every unrelated edit.

- **Unchanged rules are skipped.** When the block and the query a tenant would receive are byte-identical on the base and the head, that tenant's result is `skipped` (`unchanged`): no query is sent and nothing is gated. Editing a rule's description, tags or references costs nothing.
- **Grandfathering.** With `grandfather = true` (the default), a changed rule whose base version is already over its budget on a tenant is held to "no worse": it passes when its mean and its peak are each no higher than the base's, over the same window. The result is `grandfathered`, never above `warning`. A base that could not be measured, is a lower bound, is a cut read under a `<`, `<=`, `==` or `!=` trigger, or covers under 3 days grandfathers nothing. A team that wants every rule it touches brought under budget sets `grandfather = false`, globally or in an override.

`max_increase` is a third limit for changes: how many alerts a day a change may *add* to the base's mean. It is not checked for a new rule, a base with no counts, or a base that is a cut read under a `<`, `<=`, `==` or `!=` trigger. A base that is a lower bound under `>` or `>=` is used as measured: the rise it gives can only be overstated.

## Adopting the gate

Turning on `breach = "error"` on a catalogue you have never measured is how a gate gets switched off again a week later. Adopt it in this order. Each step is a pull request or a command a person reads; none of them blocks anyone until the last.

1. **Start with the bundled default.** It measures and reports and fails nothing. Run `opentide setup ci`, which adds one backtest step per enabled platform on pull requests ([CI/CD](../workflows/ci-cd-nightly.md#backtest-on-pull-requests)), and give each tenant a read-only credential for backtests ([Configuration](../configuration.md#a-read-only-credential-for-backtests)). The first runs are comments on pull requests, not red builds.
2. **Read a week of reports.** Look at three things: which rules are `over` and by how much, how many results are `unreachable` or `incomplete` (a credential nobody set, a retention that is shorter than a rule's lookback), and the fidelity of the platforms you care about. An `unreachable` tenant fails once the gate is on, so fix the credentials now.
3. **Measure the debt.** `opentide backtest --all` measures every rule against its budget with no base, so nothing is grandfathered: every rule over budget is `over`. That is the list a team burns down. Run it where a person reads it, and write it down.

   ```bash
   opentide backtest --all --plan
   opentide backtest --all --platform sentinel --format markdown --output backtest-debt.md
   ```

4. **Set the budget to what your SOC can triage.** Start from the bundled 5 a day and 25 on the peak, give the severities and tenants that differ their own overrides, and put `breach = "off"` on the classes you do not triage. A budget set to today's noise is a budget nobody believes.
5. **Turn the gate on, one platform at a time.** Use an override rather than the global key, so that a platform whose calibration is not good enough yet stays at `warning`. The bar is in [the calibration report](#when-to-trust-the-number): a median error of 10% or less and a 90th percentile of 25% or less over at least 20 rules:

   ```toml
   [[overrides]]
   name = "gate-sentinel"
   conditions = { platforms = ["sentinel"] }
   breach = "error"
   ```

   Make `estimated` platforms follow later, with `estimated_breach`, when calibration supports it ([below](#when-to-trust-the-number)).
6. **Burn down the grandfathered rules.** A rule that is over budget and untouched costs nothing. A rule that is over budget and touched is held to no worse. The debt shrinks as rules are tuned, and each tuned rule can be re-checked with `opentide backtest --uuid <uuid> --tenant <tenant> --samples 5`, which adds the top grouping values (the entities that raised the most alerts, 1 to 20, with their exact counts) to the table and the JSON. Where a rule really is noisy by design, give it an exception with an owner and an end instead of raising the budget for everyone.

Because the budget is a review gate and not a deploy gate, `opentide deploy` never reads `backtest.toml`. An emergency detection can still be deployed; what it cannot do is merge through a gated pull request while over budget without an exception someone owns.

## When to trust the number

A backtest is a measurement with a method, and it can be wrong. Trust it as far as its fidelity and its notes allow, and do not treat any platform's number as exact until it has been calibrated.

**What a backtest cannot know.**

- **The past is not the future.** It counts what the rule would have done over the window. A new attack, a new log source or a migration moves the rate. The budget is a guardrail against a rule that is already noisy, not a forecast.
- **Late data.** The window ends at a UTC midnight at least an hour ago, so most late data has landed, and some has not. Platforms that ingest slowly read low.
- **Lookups and watchlists as they are now.** A rule that reads a lookup, a watchlist, a threat-intelligence table or a function that changes over time is replayed against what they hold today, not what they held on each day of the window.
- **State the platform keeps and the API does not show.** Suppression windows, open signals and cool-offs are reproduced from documentation where no vendor engine can replay them. Where a vendor leaves an order open, the specification fixes one, and where no vendor source confirms a behaviour, `--plan` lists it as unverified and the model leaves it off. A guardrail that is unverified never produces `would_deactivate`.
- **Retention.** A rule whose lookback is longer than the platform keeps data cannot be replayed whole. The result is `estimated`, with the note `retention_limit`.
- **A replay run by run is as faithful as the platform's alert model is known.** Where a platform's own engine can replay the rule, that is preferred, and its limits (preview calls that lose suppression state at a boundary, a cap on test detections) are reported, not hidden.

**Calibration.** For a rule that is deployed and unchanged over a window, the platform's own alert store holds the true count, and `opentide backtest --calibrate` compares the two. It is a report, never a gate: it exits `0` when it was produced and `2` for a usage or configuration error, a poor calibration is never exit `1`, and it changes no level.

- **Which rules.** The version of each rule file in force at the window's start, on the history of the checked-out branch. A rule is left out, and listed with its reason, when it changed during the window (`changed`), was not deployed (`not_deployed`), is not enabled on the default branch's strategy (`not_enabled`), the history does not reach back to the window's start (`history_unavailable`), or, on Elastic, the store shows its alerts were closed in bulk (`closed_in_bulk`: at least 10 closed within two minutes, and most of the rule's alerts). A shallow clone does that: check out the full history (`fetch-depth: 0` in GitHub Actions) and run it on the default branch.
- **The real count.** The platform's alert store is asked for the rule over the measured window, by the vendor id the deployment state held at the window's start, or by the rule's UUID where the platform keeps no id. Elastic is the one platform with an alert store today (the alerts index of the tenant's space, counted by the rule's `rule_id`); every other platform is `unsupported` for calibration (`no_alert_store`), as is an Elastic credential that may not read the index. A store that cannot be reached leaves the rule unmeasured rather than compared.
- **What it reports,** per platform and fidelity: how many rules were compared, the ratio of the backtest's total to the real total (above 1 means the backtest over-counts), the median and the 90th percentile of the absolute error (`|backtest - real| / max(real, 1)`, as fractions), and the five rules furthest off. Counts only: no entity, row or query text.
- **The bar.** Turn `breach = "error"` on for a platform once its report shows a **median error of 10% or less and a 90th percentile of 25% or less over at least 20 rules**. Below 20 rules the report says it is indicative only: a small catalogue can show that a platform is badly off, not that it is good. Re-run it as the catalogue grows.

Until a platform has been calibrated on a real tenant, treat an `estimated` result as a warning, not a verdict (`estimated_breach = "warning"`), and keep your gate on `replayed` and `native` results.

Nothing on this page promises an accuracy. The calibration bar is per platform, and a platform's number is as good as its last calibration shows.

## What a backtest never does

- It creates, changes or removes no rule, alert, detection, event, job or notification on a tenant. The only exception is Datadog's historical job, on a tenant whose `[tenants.backtest]` sets `native_jobs = true`: the job is a write, it notifies no one, and it needs a credential that may write. A backtest cancels and deletes every job it creates, whatever ends the run: an error, the timeout, an interrupt or a cut request. It never resends a create that may have reached the tenant, except after a `429`. When it cannot confirm a job is gone, the result carries the note `job_may_remain` and the job is named on standard error, so an operator can delete it. A job's name is never written to a report. An interrupted run (Ctrl-C) ends with exit `130` and no report, so a job that could not be confirmed deleted is named on standard error only.
- It does not use the endpoints that raise real alerts: Graylog's event-definition execute, Elastic's rule run and gap fill, Google SecOps's retrohunt, a Microsoft Defender detection rule save, a SIEM job outside the opt-in. A test in the repository fails if a backtest module names one.
- It shares the tenant's query capacity with the SOC's own hunting, so it folds queries where it can, stops at a cost bound, keeps concurrency below the vendor's limits, and meters Microsoft Defender's query time so that it stops before Defender blocks the tenant's own hunting.
- It never prints rows or a secret, and never prints what a platform answered: a result that could not be measured names the class of the failure and the variables to set. `--samples` is the one place an entity name appears, and only in the table and the JSON, never in the Markdown or SARIF a pull request shows; a cached measurement taken with `--samples` keeps those values in a file readable by its owner only (mode `0600` on Unix).
- Without a `[tenants.backtest]` table, a backtest signs in with the tenant's `setup` credential, which is usually the deploy credential. Give each tenant a read-only credential for backtests so that CI never holds a write scope for one (below).

### A read-only credential

A tenant may carry a `[tenants.backtest]` table holding a credential that replaces the tenant's `setup` credentials for backtests, and for backtests alone. A deploy, a query and a drift run never read it, and a backtest never reads the `setup`'s secret, so a deploy token cannot sign in a read-only run. The table supplies the credential and is not merged with the `setup`'s: its keys are the platform's own credential keys, each a `$NAME` placeholder (a literal is refused), and an unset variable is reported by name, with the tenant not measured and the result `unreachable`. The settings (URLs, workspace ids, region) stay the `setup`'s. A tenant with no table signs in with its `setup` credential, usually the deploy one, so a read-only table is what keeps a write scope out of a backtest: it is recommended, not required. A table is not assumed to be read-only: Elastic's rule preview is tried with its credential, and a tenant that refuses it for privilege (HTTP 403) is replayed instead, with the fidelity saying so, or the rule is `unsupported` with the reason where it has no replay (Kibana KQL, EQL sequences, a rule with `filters` or exclusions outside its query); a `401` stays `unreachable`. Datadog's job creates an object, so it runs only under `native_jobs`. The SDKs' `Connection.backtest` (Python, Rust and Node.js: [Backtest a rule](../../sdk/backtest.md)) use the same table. [Configuration](../configuration.md#a-read-only-credential-for-backtests) has the keys.

## Platforms

Fidelity, method, the main limit and the least privilege a backtest needs, for each built-in platform. The research and its sources are in [RFC 0023, Appendix A](https://github.com/opentidehq/specifications/blob/main/rfcs/0023-backtesting-and-alert-budgets.md); the behaviour is the specification's ([`specs/backtest.md`](https://github.com/opentidehq/specifications/blob/main/specs/backtest.md)). Every backtester is written; a cell marked *(not yet recorded)* or *(unverified)* comes from the vendor's documentation and has not yet been recorded from a tenant.

| Platform | Fidelity | Method | Main limit | Least privilege |
|----------|----------|--------|------------|-----------------|
| `sentinel` | `replayed` | Log Analytics query, folded or run by run | 5 concurrent queries, 200 requests per 30 s, 500,000 records and 10 minutes per query | Read access to the workspace's data (not yet recorded) |
| `microsoft_defender` | `replayed`; `estimated` when the read span is longer than retention | Graph `runHuntingQuery` (advanced hunting) | 30 days of retention (a 24H rule's 30-day lookback is estimated), 100,000 rows, a per-tenant query-time quota that is metered | `ThreatHunting.Read.All`, and nothing on detection rules or alerts |
| `splunk` | `replayed`; `estimated` for `Real Time` rules | Search jobs with `earliest_time`, `latest_time` and `now` per run, or folded | Search concurrency per role | A role with the `search`, `rest_properties_get` and `dispatch_rest_to_indexers` capabilities and no write capability, whose `srchIndexesAllowed` lists the indexes the rules read and whose `srchIndexesDefault` lists those a rule with no `index=` reads ([Splunk's role](#splunks-read-only-role)) |
| `elastic` | `native` | Rule preview (`POST /api/detection_engine/rules/preview`), alerts read from the preview index | 60 s per preview call, so a long window is chunked and `state_reset` marks the boundaries. The start of the data is read from the rule's own index patterns (the oldest `@timestamp` of each) and clips the window | Native, with the `setup` or the `[tenants.backtest]` credential: the Kibana Security feature, `read` on the rule's indices (and, for a rule on a data view, the Kibana read of the view), `create_index`, `write` and `read` on `.preview.alerts-security.alerts-<space>`, and `read` on `.internal.preview.alerts-security.alerts-<space>-*` (the index behind it; Kibana checks both before it previews). A credential Kibana refuses the preview (403), or one that lacks either preview index (Kibana answers `Missing "read" privileges`), falls back to a replay of Lucene, EQL events and ES\|QL (`read` and `view_index_metadata` on the rule's indices; a Lucene query, an EQL event query without pipes and an ES\|QL `FROM` query that only filters and reshapes rows (`WHERE`, `EVAL`, `KEEP`, `DROP`, `RENAME`, `DISSECT`, `GROK`, `ENRICH`) are folded; an EQL sequence or pipe, an ES\|QL query that aggregates, sorts or limits, and one that reads the clock (`NOW()`, a `?` parameter) are run by run); Kibana KQL and EQL sequences have no replay and are `unsupported`, and so is a Lucene or EQL rule with `filters` or exclusions, which only the preview applies. The start of the data is one `read` search on those indices; without it the retention is unknown (`retention_unknown`). `--calibrate` also needs `read` on `.alerts-security.alerts-<space>`; without it the rule is `no_alert_store` |
| `google_secops` | `native` | The test rule (`legacy:legacyRunTestRule`), which persists nothing; a YARA-L detection rule holds no search to replay, so only this engine measures it | 14 days and 10,000 detections a call (`truncated` past it), 3 calls a minute | The Chronicle `legacy` test-run permission on the instance (name not yet recorded) and UDM search for the data-presence count |
| `datadog` | `estimated`; `native` with `native_jobs` | Logs Aggregate per query and window, then the signal model; scheduled rules per run; or a historical job, always deleted afterwards | Logs Aggregate returns counts, not events, so a row has a resolution of one minute; the historical jobs API is beta | `logs_read_data`, and `logs_read_config` for the retention; no Cloud SIEM scope. `native_jobs` needs a key that may write rules |
| `crowdstrike` | `replayed` | Next-Gen SIEM query jobs | A 168-hour lookback bound (not yet recorded) and 30 concurrent searches shared with production | `NGSIEM: Read` and `NGSIEM: Write`, the scopes `opentide query` uses: CrowdStrike lists Write for starting a search job |
| `graylog` | `replayed` | `POST /api/search/messages` and `/api/search/aggregate`; on Graylog 6.3, whose aggregate endpoint takes no `timeunit` grouping, a count of the whole (a rule with no `group_by` field) is `POST /api/views/search/sync`, a search that stores nothing | Cluster load | A token that may search the streams (`streams:read` on each, which the search for the start of the data needs too); no write permission on definitions, notifications or streams |
| `exabeam` | `replayed` | `POST /search/v2/events` with `groupBy`, windowed client-side | 100 requests a minute, 31 days of default search | A credential that may search events; nothing over rules (not yet recorded) |
| `sentinel_one` | `estimated` | Deep Visibility PowerQuery over the window, then correlation and cool-off client-side | 14 days of Deep Visibility by default, up to 365 | A token that may run Deep Visibility queries on the tenant's account and site, as `opentide query` needs; nothing over rules, threats or agents |
| `carbon_black_cloud` | `estimated` | Process search, distinct `process_guid` per report, over the watchlist's rolling hour | 30 days of events, 1,000 POSTs per 5 minutes | Process-search read (`org.search.events` READ); nothing on watchlists, reports or alerts (unverified) |

How the alert model reaches each platform's count, in one line each:

- **Sentinel** applies the trigger per run, `AlertPerResult` capped at 150 (30 for near-real-time rules; both caps unverified), suppression for the whole rule, and no deduplication across runs: overlapping lookbacks raise duplicates, as Microsoft documents.
- **Microsoft Defender** counts one alert per result, or one per run for `single_alert`. A cap of 150 per run and entity deduplication are unverified and left off.
- **Splunk** applies the trigger, one notable per run that returns a result (`trigger.type` `once`, or unset: a deploy leaves Splunk's `alert.digest_mode` at its default of 1) or per result (any other type), and throttling per group, statefully. All of it is read from the saved search a deploy writes, so a key of the block's `advanced` table counts as it does in Splunk. A relative time modifier is reproduced exactly because each run sets `now`.
- **Elastic** is Elastic's own: the per-run cap, thresholds, new terms, sequences, suppression and document deduplication.
- **Google SecOps** counts detections only when the block's `alerting` is on in the measured strategy.
- **Datadog** counts matches per window and group, then keeps an open signal for `keep_alive` (1 hour by default), up to `max_duration` (1 day). `new_value` and `sequence` rules are estimated. `signal.downgrade_non_production` changes a signal's severity, not its count.
- **SentinelOne** estimates a rule that has no runs: single events one alert each, correlation per entity within its window and in order, and the cool-off applied afterwards. A correlation whose sub-queries need different match counts is `unsupported`, because the model holds one count.
- **Carbon Black** groups alerts by `threat_id` over distinct `process_guid`; the grouping is unverified for watchlist alerts.

### Splunk's read-only role

The backtest reads the tenant's retention with `| rest /services/data/indexes`, the rule's events with search jobs, and nothing else. What the role needs, checked against Splunk Enterprise 10.6:

- **`search`**: to run the jobs. A role without it is refused and the result is `unreachable` (`credentials`).
- **`rest_properties_get` and `dispatch_rest_to_indexers`**: to list the indexes and their `frozenTimePeriodInSecs` for every server. Without `dispatch_rest_to_indexers` Splunk restricts the `rest` command to the local instance and adds a warning, which the backtest treats as a partial answer (the local list may differ from the indexers'): the retention is then unknown for the run, so nothing is `clipped` and a day before the data begins counts as a quiet day. The rule is still measured, and each result carries the note `retention_unknown`.
- **`srchIndexesAllowed`**: the indexes the rules read. An index the role may not search returns no events, which reads as `no_data`, as an index that does not exist does.
- **`srchIndexesDefault`**: the indexes a search with no `index=` reads (a rule that names only a `sourcetype`).
- **No write capability**: the role needs none of `edit_*`, `schedule_search` or `admin_all_objects`. A deploy credential stays in the tenant's `[tenants.setup]`; the role's token goes in `[tenants.backtest]` (`token = "$SPLUNK_RO_TOKEN"`).

### What cannot be backtested

A platform or a rule type with no backtest is `unsupported` with a reason, never a count. A rule that is `unsupported` is not within budget; it is outside it, and the report says so.

| What | Why |
|------|-----|
| `harfanglab` | Sigma and YARA rules run on the agent; there is no queryable history of what they match. |
| `sysdig` | Falco runs on system calls that are not stored. |
| `bitdefender` | Raw events need a paid retention add-on, and YARA rules scan files. |
| Splunk finding-based (risk) detections | They are built on other rules' alerts. |
| A Splunk rule whose `advanced` sets `dispatch.index_earliest` or `dispatch.index_latest`, or turns the search off (`disabled`, `is_scheduled`) | A replay does not bound a run by index time, and a search that never runs has no count. |
| Datadog rules with a `from: signals` query, and `third_party` rules | They are built on other rules' or products' findings. |
| Datadog `anomaly` and `impossible_travel`; Elastic `machine_learning` | They depend on a learned baseline, and they are `unsupported` today. A later release may replay them natively where the vendor's engine can (Datadog's historical job, Elastic's rule preview). |
| An `HOURLY`, `MINUTELY` or `SECONDLY` recurrence with `INTERVAL` above 1, where the zone changes its offset between the day before `schedule.start` and the end of the window | Its steps are counted in local time, which no arithmetic on instants reproduces ([clock changes](#schedules-time-zones-and-clock-changes)). |
| An Elastic rule whose data view defines runtime fields, or that Kibana refuses to this credential or does not have | Only a replay reads the view's index pattern, and it cannot do so faithfully (the native preview runs the rule as deployed and is not affected). The result is `unsupported`, never `unreachable`, because a read-only credential, which is recommended, may be refused the view. |
| A Google SecOps detection rule the test rule cannot be planned for | A rule that holds no search is measured by the platform's own engine or not at all: it is never given an empty estimate. |
| A Graylog rule with `stream_categories` | The deployed definition searches every stream of each category, and the search API does not take categories. |
| A Graylog aggregation whose `condition` is anything but one comparison of `count()` with a whole number (`AND`, `OR`, `NOT`, another function, `count(field)`, a fraction or negative number) | The replay reads messages and counts them per bucket, so it can judge no other condition; counting without it would count every bucket that has a message. The result names the condition. |
| A Graylog aggregation with no `group_by` whose condition holds for a run that matched no message (`count() < 5`, `count() <= 5`, `count() == 0`, `count() >= 0`) | Graylog's documentation does not say whether such a run raises an event. With a `group_by` a bucket exists only where a message does, and the condition is judged. |
| A SentinelOne correlation whose sub-queries need different match counts | The alert model holds one count for the correlation. |
| Plugin platforms | Until the plugin API gains a backtest hook. |

A Splunk rule is recognised as risk-based from its search, because the block has no field that says so; a search that cannot be read that way is also `unsupported`, as `splunk_risk_unresolved`, so that a risk rule is never replayed into a wrong count. A budget on the sum of many rules' alerts, incident counts and forecasts of log growth are not in the first release: each is `unsupported` or absent, not approximated.

## See also

- [`opentide backtest`](../../cli/backtest.md): the command, its flags and its output.
- [Configuration: backtest budget](../configuration.md#backtest-budget): every key of `backtest.toml` and its validation codes.
- [CI/CD: backtest on pull requests](../workflows/ci-cd-nightly.md#backtest-on-pull-requests): the generated step.
- [Statuses, strategies and tenants](./statuses-and-strategies.md): why a rule is measured where its release deploys it.
- [Platforms](./platforms.md): which platforms can deploy, validate and query.
- [RFC 0023](https://github.com/opentidehq/specifications/blob/main/rfcs/0023-backtesting-and-alert-budgets.md) and [`specs/backtest.md`](https://github.com/opentidehq/specifications/blob/main/specs/backtest.md): the rationale, the research and the normative text.
