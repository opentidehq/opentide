---
title: "RFC: Backtesting and alert budgets"
description: "Proposal for opentide backtest: replay a rule's schedule and alerting logic over a past window on its deployment tenants, count the alerts it would have raised, and hold every change to an alert budget in CI, per tenant, platform, rule or severity, with expiring exceptions and a calibration loop against the alerts each platform really raised."
---

# RFC: Backtesting and alert budgets

| | |
|---|---|
| **Status** | Proposed |
| **Date** | 2026-12-03 |
| **Command** | `opentide backtest` (new); MCP `backtest_rule`; SDK `Connection.backtest` |
| **Configuration** | `.opentide/configurations/backtest.toml` (new) |
| **Builds on** | `opentide query` ([query.md](./query.md)), the deploy plan's tenant routing (`plan::rule_tenants`), `--changed` (`opentide_compile::git`), `opentide setup ci` |
| **Specs it calls for** | opentidehq/specifications: the `backtest.toml` schema, and an `alert budget` section in the deployment specification |

RFCs normally live in opentidehq/specifications `rfcs/`. This one is written here, beside the code
it plans, and moves there with a number when the specification is drafted (phase 0).

Research was done on 2026-12-03 against:

- the vendors' public documentation and API references for the fourteen built-in platforms;
- vendor source code where the documentation is silent (Kibana's `run_rule_preview.ts`, Graylog's
  `EventProcessorExecutionJob` and `AggregationEventProcessor`);
- opentide's own connectors and platform models at `153fc42`.

A fact the public sources did not settle is marked **(unverified)**. Each is listed with the probe
that settles it in [Open questions](#15-open-questions).

## 1. Summary

A rule that passes `validate` can still flood a SOC. Today the first measure of a rule's noise is
production: it deploys, it fires, someone tunes it. This RFC moves that measure into the pull request.

- **`opentide backtest`** replays each changed rule on the tenants it deploys to, over a past
  window (14 days by default), and counts the **alerts** it would have raised, not the rows its
  query returns. It reproduces the rule's schedule (run frequency, lookback, ingestion delay), its
  trigger threshold, its per-run caps, its grouping and deduplication, and its suppression state
  across runs.
- **Alert budgets**, borrowed from SRE error budgets, set how many alerts a rule may raise:
  `alerts_per_day` (the mean over the window), `peak_day` (the worst UTC day) and `max_increase`
  (against the rule's version on the base branch). Budgets are scoped by platform, tenant, rule,
  severity or status. The most specific budget wins. **Pools** cap the total a tenant's SOC
  receives across all its rules.
- **The gate.** In CI, a rule over budget fails the check. It passes only through an
  **exception**: an entry in `backtest.toml` with a reason, an owner and a mandatory expiry date,
  reviewed like any other change.
- **Fidelity is reported, never implied.** Each result says how it was measured:
  - `native`: the vendor's own engine replays the rule (Elastic, Google SecOps, Datadog).
  - `replayed`: opentide replays the schedule run by run (Sentinel, Defender, Splunk, CrowdStrike,
    Graylog, Exabeam).
  - `estimated`: a streaming rule is approximated by one search plus client-side grouping
    (SentinelOne, Carbon Black).
  - `unsupported`: there is no history to replay (YARA, Falco).

  A result that is incomplete (truncated, clipped by retention, aborted) is a lower bound and fails
  closed.
- **Accuracy is measured, not assumed.** For rules already deployed, the platform's own alert
  store is ground truth. `opentide backtest --calibrate` compares the backtest of the deployed
  version with the alerts it actually raised over the same window, per platform. A platform
  becomes eligible to gate once its calibration error is under a published bound.

```text
opentide backtest --changed --platform sentinel --window 14d --format markdown
```

```text
rule                          tenant         fidelity   alerts/day  peak day  budget   Δ vs base  status
Suspicious LSASS access       sentinel-prod  replayed        3.4        11     5/day    +3.4 (new)   within
Rare parent of rundll32       sentinel-prod  replayed       41.2        97     5/day    +38.0        over
Brute force against Entra ID  sentinel-prod  replayed        0.0         0     5/day    −0.6         no_data
```

## 2. Motivation

**Alert volume is a property of the rule and the tenant, and nothing measures it before deploy.**
`validate` checks that a rule is well formed. `validate query --live` checks that its query runs.
Neither says whether a rule raises 2 alerts a week or 2,000 a day. The answer depends on the
tenant's data, the rule's schedule and the platform's alerting semantics, which differ more than
detection engineers expect:

- a Sentinel rule in `AlertPerResult` mode raises up to 150 alerts per run, the 150th a summary;
- a Defender custom detection deduplicates alerts across overlapping runs on identical entities;
- Elastic dedupes overlapping lookbacks by document, but not for ES|QL results without `_id`;
- Graylog with a lookback longer than its interval raises one event per log line per hop;
- Datadog folds matches into an open signal for as long as they keep arriving within `keepAlive`.

The same query, then, gives different alert counts on different platforms. A count of rows is not
a count of alerts.

**Vendors are converging on the idea, one console at a time.** Splunk ES 8 has a detection
"Test panel" that estimates findings; Sentinel's wizard simulates results; Elastic previews rules;
Google SecOps has retrohunts and test rules; Datadog has historical jobs; SentinelOne simulates
seven days; Panther replays data. Each one is a button in its own console. None of them is a
pull-request check, none is portable across platforms, and few have an API. opentide already
authenticates to every tenant, already knows how a rule routes to its tenants, and already has a
parser for every query language. Those are the three things a cross-platform backtest needs.

**Error budgets gave SRE a way to say "no" to a change with a number.** An alert budget does the
same for detection engineering:

| SRE | Detection engineering |
|-----|-----------------------|
| SLO: 99.9% availability | Alert budget: ≤ 5 alerts per day for this rule on this tenant |
| Error budget remaining | Budget headroom: budget − backtested rate |
| Burn rate | Backtested alerts per day ÷ budget |
| Error budget policy: freeze releases when spent | CI gate: a change over budget does not merge |
| Policy exception, signed off | `[[exceptions]]` entry, reviewed, with an expiry |
| Post-release monitoring | Calibration: backtest of the deployed version against its real alerts |

## 3. Terminology

| Term | Meaning |
|------|---------|
| **Backtest** | Replaying a rule over a past window on one tenant to count the alerts it would have raised. Read-only: it never raises a real alert. |
| **Window** | `[from, to)` in UTC, the period whose alerts are counted. A run belongs to the window when its run time falls in it. |
| **Settle delay** | How far `to` sits before now, so late-arriving data has landed. Default `1h`. |
| **Run** | One scheduled execution of a rule: a run time `t`, reading `[t − delay − lookback, t − delay)`. |
| **Alert model** | How a platform turns one run's results into alerts: per run or per result, threshold, per-run cap, deduplication across runs, suppression. |
| **Fidelity** | How faithfully a result reproduces the platform: `native`, `replayed`, `sampled`, `estimated`, `unsupported` (5.4). |
| **Alert budget** | The limits a rule must stay within on a tenant: `alerts_per_day`, `peak_day`, `max_increase`. |
| **Pool** | A budget on the sum of many rules' alerts: a tenant's or a platform's total. |
| **Exception** | A reviewed, expiring permission for one rule (optionally on one tenant) to exceed its budget. |
| **Calibration** | Comparing the backtest of a deployed rule with the alerts the platform actually raised over the same window. |

## 4. Scope

**In 1.0:**

- `opentide backtest` for one rule, a set of rules, or the rules a change touches (`--changed`).
- The schedule and alert model of every built-in platform's block, extracted offline.
- `--plan`, an offline dry run: the runs, the queries, the retention needed and the cost, with no
  tenant.
- Native backtests on Elastic and Google SecOps. Replay on Sentinel, Defender, Splunk, CrowdStrike,
  Graylog and Exabeam. Estimates on SentinelOne and Carbon Black. Datadog's historical jobs behind
  an opt-in.
- `backtest.toml`: defaults, budgets, pools, exceptions, policy.
- The CI gate in `opentide setup ci` (GitHub, GitLab, Azure), JSON, Markdown and SARIF output.
- `--calibrate` against each platform's alert store.

**Out of 1.0:**

- Incident counts. Incident grouping is reported where the platform's alert store exposes it, but
  budgets count alerts (open question 15.4).
- Splunk finding-based (risk) detections. They need every upstream event-based detection
  backtested first.
- Forecasting. A backtest measures the past; it does not model growth in log volume.
- Plugin platforms. A plugin may implement the backtest hook later (9.3).
- HarfangLab, Sysdig and Bitdefender rules: no queryable history of what they match (6.13–6.14).

## 5. Measuring a rule

### 5.1 One model for every platform

Every platform block is reduced, offline, to two values. Neither needs a tenant, and both are
derived from the block the deploy sends, after the tenant's modifiers.

```rust
/// When a rule runs and what each run reads.
pub enum Schedule {
    /// Runs every `every`, reading `lookback` back from `t - delay`.
    Interval { every: Span, lookback: Span, delay: Span, clock: Clock },
    /// Splunk and Graylog cron: runs at each cron time, reading `earliest..latest` relative to it.
    Cron { expr: Cron, earliest: RelTime, latest: RelTime, tz: Tz },
    /// Evaluated per event at ingest, or in micro-batches too short to matter (NRT).
    Streaming { delay: Span, clock: Clock },
}

/// Which timestamp a run's window filters on.
pub enum Clock { Event, Ingest }

/// How a run's results become alerts.
pub struct AlertModel {
    pub unit: AlertUnit,                 // Run | Result | Group(fields) | Event
    pub trigger: Option<Trigger>,        // results-count operator and threshold, per run
    pub per_run_cap: Option<Cap>,        // n, and what happens past it (Summary | Drop | Fold)
    pub dedup: Dedup,                    // None | Document | Columns(fields) | OpenSignal{keep_alive, max}
    pub suppression: Option<Suppression>,// whole rule or per group, for a duration
    pub guardrail: Option<Guardrail>,    // the platform disables the rule past this
}
```

`Schedule` and `AlertModel` live in `opentide-compile` (`backtest::model`), are pure and are
tested without I/O. `opentide backtest --plan` prints them.

### 5.2 Schedules and recurrence

**Run times.** For an interval schedule the runs are `t_k = anchor + k·every`. The anchor is the
Unix epoch, so two backtests of the same rule over the same window enumerate the same runs. For a
cron schedule the runs are the cron's fire times in the window, in the block's time zone. A
streaming rule has no runs. Each event that matches is a candidate alert at its own time, after
`delay`.

**What each run reads.** Run `t` reads `[t − delay − lookback, t − delay)` on the block's clock:

| Platform | `every` | `lookback` | `delay` | Clock |
|----------|---------|------------|---------|-------|
| Sentinel scheduled | `frequency` (5m–14d) | `lookback` (5m–14d) | 5m (built in) | event (`TimeGenerated`) |
| Sentinel NRT | 1m | 1m | 2m | ingest |
| Defender | `1H`, `3H`, `12H`, `24H` | 4h, 12h, 48h, 30d (fixed per frequency) | — | ingest prefilter |
| Defender NRT | streaming | — | — | ingest |
| Splunk | `cron` | `dispatch.earliest_time`..`latest_time` (with the tenant's skew) | in the offsets | event (`_time`) |
| Elastic | `interval` | `interval` + `lookback` (`from`) | — | `@timestamp` or the override |
| CrowdStrike | `frequency` (≥ 5m) | `lookback` (≤ 168h) | — | event or `use_ingest_time` |
| Graylog | `every` or `cron` | `window` | until indexed | event |
| Exabeam | 4m | 4m | `delay` (7m–6h) | `approxLogTime` |
| Google SecOps multi-event | 10m, 1h or `match_window/10` (≤ 24h) | `match.window` | settlement + true-ups | event |
| Datadog real-time | sliding | `detection.window` | — | event |

**Overlap.** When `lookback > every`, consecutive runs read the same data. Whether that duplicates
alerts is a property of the platform, so it sits in `AlertModel.dedup`, not in the schedule:

- Sentinel duplicates;
- Graylog duplicates once per hop;
- Elastic dedupes by source document (`Dedup::Document`);
- Defender dedupes runs that see the same entities and details (`Dedup::Columns`).

**Data the window needs.** The first run in the window reads `delay + lookback` before `from`. The
backtest therefore needs data from `from − delay − lookback`. A 24h Defender rule reads 30 days, so
it cannot be replayed on 30 days of Advanced Hunting retention at all (6.2).

**Phase.** A real rule's runs are anchored to when it was enabled, not to the epoch. For a
row-wise rule with document deduplication the anchor changes nothing. For an aggregating rule (a
threshold, a `summarize ... by`, a `stats count by`) the bucket edges move with the anchor, and so
can the count. `--phases N` replays at N evenly spaced anchors and reports the spread
(`alerts_per_day: {min, max}`). The gate uses the maximum. The default is 1, and the plan warns
when an aggregating rule's `every` is over an hour.

**Suppression and other state.** Suppression, throttling, open signals and cool-offs carry state
from run to run. The simulator walks the runs in order and threads that state through, as the
platform does. A native backtest that has to be split into chunks (Elastic's 60-second preview
budget, SecOps's 14-day test window) loses state at each boundary. The result says so (5.5,
`state_reset_at`).

### 5.3 Execution plans

There are four ways to measure a rule on a tenant. The planner picks the most faithful one the
platform, the rule and the budget of queries allow.

1. **Native.** The vendor's engine replays the rule. opentide sends the compiled rule and reads
   back the alerts it would have raised: Elastic's rule preview, SecOps's test rule, Datadog's
   historical job. The alert model is the vendor's, so the simulator does nothing.
2. **Replay, folded.** opentide's parser classifies the query (5.6). When it is **row-wise** (it
   filters and projects, with no aggregation, join, `take`, `top` or `sample`), its result over
   the whole span is the union of what each run sees. The planner then sends **one** query (or one
   per chunk the platform's limits require) over `[from − delay − lookback, to)`. That query
   returns each matching row's timestamp and the columns the alert model needs (dedup keys, group
   fields) or, when the model counts results only, counts per `every`-sized bin. The simulator
   assigns rows to runs locally. This is exact for a row-wise query and costs one query instead of
   thousands.
3. **Replay, run by run.** An aggregating query is sent once per run, each with its own window and,
   where the language has one, its own "now" (Splunk `now`; KQL with `now()` and `ago()` rewritten
   to the run's time on the lossless tree). The results feed the simulator.
4. **Estimate.** For a streaming rule: one search over the window, then the platform's grouping,
   correlation window and cool-off applied client-side.

**Cost bound.** `max_queries_per_rule` (default 200) caps each rule on each tenant. A 5-minute
aggregating Sentinel rule over 14 days is 4,032 runs. Past the cap, the planner samples runs
stratified by hour of day and day of week, replays those, and extrapolates with a 90% interval.
Fidelity then drops to `sampled`, and the gate compares the interval's upper bound with the budget.

**Self-check.** A folded replay re-sends a few runs (default 3) one by one and compares them with
the folded result. Any mismatch downgrades the result to `sampled`, reports `self_check_mismatch`,
and is a bug to file. Never silent.

### 5.4 Fidelity

| Fidelity | Meaning | Default gate behaviour |
|----------|---------|------------------------|
| `native` | The platform's own engine replayed the rule over the window. | Gates. |
| `replayed` | opentide replayed every run and applied the platform's alert model. | Gates. |
| `sampled` | Runs were sampled under the cost bound, or the self-check disagreed; the result carries an interval. | Gates on the interval's upper bound. |
| `estimated` | A streaming rule approximated by a search and client-side grouping. | Gates; `fidelity_floor` can make it warn. |
| `unsupported` | No history to replay on this platform or rule type. | `on_unsupported` (default `warn`). |

### 5.5 Completeness: a result that is not complete is a lower bound

A backtest never reports a count it knows is too low as if it were exact. Each of these flags makes
the result a lower bound (`lower_bound: true`). The policy `on_incomplete` (default `fail`) decides
what the gate does with it.

| Flag | When |
|------|------|
| `truncated` | A row or detection cap was hit: Log Analytics' 500,000 records, Defender's 100,000 rows, SecOps's 10,000 test detections, Elastic's preview alerts. Counting queries are used where they exist, so this should be rare. |
| `clipped` | Retention does not reach `from − delay − lookback`. The effective window is shorter, and the rate is computed over it. |
| `aborted` | A native preview stopped early (Elastic `isAborted`). |
| `partial` | The platform answered with a partial result (Log Analytics `LogsQueryPartialResult`). |
| `state_reset_at` | A chunked native backtest lost suppression state at these times. Not a lower bound; the count may be too high. |

Separately from the flags:

- **`no_data`.** The rule's source had no events in the window (6.15). Zero alerts with no data is
  not a pass; `on_no_data` (default `warn`) decides.
- **`would_deactivate`.** The platform would have disabled the rule: CrowdStrike past 50 or 100
  outcomes a day, Exabeam past 50 triggers in 5 minutes, SentinelOne correlation past 2,000,000
  entities. Always a failure, whatever the budget, since the rule would stop detecting.

### 5.6 What the engine adds

The backtest relies on opentide's parsers, which a console button cannot:

- **Classifying queries** (row-wise or aggregating) on the typed AST of every query language, so
  folding is chosen safely and never guessed.
- **Rewriting time.** `now()`, `ago()`, `startofday()` and their equivalents are found on the
  lossless tree and rebased to each run's time. A query whose time functions cannot be rebased is
  replayed with a warning (`time_relative_query`) and graded `sampled`.
- **Appending the projection the simulator needs** (the timestamp, dedup and group columns, or a
  count per bin) at the end of the pipeline, through the language's tree, not by string
  concatenation.
- **Per-tenant text.** The text each tenant receives is `RuleQuery::text_for(tenant)`, with that
  tenant's exclusions, exactly what deploy sends.

## 6. Per platform

| Platform | Fidelity (1.0) | Method | Main limit |
|----------|----------------|--------|-----------|
| `elastic` | `native` | Rule preview (`POST /api/detection_engine/rules/preview`), alerts read from `.preview.alerts-security.alerts-<space>` | 60 s per preview call: chunked |
| `google_secops` | `native` | Test rule (`legacy:legacyRunTestRule`), which persists nothing | 14 days and 10,000 detections a call, 3 calls a minute |
| `datadog` | `native` (opt-in) or `estimated` | Historical job; otherwise logs aggregate plus the signal model | Beta API; needs `security_monitoring_rules_write` |
| `sentinel` | `replayed` | Log Analytics query, folded or per run | 5 concurrent queries, 200 per 30 s |
| `microsoft_defender` | `replayed`, or `estimated` for `24H` | Graph `runHuntingQuery` | 30-day retention; quota of 4 hours of query time a day |
| `splunk` | `replayed` | Search jobs with `earliest_time`, `latest_time` and `now` per run, or folded | Search concurrency |
| `crowdstrike` | `replayed` | NG-SIEM query jobs | 168h lookback; 30 concurrent searches |
| `graylog` | `replayed` | `POST /api/search/messages` and `/api/search/aggregate` | Cluster load |
| `exabeam` | `replayed` | `POST /search/v2/events` with `groupBy` | 100 requests a minute; 31 days |
| `sentinel_one` | `estimated` | PowerQuery over the window, then correlation and cool-off client-side | 14 days of Deep Visibility by default |
| `carbon_black_cloud` | `estimated` | Process search, distinct `process_guid`, the watchlist's 1h rolling window | 30 days; 1,000 POSTs per 5 min |
| `harfanglab` | `unsupported` | Sigma and YARA run on the agent; telemetry is not Sigma | — |
| `sysdig` | `unsupported` | Falco has no stored raw events | — |
| `bitdefender` | `unsupported` | No raw events by default; YARA scans files | — |

So: 3 native, 6 replayed, 2 estimated, 3 unsupported.

### 6.1 Sentinel

- **Schedule:**
  - Scheduled rules: `scheduling.frequency` and `scheduling.lookback` (5m–14d, `lookback ≥ frequency`), plus Sentinel's built-in 5-minute delay. Runs read on `TimeGenerated`.
  - NRT (`scheduling.nrt`): every minute over the previous minute's ingested events, with a 2-minute delay, on `ingestion_time()`.
- **Alert model:**
  - `trigger.operator`/`threshold` apply to each run's result count, not cumulatively.
  - `grouping.event = SingleAlert`: one alert per triggering run.
  - `AlertPerResult`: one per row, capped at 150. Past 150, rows 1–149 alert and the 150th summarises (`Cap::Summary`). NRT caps at 30.
  - `alert.suppression` stops the whole rule for its duration after an alert (`Suppression::Rule`).
  - No cross-run dedup: overlapping lookbacks raise duplicates, as Microsoft documents.
  - Incident grouping (`grouping.alert`) is reported, not budgeted.
- **Retention:** the analytics tier (90 days by default, up to 2 years). Data only in the data lake is not visible to rules, and not to the backtest.
- **Native:** the wizard's "Test with current data" graphs results for 50 runs. It counts results, not alerts, and has no documented API **(unverified)**. Not used.
- **Limits:** 5 concurrent queries per user, 200 requests per 30 s, 500,000 records, 10 minutes per query. Folding keeps a backtest to a few queries.

### 6.2 Microsoft Defender XDR

- **Schedule:** `schedule.frequency` `1H`, `3H`, `12H` or `24H` read a fixed 4h, 12h, 48h or 30d. A beta `schedule.lookback` overrides it. The service prefilters on `ingestion_time()`.
- **Alert model:**
  - One alert per result, capped at 150 per run.
  - Runs that see the same entities, custom details and dynamic details raise one alert (`Dedup::Columns` over the mapped entity columns from `entities`).
- **Retention:** 30 days (90 with an eligible licence).
  - A `24H` rule needs 30 days before the window starts, so it cannot be replayed on native data. It is graded `estimated`: one query over the window, deduplicated by entity.
  - A `12H` rule replayed over 14 days needs 16 days of data.
- **Native:** none. Saving a rule runs it over the past 30 days and raises **real** alerts, so the backtest never creates a rule.
- **Limits:** Graph `runHuntingQuery` with a `Timespan`; 100,000 rows, a 10-minute timeout per query, and a per-tenant CPU quota (Microsoft's API terms state 45 calls a minute and 4 hours a day). The planner meters query time per tenant and stops with `quota_exhausted` before Defender blocks the tenant's own hunting.

### 6.3 Splunk Enterprise Security

- **Schedule:** `scheduling.schedule.cron` (or `frequency`) and `timerange.earliest`/`latest` (or `lookback`), as deploy writes `cron_schedule` and `dispatch.earliest_time`/`latest_time`, with the tenant's skew.
  - Each run is a search job with `earliest_time`, `latest_time` and `now = t`, which reproduces relative time modifiers exactly.
  - Row-wise searches are folded and return `_time` plus the throttle fields.
- **Alert model:**
  - `trigger.condition`, `comparator` and `threshold` (`counttype`, `relation`, `quantity`) apply per run.
  - `trigger.type = once` (digest) gives one alert per run; otherwise one notable per result.
  - `trigger.throttling` (`fields`, `duration`) suppresses per group in a window, statefully.
  - `custom_condition` (`alert_condition`) is a search over the results: it is appended to the replayed search.
- **Retention:** per index (`frozenTimePeriodInSecs`); read from `| rest /services/data/indexes`, so `clipped` is exact.
- **Native:** the ES 8 detection Test panel gives estimates "calculated from average output", with no documented API. Not used, but its output is a useful sanity check in calibration.
- **Out of scope:** finding-based (risk) detections.

### 6.4 Elastic Security

- **Native preview**, already used by `opentide query` for Kibana KQL and by `validate query --live`.
  - `POST /api/detection_engine/rules/preview` with the compiled rule, `timeframeEnd` and `invocationCount`.
  - Kibana replays the schedule itself (each invocation advances by `interval`, carrying the executor state), so `max_signals`, threshold, new terms, EQL sequences, suppression and document dedup are Elastic's own.
  - Alerts are counted in `.preview.alerts-security.alerts-<space>` by `kibana.alert.rule.uuid = previewId`.
- **Chunks:** one preview call has 60 seconds for all its invocations (`PREVIEW_TIMEOUT_SECONDS`, code-verified). The planner sizes chunks from the first chunk's duration, moves `timeframeEnd` across the window, and reports `state_reset_at` at each boundary.
- **Building blocks.** EQL sequences raise a building-block alert per event. `building_block` rules and building-block alerts are not counted by default (`count_building_blocks = false`), since they do not reach the queue.
- **ES|QL caveat:** results without `_id` are not deduplicated across overlapping runs. The preview reproduces that, as the platform does.
- **Never:** `_bulk_action` `run` or `fill_gaps`, which raise real alerts and fire actions.

### 6.5 Google Security Operations

- **Native test rule:** `legacy:legacyRunTestRule` takes the rule text and a time range of at most 14 days, and streams detections without persisting them. Windows over 14 days are chunked.
- **Cap:** `maxResults` at most 10,000 per call. `tooManyDetections` sets `truncated`.
- **Rate:** 3 calls a minute; the planner queues.
- **Retrohunt** persists detections and raises SOAR alerts when alerting is on. It is never used by default; `allow_persisting = true` on the tenant opts in, for windows the test rule cannot cover.
- **Alert model:**
  - The budget counts detections when the block's `alerting` is on.
  - With alerting off the rule raises no alerts. Its detections are still reported (`detections`), and pools can count them (`count = "detections"`).
  - Each rule version is limited to 10,000 detections a day; a day past it sets `would_deactivate`.
- **Retention:** 12 months by default.

### 6.6 Datadog Cloud SIEM

- **Native, opt-in:** a historical job (`POST /api/v2/siem-historical-detections/jobs`) with the compiled rule as `jobDefinition` and no notifications. It returns lightweight historical signals that notify no one. It needs `security_monitoring_rules_write`, which the deploy key already has. It is a beta API, so it sits behind `native = true` on the tenant.
- **Estimated otherwise:** `/api/v2/logs/analytics/aggregate` per query, with buckets at `detection.window` and grouped by `group_by`. The signal model is then applied client-side:
  - `cases[].condition` is evaluated on the aggregates;
  - an open signal absorbs matches while they arrive within `signal.keep_alive`, until `max_duration`.
- **Methods:** threshold and new value are estimated; anomaly and impossible travel are `unsupported` without the historical job.
- **Retention:** 12–15 months.

### 6.7 SentinelOne

- The block's rules are real-time: `Single Event` and `Correlation`.
  - **Single event:** one PowerQuery over the window counts matching events.
  - **Correlation:** sub-queries return events with the correlation entity and time. The simulator applies `time_window`, `matches_required` and `match_in_order` per entity.
  - **`condition.cool_off`** (up to 24h, per rule and account) is applied statefully.
- **Retention:** 14 days of Deep Visibility by default, up to 365.
- **Native:** the console's "Simulate" (7 days) has no API that was found **(unverified)**.

### 6.8 CrowdStrike Falcon (Next-Gen SIEM)

- **Schedule:** `schedule.frequency` (≥ 5m) and `schedule.lookback` (≤ 168h). Replayed through query jobs, folded when the CQL is row-wise.
- **Alert model:**
  - `details.trigger = summary`: one detection per non-empty run.
  - `verbose`: one per row, capped at 50 per run.
  - Thresholds and grouping are in the CQL, so the rows are the outcomes.
  - **Guardrail:** the rule is deactivated past 50 outcomes a day when it runs more than once a day, 100 otherwise (`would_deactivate`).
- **Limits:** 30 concurrent scheduled searches per customer. The backtest shares them with production, so its concurrency defaults to 2 on this platform.

### 6.9 Graylog

- **Schedule:** `schedule.every` and `window`, or `cron`. Equal values give tumbling windows; a longer window gives hopping windows, and Graylog raises an event per message per hop (`Dedup::None`).
- **Alert model:**
  - Filter-only: one event per message, capped by `event_limit` per run.
  - Aggregation: one event per `group_by` bucket meeting `condition`, replayed through `/api/search/aggregate`.
  - Notifications' grace period throttles notifications, not events. Budgets count events, and the notification count is reported beside them.
- **Never:** `POST /api/events/definitions/{id}/execute`. It stores real events and sends notifications.

### 6.10 Exabeam

- **Schedule:** every 4 minutes over 4 minutes, ending `delay` (7m–6h) before the run, on `approxLogTime`. 30 days is 10,800 runs, so queries are folded with `groupBy` and windowed client-side.
- **Alert model:**
  - `sequences[].threshold` (`function`, `operator`, `value`, `within`) per `group_by`;
  - `correlation.within` for ordered sequences;
  - `suppression` (`for`, `group_by`).
  - **Guardrail:** more than 50 triggers or 500 sequence matches in 5 minutes stops the rule.
- **Limits:** 100 requests a minute per source IP; 31 days of default search.

### 6.11 Carbon Black Cloud

- **Model:** watchlist query IOCs run every 5 minutes over a rolling hour and are not retroactive.
- **Estimate:** a process search over the window, counting distinct `process_guid` per report, grouped as alerts are (`threat_id`) **(unverified for watchlist alerts)**.
- **Native:** "Evaluate on all existing data" (`processes/watchlist_evaluation`) returns hits, not alerts. It is kept for calibration.
- **Limits:** 30 days of events; 1,000 POSTs per 5 minutes shared across search APIs.

### 6.12 Datadog, Elastic and SecOps machine-learning methods

Anomaly-style methods (Elastic `machine_learning`, Datadog `anomaly_detection`, SecOps metrics) depend on a model's state. They are `native` where the vendor's engine replays them, and `unsupported` otherwise.

### 6.13 HarfangLab

Sigma and YARA rules run on the agent. Live telemetry is field filters, not Sigma, and retention is
the customer's choice. A Sigma-to-filter translation would grade `estimated`. That is left to a
later RFC, alongside the `opentide query --rule` follow-up in [query.md](./query.md).

### 6.14 Sysdig and Bitdefender

- **Sysdig:** Falco rules run on syscalls that are not stored. A fixture replay with Falco's
  `replay` engine on `.scap` captures belongs to rule tests, not to a budget.
- **Bitdefender:** raw events need a paid retention add-on, and YARA rules scan files.

Both are `unsupported`, which is reported, never a fake pass.

### 6.15 Data presence

Zero alerts means "quiet" only if the rule's source had data. Each replayed or estimated result also
counts the source's events over the window with the rule's source filter alone (the table,
index, data view, repository or stream, before the detection logic). Native results get the same
probe through the platform's search. `source_events: 0` sets `no_data`.

## 7. Budgets, pools and exceptions

### 7.1 `backtest.toml`

A new configuration file, `.opentide/configurations/backtest.toml`, with a bundled default, a typed
model in `opentide-schema` (`BacktestConfiguration`), a JSON Schema, and checks in `validate`.

```toml
[backtest]
window = "14d"              # default --window
settle = "1h"               # to = now − settle, floored to the hour
strategy = "RELEASE"        # backtest on the tenants this strategy deploys the rule to
compare_base = true         # backtest the base branch's version too, over the same window
max_queries_per_rule = 200  # per tenant, before sampling (5.3)
concurrency = 4             # tenants at once; per-platform caps apply (6.8)
phases = 1
count_building_blocks = false

[policy]
mode = "warn"               # enforce | warn | off
fidelity_floor = "estimated" # results below this are treated as unsupported
on_unsupported = "warn"     # pass | warn | fail
on_no_data = "warn"
on_incomplete = "fail"
on_expired_exception = "fail"
max_exception_days = 90

[[budgets]]                 # the default: every rule, every tenant
alerts_per_day = 5
peak_day = 25

[[budgets]]
severity = ["critical", "high"]
alerts_per_day = 2          # a high-severity rule must be precise

[[budgets]]
platform = "splunk"
tenant = "splunk-soc-emea"
alerts_per_day = 10
max_increase = "+50%"       # or an absolute "+3/day"

[[budgets]]
rule = "5b0e1f0c-4b47-4f4e-9d0a-7c1f6d1d8a11"
status = ["PREVIEW"]
alerts_per_day = 20         # tuning in preview may be noisier

[[pools]]
tenant = "sentinel-prod"
alerts_per_day = 300        # what the SOC triages on this tenant
baseline = "artifact"       # where the rest of the rules' rate comes from (7.4)

[[exceptions]]
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenant = "sentinel-prod"    # optional: every tenant when absent
allow = { alerts_per_day = 60 }   # or `waive = true`
reason = "Noisy by design during the Entra ID migration; automated triage closes 95%."
owner = "soc-detection"
ticket = "DET-1432"
expires = 2027-01-15
```

### 7.2 Budget keys

| Key | Meaning |
|-----|---------|
| `alerts_per_day` | Mean alerts per day over the effective window. The primary limit. |
| `peak_day` | Alerts on the worst UTC day of the window. Catches bursty rules a mean hides. |
| `max_increase` | Increase over the base branch's version on the same tenant and window, as `+N%` or `+N/day`. A new rule's base is 0, so it applies only to changed rules. |
| `count` | `alerts` (default) or `detections` (SecOps with alerting off, 6.5). |

Selectors:

| Selector | Matches |
|----------|---------|
| `platform` | A platform id. |
| `tenant` | A tenant name. |
| `rule` | A rule UUID. |
| `severity` | The rule's displayed severity. |
| `status` | The block's status. |
| `flags` | All the listed flags are set on the block. |

A selector absent from an entry matches everything. Lists match any of their values.

### 7.3 Resolution

Every rule × tenant pair resolves to exactly one budget, key by key:

1. Collect the `[[budgets]]` entries whose selectors all match.
2. For each key (`alerts_per_day`, `peak_day`, `max_increase`), take the value from the most
   specific entry that sets it. Specificity ranks, from most to least specific:
   `rule` > `tenant` > `platform` > `severity` > `status` > `flags`. Then the number of selectors
   set breaks ties.
3. Two matching entries that are equally specific and set the same key to different values are a
   configuration error, reported by `validate` and by `backtest` with exit 2. That is never
   resolved by file order.

The result records which entry supplied each key (`budget.source`), so a reviewer sees why a rule
got 2 per day.

### 7.4 Pools

A pool bounds the sum over many rules: what a tenant's SOC can triage.

Checking a pool needs every rule's rate, not just the changed ones. That rate comes from a
**baseline**: the JSON report of a full backtest (`opentide backtest --all`) on the base branch,
run on a schedule (the nightly job, 10). It is stored as a CI artifact (`baseline = "artifact"`) or
under `.opentide/states/backtest/` (`baseline = "state"`, committed like deployment state).

A pull request's pool check is:

```text
baseline total − Σ changed rules' base rate + Σ changed rules' head rate ≤ pool
```

A baseline older than `baseline_max_age` (default 7 days) is reported. A missing one makes the
pool `unsupported`. The PR report shows the **headroom**: pool minus the projected total.

### 7.5 Exceptions

An exception lets one rule (on one tenant, or every tenant) exceed its budget, for a time:

- `reason`, `owner` and `expires` are required.
- `expires` is at most `max_exception_days` (default 90) after the commit that adds or extends the
  exception. `validate` checks it against the date of that commit in git history (the date on
  which the file's line changed), not against today, so a stale branch cannot extend it.
- `allow` raises named limits; `waive = true` lifts them all. A waiver still reports the measured
  rate.
- An expired exception is a finding (`backtest_exception_expired`). With `on_expired_exception =
  "fail"`, every PR that touches the rule fails until the exception is renewed or the rule is
  tuned. A nightly run lists all expired exceptions, whether or not their rules changed.
- `would_deactivate` cannot be excepted.

**Where exceptions are read from.** `opentide setup ci` replaces `.opentide/configurations` with the
default branch's copy before any credential is used (`trusted_config`). Budgets and exceptions are
policy, so they come from that trusted copy too: a pull request cannot raise its own budget.

An exception added in the same pull request is reported as **pending** (`excepted: pending`), and
the check still fails. Two flows follow:

- **The default:** land the exception first, in its own pull request, which `CODEOWNERS` on
  `backtest.toml` routes to the budget's owners.
- **The opt-in:** `exceptions_from = "head"` honours the pull request's own exceptions. It is meant
  for repositories whose branch protection already requires the budget owners' review of that file.

Open question 15.1 asks whether the pending flow is too strict for small teams.

## 8. The command

### 8.1 Usage

```text
opentide backtest [--platform P]... [--tenant T|all]...
                  [--changed | --all | --file F... | --uuid U...]
                  [--window 14d | --from T --to T] [--strategy S]
                  [--plan] [--calibrate] [--phases N] [--no-base]
                  [--format table|json|markdown|sarif] [--output PATH]
```

- **Tenants.** Unlike `opentide query`, the default tenants are the ones the deploy would send the
  rule to under `backtest.strategy` (`plan::rule_tenants` after modifiers, as `validate query
  --live` already does). `--tenant` narrows them; it never adds a tenant the rule does not deploy
  to.
- **Window.**
  - `--window` sets the length.
  - `--to` defaults to `now − settle`, floored to the hour. Base and head, and any retry within the
    hour, therefore read the same data, and a cache keyed on the compiled query, the alert model,
    the tenant and the window can answer a rerun.
  - The cache is local (`.opentide/cache/backtest/`, git-ignored) or the CI cache.
- **`--plan`** needs no tenant. For each rule × tenant it prints:
  - the schedule and alert model;
  - the number of runs;
  - the data span required (`from − delay − lookback`);
  - the method and fidelity it expects;
  - the queries it would send, and their count.

  `validate` can run it to warn about a rule whose lookback cannot fit in its platform's
  retention.
- **`--compare base`** (on by default when `--changed`) rebuilds each changed rule from the merge
  base (`opentide_compile::git`) and backtests it over the same window.

### 8.2 Exit codes

| Code | When |
|------|------|
| 0 | Every result is within budget, excepted, or only warns under the policy. |
| 1 | A result is over budget and not excepted, `would_deactivate`, or fails the policy (incomplete, no data, unsupported, as configured). |
| 2 | Usage error, configuration error (7.3), or nothing could run (no credentials, every tenant unreachable). CI's existing "exit 2 means skip" applies. |
| 3 | Partial: some tenants could not run; the rest are within budget. |

With `mode = "warn"`, budget overruns are warnings and exit 0. Every other code is unchanged.

### 8.3 Output

The `--json` envelope's `data`:

```json
{
  "window": {"from": "2026-11-19T10:00:00Z", "to": "2026-12-03T10:00:00Z", "settle": "1h"},
  "results": [{
    "rule": {"uuid": "…", "name": "Rare parent of rundll32", "path": "rules/rundll32_rare_parent.yaml"},
    "platform": "sentinel",
    "tenant": "sentinel-prod",
    "fidelity": "replayed",
    "method": "folded",
    "window": {"from": "2026-11-19T10:00:00Z", "to": "2026-12-03T10:00:00Z", "clipped": false},
    "schedule": {"every": "PT1H", "lookback": "PT2H", "delay": "PT5M", "runs": 336},
    "alerts": 577,
    "alerts_per_day": 41.2,
    "peak_day": {"date": "2026-11-27", "alerts": 97},
    "daily": [38, 41, 29, …],
    "source_events": 1840233,
    "flags": {"lower_bound": false, "truncated": false, "no_data": false, "would_deactivate": false},
    "queries_sent": 2,
    "base": {"alerts_per_day": 3.2},
    "delta": {"alerts_per_day": 38.0, "ratio": 12.9},
    "budget": {"alerts_per_day": 5, "peak_day": 25, "max_increase": null,
               "source": {"alerts_per_day": "budgets[0]", "peak_day": "budgets[0]"}},
    "status": "over",
    "breaches": ["alerts_per_day", "peak_day"],
    "exception": null
  }],
  "pools": [{"tenant": "sentinel-prod", "alerts_per_day": 300, "projected": 271.4, "headroom": 28.6,
             "baseline": {"from": "artifact", "age_hours": 9}}],
  "summary": {"within": 12, "over": 1, "excepted": 1, "unsupported": 2, "failed": 0}
}
```

- **`status`** is one of `within`, `over`, `excepted`, `excepted_pending`, `unsupported`,
  `no_data` or `failed`.
- **`--format markdown`** writes the PR summary (`$GITHUB_STEP_SUMMARY`, a GitLab MR note):
  - over-budget rules first;
  - a sparkline of `daily` for each rule;
  - pools with their headroom.
- **`--format sarif`** puts one result on each over-budget rule's file, so the breach shows as an
  annotation on the diff.
- **Data stays out of reports.** Results carry counts, never rows. `--samples N` adds up to N
  grouping keys (the noisiest entities) to the JSON only, and never to Markdown or SARIF, because
  PR comments are widely readable.

### 8.4 MCP and SDK

- **MCP `backtest_rule`**:
  - refuses until `live: true`, as `run_query` does;
  - runs the CLI command in process;
  - returns the result model, so an agent tuning a rule can loop on the alert rate directly.
- **SDK.** `await Connection.open(tenant).backtest(rule, window=...)` returns the same model in
  Python and Node. `opentide.backtest.plan(rule, platform)` is the offline `--plan`.

## 9. Wiring

### 9.1 Crates

| Crate | Adds |
|-------|------|
| `opentide-schema` | `BacktestConfiguration` and its JSON Schema; `Platform.backtest: Option<Fidelity>` in `PLATFORMS`, the best fidelity a platform offers (`info --json` prints it). |
| `opentide-compile` | `backtest::model` (`Schedule`, `AlertModel`, one `from_block` per platform); `backtest::plan` (runs, spans, folding decisions, cost); `backtest::simulate` (results to alerts, pure); `backtest::budget` (resolution, pools, exceptions). All I/O-free. |
| `opentide-analysis` | `classify(query) -> Shape { RowWise, Aggregating, TimeRelative }` and the time and projection rewrites, per language, on the typed AST. |
| `opentide-connectors` | `trait Backtester { fn native(..); fn rows(..); fn bins(..); fn source_events(..); fn alerts_raised(..) }`, implemented per platform. `alerts_raised` reads the alert store for `--calibrate`. `Platform::backtester()` beside `query_runner()`. |
| `opentide-cli` | `commands/backtest.rs`, its args in `tree.rs`, the `ship` group, `help.rs`, the output schema in `data/output-schemas.json`, the MCP tool. |
| `opentide` (facade) | `backtest` and `backtest::plan` re-exports. |

The layers hold: the model and simulator sit in `opentide-compile`, below the connectors, and
`opentide-analysis` already sits beside compile in the domain layer.

### 9.2 Read-only by construction

Each `Backtester` uses only search, preview and test endpoints. These are refused in its module and
named in a test that greps the connector for them:

- Graylog `/execute`;
- Elastic `_bulk_action`;
- SecOps `retrohunts.create` (except under `allow_persisting`);
- Defender `detectionRules` writes;
- Datadog historical jobs (except under `native = true`).

Tenants may set a separate read-only credential for backtests (`[tenants.backtest]` in the
platform's toml, which overrides `setup`'s credentials). That is the recommended set-up, since CI
then needs no write scope (open question 15.2).

### 9.3 Plugins

`PlatformPlugin.backtest(rule, window) -> BacktestResult` is optional. A plugin without it is
`unsupported`.

## 10. CI

`opentide setup ci` gains a backtest step next to the per-platform `validate query --live` loop:

```yaml
backtest:
  if: github.event_name == 'pull_request'
  needs: validate
  steps:
    - uses: actions/checkout@<pinned>
      with: { fetch-depth: 0 }
    # the existing trusted_config step runs here: budgets and exceptions come from the base branch
    - run: |
        opentide backtest --changed --platform "$P" \
          --format markdown --output opentide-reports/backtest-$P.md \
          || code=$?
        cat opentide-reports/backtest-$P.md >> "$GITHUB_STEP_SUMMARY"
        [ "${code:-0}" = 2 ] && exit 0            # no credentials for $P: skip, as queries do
        exit "${code:-0}"
```

- **Pull requests:** backtest the changed rules, with base comparison and the pool check.
- **Nightly** on the default branch:
  - `opentide backtest --all --format json` refreshes the pool baseline;
  - `--calibrate` publishes the calibration report;
  - every expired exception is listed.
- **Fork pull requests** have no secrets: exit 2, skipped, said in the summary.
- **Rollout:** the generated pipeline sets `mode = "warn"` for the first release that ships
  backtests. A team turns on `enforce` when its calibration report is good enough for it (11.4).

## 11. Accuracy

A backtest is only useful if the number is right, and only safe if a wrong number is visible.

### 11.1 Where a backtest can be wrong

| Source of error | Effect | What the design does |
|-----------------|--------|----------------------|
| The past is not the future: new log sources, seasonal load | Under- or over-estimate | A rate over 14 days, a `peak_day` for bursts, and calibration over time; noted on every report. |
| Late-arriving data | Under-estimate near `to` | `settle` (1h); platforms' own delays modelled (Sentinel 5m, Exabeam `delay`, SecOps settlement). |
| Retention shorter than `window + lookback + delay` | Under-estimate | `clipped`, an effective window, the rate over it; `--plan` warns before any query. |
| Row and detection caps | Under-estimate | Count queries and bins instead of rows; `truncated` makes it a lower bound, which fails closed. |
| State across runs (suppression, throttling, dedup, open signals) | Either way | Simulated in run order; chunk boundaries reported (`state_reset_at`). |
| Phase of the schedule | Either way, for aggregating rules | `--phases N`; the gate takes the maximum. |
| Time-relative query text (`now()`, `ago()`) | Either way | Rebased per run on the tree; if impossible, `time_relative_query` and `sampled`. |
| Per-tenant differences (exclusions, Elastic exception lists, watchlists, lookups) | Either way | The tenant's own compiled text and rule; lookups and watchlists are read as they are now (noted). |
| Folding a query that is not row-wise | Wrong count | The parser decides; the self-check re-runs samples and downgrades on mismatch. |
| A platform's alert semantics misread | Systematic | Calibration against the platform's real alerts (11.3). |
| No data in the source | False "quiet" | `source_events`, `no_data`. |

### 11.2 Testing the simulator

The simulator is a pure function from rows to alerts, so most of its correctness is proven offline:

- **Semantics fixtures.** For each platform, synthetic row streams with known alert counts:
  - Sentinel's 149 + 1 summary;
  - NRT's 29 + 1;
  - Defender's entity dedup across overlapping runs;
  - Elastic's document dedup, and ES|QL without `_id`;
  - Graylog's one event per hop;
  - Splunk throttling by fields, with a missing field;
  - Datadog `keepAlive` and `maxSignalDuration`;
  - CrowdStrike verbose versus summary;
  - Exabeam suppression by field;
  - SentinelOne cool-off.
- **Properties** (proptest):
  - a lower threshold never lowers the count;
  - a longer suppression never raises it;
  - for a row-wise query, folded equals run-by-run;
  - splitting a window at a day boundary sums to the whole when the model has no state.
- **Cassettes** (`opentide-cassette`): every `Backtester` against recorded vendor answers, covering
  request shape, chunking, truncation, partial results and polling.
- **Mutation testing** on `backtest::simulate`, as for `validate/` (#1614).

### 11.3 Calibration against the platforms' real alerts

For a rule that is deployed and unchanged across a window, the platform's alert store holds the
true count:

| Platform | Alert store |
|----------|-------------|
| Sentinel | `SecurityAlert` |
| Defender | `AlertInfo` |
| Splunk | `notable` or findings |
| Elastic | `.alerts-security.alerts-<space>` |
| SecOps | detections |
| Datadog | signals |
| CrowdStrike | detections |
| Graylog | `gl-events` |
| Exabeam | `rule-trigger` events |
| SentinelOne | alerts |
| Carbon Black | alerts |

In each store, the alerts are found by the vendor id that `.opentide/states/deployment/` keeps.

`opentide backtest --calibrate` does the following:

1. Selects deployed rules whose deployed version did not change during the window, according to
   the deployment state's git history, and which were enabled throughout it.
2. Backtests that version over the window.
3. Counts the real alerts over the same window with `alerts_raised`.
4. Reports, per platform and per fidelity: the ratio `backtest / real`, its median and p90 absolute
   error, and the rules furthest off.

Rules whose alerts were closed in bulk, or whose platform suppression was edited by hand, are
excluded when the store shows it.

### 11.4 When a platform may gate

A platform's results gate only when its calibration meets the bar on a tenant:

- the median absolute error is 10% or less;
- the p90 absolute error is 25% or less;
- at least 20 rules were calibrated.

Below that bar, its results report and warn.

- The bar is set per fidelity, so an estimate can be held to a looser bar
  (`calibration.estimated.p90 = 0.5`).
- The nightly calibration report is the evidence. `info --json` reports each platform's last
  calibration (`backtest.calibrated`), so the claim "this number is accurate to within X" is
  backed by data from the user's own tenant.

## 12. Alternatives considered

| Alternative | Why not |
|-------------|---------|
| **Count the query's rows over the window.** | Cheap, and it is what `opentide query` returns today, but it is not an alert count. It ignores schedule overlap, thresholds, per-run caps, dedup and suppression, and errs by orders of magnitude on both sides (2). It is the folded plan's input, not its output. |
| **Use only the vendors' native backtests.** | Three platforms have one with an API. Sentinel, Defender and Splunk, the most used, have none. Native results are used wherever they exist. |
| **Deploy the rule to a staging tenant and count real alerts.** | Staging lacks production's data, which is what makes a rule noisy. Defender and SecOps retrohunts create real alerts in production. The `PREVIEW` strategy remains the place for that check, after the backtest. |
| **Budgets in the rule's YAML.** | The author would set their own limit. Budgets are SOC policy, owned separately (`CODEOWNERS` on `backtest.toml`) and read from the trusted configuration, as error budgets are set by SRE, not by the team that ships. A rule-level hint (`expected_alerts_per_day`) may come later as documentation, not as policy. |
| **An override flag, as `--allow-bulk` overrides `max_changed_rules`.** | A flag leaves no reviewed record of why and until when. Exceptions do, and they expire. |
| **Gate on incidents instead of alerts.** | Incident grouping is configured per tenant, can be overridden by Defender's correlation engine, and is not exposed by every platform. Alerts are the unit every platform has. Incidents are reported where available (15.4). |
| **Sample every rule's runs instead of folding.** | Folding is exact and cheaper for the row-wise majority. Sampling is the fallback, with an interval. |

## 13. Risks

| Risk | Mitigation |
|------|------------|
| Load on production tenants and quotas (Defender's 4 hours a day, Log Analytics concurrency, CrowdStrike's 30 searches). | Folding first; `max_queries_per_rule`; per-platform concurrency; Defender query-time metering with `quota_exhausted`; the cache; only changed rules on PRs. |
| A false pass lets a noisy rule through. | Lower bounds fail closed; `no_data` surfaced; the self-check; calibration gating (11.4); `warn` before `enforce`. |
| A false fail blocks a good rule. | Exceptions with expiry; `peak_day` and `alerts_per_day` reported separately; `--phases` spread shown. |
| Data leaking into PR comments. | Counts only; samples only in JSON and only on request. |
| Credentials in CI with more than read scope. | `[tenants.backtest]` read-only credentials; the trusted configuration; the write-endpoint denylist tested. |
| Vendors change semantics (caps, dedup). | Semantics fixtures name their source; calibration drift shows the change; the nightly flags a platform whose error jumps. |
| Beta APIs (Datadog historical jobs, Defender's `lookback`). | Behind opt-ins; the estimated path stays. |

## 14. Plan

| Phase | Delivers | Exit criteria |
|-------|----------|---------------|
| 0 | This RFC accepted; the `backtest.toml` schema and the alert-budget section in opentidehq/specifications; issues per phase. | Maintainers' approval. |
| 1 | Offline: `Schedule` and `AlertModel` for all 14 blocks; `backtest::simulate` with its fixtures and properties; `backtest.toml` model, validation and resolution; `opentide backtest --plan`; `validate` warns on lookback versus retention. | Fixtures for every alert-model quirk in 6; `--plan` snapshot cases. |
| 2 | Sentinel (replayed) and Elastic (native) end to end; `--json`, Markdown and SARIF; base comparison; the cache; `opentide setup ci` job in `warn`; docs (`docs/cli/backtest.md`, `docs/usage/concepts/alert-budgets.md`); changelog. | Cassettes; a live run on the maintainers' Sentinel and Elastic tenants. |
| 3 | Splunk, Defender, CrowdStrike, Graylog, Exabeam (replayed); SecOps (native); the analysis crate's classifier and rewrites for KQL, SPL, CQL, Lucene and Exabeam. | Cassettes; self-check zero mismatches on the corpus's rules. |
| 4 | `--calibrate`, the nightly baseline and pools, expired-exception sweep; SentinelOne, Carbon Black and Datadog (estimated, and Datadog native opt-in); MCP `backtest_rule`; SDK. | Calibration published for at least Sentinel and Elastic; `enforce` documented. |
| 5 | Companion PR on opentidehq/skills (a backtest skill, platform capabilities in `coverage.json`); `info --json` `backtest`; review of defaults with users' calibration data. | — |

## 15. Open questions

1. **Exceptions in the same pull request.** Is "pending until merged" (7.5) too strict as the
   default? The alternative is to honour head exceptions when the CI platform reports a
   `CODEOWNERS` approval, which is platform-specific.
2. **Read-only credentials.** Should `[tenants.backtest]` be required in `enforce` mode, so CI never
   holds deploy credentials for a backtest?
3. **Default budget.** Is 5 alerts per rule per day, 25 on the worst day, the right bundled
   default? It should come from users' calibration data after phase 4.
4. **Incidents.** Should a later version budget incidents, where the platform exposes their
   grouping (Sentinel, Defender, Splunk findings)?
5. **Sentinel results simulation API (unverified).** Probe: capture the portal's call behind "Test
   with current data". If an ARM endpoint exists, it gives a native result count per run, though
   still not alerts.
6. **SentinelOne "Simulate" API (unverified).** Probe: the console's network calls on a test site.
7. **Datadog historical job limits (unverified).** The maximum range, the concurrency, and whether
   `notifications: []` guarantees no notification. Probe: a job on the maintainers' tenant.
8. **Defender quota (unverified).** Does Graph `runHuntingQuery` share the 45 calls a minute and
   4 hours a day of the legacy API? Probe: meter a 200-query backtest and read the 429 headers.
9. **Carbon Black watchlist alert grouping (unverified).** Is it by `threat_id` for watchlist hits?
   Probe: calibration on a deployed watchlist.
10. **SecOps true-ups.** Does the test rule reproduce late-data true-up runs, or count each
    detection once? Probe: compare test-rule and real detection counts in calibration.
11. **Baselines.** CI artifact or committed state (`.opentide/states/backtest/`)? A committed
    baseline is auditable but churns. An artifact expires.
12. **Severity source.** Budgets select on the rule's displayed severity. Should a block-level
    severity (Sentinel `severity`, Splunk `trigger.severity`) override it per platform?

## 16. References

- Microsoft Sentinel: [scheduled rules](https://learn.microsoft.com/en-us/azure/sentinel/scheduled-rules-overview), [create rules](https://learn.microsoft.com/en-us/azure/sentinel/create-analytics-rules), [NRT rules](https://learn.microsoft.com/en-us/azure/sentinel/near-real-time-rules), [ingestion delay](https://learn.microsoft.com/en-us/azure/sentinel/ingestion-delay), [Azure Monitor limits](https://learn.microsoft.com/en-us/azure/azure-monitor/service-limits)
- Microsoft Defender XDR: [custom detections](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules), [advanced hunting](https://learn.microsoft.com/en-us/defender-xdr/advanced-hunting-overview), [runHuntingQuery](https://learn.microsoft.com/en-us/graph/api/security-security-runhuntingquery?view=graph-rest-1.0), [API terms](https://learn.microsoft.com/en-us/legal/microsoft-365/api-terms)
- Splunk: [savedsearches.conf](https://help.splunk.com/en/splunk-enterprise/administer/admin-manual/10.6/configuration-file-reference/10.6.1-configuration-file-reference/savedsearches.conf), [ES 8 event-based detections](https://help.splunk.com/en/splunk-enterprise-security-8/administer/8.3/detections/create-event-based-detections-in-splunk-enterprise-security), [estimate alert volume](https://help.splunk.com/en/splunk-enterprise-security-8/administer/8.8/detections/estimate-the-volume-of-alerts-from-detection-outputs-in-splunk-enterprise-security)
- Elastic: [rule preview API](https://www.elastic.co/docs/api/doc/kibana/operation/operation-rulepreview), [`run_rule_preview.ts`](https://github.com/elastic/kibana/blob/main/x-pack/solutions/security/plugins/security_solution/server/lib/detection_engine/rule_preview/api/preview_rules/run_rule_preview.ts), [common rule settings](https://www.elastic.co/docs/solutions/security/detect-and-alert/common-rule-settings), [alert suppression](https://www.elastic.co/docs/solutions/security/detect-and-alert/suppress-detection-alerts)
- Google SecOps: [run frequency](https://docs.cloud.google.com/chronicle/docs/detection/rule-execution-frequency), [detection delays](https://docs.cloud.google.com/chronicle/docs/detection/detection-delays), [retrohunt](https://docs.cloud.google.com/chronicle/docs/detection/run-rule-historical-data), [legacyRunTestRule](https://docs.cloud.google.com/chronicle/docs/reference/rest/v1alpha/projects.locations.instances.legacy/legacyRunTestRule), [detection limits](https://docs.cloud.google.com/chronicle/docs/detection/detection-limits)
- Datadog: [historical jobs](https://docs.datadoghq.com/security/cloud_siem/historical_jobs/), [run a historical job](https://docs.datadoghq.com/api/latest/security-monitoring/run-a-historical-job/), [real-time rules](https://docs.datadoghq.com/security/cloud_siem/detect_and_monitor/custom_detection_rules/create_rule/real_time_rule/)
- CrowdStrike: [NG-SIEM correlation rules](https://developer.crowdstrike.com/ngsiem/correlation-rules/), [Terraform correlation rule](https://developer.crowdstrike.com/cac/terraform/provider/next-gen-siem/resources/correlation-rule/)
- Graylog: [`AggregationEventProcessorConfig`](https://github.com/Graylog2/graylog2-server/blob/master/graylog2-server/src/main/java/org/graylog/events/processor/aggregation/AggregationEventProcessorConfig.java), [event definitions](https://go2docs.graylog.org/current/interacting_with_your_log_data/event_definitions.html)
- Exabeam: [evaluation delay](https://docs.exabeam.com/en/threat-detection-management/all/threat-detection-management-guide/correlation-rules/create-correlation-rules/correlation-rule-evaluation-delay.html), [Search API](https://developers.exabeam.com/exabeam/reference/search-2)
- Carbon Black Cloud: [watchlist API](https://developer.carbonblack.com/reference/carbon-black-cloud/cb-threathunter/latest/watchlist-api/), [process search](https://developer.carbonblack.com/reference/carbon-black-cloud/platform/latest/platform-search-api-processes/), [rate limiting](https://developer.carbonblack.com/reference/carbon-black-cloud/rate-limiting)
- SentinelOne: [Singularity Complete retention](https://www.sentinelone.com/platform/singularity-complete/); custom rule behaviour from third-party documentation (marked in 6.7)
- Sysdig: [data retention](https://docs.sysdig.com/en/administration/data-retention/); Bitdefender: [retention policies](https://www.bitdefender.com/business/support/en/77211-151423-retention-policies.html), [YARA detection rules](https://www.bitdefender.com/business/support/en/77212-1118491-yara-detection-rules.html)
- Prior art: [Panther Data Replay](https://docs.panther.com/detections/testing/data-replay); Google SRE Workbook, "Implementing SLOs" and "Error budget policy"
