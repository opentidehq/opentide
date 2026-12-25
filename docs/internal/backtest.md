---
title: "Design: opentide backtest"
description: How opentide backtest is built, where each part lives, the interfaces its sub-issues code against, the extension point for a platform, and where the RFC and the code differ.
---

# Design: `opentide backtest`

**Conclusion.** `opentide backtest` replays a changed rule on the tenants it deploys to and counts the
**alerts** it would have raised, not the rows its query returns; a pull request over its alert budget
fails once the gate is on. The normative text is
[`specs/backtest.md` 1.0](https://github.com/opentidehq/specifications/blob/main/specs/backtest.md);
[RFC 0023](https://github.com/opentidehq/specifications/blob/main/rfcs/0023-backtesting-and-alert-budgets.md)
is the rationale, and where they differ the spec wins. The work is the epic
[#3632](https://github.com/opentidehq/opentide/issues/3632); this page is its design record.

This page opens with the scaffold (issue 00, [#3633](https://github.com/opentidehq/opentide/issues/3633)):
the shared types, the final signatures and the empty modules that about twenty sessions code against. Nothing
here is visible to a user: there is no command, and every platform's `backtest` capability reads `no`.

**How this page grows.** Each later issue appends **its own heading** at the end (`## 10. The planner (07)`)
and never edits another's. Sections 1 to 6 are the scaffold's; a change to one of them is a change to a
contract, and goes in a pull request of its own.

## 1. Where the parts live

A pure core, a thin edge, one command (decision D1 of the epic).

| Part | Where | I/O | Filled by |
|---|---|---|---|
| `BacktestConfig`, `Budget`, `Override`, `Exception`, `Level` (data only) | `crates/opentide-schema/src/configuration/backtest.rs` | none | 01 (parsing) |
| `Fidelity`, `BacktestSupport`, the `backtest` column of `PLATFORMS` | `crates/opentide-schema/src/platforms.rs` | none | 18 flips `Pending` to `Available` |
| Window, schedule, alert model, observation, result, budget types | `crates/opentide-compile/src/backtest/{window,schedule,alert_model,observation,result,budget_types}.rs` | none | 00 (types), 04 (runs) |
| Extraction of a block's schedule and alert model, one file per platform | `crates/opentide-compile/src/backtest/extract/<platform>.rs` | none | 04a, 04b, 04c |
| The simulator: rows to alerts | `crates/opentide-compile/src/backtest/simulate/{mod,signal,correlate}.rs` | none | 05a, 05b |
| Budget resolution | `crates/opentide-compile/src/backtest/budget.rs` | none | 02 |
| The gate: statuses, levels, exit codes | `crates/opentide-compile/src/backtest/gate.rs` | none | 03 |
| Query classification, time rebasing, source filters | `crates/opentide-analysis/src/backtest/{kql,spl,cql,exabeam,lucene,source}.rs` | none | 06a, 06b |
| The `Backtester` trait, the requests and answers, `Platform::backtester()` | `crates/opentide-connectors/src/backtest/mod.rs`, `src/connector.rs` | trait only | 00 |
| The planner, the executor, the cache | `crates/opentide-connectors/src/backtest/{plan,exec,cache}.rs` | `exec` sends | 07, 08 |
| One backtester per platform | `crates/opentide-connectors/src/backtest/<platform>.rs` | sends, read-only | 11a to 11l |
| The command | `crates/opentide-cli/src/commands/backtest.rs` | the terminal | 10a, 10b |

`opentide-connectors` gains one edge, to `opentide-analysis` (domain tier 2 on tier 1, downward:
`xtask/layers.toml` needs no edit). It does **not** enable analysis's `queries` feature, which pulls the
workspace's filesystem-using module. Both crates still build for the WASI and wasm targets
(`scripts/engine/build-wasm.sh clippy`).

Why the planner is in `opentide-connectors`: it reads the classification of `opentide-analysis` and the
extraction of `opentide-compile`, which are the same tier (domain tier 1) and cannot depend on each other.
The planner needs both, so it sits above them.

## 2. The types

The names are the spec's, spelled as `--json` prints them. Every enum has `name()`, `parse()`, `ALL`,
`Display` and `Serialize` from one macro (`string_enum!`), and a round trip test per variant.

| Type | Variants or fields | Spec |
|---|---|---|
| `Status` | `skipped`, `unreachable`, `unsupported`, `would_deactivate`, `excepted`, `grandfathered`, `over`, `incomplete`, `no_data`, `within`, in the order the first that applies is taken | Statuses and levels |
| `Level` | `off`, `info`, `warning`, `error`, in that order (`off` lowest) | Terminology |
| `LowerBound` | `truncated`, `aborted`, `partial`, `timed_out`, `quota_exhausted` | Completeness |
| `Note` | `clipped`, `retention_unknown`, `sampled`, `streaming`, `retention_limit`, `self_check_mismatch`, `time_relative_query`, `state_reset`, `exception_pending`, `exception_expired`, `config_changed`, `job_may_remain` | Completeness |
| `PlanKind` | `native`, `folded`, `per_run`, `estimate` | Output |
| `Fidelity` | `native`, `replayed`, `estimated` | Fidelity |
| `SkipReason` | `unchanged`, `retired` | Statuses and levels |
| `Breach` | `daily_mean`, `daily_peak`, `max_increase` | Statuses and levels |
| `Window` | `{ from, to }`, whole UTC days; `ending_before(now, days)`, `days()` (a partial day counts: the length of `daily`), `whole_days()` (what "under 3 days" reads), `contains`, `effective` | The window |
| `Schedule` | `Interval { every, lookback, delay, clock, active, mask }` (CrowdStrike's span, Exabeam's recurrences), `Cron { expression, zone, .. }`, `Recurrence { rrule, zone, start, .. }` (Datadog), `Streaming { delay, clock }`; `Clock` is `event` or `ingest`. `runs(window, anchor)` takes the anchor of `--phases N` | Schedules and runs |
| `AlertModel` | `unit`, `group_by`, `trigger`, `cap`, `dedup`, `suppression`, `guardrail`, `correlation`; `columns()` is the one order of the columns it names | The alert model |
| `Observation` | `{ at, group, id, label }`: what a backtester returns per matching row; `group[i]` is `AlertModel::columns()[i]` | Output |
| `Measurement` | a result before grading; `BacktestResult` adds the rule, status, level, budget, breaches and exception | Output |
| `ResolvedBudget` | every key and where it came from (`Source`), `without_exception`, `notes` | Which budget applies |

**Report and cache forms.** `to_json` is what a report prints (`BacktestResult`, `Window`, `ScheduleSummary`, `ResolvedBudget`); `Serialize` and `Deserialize` on `Measurement` and `AlertModel` (and what they hold) are the lossless form the on-disk cache (08) keys and keeps. They are different on purpose: `Window` prints `days` in a report and keeps `{from, to}` in the cache. `Measurement.peak()` is derived from `daily`, so the two cannot disagree.

`BacktestResult::to_json` writes the document of the spec's Output in its key order, and a unit test holds the
spec's sample as a golden string, compared compactly so that key order counts. `daily_mean` prints to one
decimal, as the sample does (`41.2`).

Types that go beyond the spec's text, on purpose, which a reviewer should look at:

- `AlertModel` has a `correlation` part (`Correlation { labels, within, matches_required, ordered }`). The spec's
  alert-model table names sequences and correlation (Exabeam, SentinelOne, Datadog, EQL); without a place for
  them 04 and 05b would have edited this file to agree. Its semantics are in "05b" below.
- `BacktestResult` has `samples` (`--samples` grouping keys) and `cause` (why a tenant was `unreachable`), printed after `exception` only when set. The spec puts the keys in the JSON without naming them: the names are provisional until it does.
- `duration_text` writes the file's grammar (`m`, `h`, `d`); sub-minute values round up to a minute and zero is `"0m"`, which 10b prints for a streaming rule's lookback.
- `Guardrail` has `verified: bool`. The spec says a guardrail marked **(unverified)** MUST NOT produce
  `would_deactivate`; the model has to say which are.

## 3. The signatures a later issue fills

Each returns a typed `NotModelled { what }` until filled, never `todo!`, never a panic. A fill is a
replacement of one function body inside one file.

| Function | Signature | File | Issue |
|---|---|---|---|
| `Schedule::runs` | `(&self, &Window, anchor: Duration) -> Result<Runs, NotModelled>` | `schedule.rs` | 04 |
| `extract::extract` | `(PlatformId, block: &Json, tenant_setup: &Json) -> Result<Extracted, Unsupported>`, dispatching to each platform file's `extract` | `extract/mod.rs` and 14 files | 04a to 04c |
| `simulate::simulate` | `(&AlertModel, &[Run], &[Observation], &Window) -> Result<Simulated, SimError>` | `simulate/mod.rs` | 05a |
| `signal::open_signals` | `(&AlertModel, &[Alert]) -> Result<Vec<Alert>, SimError>` | `simulate/signal.rs` | 05b |
| `correlate::correlate` | `(&AlertModel, &[Observation]) -> Result<Vec<Observation>, SimError>` | `simulate/correlate.rs` | 05b |
| `budget::resolve` | `(&BacktestConfig, &RuleFacts, today: Date) -> Result<ResolvedBudget, NotModelled>` | `budget.rs` | 02 |
| `gate::grade` | `(&Measurement, &ResolvedBudget, Option<&Measurement>, &GateContext) -> Result<Graded, NotModelled>` | `gate.rs` | 03 |
| `analysis::backtest::classify` and the rest | `(LanguageId, &str) -> QueryShape`, `time_relative`, `rebase` (`-> Result<Rebase, NotRebasable>`, below), `source_filter`, each dispatching to a language's file | `backtest/{kql,spl,cql,exabeam,lucene}.rs` (and `datadog.rs`, its `source_filter` alone) | 06a, 06b, 11i |
| `plan::plan` | `(&PlanInput) -> Result<Plan, NotModelled>`; a `PlannedQuery` holds its `PlannedRequest` (rows, bins, source or native, with text and language), its label and its `(phase, run)` | `plan/mod.rs` | 07 |
| `exec::execute` | `(&dyn Backtester, TenantContext, &Plan, ExecInput) -> BoxFuture<Result<Measurement, ExecError>>`; `ExecInput` holds the window, the time budget left of `timeout`, and the cache | `exec.rs` | 08 |
| `CacheKey::of` | `(&Json, &AlertModel, &str, &Window) -> CacheKey` (infallible: a SHA-256 of the four, each length-prefixed); `exec` puts everything else that changes an answer in the first (below) | `cache.rs` | 08 |

`rebase` returns `Result<Rebase, NotRebasable>` (changed in 06a, #3642, with the orchestrator's approval; nothing
called it before):

| | Meaning | What the caller does |
|---|---|---|
| `Rebase::Rewritten { text, substitutions }` | The time functions were moved to the run's instant (KQL: `now()` to `datetime(<t>)`, `ago(d)` to `datetime(<t>) - d`); `substitutions` counts them, 0 when the query reads no clock | Send `text` |
| `Rebase::JobParameter` | The platform takes the instant as a job parameter (Splunk's `now`, `earliest_time`, `latest_time`) | Send the query as it is, and the instant as the job's parameter (11c) |
| `NotRebasable::Unsupported` | No rebasing for this language (yet), or the text hides what it reads (a Splunk macro, a KQL stored function) | Replay as written, `estimated`, note `time_relative_query` |
| `NotRebasable::Shadowed` | The query binds `now` or `ago` itself (`let ago = ...`, a parameter) | The same |
| `NotRebasable::Malformed` | The text does not parse, has no query (the empty text), or a clock call has arguments the language does not give it (`ago()`) | The same; `validate` reports the text |
| `NotRebasable::Generator` | The query generates rows by the real clock (`makeresults`, `gentimes`, `reltime`, `time()`) | The same |

A `QueryShape::RowWise` query for which `time_relative` is `true` is not folded: its time functions are part of what it
selects, so one query over the span would not return what each run sees (the planner's contract, stated on `classify`
and on `QueryShape::RowWise`). Text that does not parse or holds no query is `QueryShape::Unknown`, `time_relative`
`true` and `Malformed`, in every language.

Three signatures differ from the epic's first sketch because a stub cannot return a value it does not have:
`budget::resolve` and `gate::grade` return `Result<_, NotModelled>` (the fills keep the `Result`, which gives
02 and 03 room to refuse an inconsistent input), and `Schedule::runs` too. `gate::exit_code` is final and
implemented: 1 when any result is at `error`, else 0 (no exit code 3: decision D3).

The three platforms without a backtest (HarfangLab, Sysdig, Bitdefender) answer `Unsupported::Platform`
for good, and a test holds that to the registry's `Unsupported` rows.

## 4. The extension point: a platform's backtester

A platform adds `crates/opentide-connectors/src/backtest/<platform>.rs` (a stub exists for each of the eleven)
and one line in its `impl Platform`:

```rust
fn backtester(&self) -> Option<&dyn crate::backtest::Backtester> { Some(&self.backtester) }
```

`Platform::backtester()` defaults to `None`, beside `query_runner()` and `auditor()`; `alert_store()` is the
same for calibration (12). The `Backtester` trait only **fetches**:

| Method | Answers |
|---|---|
| `limits()` | `Limits { max_span, max_rows, native_chunk, concurrency, per_minute }`, which the planner (07) reads |
| `retention(cx, now, sources)` | How long, counted back from `now`, the tenant keeps the data of the rule's `sources` (the tables, indexes, data views or streams its queries read); a platform that keeps no data per source ignores them |
| `retention_reads_sources()` | Whether `retention` answers differently for different `sources` (Splunk): the command then asks once per set of sources, else once per tenant |
| `rows(cx, &RowsRequest)` | `Rows { observations, truncated, partial }` |
| `bins(cx, &BinsRequest)` | `Bins { bins, truncated, partial }`, counts per `every`-sized bin |
| `source_events(cx, &SourceRequest)` | `SourceEvents { events, partial }`, for data presence |
| `native(cx, &NativeRequest)` | `NativeAlerts { alerts, aborted, truncated, state_resets }`, one chunk of the vendor's own replay |

It does **not** reuse `QueryRequest` and `QueryRunner`: `QueryRequest.limit` is at most `MAX_QUERY_LIMIT`
(5,000), and a folded replay needs up to 500,000 rows or bins. Counting alerts is the simulator's work; the
backtester returns rows.

### What the facade promises

Nothing yet: the reveal (#3667) unhid the command, the MCP tool and the SDKs, not these extension points. `Platform::backtester()`, `Platform::alert_store()` and the `backtest` modules of `opentide-compile`, `opentide-analysis` and `opentide-connectors` are `#[doc(hidden)]`. The `Platform` trait is re-exported by the facade and its `Backtester` types name `opentide-compile`'s, so `scripts/ci/changes.py` still lists `opentide-compile` in `FACADE_SOURCES` (the facade's semver check needs it while the types are reachable).

### Read-only by construction

Each platform file declares `pub(crate) const FORBIDDEN: &[&str]`, the endpoints it must never name, and
`crates/opentide-connectors/tests/backtest_read_only.rs` walks `src/backtest/` and reads each file's code (less the declaration and the `#[cfg(test)]` tail) against that file's own list. A directory `<platform>/` answers to its `mod.rs`'s list; the shared files (`mod.rs`, `plan.rs`, `exec.rs`, `cache.rs`) answer to all lists. An empty list carries a comment saying why. No file count is asserted. The list is the file's own, so no issue edits another's. The one write the
spec allows, a Datadog historical job under `native_jobs`, is an entry of the test's `ALLOWED_WRITES`
(`(file, forbidden string)`), which 11j adds. A file with no list fails; the test shows its own check fails on a
planted string.

It is a test by **endpoint, not by verb**, unlike `tests/drift_read_only.rs`: every KQL, SPL and CQL query is
a `POST`, so a list of verbs would forbid the backtest itself. The scaffold seeds each file with the endpoints
the spec names (and the obvious rule writes of Sentinel, Splunk and Carbon Black): Graylog `events/definitions`, Elastic `_bulk_action`, Google SecOps `retrohunts`, Microsoft
Defender `detectionRules`, Datadog `siem-historical-detections`. Elastic's rule preview is a `POST` that writes
into the preview index: it is not on the list.

**Elastic's list (11b)** is wider, because the file can reach `Client::call_for` and `es()`: `_bulk_action`,
`fill_gaps`, the helpers that send a rule's create, replace and delete (`create_rule`, `update_rule`,
`delete_rule`, `rule_query`, `.rules()`: the rules endpoint is the prefix of the preview's path, so it cannot be
named by path), the verbs that are never a read (`Method::PUT`, `Method::DELETE`, `Method::PATCH`), `_bulk`,
`rules/_import`, `/api/detection_engine/signals`, `/api/exception_lists`, `/api/lists`, `/api/cases`,
`saved_objects`, `/api/actions`, `/api/alerting`, `_run_soon`, `_ml/`, `/_doc`, `/_create`, `_reindex`,
`_update_by_query`, `_delete_by_query`. `POST` is not on it: every query is one. `tests/backtest_elastic.rs`
also checks every request a backtest sent at runtime.

**The least privilege an Elastic backtest needs** (for 09 and 18 to collect): native: the Kibana read feature
for Security (detection rules), `read` on the rule's indices, and `create_index`, `write` and `read` on
`.preview.alerts-security.alerts-<space>`, and `read` on `.internal.preview.alerts-security.alerts-<space>-*`
(Kibana checks both), which a read-only credential lacks (its `403`, the preview log's
security error, or Kibana's own `Missing "read" privileges` log, is `ConnectorError::Forbidden`, and the executor falls back to the replay the planner attached to
the native plan, `specs/backtest.md` 1.9; a rule with none, Kibana KQL and EQL sequences, is `unsupported`, and a
`401` stays `Authentication`, `unreachable`). Replay: `read` and
`view_index_metadata` on the rule's indices, nothing else.

**`Limits.native_chunk` is a data window.** It keeps the scaffold's meaning: the longest window the planner
hands one `native()` request. Elastic sets it to one UTC day so daily counts stay whole. Kibana's preview has
60 seconds of wall-clock per call (`PREVIEW_TIMEOUT`), so `native()` splits its window into preview calls itself:
the first replays 6 runs, the next are sized from how long it took (`invocations_per_call`), and every internal
boundary is a `state_reset`. A backtest tenant's client waits `Limits.request_timeout`
(`PREVIEW_WAIT`, 75 s), which `backtest_connection` applies to the tenant's read timeout (its connect timeout stays the tenant's own). A 502 or 504 from a proxy in front of
Kibana is `Inconclusive` (the tenant answered): the planner should shrink the call, not call the tenant
`unreachable`. Sentinel maps its cut query to `truncated` because its chunk still holds a partial table; a cut
Elastic preview returns no counts at all, so "cannot say" (`Inconclusive`) is the honest answer, and the executor
(#3698) must end such a tenant as `incomplete`, never `within`.

**Counting.** A preview's alerts are counted in the preview index by Elasticsearch, per UTC day, in one search with no
documents (`size: 0`, #3703): a `date_histogram` on `@timestamp` (`calendar_interval: day`, `time_zone: UTC`) over
`.preview.alerts-security.alerts-<space>`, filtered to `kibana.alert.rule.uuid = previewId` and the call's half-open span,
with a `filter` sub-aggregation (`must_not exists kibana.alert.building_block_type`) that leaves building blocks out of a day's
count. A count has no document cap, so a noisy rule (more than the 1,000 documents a search reads) is counted complete.
`truncated` is only for a run at the rule's per-run cap and Kibana's maximum-alert warning. The cap check needs the busiest run's
alerts, building blocks included (Kibana's `max_signals` counts them): a `terms` aggregation of **one bucket** on
`kibana.alert.rule.execution.uuid` gives it without a document or a bucket per run. `shard_size` is 1,000: each shard reports its
1,000 busiest runs, so the busiest run's count is **exact on one shard, and on several while a call has fewer alert-raising runs
than that** (a call's runs are sized from how long the first took, so a fast rule can hold more than a few hundred; beyond 1,000
alert-raising runs on a multi-shard index the count can undercount, boundedly). An alert with no execution id falls in one
`(none)` bucket: that can only say `truncated` when no run is at the cap (a lower bound said, never a cap hidden), and Kibana
writes the id on every preview alert, so it only arises on a malformed answer. A search that timed out or lost a shard or a
remote cluster counted part of the alerts: it is `Inconclusive` (`request_partial`, as the replay reads it), never a complete count.
No `_id` deduplication is needed: the preview is one write alias, an `_id` is unique within a backing index, and Kibana's own
bulk-create conflict drops a repeated one; a per-run duplicate under a **different** `_id` (an ES|QL query that does not keep
`_id`) still counts, as the spec says ("Elastic dedupes by document"). `NativeAlerts.counted` carries the days (`DayCount { day, alerts }`) beside `alerts`, and `exec::native` adds
each to the window's day: a day with 0 is a quiet day, a day outside the window is not read. A preview's `logs[].warnings`
other than the maximum-alert warning make the count unknown, so `native()` returns `Inconclusive` rather than a
complete 0; `NativeAlerts` has no `partial` flag.

**Exabeam's list (11g)** names the rules API (`correlation-rules`, `RULES_PATH`, `create_rule`, `update_rule`,
`delete_rule`, `deploy_rule`, `rule_call`), the case and outcome writes (`/threat-center`, `/cases`, `/outcomes`)
and the verbs that are never a read. The backtester sends `Session::search` and nothing else; the sign-in is the
connector's. `tests/backtest_exabeam.rs` checks that only `POST /auth/v1/token` and `POST /search/v2/events` reach
the stand-in tenant.

**Exabeam's replay (11g).** Every vendor field name here is unconfirmed: the fixtures are `synthetic` and the
capability stays `no` until 18 records them.

- *Rows* read `approxLogTime` and the model's columns, no `groupBy`; *bins* send `groupBy` on the clock and the
  columns with `COUNT(*) AS opentide_count` and read the count **by that name**, then fold into epoch-aligned bins
  client-side (05b's simulator windows the rest).
- *Pages.* A search returns at most 3,000 rows (`PAGE`). A part that fills a page (3,000 rows, or `totalRows` past
  the rows held) is **split in halves at a whole second** and both are read, down to one second; a part of one
  second that is still full is `truncated`. Halves are cut at seconds because the API writes whole seconds.
- *Windows.* Chunks are cut at epoch multiples of the chunk (the hint, else one UTC day, at most 31 days) and every
  row is clamped to `[start, end)` of its own request, so an edge row is counted by one chunk only.
- *Source events.* The request's `count_query` alone, summed over every returned source and over 31-day parts.
  06b's Exabeam `source_filter` is still `None` (its file is a stub), so a request without a count query is an
  error ("cannot say"), never 0.
- *Query text* is read on the Exabeam syntax tree (`opentide-exabeam`): one that does not parse, or has a
  statement or clause of its own (`SELECT`, `FROM`, `GROUP-BY`, `ORDER-BY`, `LIMIT`, a pipe), is refused, since
  the request's own `fields` and `groupBy` would contradict it. When the Exabeam parser cannot read a rule's
  advanced operators (06b `Unknown`), the planner replays run by run, which at 10,800 runs exceeds
  `max_queries_per_rule` and samples: the plan table says so.
- *Retention* is the default search span, 31 days, with no request (`MAX_SPAN`), so the planner clips the window.
- *Timeouts.* `Limits.request_timeout` is `REQUEST_TIMEOUT` (150 s), which the client waits (`backtest_connection`
  builds its read timeout, `exec::read_timeout`); the search sets no timeout of its own. A chunk that times out or answers `408`, `502`,
  `503` or `504` is never sent again: the table so far is `truncated`, or, when no chunk answered,
  `Inconclusive` (the planner shrinks the chunk), never `unreachable`. A `429` or `5xx` at the sign-in is
  `Inconclusive` with its status; a `401` or `403` there is `Authentication`.
- *Unreadable answers.* A `200` with no `rows` array, a row that is not an object, a time that is an integer
  outside the millisecond range (seconds and microseconds are not told apart from a time in 1970), or a count
  that is missing or negative is an error (`Answer`), never a complete zero. Cells that are floats, arrays or
  objects become their JSON text, so distinct groups stay distinct. `endTime` is rounded up to a whole second
  and the rows are clamped to the half-open window.
- *Cap.* Exactly 500,000 rows is complete; 500,001 is `truncated` at 500,000.
- *For the recording in #3667:* whether `groupBy` has its own bucket cap, the time unit of `approxLogTime`,
  and the server-side wait.
- *Retries.* There is no transport retry and no `.idempotent()`. A `429` is waited out and resent by the
  session's own loop on `exabeam::shared_pacer()`, whose 100-a-minute window a deploy in the same process shares
  (ten resends, then `Inconclusive` with status 429).
- *Failures* are the class and the HTTP status in fixed words; the tenant's `errors[]` text never reaches a result,
  and an `errors` list on a `200` makes the answer `partial`.

**The least privilege an Exabeam backtest needs** (for 09 and 18 to collect): an API key whose role may search
events (`POST /search/v2/events`) and nothing on correlation rules, cases or outcomes. A key that cannot is
refused at the sign-in or on the search (`401` or `403`): `Authentication`, so the tenant is `unreachable`.

### Google SecOps (11h)

Native, through the test rule (`v1alpha legacy:legacyRunTestRule`), which persists nothing. A retrohunt persists
detections and raises SOAR alerts, so it is never used. The request and answer shapes (`detectionTime`,
`timeWindow`, `progressPercent`, `tooManyDetections`, `warnings`, `error.code`) are **synthetic**, read from the API
reference and not recorded; the capability stays `no` until 18's probe.

**`Limits.native_chunk` is the test window, 14 days.** One `native()` request covers up to 14 days (the planner
aligns it to UTC days) and `native()` cuts longer ones into calls of at most 14 days itself: a window of 14 days is
one call, 14 days and a second is two. Every boundary inside the request is a `state_reset`, as the start of any
request after the first. The test rule has 3 calls a minute: a `Pace` held by the connector (one run at a time,
`Pacer` of 3 a minute, shared by the process, queued and not refused).

**Request timeout.** `Limits.request_timeout` is `REQUEST_TIMEOUT` (12 minutes: the 10-minute `SERVER_WAIT`,
**unverified**, the API states no bound, and a margin). The transport waits for an answer's head for the tenant's
`HttpSettings.timeout` plus its connect timeout and a request's own `.timeout()` cannot lengthen that, so the backtest
connection is built with `exec::read_timeout`, which raises the client's read timeout to the limit; this file sets no
per-request timeout. A tenant connected without it cuts a longer run and ends `incomplete`. A client timeout, a `504`
and a stream that stops before `progressPercent` reaches 100 are a cut call: `ConnectorError::Inconclusive`, and the
executor must end the tenant `incomplete`, never `within`.

**Retries are ours.** No request is `.idempotent()`; a `429`, `502`, `503` or `408` is resent by the file's own loop
(`Pace::retrying`, 3 resends, `Retry-After` honoured, at most two minutes), and every send takes its place in the
window again. A `504` is never sent again: a long run would run again. A `401` or `403` is `Authentication`, sent
once.

**Every message is read.** The answer is a streamed array of messages. An `error` in any message is the call's,
classed by its `code` (the gRPC status, or the `status` name when there is no number), never by its message words:
`UNAUTHENTICATED` and `PERMISSION_DENIED` are `Authentication` (the executor ends the tenant `unreachable`);
`RESOURCE_EXHAUSTED`, `ABORTED`, `DEADLINE_EXCEEDED`, `INTERNAL` and `UNAVAILABLE` are `Inconclusive`; anything else is
a rule the test rule refused (`Refused`). A non-blank `warnings` entry (the rule matched nothing because its data is
missing) is `Inconclusive` in fixed words, never a complete 0; `NativeAlerts` has no `partial` flag. A detection with
no readable time is an error, never dropped.

**Counting.** A detection counts at its `detectionTime`, else the end of its `timeWindow`, only inside its own call's
`[start, end)`, so adjacent calls tile (a detection at a boundary counts once). One `id` seen twice is one.
**A match across a boundary.** A rule's `match` window (`opentide_analysis::backtest::yaral::lookback`, read off the
syntax tree) is how far a match reaches back, so a call that continues another also asks for that much before its own
window (its own part is that much shorter, so no call is over 14 days) and keeps only the detections in its own part:
a match whose events fall on both sides of the boundary is seen whole by the call that keeps its detection, and
counted once. A `match` window that cannot be read leaves no overlap and, where there is a boundary, sets `truncated`
(the lower bound; `NativeAlerts` has no `partial`). Detections outside a call's own window are dropped, and that is
right once the overlap is in; it assumes `detectionTime` is the time of the detection, not of its generation
(**unverified**, for 18's probe). `tooManyDetections`, or 10,000 detections or more in
one call, is `truncated`: the API coerces `maxResults` to its cap, so a call that returns exactly the cap may have
been cut with no flag (a probe for 18). The answer is read whole: the transport
bounds a body at 64 MiB and the file does not parse it incrementally. Late data (RFC question 15, whether the test
rule applies the late-arriving-data re-runs) is open: detections are counted once each and the plan prints
`unverified`. `alerting` off is the extraction's (`not_counted`), not this file's. The 10,000 a day a rule version may
raise is the simulator's `would_deactivate`.

**Data presence.** The YARA-L arm of `opentide_analysis::backtest::source_filter` (`backtest/yaral.rs`, on
`opentide_yaral::inspect`, a documented accessor of the crate) reads the rule's own `events` block: the
`metadata.event_type` and `metadata.log_type` literals each event variable is bound to (an `or` on one field is a
list, two lines on one field are read as alternatives, a superset, and `nocase` is kept). `sources` is one UDM filter
per variable and `count_query` is the only one or their union. `source_events` runs `udmSearch` on each source and
**sums** them; a filter of one source runs its `count_query`. The API returns at most 10,000 events, so a search that
returns that many, or says `moreDataAvailable` or `stats.tooManyResults`, is `partial` (a lower bound that is not 0).
An `events` member that is neither a list nor an object holding one (`search.rs` accepts the nested form) is
unreadable, never 0. When a source cannot be determined (a variable with no such literal, a binding to a name, a
regular expression, a list or a negation, an `or` across fields, a rule that does not parse) there is no filter, and a
`SourceRequest` with none is `Inconclusive`: cannot say, never 0.

**Pace.** One `Pace` per process (`Pace::shared`), keyed by tenant, so two connectors in a process (an MCP server and a
command line run) share the vendor's 3 calls a minute; a connector can be given its own with `paced`.

**Read-only.** `FORBIDDEN` names the retrohunt, rule write, deployment, alert and case endpoints and the connector's
helpers that send them, the reference lists and data tables, and the verbs that are never a read. `tests/backtest_google_secops.rs`
also checks every request a backtest sent at runtime: only the test rule, `udmSearch` and the token.

**The least privilege a SecOps backtest needs** (for 09 and 18 to collect): the Chronicle API `legacy` test-run
permission on the instance (`chronicle.legacy.legacyRunTestRule`, **unverified** name) and, for the data-presence
count, `chronicle.instances.udmSearch`: no rule, retrohunt or case write.

**Datadog's list (11i)** names the Cloud SIEM API as a whole (`security_monitoring`: rule create, update and
delete, validation, signal state and assignees), the connector's helpers that send a rule (`deploy_rule`,
`RuleDeploy`, `RULES_PATH`, `VALIDATION_PATH`), the historical job (`siem-historical-detections`, 11j's file
only) and the verbs that are never a read (`Method::PUT`, `Method::DELETE`, `Method::PATCH`). The file's own
requests are `POST /api/v2/logs/analytics/aggregate` and `GET /api/v1/logs/config/indexes`, both marked
read-only, and `tests/backtest_datadog.rs` checks every request it sent at runtime.

**The least privilege a Datadog backtest needs** (for 09 and 18 to collect): an application key with
`logs_read_data` (Logs Aggregate) and, for the retention, `logs_read_config`; without the second the retention is
unknown (`None`): the documented 12 to 15 months is a floor of what Datadog keeps, not what the tenant's index says, so it is never reported as the retention. No Cloud
SIEM scope: a backtest reads no rule and no signal. A backtest tenant's client waits `Limits.request_timeout`
(`AGGREGATE_WAIT`, 90 s), which `backtest_connection` applies to its read timeout; no request sets a timeout of its own.

**Datadog's counts (11i).** Everything is Logs Aggregate: `bins` is a `timeseries` `count` at the rule's window,
one facet per model column; `rows` is the same at one minute, one observation per (minute, group) that matched
(Datadog's aggregate carries counts, not events); `source_events` is a `total` over the rule's `index:` and
`source:` clauses alone, cut out of the Datadog search syntax tree by `opentide_analysis::backtest::source_filter` (the
planner's count query; `source_events` sends it as given). The count is read from the compute `c0`, by name. A `meta.status` that is not
`done`, or any `meta.warnings`, is `partial`; `timeout` is also `truncated`. A cut chunk (`408`, `502`, `503`,
`504`, no answer in 90 s) is never sent again and is `truncated`; with no chunk answered it is `Inconclusive`.
Only a `429` is sent again, on the pacer, after its `Retry-After` or `X-RateLimit-Reset`. A condition on `sum`,
`max` or `count_distinct` is the extractor's (04c), not this file's. **Unverified until a tenant records them:**
the aggregate's `to` is taken as inclusive (a request asks `end` less a millisecond), buckets are anchored at
`from`, a facet's limit is 1,000 (100 with several), and Logs Aggregate allows a few hundred requests an hour
(the pace is 250). The capability stays `no`.

**Datadog's historical job (11j)** is `backtest/datadog_jobs.rs`, called from `native()` of 11i's backtester (no second
`Backtester`); `datadog.rs`'s list stays strict, and `tests/backtest_read_only.rs`'s `ALLOWED_WRITES` allows the one
job endpoint in `datadog_jobs.rs` and nowhere else (`datadog_jobs.rs` has its own list, which also forbids converting a
job result into a signal, which notifies). **The promise: a job we create is always deleted, or else reported.**

- **The opt-in fails closed.** `native()` refuses, sending nothing, unless the backtester was told about the tenant by
  the new trait hook `Backtester::configure(&Tenant, &tenant::Backtest)`, which allows the tenant's full label only when
  `Backtest::native(NativeWrite::Job)` is `Allowed` (`native_jobs = true` and the setup credential) and **withdraws** it
  otherwise. The list is the instance's own. The command and the SDK call `configure` right after `backtest_connection`.
- **A job outlives its request.** The executor drops a request on cancel or deadline, so a job's lifecycle (create,
  poll, signals, cleanup) is a task of its own that owns its cleanup; the request only awaits it. A cancel, or the
  request dropped, fires the task's token and the task cancels and deletes. `Backtester::settle` (a new trait hook,
  awaited by `execute` before it returns, bounded) waits for what is left. The create is sent on a token of its own and
  never resent (only a `429`, which was not executed, is). A create whose outcome is unknown (cut, reset, `5xx`, an
  unreadable `2xx`) looks the job up by its unique name (`opentide backtest: <rule> [<run id>]`, `GET .../jobs`) and
  deletes it, else the error says a job so named may remain. The lookup **pages through every job** (100 a page, until
  an empty page, at most 50 pages), matching the exact name; "not found" is said only after a complete scan, and a scan
  cut (an error, the page cap, a page repeated) means the job may remain. A create that never connected (not sent)
  does not say "may remain".
- **"May remain" does not depend on anyone listening** (backtest 1.4). When a job cannot be confirmed gone, the task
  logs an ERROR with fixed text and the job's name (stderr at the default verbosity, never stdout, so `--format json`
  stays pure) and keeps it on a list of the run; `settle` (scoped to the `execute` call that made the job, never
  aborting a live job's task, bounded by constants: the create's read timeout, `CLEANUP_WAIT` and a margin) returns it
  and `execute` adds the note `job_may_remain` to the measurement (without the name). A `settle` whose bound runs out
  puts each unfinished job on that list too. The note survives an error: a run that fails and leaves a job returns
  `ExecError::JobMayRemain` (its `reason` and `cause()` are the failure's), which the command's `unreachable` result
  turns into the note; a cancelled run is wrapped too (its `cause()` is `Cancelled`, which reports nothing for the tenant, and its error names the job for an SDK caller). The log line is at ERROR
  so that `--quiet` prints it, and the job's task carries the caller's `tracing` dispatcher, since the CLI sets its
  log layer for the calling thread only.
- **Ctrl-C and an abort.** `settle` is bounded (`SETTLE_WAIT`, 160 s), longer than the CLI's 5 s interrupt grace. The
  backtest command never drops `execute` on a press (`watched_to_settle`: the press cancels the token and the run
  goes on to its end, where each executor runs `settle`). The first Ctrl-C says that Datadog jobs are being cleaned
  up and that a second abandons them, and the process outlives the grace while a job is pending, up to `SETTLE_WAIT`;
  a second Ctrl-C or the end of that wait prints every name of `datadog_jobs::pending_jobs()` (jobs created and not
  confirmed deleted, and those that may remain) to stderr with `error: interrupted`. The SDKs' abort is one
  backtest's `BacktestCancel` (`Connection::backtest_until`): it cancels a child of the connection's token and the
  call settles after the cleanup, with `interrupted`, or `Error::Backtest` naming a job it could not delete.
- **Cleanup is outside every pace.** The job's own requests (create, poll, signals) take a pace of their own, apart from
  Logs Aggregate's; cancel and delete take none (a `429` is still waited out) and count `CLEANUP_WAIT` from the first
  send. A delete that fails is reported in place of the count (`Inconclusive`, naming the job, and saying when nothing
  was sent), or logged beside the run's own failure.
- **A chunk** (`Limits.native_chunk`, 7 days) is one job: a `jobDefinition` of the compiled rule with every case's
  notifications emptied (`fromRule` needs a deployed rule), polled for `jobStatus` (5 s doubling to 1 min, 20 minutes of
  the pace's clock), then `.../histsignals` (paged, clamped to the half-open window, at most 50 pages: past that
  `truncated`). One job at a time. Failures are the connector's classes with fixed words; a `failure.reason` is read by
  its code (`rule_configuration` is `Refused`, anything else `Inconclusive`; nothing yet reads it as "shrink the chunk").
  A job id the tenant gives is used only when it is letters, digits, `-`, `_` and `.`.
- **Unverified until 18 probes a tenant (RFC question 12):** the `jobStatus` values (`DONE`, `STOPPED` are guesses), the
  unit of `from` and `to` (milliseconds), `signalOutput: false`, the index (`cloud_siem`; log signals may live in another),
  the maximum range and concurrency, that a job with no notifications notifies no one, the list's paging and sorting
  parameters, and whether a job object expires (the file deletes it).
- **Least privilege:** the Cloud SIEM rules-write scope (create, cancel), rules read (the job), signals read, and the
  right to list and delete a job.

### The capability column

`Platform` in `crates/opentide-schema/src/platforms.rs` gains `backtest: BacktestSupport`:
`Unsupported` (HarfangLab, Sysdig, Bitdefender), `Pending(Fidelity)` (the fidelity the other eleven target:
the spec's Platforms table) and `Available(Fidelity)` (none yet: issue 18 flips it). `opentide info --json`
prints nothing new; `opentide_workspace::info` is not touched. `cargo xtask verify` still proves the registry's
table lemmas.

## 5. What the scaffold proves

| Test | Pins |
|---|---|
| `window::tests` | `ending_before` at 00:59:59 and 01:00:00 UTC, a window of 0, 1 and 90 days, across a year end and before the epoch, at the ends of time; `new` refuses an end that is not a midnight and an empty window |
| `result::tests` | the spec's sample as a golden string, in key order; the empty result; the mean; rounding to one decimal |
| every `string_enum!` | the spelling of each name, a round trip per variant, and no other text parses |
| `gate::tests` | `exit_code`: 0 with no result at `error`, 1 with one anywhere, whatever the status |
| `extract::tests` | each of the 14 platforms dispatches to its own file; the three without a backtest are the registry's `Unsupported` rows |
| `backtest_read_only` | a planted forbidden string is reported; a clean file with the same list is not; each string is checked; an allowed write is allowed in its file only |
| `platforms::tests` | the `backtest` column of each of the 14 rows |

## 6. Where the RFC and the code differ

Facts of the RFC that do not match the code. 1 to 3 were fixed in the spec before it was accepted; the rest are
for the implementation.

1. **The planner's crate.** Appendix B puts the planner in `opentide-compile` and the classification in
   `opentide-analysis`; the two are the same tier and cannot depend on each other. Fixed: the planner is in
   `opentide-connectors` (D1).
2. **Layering.** 4.7 and `specs/configuration.md` 1.3 say `[[overrides]]` merge "as `sharing.toml`'s arrays do"
   and replace in place; `merge_named` (`crates/opentide-schema/src/configuration/sharing.rs`) merges key by
   key. Fixed: entries are replaced **whole**, unlike `sharing.toml` (D2). Do not reuse `merge_named`.
3. **Exit code 3.** 6.2 says 3 "as elsewhere"; `docs/cli/exit-codes.md` says 3 is `share` only, and `drift`
   uses 1 for `drift_incomplete`. Fixed: the spec has no exit 3 (D3); `unmeasured = "warning"` is the soft
   option.
4. **`QueryRunner` cannot carry a folded replay** (limit 5,000): the `Backtester` has its own requests.
5. **Elastic's preview is a write** into the preview index, and 9's "a backtest never writes" is about rules,
   alerts and jobs. The denylist is by endpoint, not by verb (section 4).
6. **SentinelOne has no query engine** in the workspace (S1QL is a future language), so 5.6's "the parser
   classifies" cannot apply: its plan is always `Estimate` (streaming), and needs no classification.
7. **The trusted configuration.** 8 says the step runs "after the trusted configuration is restored"; the
   generated `reviewed(...)` macro restores it inside each step
   (`crates/opentide-compile/src/ci/templates/github.yml.j2`), and `trusted_config` exits **0** ("no tenant is
   reviewed") when the default branch has no `.opentide/configurations` (`ci/mod.rs`): a pass that measured
   nothing, against 6.2's "never a pass". Kept for bootstrap; issue 13 states it in the CI docs.
8. **Calibration finds a rule's real alerts** "by the vendor ids in `.opentide/states/deployment/`", but only 8
   of the 14 platforms keep a state file (`ExternalId` in `platforms.rs`). Sentinel, Defender, Splunk, Elastic
   and Carbon Black address the remote rule by its UUID or a name derived from it. Elastic's store (`.alerts-security.alerts-<space>`, by `kibana.alert.rule.rule_id`) is the first `AlertStore` implementation (#3874); the others have none. Issue 12 selects "deployed
   unchanged" from git history and takes the id from state or the UUID.
9. **The conformance fixtures.** The specifications repository's `fixtures/backtest/` holds the **budget-file**
   set (valid, invalid, warning, resolution, status; with `catalogue.toml` and the reference
   `scripts/test_rfc_0023.py`). Issues 01 to 03 copy it verbatim and run every file as a case. The
   **semantics** fixtures (alert models, platforms) originate here and are copied to the specifications
   repository later, as drift's were.

## 6a. What the simulator decides (issue 05a)

Where the spec leaves a choice, `simulate::simulate` takes this one; each is held by a test or a fixture
(`crates/opentide-compile/tests/fixtures/backtest/simulate/`, which the specifications repository copies).

- **Order of a run:** the unit makes candidates of the rows not seen before, the trigger judged on the **raw**
  result count (per group: the group's raw count) before deduplication and throttling; the previous run's fold
  joins them; suppression; the per-run cap. Alerts are raised at the run time and counted in the UTC calendar
  day of it (so a clipped window that starts mid-day still buckets at midnight). A run outside the window by its
  run time is not walked.
- **State is opened by an alert.** A document or entity is seen, and a suppression window opens, only for an
  alert the run raised: a candidate the cap dropped has raised none, so Elastic's `max_alerts` leaves the
  document to a later overlapping run. A summary alert marks the rows it summarises seen and opens no group.
- **Trigger.** Per run, a count of the results of the read span. A trigger met by zero results raises one alert
  for a per-run unit and none for a per-result unit. For a per-group unit it is judged on each group's rows.
- **Cap.** `Summary`: `n - 1` alerts and a summary, `n` in all, none for `n = 0`. `Fold`: the rest are raised
  in the next run, ahead of its own; what is left after the last run is lost.
- **Suppression** runs from the alert and ends at `start + duration` exactly (an alert there is raised);
  suppressed results do not extend it. Whole rule: the rule stops (Sentinel), so a run raises all its alerts and
  the window opens at the run. Per group: the first alert of a group in a run wins (Splunk, SecOps). A result
  without the field is one group of the empty value (Splunk's page is silent: **unverified**). Because the
  whole-rule window is per run, a longer duration can raise the count of a run with several alerts, so the
  monotone property is stated for one alert per run or per group.
- **Per event** has no runs: each row in the window is a run of its own at its own time, without trigger or cap.
- **Guardrail:** more than `outcomes` in a UTC day when `per` is a day, else in any span of `per`; never when
  not verified.
- **Not here:** open signals and correlation are 05b's (below).

## 05b. The stateful stages: open signals and correlation

Issue [#3641](https://github.com/opentidehq/opentide/issues/3641) fills `simulate/signal.rs` and
`simulate/correlate.rs`. `simulate` runs `correlate` on the rows before the walk and `open_signals` on the
alerts the walk raised.

- **Signal end.** A signal starts at its first match, `start`, and has a latest match, `last`. It ends at
  `min(last + keep_alive, start + max_duration)`: `keep_alive` extends it from the last match, `max_duration` caps
  it from the first. A sum past the clock saturates (the signal never closes). A match at `t < end` is absorbed
  and becomes `last`; a match at `end` or after opens a new signal. A zero `keep_alive` or `max_duration`
  absorbs nothing.
- **Ends are exclusive (unverified).** Datadog, SentinelOne and Exabeam document the durations and not the
  instant a window or signal closes at. Every window here ends exactly at its end, as a suppression's does, so a
  match at the end is outside it. The fixtures that sit on a boundary are `verified: false`.
- **Signals are counted on the day they open.** The alert of a signal is the match that opened it, at that
  match's time; what it absorbs raises nothing on a later day.
- **The group of a signal** is the alert's `key`, the values of the model's `group_by`. For Datadog the extractor
  (04c, and the backtester 11i) puts `signal.group_by` there. A cap's summary alert has an empty key and falls in
  the whole rule's group.
- **A completion consumes the entity's matches.** Per entity (`group_by`; none means one entity), the matches
  within `within` of the arriving row (`row.at - match.at < within`) satisfy an unordered correlation when every
  label has `matches_required`, an ordered one when a greedy scan finds `matches_required` of the first label,
  then of the second after them, to the last. The completing row goes on to the walk and the entity's matches are
  cleared, so alerts are disjoint completions. A rule's repeats are the cool-off's or suppression's to limit
  (SentinelOne `condition.cool_off` and Exabeam `suppression` are the walk's per-group suppression).
- **Ordered completion is a greedy scan**, made only when the arriving row is of the last label and every label
  has its count (kept as matches enter and leave the window), so a push is not a rescan.
- **Rows.** Only rows whose label is named take part; an unlabelled row is the only label's when there is one and
  is ignored when there are several. No label named: the rows pass through. `matches_required` of 0 is 1. One
  `matches_required` serves every label because 04b makes any other Exabeam shape unsupported; a rule that counts
  nothing (`outcome` none, `test_mode`) is `Extracted.not_counted` and never reaches the simulator.
- **Datadog `sequence`.** `within` is the sum of the `within` of every step but the first (the longest a whole
  sequence can take); a step's `window` is what its condition is tested over, which the backtester applies when
  it makes the step's matches. That can only over-count, and Datadog is `estimated`.
- **A fold is marked seen at carry.** A folded candidate raises its alert in a later run, so its documents (or
  entities) are seen when it is carried: an overlapping run does not raise a fresh candidate beside it. The fold
  counts as raised for deduplication, also if the next run's suppression then silences it (the same window would
  silence its fresh re-detection).
- **Per-group pass.** The first candidate of a group is kept, not the first raised alert; the two never differ in
  what a run raises, because the cap keeps a prefix in order. A group whose first candidate the cap dropped opens
  no window.
- **The daily series** is sized from the calendar-day span of the window (`calendar_days`), so a window whose `to`
  is not a midnight keeps its last day.
- **No state crosses `simulate` calls.** Each call starts with no window, seen document, signal or carry; a
  chunked or fallback replay that splits a window loses them, which is `state_reset`.
- **Guardrails** for Exabeam (50 triggers in 5 minutes) and SentinelOne (2,000,000 entities) are unverified
  (RFC question 16): the model's `verified` is false and the simulator never sets `would_deactivate` for them.

## 6b. What the classifier decides (issues 06a and 06b)

`classify`, `time_relative`, `rebase` and `source_filter` read each language's **parse tree**, never its text. In
every language, text that does not parse or holds no query is `Unknown`, time-relative, `Malformed` to rebase and
has no source filter; what the tree does not show (a macro, a saved or stored query, a function the catalog lacks,
a lookup file, a context table) is `Unknown`, and `Unsupported` to rebase where it may hide a clock. A query is
`RowWise` only when every part is: a wrongly row-wise query is folded into one query and undercounts alerts. A
`RowWise` query that is time-relative is still not folded (the contract stated on `QueryShape::RowWise`).

| Language | `RowWise` | Not (`Aggregating`) | Clock and `rebase` | Catalog test |
|---|---|---|---|---|
| CQL | filters, `case`/`match`, `:=`, calls of per-event functions | an aggregating function, `[count()]`, `join`, `selfJoinFilter`, `sample`, `defineTable`, `remoteTable`, `head`/`tail`/`sort`/`top` | `now()` becomes epoch milliseconds; `start()`/`end()` are time-relative and `Unsupported` | every function of `data/catalogs/cql/functions.toml` is in `FUNCTIONS` |
| Exabeam | a filter, `FROM`, `WHERE`, `SELECT` of fields and `RGX_EXTRACT`, `ORDER-BY` | `GROUP-BY`, `COUNT`/`MIN`/`MAX`/`SUM`/`AVG`, `SELECT DISTINCT`, `LIMIT`, `FOREACH` | none: absolute ranges only, so the text is its own rebase | the five aggregates and `RGX_EXTRACT` are in `COLUMN_FUNCTIONS` |
| Lucene (Graylog, Carbon Black) | every query that parses (one grammar serves both dialects) | none: a Graylog aggregation is the block's `series`/`group_by`, which the alert model reads | no function; date math in a range bound, quoted or not, or after a comparison, quoted or not, behind any modifier or group (`[now-1h TO now]`, `t:>now-1h`, `NOT t:>="now-1d"`, `t:(>="now-1d")`) is time-relative and `Unsupported` | the corpus (`tests/backtest_classify.rs`) |

SentinelOne's PowerQuery and Datadog's search syntax need no classification: their plan is always `Estimate`
(streaming), and neither is a language of this crate. This issue adds none.

**The source filter** is the source only, never the detection logic. The spec counts the source's events "with the
rule's source filter alone (the table, index, data view, repository or stream, before the detection logic)", so a
`no_data` result means "the source had no events", not "the rule's filter matched nothing": a rule for a rare event
(`EventID == 1102`) that is correctly quiet must not read `no_data`. Issue #3643 also asked for the `where` clauses
before the first aggregation; the spec wins, and a test per language holds a detection predicate out of the count.
A later change to what is counted is a change to these functions only.

The result is the scaffold's `SourceFilter { sources, count_query }` (not the `{ text, kind }` the issue sketched:
`opentide-connectors`'s `SourceRequest` already holds this type, and the spec counts several sources and sums them).
`count_query` counts **every** listed source in one query, so that its result is their sum. The answer is `None`
whenever one query cannot, whenever the query may read a source the filter does not name, and for a filter that
names no useful source: never a partial filter.

| Language | Sources | `count_query` | `None` when |
|---|---|---|---|
| KQL | `Shape.tables`, once each (a `let`-bound name is not one) | `['T'] \| count`, or `union ['A'], ['B'] \| count`; names are always bracket-quoted | no table (`print`, `datatable`); a wildcard (`*`, `Sign*`, a `union` or `search` leg), a table of another database, a stored function, `table()`, `external_table()`, `materialized_view()`, a `let` function or an alias of one called with an argument (which may be a table), an `as` alias in any case, a piped `find`, or the subquery of a `partition` or `mv-apply` (which the parser reads as an unknown operator) (a quoted wildcard would count 0, and the others are sources the shape does not list or names it takes for tables); no parse |
| SPL | the `index=` (or `index IN (...)`) values of the first search, else `sourcetype=`, else `source=`; `(index=a OR index=b)` is two | those terms with the narrowing ones, `\| stats count` | `index=*`; a negated or non-equality term; two of the primary field; a top-level `OR`; a first stage that is not a search; a subsearch, `join`, `append`, `appendcols`, `union`, `multisearch`, `tstats`, `from`, a lookup or a macro anywhere (another source) |
| CQL | the leading `#repo=` / `#type=` tags, as one entry | `<tags> \| count()` | the query starts with a free-text term, a field or another tag; `#repo=*`; a repeated tag; `join`, `selfJoin`, `selfJoinFilter`, `correlate`, `defineTable`, `readFile`, `readPersistedAggregation`, a saved query, a parameter or an unknown function anywhere |
| Exabeam | the `product` values of the first filter of the first statement (else `vendor`) | the `product` and `vendor` terms of that filter, joined with `AND` | no top-level conjunct on either field; two of the primary field; a comparison, range or negated term; the filter follows a `GROUP-BY`, `LIMIT`, aggregate or `DISTINCT`; a column is aliased as `product` or `vendor` |
| Lucene (Graylog, Carbon Black) | none | none: the query is the detection logic | always. The Graylog backtester counts its streams; Carbon Black's reports that it cannot say |

**Exabeam's `|`.** Between statements it is a pipeline, not a union: each statement works on the output of the one
before, so the events all come from the first statement and its source is the query's. `product` and `vendor` are the
Common Information Model's fields for what produced the event; the others (`activity_type`, `outcome`, ...) are the
rule's.

**CQL and lookup files.** A call that is given a named argument `file` (`match(file=...)`, `wildcard(file=...)`) is
`Unknown`, like `lookup` and `hashMatch`: it is per event, but the file is the tenant's, and one that changes between
runs changes the result. The grammar's node kinds are held by a table too (`NODES` in `cql.rs` and `exabeam.rs`,
checked against `debug_productions` and `debug_node_kinds`), so a node kind added to either grammar fails a test until
it is classified, and one the table lacks is `Unknown`, never row-wise.

**Lucene and date math.** The issue said Lucene is never time-relative. That was wrong about date math in a range
(`[now-1h TO now]`, which `query_string` takes): such a query is time-relative and `Unsupported` to rebase, so it is
never folded. The orchestrator approved this on #3705, because it errs on the safe side.

**YARA-L: done in 11h.** The issue lists the events block's source filter, but `LanguageId::Yaral` answers `None`
here. The SecOps backtester (11h, #3656) builds its own data-presence count from the events block, since that count
is a SecOps API shape and not query text.

## 6c. What the executor decides (issue 08)

`exec::execute` (and `execute_with`, the simulator injected) sends a `Plan` and returns one `Measurement`. It adds
`Plan.fallback` and `Phase.population` / `Phase.population_by_day` to the planner's types, `Limits.request_timeout`
to the platform's, `Measurement.phase_peak` to the result's, and `compile::backtest::sample` for the extrapolation.

- **Sent, shared, paced.** Every request of a plan (and the `retention()` call, which is not counted in
  `queries_sent`) goes through one place: the tenant's permits (`Limits.concurrency`), its pacer
  (`Limits.per_minute`), the deadline (`ExecInput.budget`) and the cancellation token. The permits and pacer are a
  process-wide map keyed on the tenant label, concurrency and rate, so rules that run side by side share a tenant's
  capacity. The plan's futures are polled together by `runtime::all`, which re-polls each pending one on every wake:
  quadratic in the plan's queries, which `max_queries_per_rule` bounds.
- **Retries and pace.** The executor paces once per request and does not count an attempt a backtester sends
  again, so a backtester that resends must do so under its own pace, which holds the resend to the vendor's
  rate (Sentinel and Elastic resend after a 429, 502, 503, 408 or 401 under their own `Pace`; the executor's pacer
  does not resend). `backtest_connection` builds the tenant's client with `HttpClient::with_read_timeout` and
  `exec::read_timeout(&limits, &settings)` from the platform's own `limits()`, so its read timeout (the client's own;
  `HttpSettings` is untouched) is at least `Limits.request_timeout`; the tenant's `timeout`, its connect timeout, is untouched, so an unreachable
  tenant fails as fast as in a deploy. A request's own timeout cannot lengthen the client's, so no backtester sets one.
  A caller does not build the client itself.
- **Failure classes.** `Refused` on a main query is `ExecError::Rejected`; every `ExecError` is reported `unreachable` (level
  `unmeasured`) with `reason()` as its reason, `Rejected` included, never `unsupported`, which would pass at `info`; a
  credential the tenant does not accept must be `ConnectorError::Authentication` (`unreachable`, `credentials`),
  because `Refused` cannot say which. Both carry the HTTP `status` the tenant answered (`None` where no answer came: a
  refusal found before any request), set where the answer becomes the error, so a drift read-back prints it
  (`credentials refused (HTTP 403)`) with no help from the client. A refused source count or self-check run is dropped, not fatal. `Timeout`,
  `QueryTimedOut`, `Gateway` and `Inconclusive` 408, 502, 503 and 504 are `timed_out` (one query's, the others
  go on); an unreadable answer, another `Inconclusive` 5xx, or an `Inconclusive` 200 (Elastic's preview with
  warnings) is `partial`; a 429 is the quota; every other failure of the tenant is `ExecError::Connector` (`unreachable`) and nothing is
  sent after it. Of several failures the one of the earliest request in the plan is reported.
- **`quota_exhausted`** has two sources. The backstop: an `Inconclusive` 429 that outlasted the retries halts the
  sends and keeps what finished. And the Defender meter (`microsoft_defender::Meter`, #3708, which the spec's
  "Safety and cost" requires), proactive: a process-wide account, per tenant, of the query time spent (the response's
  `Stats.ExecutionTime`, else the time the request took), checked before each Defender request, so a run stops
  before Defender blocks the tenant's own hunting. **The vendor's limits** (the advanced hunting API's quotas, per
  tenant): 10 minutes of running time every hour and 4 hours a day
  ([Microsoft Defender XDR advanced hunting API](https://learn.microsoft.com/en-us/defender-xdr/api-advanced-hunting),
  [API terms](https://learn.microsoft.com/en-us/legal/microsoft-365/api-terms)); the Defender for Endpoint page says
  3 hours a day
  ([run-advanced-query-api](https://learn.microsoft.com/en-us/defender-endpoint/api/run-advanced-query-api)), and the
  lower is taken (`DAILY_QUERY_TIME`, 3 h; `HOURLY_QUERY_TIME`, 10 min). Graph's `runHuntingQuery` names the quota
  (call count and execution time, a 429 when it is reached) but gives no figure, so these are taken to hold for it
  (still **unverified** for Graph, RFC 0023 question 13). The backtest takes half of each (`HEADROOM`, a constant, not
  a setting: the spec adds none): `HOURLY_QUERY_BUDGET` 5 min an hour and `QUERY_TIME_BUDGET` 90 min a day. Both
  windows roll (`HOURLY_WINDOW`, `METER_WINDOW`); "rolling" is our reading of Microsoft's "every hour" and "a day",
  not a vendor statement (the vendor does not say how it counts). A request is not sent while either budget is spent
  (`Inconclusive` 429, which the executor reports `quota_exhausted`); other tenants have their own account. **Neither
  limit is a guarantee**: a query's cost is known only after it ran, so the queries in flight when a budget is
  crossed (up to the slots' worth, `CONCURRENCY`) finish and overspend it, and the tenant's own hunting is not in the
  account at all. The 429 Defender itself answers is what covers that case: the backstop above stays, and a run that
  meets it is `quota_exhausted` too.
- **Folded replay.** The queries with `run: None` are the folded ones, those with `run: Some` beside them in a
  folded plan are the self-check's. The self-check compares, for three runs, the simulator on the run's own rows
  with the simulator on the folded rows inside the run's span. It is skipped when a folded query was lost, or the
  rows were `truncated`, `partial`, `timed_out` or out of quota, so a transient 504 is not a bug report. On a
  mismatch the executor runs `Plan.fallback` (run by run, sampled past the cost bound) with `self_check_mismatch`;
  a fallback that fails, or runs out of time or quota, leaves the folded count with `self_check_mismatch`,
  `estimated` and a lower bound. With no fallback the folded count is kept as `estimated`.
- **Rows of several queries** merge so that a row both spans cover counts once (as often as the query that saw it
  most), and a row only one span covers is summed. A count query's bins expand to rows, at most one million per
  execution.
- **`--phases N`.** The phase with the highest `daily_mean` gives `daily`; the busiest day over every phase is
  `Measurement.phase_peak`, the guardrail flags are OR-ed, and the widest peak interval is kept.
- **Sampling.** `sample::extrapolate` takes one stratum per UTC day: the day's runs before sampling
  (`Phase.population_by_day`, from the window's first day; where the plan leaves it empty, `population` spread
  evenly and rounded up, an approximation that errs high) and the alerts of each sampled run. The estimate is
  `population x mean`; the variance has the finite-population correction and a Poisson floor; a sample of zeros is
  bounded by the rule of three. `daily_mean` and `daily_peak` are checked on the upper bounds. `would_deactivate` of a
  sampled phase also holds when a verified one-day guardrail is under the peak's upper bound. `schedule.runs` is the
  population, not the sample.
- **The effective window** comes from the plan, in every arm (`Plan.effective`, and `Plan.retention`, the retention the plan was made with). The planner starts it at the **first run whose whole read span is in the data** (that run's time, `now` less the shorter of the block's and the tenant's retention, plus the lead, taken to the next run), so its first day is partial and `daily_mean` is over the days of `daily`; a native or streaming plan, which has no runs, starts it at where the data begins plus the lead. A plan made with the retention is executed over its own window and its own runs, never clipped again by the executor; a plan made without (the SDK's `execute`, which asks the tenant itself) is clipped by the executor from the same rule. A cached measurement carries its window, so `CACHE_SCHEMA` is 2.
- **The cache key** is `CacheKey::of` over: the plan (every request, the kind, phases, fallback, notes), the
  schedule and retention, the row cap, a schema number and the build's version, the platform and tenant, the alert
  model and the window. A result cut short (`timed_out`, `quota_exhausted`, `partial`, `aborted`) is not cached;
  `truncated` is.

## 7. Verus

Rule 1 of `.agents/skills/verus/SKILL.md` (exact arithmetic) puts `Window::ending_before` in scope: its
result has an exact specification (`to % 86400 == 0` and `now - 3600 - 86400 < to <= now - 3600`, with the
saturation at the ends of time), and a failure would be quiet. The scaffold holds it by boundary tests
(00:59:59 and 01:00:00, 0, 1 and 90 days, a year end, before the epoch, the ends of time); its proof is a
follow-up issue under #2587, linked from #3632. `Window::effective` (a clamp) and `days()` are small enough
to go with it. 05b's day buckets and the saturating signal and window ends (`calendar_days`, `bucket`,
`Open::end`, `Entity::expire`) pass rules 1 and 4 too: their proof is #3704, a sub-issue of #2587, also linked
from #3632; the PR holds them by boundary tests at -1 s, exact and +1 s. The other proved module the scaffold touches is `platforms.rs`: its new `backtest` column and
the `Fidelity` and `BacktestSupport` enums sit inside the `verus!` block, so `cargo xtask verify` still
proves the registry's table lemmas with them.

## 8. The planner (issue 07)

`plan::plan(&PlanInput) -> Result<Plan, NotModelled>` is pure and deterministic: the same input gives the
same plan. It errs only while `Schedule::runs` is not filled. Unsupported rules never reach it (`extract`
refuses them first). The input carries what the issue's signature spread over arguments, plus the rule's UUID
(the seed), `now` (what retention is counted from) and the shape of the rule's queries (`shape_of`).

**Selection**, in order: native (the platform has a `native_chunk`, the credential may run it, a compiled
rule is given); estimate (a streaming schedule); folded (the shape is row-wise and no query reads the clock);
run by run (everything else, including an unclassified query and a row-wise query whose time functions the
planner would have to rebase). A folded plan whose chunks exceed the cost bound falls back to a sampled
run-by-run plan.

**Folded** cuts `[first read, to)` into chunks of the platform's `max_span`, on UTC midnights where the length
is a day or more, so that the chunks tile the span exactly. It counts per `every`-sized bin when the model
needs no columns, dedups nothing, the period divides a day and a run's read span starts and ends on a bin (the span
then starts on the grid of run times); otherwise it reads rows. An Elastic run reads its end instant too, so it
always reads rows. Three runs (one in each third of the window,
seeded) are also sent one by one: the self-check.

**Cost bound.** `max_queries_per_rule` counts queries, so a rule with `n` sub-queries replays `cap / n` runs.
A run-by-run plan with that many runs or fewer sends them all; one more is sampled. The sample is
stratified by day of week and hour of day, seeded by the rule's UUID and the window, so two backtests of one
rule over one window pick the same runs. The plan's query count is at most the cap, plus the self-check's
`3n` for a folded plan and the source counts.

**The sample.** Strata are day of week by hour of day, two runs to a stratum at least; when the budget is
below that, hours merge (2, 3, 4, 6, 8, 12, 24 wide), then days. Runs are drawn without replacement from a
seeded generator. `Plan.sample` lists the units taken; `Phase.population` is each anchor's run count before
sampling. Extrapolating (each UTC day's estimate and its 90% interval, whose upper bound the gate checks)
is the executor's (`opentide_compile::backtest::sample`).

**Bounds.** `max_queries_per_rule` is never exceeded (a folded plan adds its self-check): a cap below one
run's queries sends nothing (`CostBoundTooLow`, `incomplete`); a span that a platform's limits cut into
over a million chunks sends nothing (`SpanTooFine`); `--phases` is cut to 60 (`PhasesLimited`). A folded
plan is chosen only when the runs outnumber its chunks: a daily or cron rule with a short lookback has
about as many of each and goes run by run, which also cannot hit `max_rows`. Native windows are cut at UTC
midnights and then every `native_chunk` from each (an Elastic call's own sizing is inside `native()`), and a
native plan enumerates no runs. A streaming rule that reads the clock is searched as written over history,
with `time_relative_query` and a warning: there is no single "now" to rebase on.

**Retention.** `retention_needed = now - (from - delay - lookback)`. When the backend keeps less, the effective
window starts at the first run whose read span is kept (`clipped`, `incomplete` under 3 whole days, which is
`MIN_EFFECTIVE_DAYS`); a single run that reads more than is kept is approximated over the whole window
(`retention_limit`, `estimated`; also when a run reads exactly what is kept, since no run then has its whole span).

**What the executor reads.** `Phase.runs` is what is sent one by one: every run for a run-by-run plan, the
sample past the cost bound, the self-check's three for a folded plan. A folded plan carries every run of the
phase in `Phase.folded_runs`, which the executor simulates over the folded rows, and extrapolates only when a
plan replays some of the runs (`Phase.population` above `runs.len()`, never for a folded plan).
`population_by_day` is the phase's runs by UTC day of the effective window; it is empty for a native or
streaming plan. `tests/backtest_plan_exec.rs` runs `plan_with_runs` into `execute` for a folded, a
run-by-run and a sampled rule.

**Data presence from the rule's scope.** A source is named in the query (`SourceOrigin::Query`: the request's
`filter`) or in the block (`SourceOrigin::Scope`: `Extracted::scope`, which only Elastic's `index` and Graylog's
`streams` fill). The planner asks for a count when either names one; when both do the block's wins, as in
deploy, and the query adds only its source filter. A rule that names none gets no count: its presence reads
`unknown` (`None`), never 0. A backtester that reads no scope keeps `Backtester::counts_scope_source` at
`false`, and the executor does not send it a `Scope` request. Elastic counts a scope for Kibana KQL and EQL
rules too (the span alone filters it); ES|QL names its index in its `FROM`. A replay of a rule on a data view (the
`#data_view:` scope marker) asks for its count like any other: the executor resolves the marker to the view's
indices on every request. A native plan resolves nothing, so it asks for none. A rule that names no scope but reads
the tenant's default (`Extracted::reads_tenant_default`: a Graylog rule with no `streams`, an Elastic KQL, EQL or
Lucene rule with no `index`) asks for a count of that default (`SourceOrigin::TenantDefault`), served by the
backtesters that count a scope; a tenant that sets no default leaves it unanswered (`None`), and an ES|QL rule,
which names its source in its `FROM`, never asks. A query that names a source keeps its own `Query` count.

**Time-relative text.** A text that reads the clock is rebased per run (`Rebase::Rewritten`), left to the
platform (`Rebase::JobParameter`), or replayed as written with `time_relative_query` and `estimated`.

`Extracted::append_search` is appended to every replayed text as a further pipeline stage (`| <text>`); the
caller classifies the text with it appended. Sources are counted over the effective window, one query per
sub-query whose source filter is known.

**Verus.** The chunk tiling is rule 1: `backtest::grid::cuts` is proved to tile (#5281), and the callers are held by the property test `chunk::tests::the_chunks_tile_the_span`
and the planner's tiling test, not proved: the loop's bounds are timestamp arithmetic in 128-bit nanoseconds,
and a proof is a follow-up if the maintainers want one.

## 04a. Schedule and alert model: Sentinel, Defender, Splunk, Elastic

Issue [#3637](https://github.com/opentidehq/opentide/issues/3637) fills `extract/{sentinel,microsoft_defender,splunk,elastic}.rs`.
Each reads the block as `rule_for_tenant` yields it (an ordered `Json`), never the typed model, so that a field a
block lacks is a typed `Unsupported::Kind` naming it, not a default made up here.

**Three additions to `Extracted`** (the scaffold had no place for what the spec asks the plan to print):

| Field | Holds | Used by |
|---|---|---|
| `unverified: Vec<String>` | One sentence for each behaviour the model leaves off or takes as stated until a probe or calibration settles it (the spec's **(unverified)**), which `--plan` prints | Sentinel's 5 m delay and 150/30 cap; Defender's 150 cap and entity dedup (modelled off, RFC question 13); Splunk's snaps and cron zone; Elastic's timestamp override, threshold repeat and `doNotSuppress` |
| `not_counted: Option<String>` | Why the rule's alerts are reported beside the budget, not counted | Elastic `building_block` |
| `append_search: Option<String>` | SPL the planner appends to the replayed search | Splunk `trigger.condition = custom` |

**What each platform reads.**

- **Sentinel.** Durations through `opentide_core::duration::SENTINEL`, the grammar `validate` and deploy share.
  Scheduled: every `frequency`, `lookback`, 5 m delay, event clock. NRT: 1 m, 1 m, 2 m, ingest clock, `trigger`
  ignored. `AlertPerResult` caps at 150 (NRT 30), past it a summary. `alert.suppression` is the whole rule.
  Bounds (5 m, 14 d, lookback at least the frequency) are `validate`'s: the schedule is returned as written.
- **Defender.** `Duration::parse` and the `DEFENDER_XDR_LOOKBACKS` table deploy uses; `reads_defender_xdr` places a
  query on the Defender XDR tables. A query that does not parse falls to one frequency back and says so. The
  retention is 30 days when the query reads a Defender XDR table, else unstated.
- **Splunk.** The settings are deploy's own (`splunk::deployed_run_settings`, #4687), so nothing here reads the
  block's `scheduling`, `trigger` or `advanced` a second time: the tenant's `allow_skew`, `schedule_offset` and
  `frequency_scheduling` apply as deploy applies them, and an `advanced` key wins as it does in Splunk. Every
  schedule is a `Cron` in UTC, a frequency's included (`45m` is `*/45 * * * *`, 48 runs a day); its minute and hour
  come from the rule's UUID, or are modelled as 00:00 under `frequency_scheduling = "current"`, and `unverified`
  says so. `advanced` index-time bounds, and a search turned off, are `Unsupported::Kind`. `bin_width` finds the
  widest bins a cron's reads are aligned to (`cron_bin`), so a fold still counts in bins and not in rows.
  A snap with nothing before it is an offset of zero (`@m` is `-0m@m`) and an offset with no count counts one
  (`-h` is `-1h`), as Splunk reads them. A range that starts at a boundary (`@d` to `now`), a time modifier with no
  fixed length (`-1mon`), an absolute time, `number of hosts` and `drops by` /
  `rises by` are `Unsupported::Kind`.
  A `Real Time` search (or an `rt` earliest time) has no runs, so its unit is per event whatever `trigger.type` says: the simulator walks a streaming rule only per event, and a per-run or per-result unit counted no alert at all. `trigger.throttling` is applied to it; a trigger condition is not (it counts results in a rolling window), and `unverified` says so.
  An unset `trigger.type` is one notable per run that returns a result, like `once` (specs/backtest.md 1.10): a deploy sets no `alert.digest_mode`, so Splunk's default of 1 applies; the plan no longer lists it as unverified. Any other type is one per result.
- **Elastic.** `elastic_seconds` for `interval`, `lookback` and `suppression.duration`; the window is
  `interval + lookback`, as deploy sends `from`. Documents deduplicate by document except an ES|QL query
  without `METADATA _id`, read on the syntax tree (`opentide_esql::requests_document_id`, #4688). `machine_learning` is `Unsupported` (04c's `extract/unsupported.rs` says so before this
  file reads the block) until the Elastic backtester (11b) settles what the vendor's engine replays (RFC 0023 A.13).

**Fixtures.** `crates/opentide-compile/tests/fixtures/backtest/extract/<platform>/<case>.yaml` with the expected
`<case>.json` beside it; the header comment names a vendor source (a URL from RFC 0023's references) and the
behaviour. `tests/backtest_extract_a.rs` runs every file as a case and refuses a header with no URL source or an
expected file with no case. `BACKTEST_BLESS=1` rewrites expected files for the reviewer to read in the diff.
The URLs are the RFC's references; the cases were not re-verified against the live pages in this issue.

## 04c. Schedule and alert model: Datadog, SentinelOne, Carbon Black; what is unsupported

Issue [#3639](https://github.com/opentidehq/opentide/issues/3639) fills `extract/{datadog,sentinel_one,carbon_black}.rs`
and `extract/unsupported.rs`, and `extract::extract` calls `unsupported::kind(platform, block)` before it
dispatches, so what no backtest replays is decided in one place and no platform's file reads it again. HarfangLab,
Sysdig and Bitdefender stay `Unsupported::Platform` in their files.

**Why a rule is `unsupported`.** The text of a reason is its stable name: `--plan` and `--json` print it, and
`backtest_extract_c` holds each string against this table, so rewording one is a change here.

| Platform and kind | Reason |
|---|---|
| Elastic `type: machine_learning` | an Elastic machine_learning rule depends on an anomaly job's state, which only the vendor's engine replays (RFC 0023 A.13) |
| Splunk finding-based (risk) detection | a Splunk finding-based (risk) detection is built on other rules' alerts, which a backtest does not replay (specs/backtest.md, Scope) |
| Splunk search that may read the risk index through a macro or a value the tree cannot resolve | splunk_risk_unresolved: a Splunk search may read the risk index through a macro or a value that cannot be resolved offline, so it is not backtested (specs/backtest.md, Scope) |
| Datadog `queries[].from: signals` | a Datadog rule with a from: signals query is built on other rules' signals, which a backtest does not replay (specs/backtest.md, Scope) |
| Datadog `detection.method: third_party` | a Datadog third_party rule is built on another product's findings, which a backtest does not replay (specs/backtest.md, Scope) |
| Datadog `detection.method: anomaly` | a Datadog anomaly rule depends on a learned baseline, which only the vendor's engine replays (RFC 0023 A.13) |
| Datadog `detection.method: impossible_travel` | a Datadog impossible_travel rule depends on a learned baseline, which only the vendor's engine replays (RFC 0023 A.13) |
| SentinelOne correlation, sub-queries with different `matches_required` | a SentinelOne correlation whose sub-queries need different matches_required is not backtested: the alert model holds one count |
| HarfangLab, Sysdig, Bitdefender | `<platform> has no backtest` (`Unsupported::Platform`) |

Each has a near miss that is replayed: a Datadog `logs`, `audit` or `events` query (only `signals` is not),
`threshold`, `new_value` and `sequence` (the model's `SOURCES` is walked by a test), an Elastic `query` rule, a
Splunk search of `index=risky`, and a rule that only raises risk (`actions.risk`); equal SentinelOne counts.

**A Splunk risk detection is recognised on the SPL syntax tree** (`opentide_spl::syntax_tree`; the block has no
field that says it is finding-based, so the search is what is read, #3716). A literal `risk` as the value of
`index` (`index=risk`, `index = "risk"`, `index IN (main, risk)`, `| metadata index=risk`) and the data model
`Risk` (`| tstats ... from datamodel=Risk.All_Risk`, `| from datamodel:Risk.All_Risk`,
`| from datamodel = Risk.All_Risk`, `| datamodel Risk ...`) are `SPLUNK_RISK`. So is any glob, quoted or not, that
matches `risk` and has at least one literal character in it: `risk*`, `ri*k`, `ri?k`, `?isk`, `*isk`, `ri*`, `r*`.
The price is an over-refusal on purpose: `index=r*` meant for `router` is refused, because the other side of the
choice is replaying a risk read. `risky`, `riskless`, `risk-archive`, `risk?` and `ma*` are other indexes and are
replayed. A number is a literal name too (`index=123`, an index of digits only). A string or a comment that says
`index=risk` is not a read.

Where the tree cannot resolve what is read, the safe side is `splunk_risk_unresolved`: a macro whose name has `risk`
in it, an `index` or `datamodel` that is not a literal (a `$token$`, a macro such as
``| tstats ... from datamodel=`my_dm` `` or the quoted ``datamodel="`m`"``, an `eval`), a subsearch that returns the
field `index`, and a search that does not parse, which is read as text (so a string or a comment can match there).
A glob with no literal character (`*`, `????`) matches every index, so it is `splunk_risk_unresolved` only when the
search also reads risk events: a field whose last dotted segment is `risk_object`, `risk_score`, `risk_message` or
`risk_object_type`, or whose name ends in `risk_score` (`All_Risk.risk_score`, `calculated_risk_score`), or a
`sourcetype` given as a glob with a literal character or in an `IN` list that matches `stash` (`stash*`,
`IN (stash)`). A plain `index=*` rule is replayed: a known hole.

Holes that remain, replayed and counted: a macro with no `risk` in its name that expands to the risk index, a
subsearch that returns an index by another name (`rename`, `return`), an index reached through a lookup, an
`index=*` rule with no risk-event field, and a search that names the risk index only inside a string handed to
`map` (``| map search="search index=risk"``): the Splunk backtester's writing guard refuses `map` at replay, so
that search is never run.

**The learned methods.** A Datadog `anomaly` or `impossible_travel` rule, and an Elastic `machine_learning` rule, are
`native` only where the vendor's engine replays them (Datadog's historical job, 11j; Elastic's rule preview, 11b
and #3650). `Extracted` has no field for that and gets none: `extract` answers `unsupported`, and
`unsupported::native_candidate(platform, block)` names exactly these rules (it shares its predicate with
`unsupported::kind`), so a planner that can go native calls it and otherwise reports the same reason.

**What each platform reads.**

- **Datadog.** Windows through `window_seconds`, the model's list (`0`, `1m` to `1d`), and the defaults `5m`, `1h`
  and `1d`. A real-time rule is the model's *sliding* window taken as consecutive windows of that length
  (`Interval { every: window, lookback: window }`, said in `unverified`); window `0` and `new_value` are
  streaming. Under a threshold window of `0` the model requires `keep_alive` and `max_duration` to be `0`, and an
  unset one is `0`. A scheduled rule is `Schedule::Recurrence` over `detection.window`, which must not be `0` (a
  run would read `[t, t)`: unsupported); its `rrule` is checked by the model's `rrule_problem`, its zone by
  `timezone_ok`, and a zone other than UTC is read on its own clock ([04e](#04e-zones)). `start` is a time on that
  clock and an error is a reason, not a dropped start. Retention is `None`: A.6 gives 12 to 15 months, and 11i owns it with the historical job.
- **Datadog, where a condition is evaluated.** A `Trigger` means the simulator applies the condition to each
  window's raw row count: it is emitted only for one case whose condition is one whole-number comparison of a
  plain count (the compared query sets none of `sum`, `max`, `count_distinct`), and never for a `sequence`.
  Every other condition (several cases, a compound or two-query condition, a measure) has no `Trigger` and is
  evaluated by the backtester (11i) on the aggregates before it returns rows, so nothing is applied twice;
  `unverified` says which.
- **Datadog, the signal.** Every rule dedups by `OpenSignal { keep_alive, max_duration }`. Open signals are
  keyed on `AlertModel.group_by` (05b), which is also what the trigger counts per group: `signal.group_by`, when
  set, is the model's `group_by` (said when it is coarser than the queries'); when it is not set, Datadog's default
  is no signal grouping, but the model keeps the queries' `group_by`, which opens a signal for each group and so can
  only count more signals: said in `unverified`, not hidden. `downgrade_non_production` is never read.
- **Datadog, a `sequence`.** The steps are the `Correlation`'s labels, in order, `ordered`, `matches_required: 1`:
  right only because the backtester (11i) evaluates each `steps[].condition` over the step's own window and returns
  the step matches (the per-step thresholds are in no model field). The step windows do not become the single
  `within`: it is the sum of `steps[1..].within` (each required, as deploy requires it), which can only be longer
  than any one chain needs, so it can only count more sequences. The lookback is the longest step `window`.
- **SentinelOne.** Streaming on the event clock. `Single Event` is one alert per event; `Correlation` is a
  `Correlation` over `sub_queries` (labels `sub_query_<n>`), `time_window` and `match_in_order`, keyed on its
  `entity` (`model.group_by`, which `correlate` keys on, so hosts A and B never correlate together). Sub-queries
  with different `matches_required` are unsupported: the largest under-counts one that needs fewer, the smallest
  over-counts one that needs more. Spans go through `bounded`. `cool_off` is read from the block's own `cool_off` key,
  never from the console's `coolOffSettings` (opentide#3599), `""` and `null` are none, and it is
  per entity for a `Correlation`. For a `Single Event` it is modelled for the whole rule, which is the direction of
  the error if the vendor's cool-off is per endpoint: a multi-host rule is then under-counted. RFC A.7 does not say
  which, so it stays whole-rule and says so in `unverified`, which `--plan` prints.
- **Carbon Black.** Streaming on the event clock, `Dedup::ByColumns(["threat_id"])` (unverified, RFC question 14),
  30 days of events. The watchlist named in `--plan` is the block's, else the tenant's `setup.watchlist`, read by
  the function deploy uses (`carbon_black::watchlist`). The rolling hour has no place in the model and is said.

## 04b. Schedule and alert model: CrowdStrike, Graylog, Exabeam, Google SecOps

Issue [#3638](https://github.com/opentidehq/opentide/issues/3638) fills `extract/{crowdstrike,graylog,exabeam,google_secops}.rs`.
`Extracted` and `Schedule` are unchanged: CrowdStrike's span is `Interval.active`, Exabeam's recurrences are
`Interval.mask`. Like 04a, each reads the block as `rule_for_tenant` yields it. A span past 9,223,372,036,854,775
seconds (Graylog's `MAX_DURATION_SECONDS`, which deploy refuses) is `Unsupported::Kind` on all four, never a panic.

**What each platform reads from the tenant's `setup`, and through which function.** Where deploy has a read, extraction
calls the same function, so the two cannot drift:

| Platform | Setting | Shared function |
|---|---|---|
| Graylog | `streams`, the default when a block lists none | `compile::graylog::default_streams` (used by deploy's `stream_aliases`) |
| Exabeam | `test_mode`, the default when a block sets none | `compile::exabeam::setup_test_mode` (used by `tenant_test_mode`) |
| Google SecOps | `alerting`, on unless the strategy is `PREVIEW` | `compile::google_secops::alerting_on` (used by `run_state`); extraction calls it with `RELEASE`, since it is called with the released block |
| CrowdStrike | none | `compile::crowdstrike::fix_datetime` reads `start` and `end` |

**Per platform.**

- **CrowdStrike.** `frequency` and `lookback` through `opentide_core::duration`, event clock, no delay. `start` and `end`
  become an `Active` span; a `start` that is not before the `end` is `Unsupported` (an empty rule would measure 0 alerts
  and pass the gate). `summary` is one outcome per run, `verbose` one per row capped at 50, past it dropped. The
  guardrail (50 outcomes a day, 100 at 24 h or longer) is `verified: false`, and a frequency under 5 m or a lookback over
  168 h is extracted with a line naming the rule's own value.
- **Graylog.** `every` (5 m), `window` (= `every`), or `cron` with `timezone` (UTC) and a required `window`; the cron
  goes through `cron_ok` and the zone through `timezone_ok`. A window longer than `every` hops, and **the hop count is
  `ceil(window / every)`**: the model is `Dedup::None`, so each run raises its own events, and the plan's
  `source_note` says how many runs read a message. A filter is `PerResult` capped at `event_limit` (1 to 1,000, 100
  when unset, past it dropped; 0 or more than 1,000 is `Unsupported`). An aggregation is `PerGroup` or, with no
  `group_by`, `PerRun`; its `condition` is the backtester's to evaluate and is named in `unverified`. `alert: false` is
  `not_counted`.
- **Exabeam.** 4 m over 4 m, `delay` as written (7 m when absent, null or empty; a delay that is not a string, not `m` or
  `h`, or too long is `Unsupported`), event clock. `schedule` recurrences are a `Mask`, one expression each, all UTC.
  Each is read into a typed value and written in one form:

  | `every` | expression |
  |---|---|
  | `day` | `day 08:00Z-17:00Z` (times padded to `HH:MMZ`) |
  | `week` | `week monday,friday 08:00Z-17:00Z` |
  | `month` | `month 1,15,last 08:00Z-17:00Z` (`last` for `last_day: true`) |
  | `days` | `days monday-friday 08:00Z-17:00Z` |

  A time the model's pattern refuses (`recurrence_time_ok`), a `week` or `month` with no days, a day that is not a
  weekday name or a whole number from 1 to 31, and a missing key are `Unsupported` with the path. The end's
  inclusiveness and an overnight span (`from` later than `to`) are `unverified`. Only `count more_than N` is modelled,
  on a rule with one sequence: a `Correlation` of N + 1 matches within the threshold's `within`, `PerGroup` with a
  `group_by`, else `PerRun`. Any other threshold, and any threshold beside a correlation, is `Unsupported`: a
  per-group alert without its condition over-counts, which fails a pull request for alerts never raised. Two or more
  sequences are an ordered `Correlation` over `correlation.within`. `outcome = none` and `test_mode` are `not_counted`.
  The guardrail is `verified: false`.
- **Google SecOps.** Each `run_frequency` and what it records: `LIVE` streaming; `LIVE_CUSTOMIZABLE` streaming delayed
  by `late_arriving_data_adjustment`; `HOURLY_CUSTOMIZABLE` every hour over `match.window`, delayed likewise (a window
  under an hour names the gap); `DAILY` every 24 h. The late-data and enrichment settings are read and noted for the two
  customizable frequencies only. Unset follows the rule's shape and says it is unverified. `alerting` off is
  `not_counted`. The 10,000-a-day guardrail is verified, as the RFC states it. A retrohunt is never named.

**Fixtures.** Same layout and rules as 04a, run by `tests/backtest_extract_b.rs`; every `# Source:` host is the vendor's
and every fixture that does not extract has its exact reason pinned in `the_unsupported_fixtures_say_exactly_why`.

## 11c. The Splunk backtester

Issue [#3651](https://github.com/opentidehq/opentide/issues/3651) fills `crates/opentide-connectors/src/backtest/splunk.rs`.
A run is a search job (`POST search/jobs`, polled, then its results in pages of 10,000) with the span as `earliest_time` and
`latest_time` and its end as `now`; the rule's text is sent as it is (`Rebase::JobParameter`) with stages appended
(`eval opentide_at`, then `table` or `bin` and `stats`), and the whole is parsed again on the syntax tree and must end in
exactly those stages. A text that does not parse, or has a command that writes (`outputlookup`, `collect`, `sendalert`,
`delete`, ...), is refused and nothing is sent. A macro is expanded through the tenant's read-only parser (`POST search/v2/parser` with `parse_only`, as the live check calls it; a tenant without the v2 route is asked `GET search/parser`, which Splunk 10.6 answers HTTP 405) (up to 8 levels) and the expansion is checked the same way; a parser that fails, or a macro left after 8 levels, refuses the text.

- **Never a smaller count with no flag.** A finalized job (`isFinalized`, after `max_time`), a gateway `504`, the request's
  timeout and 500,000 rows are `truncated`; a `WARN`, `ERROR` or `FATAL` message (by its type, never its text) is
  `partial`; a failed or cancelled job is an error; fewer rows than the job's `resultCount`, or more than 500,000, are `truncated` (exactly 500,000 is complete). A `401` or `403` is a refused credential (`unreachable`). A cut creation of a job is never sent again. A row with no `_time` is read at a literal, the last second of the span, never `now()`.
- **Retention.** Per index, `| rest /services/data/indexes` (`SplunkBacktest::retention_by_index`). The role needs `rest_properties_get` and `dispatch_rest_to_indexers`: without the second, Splunk restricts `rest` to the local instance and adds a `WARN`, which reads as `partial`, so the retention is unknown for the run and nothing is clipped ([the role](../usage/concepts/alert-budgets.md#splunks-read-only-role)).
  `retention(cx, sources)` answers `SplunkBacktest::retention_for(sources)` ([#3709](https://github.com/opentidehq/opentide/issues/3709)).
  It narrows only when it knows every index the rule reads, and then answers the shortest `frozenTimePeriodInSecs`
  over exactly those, so a rule that reads only a long-retention index is not `clipped` by a short one. Only `index=`
  values narrow it (`SourceFilter.retention`; a `sourcetype` or `source` is no index). An exact name matches a listed,
  enabled index, whatever its case (an internal one too); a pattern (`win*`) matches the enabled non-internal indexes
  it fits. Everything else answers the shortest over every enabled non-internal index, as before, which never counts
  a day without data as quiet: a rule with no `index=` or only a sourcetype, a pattern that matches nothing, an index
  that is disabled, unlisted or has no stated period, or any one of those among several. The executor and the command
  feed it the indexes of the plan's source counts (`exec::retention_sources`; empty when any query of the plan
  names none). `retention_reads_sources()` is `true`, so the command asks once per set of sources, sorted (every
  other platform ignores `sources`, and it asks once per tenant).
- **Pace.** Two jobs at a time (below the smallest role quota, `srchJobsQuota` 3) and 120 requests a minute, each resend
  through the pacer; Splunk states no rate.
- **Unverified**, until a recorded answer exists (the fixtures are synthetic, the capability stays `no`): the v1 endpoints on
  every version, `isFinalized` after `max_time`, the type codes of `messages`, `now` as a job parameter, and `max_count` above
  a tenant's `maxresultrows`.


## 11f. The Graylog backtester

Issue [#3654](https://github.com/opentidehq/opentide/issues/3654) fills `crates/opentide-connectors/src/backtest/graylog.rs`;
its stand-in tests are `tests/backtest_graylog.rs`, its fixtures `tests/fixtures/backtest/graylog/` (all `synthetic`; the
flip to `Available` rests on them, and tenant calibration is the maintainer's, after release).

- **Rows** are `POST /api/search/messages`, sorted by `gl2_message_id` (a total order, so `from` offsets never skip or repeat messages of one millisecond; rows are put in time order after), `Caps::page` (1,000) at a time with `from`/`size`, until an empty page (a short page is not proof of the last: the answer has no total). A message missing a `group_by` field is dropped, as Graylog's own aggregation does. OpenSearch
  answers at most `result_window` (10,000) rows of one query, so a window whose pages fill it is split at its middle and
  each half read, down to a millisecond (kept, `truncated`). More than `MAX_ROWS` (500,000) is `truncated`.
- **Bins and source counts** are `POST /api/search/aggregate` with a `count` metric and the rule's `group_by` as
  groupings (limit 10,000; a grouping that reaches it is `truncated`). One request goes per bin of the rule's `every`,
  at most `MAX_BINS` (1,500) a call and `max_rows` bins (`truncated` past it), so `Limits.max_span` is one day: the cost of a call is `span / bin` requests, which
  the planner's `max_queries_per_rule` does not see. The count is read from the `count()` schema column by name.
  A count with no `group_by` field is grouped by `timestamp` in `timeunit` buckets (the endpoint refuses an empty grouping).
  Graylog 6.3.5 refuses `timeunit` (HTTP 400, "Unable to map property timeunit": its groupings are `field` and `limit`;
  #4020), so the backtester reads that 400 once per tenant (no `GET /api/system`, which needs `system:read`) and asks
  such a tenant the search API the endpoint is built on: `POST /api/views/search/sync` with one pivot, a `count()` series
  and, for bins, a `time` row grouping of the same unit. It stores no search, a token that may search the streams may run
  it, and `tests/backtest_read_only.rs` allows the file the `api/views` it names (`ALLOWED_WRITES`).
- **Half-open windows.** Graylog's absolute range includes `to`, so a request's `to` is `end` less 1 ms and rows are
  clamped to `[start, end)` besides.
- **No query edits.** Graylog's time range is the request's, so a Lucene query is sent as written and is not rebased;
  there is no syntax-tree edit to make. A query Graylog cannot parse is its `400`, `Refused`.
- **Streams** are the request's `scope` (the aliases the block names; #3719) through `resolve_streams`, else the tenant's
  default, as deploy falls back; a source count with no `scope` uses its filter's `sources`. `stream_categories` are not read.
- **Failures.** 401/403 `Authentication`; 408/429/502/503 resent through the pacer after `Retry-After`, then
  `Inconclusive`; 504 or no answer in the client's wait (`Limits.request_timeout`, 90 s, which `backtest_connection` applies to the tenant's read timeout; no request sets a timeout of its own) is never resent: `truncated` when
  rows were read, else `Inconclusive` (never `unreachable`). An answer with a non-empty `errors` is `partial`. Unset
  credentials are `MissingCredential`. Texts are fixed: the vendor's words never reach a result.
- **Pacing.** A process-wide `Pacer` (120 a minute per tenant) takes every send, a retry included; the transport never
  resends these `POST`s (they are `read_only`, never `idempotent`).
- **Read-only list** is by endpoint: event definitions (`events/definitions`, `/execute`), notifications, streams,
  views (but for the synchronous search above), and the verbs `PUT`, `DELETE`, `PATCH`.
- **Least privilege:** a token that may search the streams; no write permission on definitions, notifications or streams.

## 11g. The rule's own sources: `scope` (#3719)

A rule can name where it reads in its block (Elastic's `index` or `data_view_id`, Graylog's `streams`), not in its query.
`Extracted.scope` holds what the block names as deploy sends it, empty when it names none; the planner copies it to
`RowsRequest`, `BinsRequest` and `SourceRequest`; the Elastic and Graylog backtesters read it when it is not empty and the
tenant's default otherwise. Every other platform names its sources in the query text and ignores it.

- **Elastic.** ES|QL has none (its `FROM`). Deploy sends the data view and leaves `index` out when a block has both, so
  the view wins: its scope is the marker `#data_view:<id>` (`DATA_VIEW_SCOPE_PREFIX`; `#` is not valid in an index name).
  The native preview ignores the marker and runs the rule as deployed. A replay resolves it before any search:
  `Backtester::scope` (a defaulted trait method; the executor calls it once per execution that is not native, through the
  same pace, deadline and cancellation as a search, and sends the requests with what it returns). Elastic reads the view
  with the `GET` `validate --live` sends and replays over its `title` (the index pattern) only when the view defines no
  `runtimeFieldMap`, **unverified for exotic views** (an alias, a cross-cluster pattern). Any other outcome is
  `ExecError::Unsupported(UnsupportedScope)` with a fixed word (`data_view_runtime_fields`, `data_view_unreadable`),
  decided before a search is sent, for a view that defines runtime fields, that Kibana refuses to this credential (403) or
  does not have (404), or that does not read as a view: the result is `unsupported`, never `unreachable`, because a
  read-only credential, which the spec recommends, may be refused the view. The read is **sent once** (`data_view_once`: the
  transport does not resend it, because a resend would not pass the executor's pacer) and its other outcomes are mapped as a
  search's are: a `401` is the credential (`unreachable`, `credentials`); a `429` is the quota and a gateway answer or no
  answer in time a timeout, each an `incomplete` result with nothing searched; any other server error is the tenant's
  (`unreachable`, with its status): it is transient, not a fact about the rule, so only the definite answers above are
  `unsupported`. An unset credential, an unreachable tenant and a cancelled run are the tenant's. The
  resolution is read once per execution and its self-check fallback reuses it (one `GET`, not one per chunk or per
  fallback); a later execution of another rule on the same view reads it again.
  The one place that reads the marker is `resolve_scope`, beside a guard in `indices()` that refuses an unresolved marker.
- **Graylog.** The block's `streams`, as deploy sends them; the tenant's `streams` when it names none. Aliases are resolved
  through the tenant's `stream_ids` table **only**, as deploy does: a raw 24-hex id is refused (`graylog_alias_unknown`).
  A rule with `stream_categories` is `Unsupported` at extraction: the deployed definition searches every stream of each
  category, and the search API is not recorded to take them, so the replay would read the listed streams or, with none,
  every stream.
- **Data presence.** The planner asks for the count of a block's scope, a data view's resolved indices and the tenant's
  default (`SourceOrigin::{Scope, TenantDefault}`, below). A native data-view plan asks for none, because it resolves nothing.
- **Tests.** `crates/opentide-compile/tests/backtest_scope.rs` (extraction agrees with the compiler's body and
  `stream_aliases`), the extraction unit tests and fixtures, the planner's scope test, the executor tests of `scope`
  (`backtest_exec.rs`), and `backtest_elastic.rs`/`backtest_graylog.rs` (a block-named index or stream is the one queried; each
  data-view outcome, through the executor).

## 04d. Enumerating a schedule's runs

Issue [#3750](https://github.com/opentidehq/opentide/issues/3750) fills `Schedule::runs` (`crates/opentide-compile/src/backtest/schedule.rs`
and `schedule/`). It returns the runs whose time is in the window's `[from, to)`, in order, each with its read span
`[t - delay - lookback, t - delay)`. No time zone database and no new crate: dates are integer arithmetic (`civil.rs`).

| Schedule | Run times |
|---|---|
| `Interval` | `anchor + k * every` for every integer `k`: an anchor moves the runs by its remainder over `every` (an anchor of `every` is zero). `active` keeps `[from, to)` of it; `mask` keeps the runs a recurrence names |
| `Cron`, 5 fields (Splunk) | Vixie: both day fields restricted is *either* (a field starting with `*`, a step on it included, makes it *both*); `0` and `7` are Sunday; a step restarts each hour (`*/7` is `:56` then `:00`) |
| `Cron`, 6 or 7 fields (Graylog) | Quartz: seconds, `?`, `L`, `L-n`, `nL`, `n#k`, a year; Sunday is 1; both day fields set must both match |
| `Recurrence` (Datadog) | `FREQ` `SECONDLY` to `WEEKLY` with `INTERVAL`, `UNTIL`, `WKST`, `BYSECOND`, `BYMINUTE`, `BYHOUR`, `BYDAY`, from `start`, else from the anchor (**unverified**) |
| `Streaming` | no runs: an empty list, not an error |

Exabeam's mask (`day`, `week`, `month`, `days` over `HH:MMZ-HH:MMZ`): the end is exclusive (**unverified**, as `Extracted::unverified`
says) and an overnight span (`from` later than `to`) runs to midnight and from midnight on the day after, its days naming the day it
starts (also **unverified**). The anchor moves nothing for a cron expression, which names its times.

**Not modelled, each named** (`NotModelled`, never a guess): an interval of zero, a time zone the database does not have, an expression
or rule it cannot read, a Quartz `W`, a recurrence rule with `COUNT`, `BYMONTH`, `BYMONTHDAY`, `BYYEARDAY`, `BYWEEKNO`, `BYSETPOS` or an
ordinal `BYDAY`, `MONTHLY` and `YEARLY`, and more than 1,000,000 runs. A 1-minute interval over 90 days is 129,600 runs.
The command reports each as the rule being `unsupported` at `info` (exit 0 when nothing else fails), with the part's own words as the
cause and nothing sent to the tenant, backtest 1.7's "no backtest for the platform, the rule's type, or its schedule"; never `unreachable`,
which is for a tenant that cannot be reached and fails the gate. (The SDK's `plan` still raises `not_modelled` for a part that is not
filled in yet and `operation_unsupported` for a refusal.)

## 04e. Zones

Issue [#3710](https://github.com/opentidehq/opentide/issues/3710). `Schedule::runs` lists a cron expression, a recurrence rule or a mask on
the clock of its zone (`schedule/zone.rs`); the refusal of a Datadog rule in a zone other than UTC is gone (a fixture,
`datadog/scheduled_rrule_in_another_zone`, still holds it: it now extracts, with the clock's note).

- **The database.** The IANA data of the `jiff-tzdb` crate, embedded, read with `jiff_tzdb::get` and parsed by
  `TimeZone::tzif`, never from the host: `jiff`'s own lookup reads `/usr/share/zoneinfo` first whenever it exists, and another
  crate of the workspace (`gix-date`) turns its defaults on, so a run would depend on the machine. `jiff-tzdb` was already a package
  of `Cargo.lock` (a dependency of `jiff`); this adds the dependency edge from `opentide-compile`, no new package. Cost on a
  minimal stripped LTO release binary on Linux and macOS: 304,784 bytes (298 KiB, 572,624 to 877,408); about nothing on Windows, where
  `gix-date` already links it through `jiff`'s defaults, and none in `opentide-wasm`. A test checks that every one of the
  598 names the models accept (`data/catalogs/tz/zones.txt`) is in it.
- **Skipped and repeated local times** (backtest 1.5 to 1.7, opentidehq/specifications#190, #191 and the 1.7 clarification of `2/24` and the `INTERVAL` refusal). One principle: a schedule that
  fires several times a day never loses a run to a clock change. **Several times a day** is a cron hour field that is `*`, has a step
  that selects more than one hour (`*/2`, `0/2`, `0-23/2`; `2/24` selects one, so it is fixed) or selects all 24 hours (`0-23`, a full list), and
  `FREQ=HOURLY`, `MINUTELY`, `SECONDLY` without `BYHOUR`: it runs at every real instant whose local time matches, a repeated time at
  both instants, a skipped time never. A **fixed local hour** (any other cron hour, such as `2`, `1-3` or `0,12`; `BYHOUR` on any
  frequency) runs once: a skipped time later by the length of the gap (an hour in most zones, 30 minutes at `Australia/Lord_Howe`, 2
  hours at `Antarctica/Troll`), a repeated time at its first occurrence. An `HOURLY` rule with `INTERVAL=1` is read hour by hour on the zone's clock, as cron is (its
  minute and second are the rule's, or the start's: RFC 5545 has `BYMINUTE` and `BYSECOND` default from `DTSTART`, and `MINUTELY` takes only
  its second), so a half-hour change keeps its minute; a `MINUTELY` or `SECONDLY` rule steps in elapsed time and reads a gap's nominal
  times for a `BYHOUR`. **`INTERVAL` over 1** (`HOURLY`, `MINUTELY`, `SECONDLY`, with or without `BYHOUR`) steps in elapsed time where RFC 5545 steps on the local
  clock, and the two differ after any change of the clock, so it is not modelled whenever the zone changes its offset anywhere from the
  start to the window's end, gap or fold: the refusal names the schedule, the zone and the first change, and is `unsupported` for the rule (`NotModelled::refusal`, `PlanRuleError::Unsupported`, `operation_unsupported` in the SDK, as every planning `NotModelled` is in the command). In UTC, or in a window with no change since
  the start, it runs; the search begins a day before the start, since a start the clock skips resolves to after its change. A run whose time on the clock is before the start's own is not in the series (RFC 5545 reads `DTSTART` on the clock), so a start inside a fold or just after a gap keeps none of the earlier local times. The fixed-hour rule is `jiff`'s `compatible` and RFC 5545's for a
  `DTSTART`. **Unverified**: no vendor states any of it (Splunk, Graylog's Quartz, Datadog), and RFC 5545 section 3.3.10 would drop a
  recurrence instance in the gap. The plan says so (Datadog and Graylog add a note when the zone is not UTC). A Datadog `start` is a
  civil time (`schedule.start`, no offset) and keeps its time of day: one inside a gap does not move the later runs.
- **Elapsed or local.** `HOURLY`, `MINUTELY` and `SECONDLY` rules step in elapsed time (the repeated hour is walked twice, each pass at its
  own instants) and read `BYHOUR` and `BYDAY` on the zone's clock; `DAILY` and `WEEKLY` step in calendar days and weeks on the zone's clock.
  A cron expression and a mask read the zone's clock. Splunk's cron (the search head's zone, **unverified**) and Exabeam's mask stay UTC.

## 05c. Whole or a lower bound

Issue [#4805](https://github.com/opentidehq/opentide/issues/4805). A backtester that reads its answer in parts (the chunks of a span, the
pages of a chunk, a rule's sources) joins what each part says of itself with `extent::Parts`, never with flags of its own.
`Parts::new(n)` knows how many parts are to be read, so a loop that stops early is `truncated` by itself: only what a part says of itself is
the caller's to pass on. The join is proved ([`proofs.md`](proofs.md), `backtest::extent`).
