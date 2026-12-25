---
title: Backtest a rule
description: Count what a rule would have raised on a tenant's own data with Connection.backtest, and read how it would be measured with opentide.backtest.plan.
---

# Backtest a rule

A backtest says how many alerts a rule would have raised over the last days on a tenant's own data, and whether that fits an alert budget. It is `opentide backtest` as a call: the same measurement, the same result document, counts only, never rows. Nothing is written on the tenant; a backtest searches, previews and tests.

Two calls, both on the Rust core:

| Call | Needs | Returns |
|---|---|---|
| `opentide.backtest.plan(rule, platform)` | nothing: no tenant, credential or network | `BacktestPlan`: which of the four plans measures the rule, over which window, with what it would send |
| `await Connection.backtest(rule)` | an open [`Connection`](./workspace.md#tenant-operations) | `BacktestResult`: the status, the alert counts per day, and why a count may be too low |

A rule is a Tide rule document: YAML text (a `str`, which is never read as a path: a one-line `str` that names a file is refused with a hint), a file (an `os.PathLike` such as `pathlib.Path`), or a mapping (any JSON object is YAML).

## Plan a rule

```python
from opentide.backtest import plan

planned = plan(open("rule.yaml").read(), "sentinel_one", window="14d")
print(planned.plan, planned.fidelity, planned.window.days, planned.queries)
# estimate estimated 14 1
```

`plan` is the command's `--plan`: `native` (the vendor's engine replays the rule), `folded` (one query, the simulator assigns rows to runs), `per_run` (one query per run) or `estimate` (a streaming rule, one search and client-side grouping), the fidelity it is expected to reach (`native`, `replayed`, `estimated`), and the `notes` and `warnings` that explain it. `planned.document` holds the whole document.

A rule that holds no search (a Google SecOps YARA-L detection) is replayed by the platform's own engine or not at all: it needs `compiled`, or `plan` and `backtest` raise `operation_unsupported` rather than plan an empty estimate. A platform without a backtest raises `operation_unsupported`; a platform that is not built in, a rule with no block for it, or an invalid window raises `usage_invalid_value`. A part of the backtest that is not filled in yet raises `not_modelled`, never a made-up plan.

## Measure a rule

```python
import asyncio
from opentide import Connection, TenantConfig

async def main() -> None:
    tenant = TenantConfig("sentinel", "prod", {...})
    connection = Connection.open(tenant)
    result = await connection.backtest(open("rule.yaml").read(), window="14d")
    print(result.status, result.level, result.alerts, result.daily_peak)

asyncio.run(main())
```

The call is async, runs on the Rust core's runtime without the GIL, and is cancellable: cancelling the task (or `connection.canceller().cancel()`) stops the searches where the platform's API allows it. Cancelling does not drop the backtest: it runs the platform's cleanup first (a Datadog historical job it created is cancelled and deleted on the tenant) and the cancellation lands when that is done. A job the cleanup could not delete raises `OpentideError` with `jobs` naming it, in place of `CancelledError`. A second cancellation drops the call mid-cleanup and names the pending jobs on standard error. A run that ends on its own with a delete the tenant refused is a result with the note `job_may_remain`, and `result.jobs` (Rust: `BacktestResult::jobs()`) names the job: the document never does. In Rust, `Connection::backtest_until(&rule, &options, &BacktestCancel)` is the per-call cancel: cancel it and await the call, which settles with `interrupted` after the cleanup (or `Error::Backtest`, naming a job that may remain).

| Option | Meaning |
|---|---|
| `window` | Whole days (`"14d"` or `14`, 1 to 90), ending at the last UTC midnight at least an hour before now. `from_date` and `to_date` (with `window=None`) are the explicit alternative |
| `max_queries_per_rule` | `[backtest]`'s: past it the runs are sampled, and the result is `estimated` with the note `sampled` |
| `timeout` | `[backtest]`'s, in seconds: what has not finished is `incomplete` with `timed_out`, never dropped |
| `budget_daily_mean`, `budget_daily_peak` | The budget the result is graded against, both or neither; the bundled 5 and 25 otherwise |
| `compiled` | The rule as a deploy sends it (JSON text): lets a platform's own engine replay it (Elastic's preview, Google SecOps' test rule). `Workspace.deploy_plan(uuids=[...])` holds it: for Elastic, `json.dumps(plan.document["payloads"]["elastic"][0]["api_request"]["payload"])`. Without it an Elastic rule written in Kibana KQL has no replay and raises `operation_unsupported` |
| `now` | An RFC 3339 instant replacing the clock, for tests against a stand-in tenant: the window ends before it and the retention is counted back from it. On a real tenant, data deleted since that instant counts as quiet days. Microsoft Defender is never asked for data older than 30 days before the real date: the result says `partial` |

The SDK never reads `backtest.toml`: budgets, overrides and exceptions are the command's. A caller that wants a rule's budget passes it. A tenant from a workspace (`Workspace.tenants`) backtests with its `[tenants.backtest]` credentials when it has them: they replace the `setup`'s credential keys for backtests only, so CI can hold a read-only credential, as the command does. A tenant built from raw credentials (`TenantConfig(platform, name, setup)`) uses those; `TenantConfig(..., backtest={...})` gives one a table in code. An unset variable of the table is `credential_unset`, naming it. A tenant that has a table opens without the `setup`'s secret: only a call that needs the `setup`'s credential (`query`, `deploy`) names the unset variable. A `[tenants.backtest]` credential is not assumed to be read-only: Elastic's preview is tried with it when `compiled` is passed, and a tenant that refuses it for privilege (HTTP 403) is replayed, or the call raises `operation_unsupported` where the rule has no replay (Kibana KQL and EQL sequences); a `401` raises `authentication_failed`. Datadog's job needs `native_jobs` and a credential that may write. The workspace's `[[modifiers]]` apply to a workspace tenant's queries, as in the command; a raw tenant has none. The offline `plan` has no tenant, so it applies no modifiers: for a workspace with `[[modifiers]]` its queries can differ from the ones `Connection.backtest` sends. A table given in code (`TenantConfig(..., backtest={...})`) takes strings, so Datadog's `native_jobs` is its own keyword (`TenantConfig(..., native_jobs=True)`; Rust's `TenantConfig::with_native_jobs(true)`); a workspace tenant carries the file's boolean.

`budget_daily_mean` and `budget_daily_peak` are the caller's: the SDK never reads `[budget]` from the workspace for them. The document's `budget.from` still names `[budget]` for a budget the caller passed. `max_queries_per_rule` and `phases` must be at least 1, and the budget finite and not negative, or the call raises `usage_invalid_value` before anything is sent. `rule` may be a path (the document's `rule.path` then names it) or YAML text.

### The result

`result.status` is one of `within`, `over`, `incomplete`, `no_data`, `would_deactivate`, `unreachable`, `unsupported`, `excepted`, `grandfathered` or `skipped`, the first that applies; `result.level` is what that status is under the budget (`off`, `info`, `warning`, `error`). A count that may be too low says so: `lower_bound` lists `truncated`, `aborted`, `partial`, `timed_out` or `quota_exhausted`, and the result is `incomplete` within budget, `over` when it is already over (more data can only add alerts). `notes` say what else a reader should know (`clipped`, `sampled`, `streaming`, `self_check_mismatch`). `result.document` is the command's `data.results[]` entry, whole.

A Datadog run that fails after it created a historical job on the tenant can leave that job running. The error then names it: `OpentideError.jobs` lists the job names and `job_may_remain` is true (Rust: `Error::Backtest`, whose `jobs` are the names and whose `cause` is the failure; its code and message are the failure's own). Delete the job on the tenant, or it runs on. The names are never in a result's document (backtest 1.4): a run that finishes with a job that may remain reports the note `job_may_remain` in the result, and the command also writes the name to standard error.

A tenant that answers part of the way is a result, never an exception. Errors are `OpentideError` with the facade's codes: `authentication_failed`, `tenant_unreachable`, `tenant_refused` (a query the tenant rejected), `interrupted`, `operation_unsupported`, `usage_invalid_value`.

## In Node.js

`plan(rule, platform, options)` is synchronous and `await connection.backtest(rule, options)` resolves to the result's document, in the command's keys and order. The options are camelCase (`fromDate`, `maxQueriesPerRule`, `budgetDailyMean`), and an `AbortSignal` stops one backtest. See [the TypeScript SDK](./typescript.md#backtest-a-rule).

## In Rust

With the `connectors` feature:

```rust
use opentide::backtest::{BacktestOptions, BacktestWindow, Rule};

let rule = Rule::from_yaml(&std::fs::read_to_string("rule.yaml")?)?;
let options = BacktestOptions::default().window(BacktestWindow::Days(14));
let planned = opentide::backtest::plan(&rule, "sentinel_one", &options)?;
println!("{} over {} queries", planned.kind(), planned.queries());
// and, on a connection:
// let result = connection.backtest(&rule, &options).await?;
// println!("{} {}", result.status(), result.alerts());
```

`BacktestResult::as_json()` is the contract (the command's document); `status()`, `level()` and `alerts()` cover what a caller branches on. The types are `#[non_exhaustive]`.
