---
title: Backtest a rule
description: Count the alerts a rule would have raised on a tenant's own data, from your own code.
---

# Backtest a rule

A backtest says how many alerts a rule would have raised over the last days on a tenant's data, and whether that fits an [alert budget](../usage/concepts/alert-budgets.md). It works like [`opentide backtest`](../cli/backtest.md), and writes nothing on the tenant. You get counts, never rows.

| Call | Needs | Returns |
|------|-------|---------|
| `opentide.backtest.plan(rule, platform)` | No tenant, credential or network | How the rule would be measured |
| `await Connection.backtest(rule)` | An open [`Connection`](./workspace.md#tenant-operations) | Status and alert counts |

`rule` is a rule document: YAML text, a `pathlib.Path`, or a mapping. A `str` is never read as a path.

## Plan a rule

```python
from opentide.backtest import plan

planned = plan(open("rule.yaml").read(), "sentinel_one", window="14d")
print(planned.plan, planned.fidelity, planned.window.days, planned.queries)
# estimate estimated 14 1
```

| `planned.plan` | How the rule is measured |
|----------------|--------------------------|
| `native` | The vendor replays the rule |
| `folded` | One query, and opentide assigns rows to runs |
| `per_run` | One query per run |
| `estimate` | One search, grouped on your side (a streaming rule) |

`planned.fidelity` is `native`, `replayed` or `estimated`. `notes` and `warnings` explain it, and `planned.document` holds everything.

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

### Options

| Option | What it does |
|--------|--------------|
| `window` | Whole days, `"14d"` or `14` (1 to 90). Default `14d` |
| `from_date`, `to_date` | Explicit dates instead of `window` |
| `max_queries_per_rule` | Above it, runs are sampled. Default 200 |
| `phases` | Replays an aggregating rule at that many anchors. Default 1 |
| `timeout` | Seconds. What has not finished is `incomplete` with `timed_out` |
| `budget_daily_mean`, `budget_daily_peak` | The budget, both or neither. Otherwise 5 and 25 |
| `compiled` | The rule as a deploy sends it, so the platform can replay it itself |
| `now` | An RFC 3339 instant instead of the clock, for tests |

The window ends at the last UTC midnight that is at least an hour old. A bad value raises `usage_invalid_value` before anything is sent.

The SDK never reads `backtest.toml`. To apply a rule's budget, pass it yourself.

### The result

`result.status` is the first of these that applies: `skipped`, `unreachable`, `unsupported`, `would_deactivate`, `excepted`, `grandfathered`, `over`, `incomplete`, `no_data` or `within`.

| Field | Content |
|-------|---------|
| `status`, `level` | The verdict, and how serious it is: `off`, `info`, `warning` or `error` |
| `lower_bound` | Why a count may be too low: `truncated`, `aborted`, `partial`, `timed_out`, `quota_exhausted` |
| `notes` | What else to know, such as `clipped`, `sampled`, `streaming` or `self_check_mismatch` |
| `document` | The command's `data.results[]` entry, whole |

With a `lower_bound`, the status is `incomplete` while within budget, and `over` once it is over. A tenant that answers only part of the way gives a result, not an exception.

## Credentials

A workspace tenant uses its `[tenants.backtest]` credentials when it has them. They replace the `setup` credentials for backtests only, so CI can hold a read-only one.

<Callout type="warn">
A `[tenants.backtest]` credential is not assumed to be read-only. With `compiled`, Elastic's rule preview is tried with it, and a Datadog job (with `native_jobs`) needs one that can write.
</Callout>

- An unset variable in that table raises `credential_unset`, naming it.
- A tenant with a table opens without the `setup` secret. Only `query` and `deploy` then need it.
- A tenant built in code uses the credentials you give it. `TenantConfig(..., backtest={...})` adds a table of strings.
- Set Datadog's `native_jobs` with `TenantConfig(..., native_jobs=True)` (Rust: `with_native_jobs(true)`).
- Workspace `[[modifiers]]` apply to workspace tenants, not to tenants built in code.
- The offline `plan` applies no modifiers, so its queries can differ from those `backtest` sends.

## Elastic rules

Without `compiled`, a Kibana KQL rule has no replay and raises `operation_unsupported`. Take it from a plan:

```python
import json

plan = ws.deploy_plan(uuids=[uuid])
compiled = json.dumps(plan.document["payloads"]["elastic"][0]["api_request"]["payload"])
```

If the tenant refuses the preview (HTTP 403), opentide replays the rule itself, or raises `operation_unsupported` for Kibana KQL and EQL sequences. A 401 raises `authentication_failed`.

## Rules that cannot be planned

| Case | Raises |
|------|--------|
| A rule with no search, such as a Google SecOps detection, without `compiled` | `operation_unsupported` |
| A platform with no backtest | `operation_unsupported` |
| A platform that is not built in, a rule with no block for it, or a bad window | `usage_invalid_value` |
| A part of the backtest not written yet | `not_modelled` |

Other errors use the [usual codes](./workspace.md#codes), such as `tenant_refused` for a rejected query.

## Stop a backtest

Cancel the task, or call `connection.canceller().cancel()`. Searches stop where the platform allows it.

opentide then cleans up before the cancellation lands: a Datadog historical job is cancelled and deleted. A second cancellation skips the cleanup and prints the pending job names to standard error.

### A job left on the tenant

| Outcome | Where the job names are |
|---------|-------------------------|
| The run finished, but a delete was refused | Note `job_may_remain`, and `result.jobs` |
| The run failed or was cancelled | `OpentideError.jobs`, with `job_may_remain` true |

Delete these jobs on the tenant, or they keep running. Job names are never in the result document.

## From Node.js and Rust

In Node.js, `plan` is synchronous and `connection.backtest` returns a promise. Options are camelCase. See the [TypeScript SDK](./typescript.md#backtest-a-rule).

In Rust, enable the `connectors` feature:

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

`BacktestResult::as_json()` is the command's document. `status()`, `level()` and `alerts()` cover what you branch on. The types are `#[non_exhaustive]`.

`Connection::backtest_until(&rule, &options, &BacktestCancel)` cancels one call. Cancel it and await the call, which settles with `interrupted` after cleanup, or `Error::Backtest` if a job may remain.

## Related

- [`opentide backtest`](../cli/backtest.md)
- [Alert budgets](../usage/concepts/alert-budgets.md)
- [Workspace](./workspace.md)
