---
title: opentide backtest
description: Replay a rule over a past window on the tenants it deploys to, count the alerts it would have raised, and report them against its alert budget as a table, JSON, Markdown or SARIF.
---

# opentide backtest

`opentide backtest` is not available yet: the command is hidden and every platform's `backtest` capability is `no` until it ships. This page holds what a report looks like; the command's usage, the budget file and the platforms are added with the command.

## Output

`--format` chooses how a report reads: `table` (the default), `json`, `markdown` or `sarif`. `--output PATH` writes the report to a file and leaves stdout with the command's own result, as [`opentide drift`](./drift.md) does.

A report carries **counts, never rows**. A result says how many alerts a rule raised each day, never which events raised them.

| Format | For | Holds |
|--------|-----|-------|
| `table` | a person at a terminal | one row per result above level `off`, then `--samples` |
| `json` | scripts, the MCP tool and the SDKs | every result, at every level, and `--samples` |
| `markdown` | a pull-request comment or a CI step summary | results at `error`, then `warning`, then `info`; never `--samples` |
| `sarif` | code scanning on the diff | one result on the rule's file for each result at `info` or above; never `--samples` |

### Table

One row per result above level `off`: the rule, the tenant, the status, the mean alerts a day and the busiest day, the budget as `mean / peak`, the base's mean and the fidelity.

```text
rule                          tenant         status   alerts/day  peak  budget  base  fidelity
----------------------------  -------------  -------  ----------  ----  ------  ----  --------
Suspicious LSASS access       sentinel-prod  within          3.4    11  5 / 25   new  replayed
Rare parent of rundll32       sentinel-prod  over          41.2*   97*  5 / 25   3.2  replayed
Brute force against Entra ID  sentinel-prod  no_data         0.0     0  5 / 25   0.0  replayed

* over budget. Reproduce: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod --samples 5
```

- A `*` marks the limit a result breached: the mean, the busiest day, or, for `max_increase`, the base's mean the rule rose from.
- `≥` before a number marks a count that is a lower bound: the result lists a `lower_bound` reason, and more data can only add alerts.
- `new` is a rule with no base on the tenant. A result nothing was measured for (`unsupported`, `unreachable`) has `-` for the numbers, the base and the fidelity.
- A result at level `off` is not a row. A table of nothing above `off` says so in one line.

`--samples N` adds, under the table, the N noisiest grouping keys of each result that has them: the entities that raised the most alerts, the values of the alert model's grouping columns, joined by ` / `.

### JSON

The report is `{window, results, summary}`; each result is the document of [the backtest document](./json-output.md#the-backtest-document). Results at every level are listed, `off` included. `summary` counts every status, zeros included, in the order `within`, `over`, `grandfathered`, `excepted`, `incomplete`, `no_data`, `unsupported`, `unreachable`, `would_deactivate`, `skipped`. Durations are written as in `backtest.toml` (`5m`, `2h`, `1d`) and instants in RFC 3339. The document validates against the `BacktestReport` schema of `opentide --json commands`.

`--samples N` adds a `samples` list to a result, `[{"key": ["host-1", "alice"], "alerts": 212}]`. Without it the key is absent.

### Markdown

The pull-request summary. It starts with the marker `<!-- opentide-backtest -->`, which a pipeline that keeps one comment finds it by, and holds nothing that changes between runs but the data: a re-run writes the same bytes. Per result:

- the limits breached (`daily_mean`, `daily_peak`, `max_increase`), *at least* the number for a lower bound;
- the base's mean and busiest day;
- a sparkline of `daily`, one block (`▁` to `█`) per day, oldest first, each scaled by the busiest day; a window without an alert is a flat run of `▁`;
- the budget, with where each limit came from (`[budget]`, `override <name>`, `exception <name>`, `as breach`);
- the command that reproduces it locally: `opentide backtest --uuid <uuid> --tenant <tenant> --samples 5`;
- for an `over` result, the exception to merge first.

The exception block is filled in from the measurement, with 20% headroom, rounded up, so that it covers what was measured. A sampled result is checked on the upper bound of its 90% interval, so the exception covers that. `daily_peak` is never below `daily_mean`. A rise over the base (`max_increase`) adds a `max_increase` line. `expires` is today plus `[backtest] max_exception_days`; the name, the reason and the owner are `TODO`:

```toml
# Over budget on sentinel-prod. To accept it, merge this into backtest.toml first:
[[exceptions]]
name = "TODO-ticket"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 50                # measured 41.2, plus 20% headroom
daily_peak = 117               # measured 97, plus 20% headroom
reason = "TODO"
owner = "TODO"
expires = 2027-03-13           # today + 90 days
```

Merge it through a pull request that `CODEOWNERS` routes to the budget's owners, then run the rule's check again. A `would_deactivate` result cannot be excepted, and no block is written for it.

### SARIF

SARIF 2.1.0 for code scanning. One result for each result at level `info` or above, on the rule's file, so the breach shows on the diff: `error` is `error`, `warning` is `warning` and `info` is `note`. The rule id is `backtest/<status>`, and for an `over` result the first limit it breached: `backtest/daily_mean`, `backtest/daily_peak` or `backtest/max_increase`. The message names every limit and the counts. Each result carries a fingerprint of the rule, the tenant and the status (not the limit breached), so code scanning follows it from run to run.

### What a report never prints

- **Rows.** A result has counts. The grouping keys of `--samples` are in the table and the JSON only, because a pull-request comment is readable by everyone with access to the repository.
- **Secrets.** Every text a report prints from a rule file, a tenant's data or an error passes through the same masking as the logs: the credentials the run used become `***`. A tenant's name is not masked.
- **Vendor text.** A result that could not be measured names the class of the failure and the variables to set, never what the platform answered.
