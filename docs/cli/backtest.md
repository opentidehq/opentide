---
title: opentide backtest
description: Count the alerts your rules would have raised over past data and check them against their alert budget.
---

# opentide backtest

`opentide backtest` replays a rule over a past window and counts the alerts it would have raised. Use it before you merge a rule, to see that it will not flood your queue.

It counts alerts, not query rows, and writes nothing to a tenant unless you [opt into Datadog jobs](../usage/concepts/alert-budgets.md#what-a-backtest-never-does). [Alert budgets and backtesting](../usage/concepts/alert-budgets.md) explains the budget and the statuses.

## Measure a change

```bash
# The rules your branch changed, without contacting any tenant
opentide backtest --changed --plan
# Measure them on your tenants
opentide backtest --changed
# One rule on one tenant
opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod
```

You get one row per rule and tenant:

```text
rule                          tenant         status   alerts/day  peak  budget  base  fidelity
----------------------------  -------------  -------  ----------  ----  ------  ----  --------
Suspicious LSASS access       sentinel-prod  within          3.4    11  5 / 25   new  replayed
Rare parent of rundll32       sentinel-prod  over          41.2*   97*  5 / 25   3.2  replayed
Brute force against Entra ID  sentinel-prod  no_data         0.0     0  5 / 25   0.0  replayed

* over budget. Reproduce: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod --samples 5
```

| In the table | Meaning |
|--------------|---------|
| `budget` | The limit as `mean / peak` |
| `base` | The mean before your change. `new` means the tenant had no such rule |
| `*` | The number that is over a limit |
| `≥` | A lower bound: the real count is at least this |
| `-` | Nothing was measured |

## Options

Name what to measure with exactly one of `--changed`, `--all`, or `--file` and `--uuid`. None, or a mix, exits `2`. `--calibrate` can run without a selector.

| Option | Purpose |
|--------|---------|
| `--changed` | Rules your change touches, against the merge base, as [`validate query --changed`](./validate-query.md) selects them |
| `--all` | Every rule in the catalog |
| `--file`, `--uuid` | This rule. Repeatable and combinable |
| `--platform` | Only this platform. Repeatable |
| `--tenant` | Only this tenant. Repeatable. It never adds a tenant a rule does not reach |
| `--window` | Whole days, `1d` to `90d`. Default: `[backtest] window`, `14d` |
| `--from`, `--to` | The window as two UTC dates (`YYYY-MM-DD`), `--to` excluded, at most 90 days. Not with `--window` |
| `--phases` | Replay at this many evenly spaced anchors and use the highest (default `1`) |
| `--no-base` | Do not measure the version before your change |
| `--as-deployed` | Measure each rule where its current status deploys it |
| `--samples` | Add the 1 to 20 entities that raised the most alerts |
| `--exclusions` | Count [what each exclusion removes](#what-each-exclusion-removes) |
| `--plan` | Show what would be measured, with no tenant, credential or network |
| `--calibrate` | Compare with [real alerts](#calibration) |
| `--format`, `--output` | `table` (default), `json`, `markdown` or `sarif`, and a file to write |

## Which rules and tenants are measured

A rule is measured where its release would deploy it, so a rule still in development counts against the production queue. It is sent with the tenant's [modifiers](../usage/configuration.md#modifiers) applied.

A rule reaches a tenant as in a deploy: the rule's `tenants` list names it, or the list is empty and the tenant is not `manual`. The tenant must also accept the strategy.

| Rule's status strategy or change | Result |
|----------------------------------|--------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | Measured on the tenants its `RELEASE` deploy reaches |
| `INERT` | No result |
| `DISABLEMENT`, `DELETION`, deleted file, dropped block or tenant | `skipped` (`retired`) |
| Nothing it raises is counted, such as Google SecOps with alerting off | `skipped` (`not_counted`) |
| With `--changed`, the tenant would receive the same block and query | `skipped` (`unchanged`) |

Nothing is sent for a `skipped` result. Any change to the query, even one space, counts as a change. A renamed file with the same `metadata.uuid` is the same rule.

## Output

A report holds counts, never rows. It says how many alerts a rule raised each day, never which events raised them.

`--output <file>` writes the report to a file, as [`opentide drift`](./drift.md) does.

| Format | For | Holds |
|--------|-----|-------|
| `table` | Your terminal | Results above level `off`, `--samples`, `--exclusions` |
| `json` | Scripts, MCP and the SDKs | Every result, `--samples`, `--exclusions` |
| `markdown` | A pull request comment | `error`, `warning`, `info` results and `--exclusions` |
| `sarif` | Code scanning | One finding on the rule's file per result at `info` or above |

`markdown` and `sarif` never carry `--samples`, because a comment is readable by everyone with access to the repository. Secrets are masked as `***` in every format. A failed measurement names the kind of failure, never the platform's answer.

<details>
<summary>JSON, Markdown and SARIF in detail</summary>

**JSON** is `{window, results, summary}`; each result is [the backtest document](./json-output.md#the-backtest-document). `summary` counts every status, zeros included. It validates against the `BacktestReport` schema of `opentide --json commands`.

Durations are written as in `backtest.toml` (`5m`, `2h`, `1d`) and times in RFC 3339.

`--samples` adds `samples` to a result, such as `[{"key": ["host-1", "alice"], "alerts": 212}]`. A result with no grouping values has no `samples` key.

**Slow queries** are listed in every format when a run of the rule took longer than [`max_runtime`](./lint.md#configuration) (`[queries]` in `lint.toml`), as [`query_slow_measured`](./diagnostics.md#query_slow_measured). They change neither a result nor the exit code. In JSON they are `lints`, left out when empty. Each has the keys of a [`lint` finding](./lint.md#json-findings), and `tenant`, `run_time_ms` and `max_runtime_ms`. Only Sentinel, Elastic, Splunk, CrowdStrike and Datadog say how long a run took.

**Markdown** starts with `<!-- opentide-backtest -->`, so a pipeline can update one comment. A re-run on the same data writes the same bytes. Each result shows the limits exceeded, the base, a sparkline of the days, the budget and its source, and the command to reproduce it.

**SARIF** is version 2.1.0. Levels are `error`, `warning` and `note` (for `info`). The rule id is `backtest/<status>`, or `backtest/daily_mean`, `backtest/daily_peak` or `backtest/max_increase` for an `over` result. A slow query has the rule id `query_slow_measured`.

</details>

### The exception to merge

For an `over` result, the Markdown report prints an exception with 20% headroom:

```toml
# Over budget on sentinel-prod. To accept it, merge this into backtest.toml first:
[[exceptions]]
name = "TODO-ticket"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
# measured 41.2, plus 20% headroom
daily_mean = 50
# measured 97, plus 20% headroom
daily_peak = 117
reason = "TODO"
owner = "TODO"
# today + 90 days
expires = 2027-03-13
```

Fill in the `TODO`s and merge it through its own pull request, then run the check again. A `would_deactivate` result cannot be excepted.

## Exit codes

| Code | When |
|------|------|
| `0` | No result at level `error` |
| `1` | A result at level `error`: `backtest_over_budget`, or `backtest_unmeasured` when nothing is over budget |
| `2` | A usage error, an invalid `backtest.toml`, a checkout `--changed` cannot read, or a report that cannot be written |
| `130` | Interrupted with Ctrl-C. No report |

With the default configuration no result is an error. `breach = "error"` turns the gate on. A tenant with unset or refused credentials is `unreachable`, not exit `2`.

## When a tenant cannot be measured

A failing tenant does not stop the others. It is `unreachable` at the budget's `unmeasured` level, for any of these:

- a credential variable is unset (the result names it),
- the tenant refuses the credentials,
- the network fails,
- the tenant refuses the query (`query_rejected`).

`[backtest] timeout` bounds the whole run. What is not finished by then is `incomplete` (`timed_out`).

<details>
<summary>More on rejected queries, retention and the base</summary>

On Elastic's native backtest, `query_rejected` names the refused request, its HTTP status and Elastic's reason, with credentials masked.

The base version is measured only when your version is over budget, or the budget sets `max_increase`.

A platform's retention is read once per tenant. When it cannot be read, the rule is measured over the whole window and noted `retention_unknown`. For Graylog and Elastic, opentide reads the age of the oldest data instead. When data starts inside the window, the result is `clipped`: its rate covers only the days with data.

An exception added by the change you are measuring does not apply yet. The result stays `over`, noted `exception_pending`.

</details>

<details>
<summary>Ctrl-C while a Datadog job runs</summary>

The first Ctrl-C cancels and deletes the jobs, and waits up to 160 seconds. A second one, or the end of the wait, names on standard error every job that may remain. Delete those on the tenant, or they keep running.

</details>

## Plan without a tenant

`--plan` shows how each rule would be measured, with no tenant, credential or network. For each rule and tenant it prints:

- the status, its strategy and the strategy the tenant is reached under;
- the schedule and alert model taken from the block;
- where the data comes from, what is unverified and what is not counted;
- why a rule is `unsupported`, retired, or reaches no tenant.

It does not give run counts, fidelity, queries or budgets, which need the tenant. `--plan` prints a table or JSON. In the SDK, [`plan()`](../sdk/backtest.md) adds the expected fidelity and queries.

The JSON has `schedule`, `alert_model`, `source`, `retention`, `unverified`, `not_counted` and `disposition` (`measure`, `unsupported`, `retired` or `invalid`) for each rule and tenant.

## What each exclusion removes

`--exclusions` measures the rule again without each [exclusion](../usage/concepts/exclusions.md) that applies to it:

```bash
opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --exclusions
```

```text
Exclusions, Suspicious LSASS access on sentinel-prod:
  backup-agent: removed 42 alerts
  old-scanner: removed nothing: a candidate for removal
```

| `outcome` | Meaning |
|-----------|---------|
| `removes` | Without it the rule raises more alerts (`alerts_removed`) |
| `removes_nothing` | Same alerts without it, day by day: consider removing it |
| `overlaps` | Removes nothing alone, but does together with those in `overlaps_with` |
| `unknown` | The counts cannot tell; `cause` says why |

- **Ask before you remove one.** A yearly task removes nothing most weeks. Try a longer `--window`.
- **It costs one more measurement per exclusion**, and never changes the status or exit code.
- To list unused exclusions across all rules, use [`opentide exclusions hygiene --unused 30d`](./exclusions.md#exclusions-that-removed-nothing).

<details>
<summary>The JSON fields and limits</summary>

Each result has `exclusions`: `name`, `source` (`rule` or `workspace`), `owner`, `expires` and the outcome. With `removes`, `at_least` marks a count cut short and `estimated` a sampled one.

`removes_nothing` needs whole counts over at least 3 days, with data known to exist. SARIF and `--plan` do not include exclusions, and `--calibrate` refuses the option.

</details>

## Calibration

`--calibrate` compares the backtest of deployed, unchanged rules with the alerts the platform really raised:

```bash
opentide backtest --calibrate --platform elastic --window 30d
```

Only **Elastic** has a readable alert store today, so other platforms show `unsupported` (`no_alert_store`). The credential needs `read` on `.alerts-security.alerts-<space>`.

It is a report, never a gate. It exits `0` when produced, and `2` for a usage or configuration error. It takes `table`, `json` or `markdown`, not `--changed`, `--plan`, `--no-base`, `--phases` or `--samples`.

Run it on the default branch with full history (`fetch-depth: 0`), and use a window of 3 days or more.

| In the report | Meaning |
|---------------|---------|
| `rules` | Rules compared |
| `ratio` | Backtest total over real total. Above 1, the backtest over-counts |
| `median_abs_error`, `p90_abs_error` | The typical and the near-worst error, as fractions (`0.1` is 10%) |
| `furthest[]` | Up to five rules furthest off |
| `indicative` | `true` below 20 rules: too few to trust |

The [bar to turn the gate on](../usage/concepts/alert-budgets.md#when-to-trust-the-number) is on the concepts page.

<details>
<summary>Which rules are left out</summary>

Each is listed under `excluded` with its reason:

| Reason | Meaning |
|--------|---------|
| `changed` | The rule file or its deployment state changed during the window |
| `not_deployed` | Added or deployed after the window started |
| `not_enabled` | Its status does not deploy from the default branch |
| `history_unavailable` | A shallow clone does not reach the window's start |
| `closed_in_bulk` | Elastic: at least 10 alerts, and more than half, closed within two minutes |

Suppressions edited by hand on the platform are not detected, so those rules are still compared.

</details>

<details>
<summary>The JSON of a calibration</summary>

`data.calibration[]` holds the figures above per platform and fidelity, plus `real_zero_rules` and `real_zero[]` for rules with no real alert. `data.rules[]` lists every rule and tenant with its `status` (`calibrated`, `unsupported`, `unreachable`, `incomplete`, `no_data`), both counts and a `cause`. `data.summary` counts them.

</details>

## The cache

Measurements are kept in `.opentide/cache/backtest/`, so a re-run on the same UTC day sends no query. The folder is ignored by git. Delete it to measure again.

A measurement taken with `--samples` keeps entity names in its file, readable by the owner only (mode `0600` on Unix).

Pointing a tenant at another workspace starts a new measurement, but changing only its credential does not. An unreadable or unwritable cache never fails a run.

## Platforms

| Platform | Backtest |
|----------|:--------:|
| `sentinel` | available (replayed) |
| `microsoft_defender` | available (replayed) |
| `splunk` | available (replayed) |
| `sentinel_one` | available (estimated) |
| `crowdstrike` | available (replayed) |
| `harfanglab` | no |
| `carbon_black_cloud` | available (estimated) |
| `elastic` | available (native) |
| `sysdig` | no |
| `bitdefender` | no |
| `graylog` | available (replayed) |
| `exabeam` | available (replayed) |
| `google_secops` | available (native) |
| `datadog` | available (estimated) |

`opentide info --json` prints the same as `platforms[].backtest`, and `opentide doctor` shows it. For methods, limits and permissions, see [each platform](../usage/concepts/alert-budgets.md#platforms).

## Related

- [Alert budgets and backtesting](../usage/concepts/alert-budgets.md)
- [Backtest budget configuration](../usage/configuration.md#backtest-budget)
- [Backtest in the SDK](../sdk/backtest.md)
- [JSON output](./json-output.md#the-backtest-document)
