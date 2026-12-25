---
title: opentide backtest
description: Replay a rule over a past window on the tenants it deploys to, count the alerts it would have raised, and report them against its alert budget as a table, JSON, Markdown or SARIF.
---

# opentide backtest

`opentide backtest` replays a rule over a past window on the tenants it deploys to and counts the alerts it would have raised. The tables below say which platforms have a backtest and at which fidelity.

```bash
opentide backtest --changed --plan
opentide backtest --all --plan --platform sentinel
opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --tenant sentinel-prod --plan
```

The idea, the budget and how to adopt the gate are in [Alert budgets and backtesting](../usage/concepts/alert-budgets.md). A backtest replays a rule over a past window of whole UTC days on the tenants its release would deploy it to, and counts the **alerts** it would have raised, not the rows its query returns. It never writes to a tenant.

| Option | Purpose |
|--------|---------|
| `--changed` | The rules whose files the change touches, against the merge base, as [`validate query --live --changed`](./validate.md) selects them |
| `--all` | Every rule in the catalogue |
| `--file`, `--uuid` | The rule in this file, or with this UUID. Repeatable, and combinable with each other |
| `--platform` | Only this platform's blocks. Repeatable |
| `--tenant` | Only this tenant. Repeatable. It narrows the tenants a rule reaches and never adds one it does not |
| `--window` | The window in whole days, `1d` to `90d` (default: `[backtest] window`, `14d`) |
| `--from`, `--to` | The window as two dates (`YYYY-MM-DD`, UTC), `--to` exclusive, at most 90 days. Not with `--window` |
| `--phases` | Replay at this many evenly spaced anchors and gate on the highest (default `1`) |
| `--no-base` | Do not measure a changed rule's base version |
| `--as-deployed` | Measure each rule where and as its own status deploys it |
| `--exclusions` | Count the [alerts each exclusion removed](#what-each-exclusion-removes), at one more measurement for each |
| `--plan` | Print what would be measured and how. No tenant, no credential, no network |
| `--samples` | Add the top N grouping values (1 to 20) to the JSON and the table |
| `--format`, `--output` | `table` (the default), `json`, `markdown` or `sarif`, and where to write it. `--plan` prints a table or JSON |
| `--calibrate` | Compare the backtest of each deployed, unchanged rule with the alerts the platform really raised: [a report](#calibration), never a gate |

Name what to measure with exactly one of `--changed`, `--all` or `--file`/`--uuid`; `--calibrate` takes the whole catalogue unless `--file` or `--uuid` name rules. `--changed` with `--file` or `--uuid`, `--all` with any other selector, and no selector at all, are usage errors (exit `2`).

## Platforms

The fidelity each platform's backtest has (`specs/backtest.md`, Fidelity). `opentide info --json` prints the same as `platforms[].backtest`, the `opentide://platforms` MCP resource lists it, and `opentide doctor` shows it for each enabled platform. The methods, limits and least privilege of each platform are on [Alert budgets and backtesting](../usage/concepts/alert-budgets.md#platforms).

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

`available (<fidelity>)` is a platform with a backtest at that fidelity (`info --json` prints `state: "available"`). Plain `no` means the platform has no backtest, and its rules are `unsupported` (`state: "unsupported"`). `state: "pending"` is a fidelity a platform targets before its backtester has shipped; no platform is there now.

## Which rules and tenants

Each rule is measured where its release would deploy it. The budget protects the production queue, and a rule in `DEVELOPMENT` is on its way there.

| The block's status maps to | What a run does |
|----------------------------|-----------------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | Measured on the tenants its `RELEASE` deploy reaches, as released |
| `INERT` | No result |
| `DISABLEMENT`, `DELETION`, or the file is deleted | `skipped` with the reason `retired` |
| The change drops the block | `skipped` with the reason `retired`, on each tenant the dropped block deployed to |
| All the rule's output is what a budget does not count: a Graylog definition with `alert: false`, an Elastic `building_block` rule, a Google SecOps rule with alerting off, an Exabeam rule whose outcome is `none` or that runs in test mode | `skipped` with the reason `not_counted`, at level `off`, with no fidelity; nothing is sent |

A tenant is reached as a deploy reaches it: a rule's `tenants` list names it, or the rule lists none and the tenant is not `manual`, and the tenant accepts the strategy. A rule with no tenant says why, in the words of `deploy --dry-run`. Each reached tenant gets the block as the deploy sends it, after the platform's `[[modifiers]]`.

`--as-deployed` asks a different question: it measures each rule on the tenants where, and as, its current status deploys it, so a `DEVELOPMENT` rule is measured on its staging tenant.

With `--changed`, a deleted rule file is retired: its blocks come from the base, and it is reported on the tenants they reach. A change that drops a platform block, or stops a block's `tenants` list from reaching a tenant, retires the rule on the tenants it no longer runs on: each is reported `skipped` (`retired`) at level `off`, never left out, and nothing is sent to it.

## Measuring a rule

Without `--plan`, a run measures each rule on each tenant it reaches: it builds the tenant's connection, plans the replay (the platform's own engine, one folded query, one query per run, or an estimate for a streaming rule), sends the queries, applies the platform's alert model and grades the count against the rule's budget. Nothing is written to a tenant.

- **A failing tenant stops no other**, and each rule is graded on its own. The tenants run side by side; the rules of one tenant run a few at a time, within the platform's own limits. `[backtest] timeout` bounds the whole run: what has not finished is `incomplete` with the lower bound `timed_out`. Ctrl-C stops the searches in flight and ends the run with exit `130`, as every command, with no report: the exit codes above are the gate's, and an interrupted run is not a pass. A Datadog tenant with `native_jobs` may have a historical job running: the first Ctrl-C says that the jobs are being cancelled and deleted and that a second Ctrl-C abandons them, and the command waits for that cleanup (up to 160 s) before it exits. A second Ctrl-C, or the end of the wait, names every job that may remain on the tenant on standard error (`warning: a Datadog historical job may remain on the tenant ...`) and exits at once: delete those jobs on the tenant, or they run on.
- **A tenant that cannot be queried is `unreachable`** at the budget's `unmeasured` level: a credential variable that is unset (the result names the variables to set), credentials the tenant refuses, a network failure, or a query the tenant refuses to run (`query_rejected`). It is never `unsupported`, which passes at `info`. On Elastic's native backtest the `query_rejected` cause names the refused call: `query_rejected: Elastic refused the rule preview on siem: POST /s/soc/api/detection_engine/rules/preview answered HTTP 400: <excerpt>`. It carries the request's method and path (the Kibana space's prefix included; never the host, a query string or a key), the HTTP status, and Elastic's own reason, masked of the credentials, on one line and cut at 300 characters (the preview log's error when the preview answered `200` and failed the rule; the body's start when it cannot be read). Every other `unreachable` cause is still a fixed word.
- **Unchanged and retired rules send nothing.** With `--changed`, when the block and query text the deploy would send a tenant are byte-identical on the base and the head (a changed description, tag or reference), the tenant's result is `skipped` with the reason `unchanged`; one blank in the query is a change. `--no-base` turns the check off.
- **The base is measured on demand**, over the same window, only when the head is over its budget (so that a rule already over budget on the base, and no worse, is `grandfathered`) or the budget sets `max_increase`. `--no-base` skips it: nothing is grandfathered and `max_increase` is not checked.
- **A change to `.opentide/configurations/`** is noted on every result as `config_changed`: budgets, exceptions and platform settings are read from the base's copy in CI, so the change's own effect is not measured until it merges (with `--changed`, the whole folder is read from the base commit through git, so a change cannot edit its own budget or tenants; a symlink there is a changed entry, never followed, and a link or submodule committed in the base's folder is refused with exit 2). With no base to read (a branch's first push, a root commit) the working tree's configuration applies and the report says so; a base without a configuration folder defines no tenants, so nothing is measured, and the report says so. When the change adds an exception that would cover an over-budget result, the result is still `over` and carries `exception_pending`.
- **A renamed rule is one rule.** A deleted and an added file with the same `metadata.uuid` are paired as a modification of the old file: a pure rename is `unchanged`, a rename with edits is measured against the old file's text on the base.
- **The data retention** is read once per tenant, never once per rule, and only when a rule has to be measured: a run whose measurements are all cached sends nothing. A tenant that refuses it, answers it partly or cannot say leaves the retention unknown for the run: the rule is still measured, over the whole window, and each result carries the note `retention_unknown` (a retention the rule's own block states is used, and says nothing). Graylog keeps no retention to read: the age of the youngest of its streams' oldest messages (the rule's own streams, else the tenant's default; one search with no query filter for each) stands for it, so a rule whose data starts inside the window, because any one of its streams' does, is `clipped` and its rate is over the days from there (the age is rounded up to the hour). A search that cannot answer (refused, failed, cut, partial or unreadable) leaves the retention unknown: the rule is measured over the whole window and the result carries `retention_unknown`. Elastic keeps none to read either: the age of the youngest of the rule's index patterns' oldest events stands for it (the block's `index`, a data view's pattern, else the tenant's `index`; one size-1 search sorted ascending on `@timestamp` for each, within the last 91 days), so a rule whose data starts inside the window is `clipped` and its rate is over the days from there (the age is rounded up to the hour). A search that cannot answer (refused, failed, cut, partial or unreadable), or an event dated after now, leaves it unknown.
- **`--samples N`** (1 to 20; more is a usage error, exit 2, the MCP tool's cap) adds the top `N` grouping values of each measured result: the values of the alert model's grouping columns that raised the most alerts, with their exact counts and nothing else (never a row). Most alerts first, ties by value. Only the table and the JSON carry them, so a run for `markdown` or `sarif` does not tally them. A result that has none to give (a platform's own backtest, a result extrapolated from a sample of runs, a rule whose alerts are not grouped by a column: the columns of a throttle or a deduplication decide which alerts are raised and name none) has no `samples`, never an empty list, and the report carries a warning that says why; a grouped rule that raised no alert has no `samples` and no warning. A cached measurement taken for fewer values than asked is not reused (the tenant is asked again), unless it held fewer values than it was taken for, which is the whole list. In the table, control characters and bidirectional overrides in a value are dropped.

## What each exclusion removes

A backtest measures a rule with its exclusions in it: the rule's own, and the entries of `exclusions.toml` that apply to it on the tenant. `--exclusions` also measures the rule without each one, everything else as deployed and over the same window, and reports the difference.

```bash
opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 --exclusions
```

```text
Exclusions, Suspicious LSASS access on sentinel-prod:
  backup-agent: removed 42 alerts
  old-scanner: removed nothing: a candidate for removal
```

In the JSON, each result has `exclusions`: a list with the `name`, `source` (`rule` or `workspace`), `owner` and `expires` of each exclusion that applies, and what was found.

| `outcome` | Meaning |
|-----------|---------|
| `removes` | The rule raises `alerts_removed` more alerts without it. `at_least` is `true` when the count without it was cut short, and `estimated` when the counts are sampled or estimated |
| `removes_nothing` | The rule raises the same alerts without it, day by day: a candidate for removal |
| `overlaps` | The rule raises the same alerts without it, but more without it and those in `overlaps_with`. Remove one, then measure again |
| `unknown` | The counts do not tell, and `cause` says why. `alerts_removed` is `null` |

- **`removes_nothing` needs evidence.** Both counts must be whole, over at least 3 days, of data known to be there: the rule raised an alert, or its source had events. A sampled count, a query that reads the clock, or a platform that did not say how far back it keeps its data (unless the rule raised an alert on the window's first day) is `unknown` instead.
- **It says what happened in this window.** An exclusion for a yearly task removes nothing in most weeks. Use a longer `--window`, and ask the owner before you remove one. [`opentide exclusions hygiene --unused 30d`](./exclusions.md#exclusions-that-removed-nothing) lists the candidates of every rule, by owner.
- **It costs one more measurement for each exclusion**, and one more when several removed nothing. They share the cache and `[backtest] timeout`, and `queries_sent` does not count them.
- **It never changes the verdict.** The status, the level and the exit code are those of the rule with its exclusions. An exclusion that could not be measured is `unknown`.
- When the rule itself was not measured, each of its exclusions is `unknown`. A retired or unchanged rule has no `exclusions`. SARIF does not carry them, `--plan` does not measure them, and `--calibrate` refuses the option.

## The cache

A measurement is kept in `.opentide/cache/backtest/`, one file per compiled rule, alert model, tenant (its platform, name and non-secret settings with each `$NAME` read from the environment: pointing a name, or the variable it reads, at another workspace is a miss; a secret (a key the platform's models list as a credential) is never hashed, so tenants that differ only in a credential share entries) and window, so a re-run of the same rule on the same UTC day sends no query. A cached measurement keeps its notes, `retention_unknown` and `clipped` included, as it was taken. The folder holds a `.gitignore` of `*`, and `opentide setup` adds `.opentide/cache/` to the repository's own. A file that cannot be read is a miss, and a cache that cannot be written loses the cache, never the run. A measurement taken with `--samples` keeps the grouping values (entity names) in its file, so the files are readable by their owner only (mode 0600 on Unix); delete the folder to measure again.

## `--plan`

`--plan` runs the selection and the routing and extracts each block's schedule and alert model, with no tenant, no credential and no network. For each rule on each tenant it reports:

- the status, the strategy it maps to and the strategy the tenant is reached under;
- the schedule (`every`, or the cron expression or recurrence rule and its zone, then `lookback`, `delay`, the clock, or streaming) and the alert model the block extracts to, with where the source is named, behaviours the model leaves off because no vendor source confirms them, and why a rule's alerts are not counted;
- `unsupported` with the reason for a platform or rule type with no backtest, `retired` for a retired rule, and a list of the rules that reach no tenant (with why) and of the inert ones.

The JSON of `--plan` holds, for each rule and tenant, the keys above: `schedule`, `alert_model`, `source`, `retention`, `unverified` and `not_counted`, with the `disposition` (`measure`, `unsupported`, `retired`, `invalid`). It names no run count, no fidelity, no queries and no budget: those need a tenant's answers (its retention, a data view) or a compiled rule. The SDK's `plan()` ([Backtest a rule](../sdk/backtest.md)) holds the plan kind, the fidelity it expects and the queries it would send.

## Exit codes

| Code | When |
|------|------|
| `0` | No result at level `error` |
| `1` | A result at level `error`: `backtest_over_budget` for an `over` or `would_deactivate` result, `backtest_unmeasured` when only an `incomplete` or `unreachable` one is |
| `2` | A usage error, a `backtest.toml` that fails validation, a checkout `--changed` cannot read, or a report that cannot be written. Never a pass |

[`--calibrate`](#calibration) is a report: `0` when it was produced, `2` for a usage error or a checkout it cannot read, never `1`.

A tenant whose credential variables are unset, or whose credentials are refused, is `unreachable` at the `unmeasured` level, never exit `2`: with the bundled configuration nothing fails, and `breach = "error"` turns the whole gate on.

## Output

`--format` chooses how a report reads: `table` (the default), `json`, `markdown` or `sarif`. `--output PATH` writes the report to a file and leaves stdout with the command's own result, as [`opentide drift`](./drift.md) does.

A report carries **counts, never rows**. A result says how many alerts a rule raised each day, never which events raised them.

| Format | For | Holds |
|--------|-----|-------|
| `table` | a person at a terminal | one row per result above level `off`, then `--samples` and `--exclusions` |
| `json` | scripts, the MCP tool and the SDKs | every result, at every level, `--samples` and `--exclusions` |
| `markdown` | a pull-request comment or a CI step summary | results at `error`, then `warning`, then `info`, and `--exclusions`; never `--samples` |
| `sarif` | code scanning on the diff | one result on the rule's file for each result at `info` or above; never `--samples` or `--exclusions` |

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
- `≥` before a number marks a count that is a lower bound: the result lists a `lower_bound` reason, and more data can only add alerts. A cut read under a `<`, `<=`, `==` or `!=` trigger has no `≥`: fewer rows can add an alert as well as drop one, so the count is no bound, and the result is `incomplete`.
- `new` is a rule with no base on the tenant. A result nothing was measured for (`unsupported`, `unreachable`) has `-` for the numbers, the base and the fidelity.
- A result at level `off` is not a row. A table of nothing above `off` says so in one line.

`--samples N` adds, under the table, the top N grouping values of each result that has them (most alerts first, ties by value), the values of the alert model's grouping columns joined by ` / `, with the number of alerts each raised.

### JSON

The report is `{window, results, summary}`; each result is the document of [the backtest document](./json-output.md#the-backtest-document). Results at every level are listed, `off` included. `summary` counts every status, zeros included, in the order `within`, `over`, `grandfathered`, `excepted`, `incomplete`, `no_data`, `unsupported`, `unreachable`, `would_deactivate`, `skipped`. Durations are written as in `backtest.toml` (`5m`, `2h`, `1d`) and instants in RFC 3339. The document validates against the `BacktestReport` schema of `opentide --json commands`.

`--samples N` adds a `samples` list to a result, `[{"key": ["host-1", "alice"], "alerts": 212}]`, the top N values, most alerts first. Without it, and for a result that has no keys, the key is absent.

### Markdown

The pull-request summary. It starts with the marker `<!-- opentide-backtest -->`, which a pipeline that keeps one comment finds it by, and holds nothing that changes between runs but the data: a re-run writes the same bytes. Per result:

- the limits breached (`daily_mean`, `daily_peak`, `max_increase`), *at least* the number for a lower bound (none for a cut read under a `<`, `<=`, `==` or `!=` trigger, which is `incomplete` and breaches nothing);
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

## Calibration

A backtest is only as good as its number. For a rule that is deployed and unchanged across a window, the platform's alert store holds the true count, and `opentide backtest --calibrate` compares the two:

```bash
opentide backtest --calibrate --platform elastic --window 30d
```

It is **a report, never a gate**: it exits `0` when it was produced and `2` for a usage or configuration error (`--calibrate` with `--changed`, `--plan`, `--no-base`, `--phases` or `--samples`, a `--format` of `sarif`, no git checkout), and a poor calibration is never exit `1` and changes no level. Run it on the default branch's checkout: the history it reads is the checked-out branch's.

**Which rules.** Each rule file is read at the version in force at the window's start, on the history of the checked-out branch (the newest revision at or before the window's first instant):

- **Changed** (`changed`): a commit changed the rule file after the window started and before it ended. A commit at the start instant is the version the window starts with; one at the end instant is after the window. Any change to the file counts, a rename included (the old path is deleted and the new one added). Commit times are taken as deploy times: a branch updated by a local fast-forward keeps its commits' own dates, so a merge made that way can be misread; a merge, squash or rebase made on the default branch stamps the merge time. For a platform that keeps deployment state (`.opentide/states/deployment/`), a change to the rule's shard during the window is a redeploy and leaves the rule out as well.
- **Not deployed** (`not_deployed`): the file was added after the window started, the revision in force deleted it, or the platform's state has no binding for the rule on the tenant.
- **Not enabled** (`not_enabled`): the block's status does not deploy from the default branch (`RELEASE`, `UNIVERSAL`): a `DEVELOPMENT`, `STAGING` or other `PREVIEW` status, `DISABLEMENT` or `DELETION`.
- **History unavailable** (`history_unavailable`): a shallow clone ends before the revision in force (its oldest commit is later than the window's start), so whether the rule changed is unknown. A clone whose oldest commit is at or before the start is enough. Check out the full history (`fetch-depth: 0`). This is per rule, never an error.

Each rule left out is listed under `excluded` with its reason. The rules that remain are backtested **as deployed** (the version in force, on the tenants a deploy of it reaches), by the same measurement as the gate: the plan, the cache and its key are the gate's, so a calibration reuses a gate run's measurements, and the alerts are counted by the same alert model.

**The real count.** The platform's alert store is asked for the rule over the measurement's effective window: by the vendor id the deployment state held at the window's start (read from the shard's history, never today's file) for a platform that keeps one, by the rule's UUID otherwise. A platform with no alert store is `unsupported` (`no_alert_store`) and is not measured at all, so no query is sent for it; a store the credential may not read, or that does not exist, is `unsupported` (`no_alert_store`) too, and one that cannot be reached or refuses the credential (HTTP 401) is `unreachable` (`alert_store_unreachable`, never the vendor's words), a backtest that is incomplete (a window of fewer than three whole days is) or found no data is not compared, so use `--window 3d` or more. Rules whose alerts were closed in bulk, or whose platform suppression was edited by hand, are excluded when the store shows it; a store that cannot show it counts them. **Elastic's store shows the first**, as described next. No store shows a suppression edited by hand yet, so a rule whose suppression was edited is counted.

**Which platforms have an alert store.** **Elastic** only, today: the alerts index of the tenant's space (`.alerts-security.alerts-<space>`), counted by the rule's `rule_id` (its UUID) over the window's `@timestamp`, with the `[tenants.backtest]` credential, which needs the `read` privilege on that index (a `403`, or a space whose alerts index does not exist yet, is `no_alert_store`, never a real count of 0). Building-block alerts are left out of the real count, as the backtest leaves them out of its own. Every other platform is `unsupported` (`no_alert_store`) until its store is added.

**Closed in bulk.** Elastic's alerts carry `kibana.alert.workflow_status` and `kibana.alert.workflow_status_updated_at` (the time of the last change of status, so for a closed alert the time it was closed). A rule's alerts were **closed in bulk** when, over the alerts counted in the window, **at least 10 of them were closed in the same two-minute slot of the clock** (slots start on the even minutes, or on the odd ones, whichever holds more; a run of closes lasting a minute or less is always in one of them) **and those are more than half of the rule's alerts**. Ten alerts closed together out of 10 raised is a bulk close, 9 is not, and 10 out of 20 is exactly half, so it is not either. The rule is left out and listed under `excluded` with the reason `closed_in_bulk`, with its platform and tenant; it is in no statistic and not in `rules[]`, because its real count says how many alerts someone closed, not how many the engine raised to triage. The time of the closing counts wherever it falls, after the window included. What the read cannot see counts the rule: an alert closed on a Kibana before 8.12 has no `workflow_status_updated_at`, so a bulk close made there is not shown, and a failed read is the store's failure (`no_alert_store` or `alert_store_unreachable`), never a rule compared as if it were not closed in bulk. Elastic documents [`kibana.alert.workflow_status` and the set-status API](https://www.elastic.co/docs/api/kibana/v8/operation/operation-setalertsstatus); Elastic staff say the closing time was added to the alert document in 8.12 ([forum answer](https://discuss.elastic.co/t/calculate-response-time-for-alerts/362141)); this is not stated in the reference, and no tenant has run the read yet.

**What it reports**, per platform and fidelity (`data.calibration[]`):

| Key | Meaning |
|-----|---------|
| `rules` | How many rules were compared |
| `ratio` | The backtest's total over the real total (above 1: the backtest over-counts); `null` when the store raised nothing |
| `median_abs_error`, `p90_abs_error` | The median and the 90th percentile of `\|backtest - real\| / max(real, 1)` over the rules, as fractions (`0.1` is 10%), interpolated linearly between the two nearest ranks. A rule with no real alert has the denominator 1, is counted in `real_zero_rules` and listed in `real_zero[]` |
| `furthest[]` | The rules furthest off (at most five): the rule's UUID, the tenant, both counts and the error |
| `indicative` | `true` below 20 rules: the report then says "fewer than 20 rules: indicative only" |

`data.rules[]` lists every rule on every tenant that was measured, with its `status` (`calibrated`, `unsupported`, `unreachable`, `incomplete`, `no_data`), both counts and a fixed `cause`; `data.summary` counts them. Counts only: no entity, row or query text is in a calibration report. `--format` is `table`, `json` or `markdown`.

**The bar.** Turn `breach = "error"` on for a platform (see the budget file's `breach` key above) once its report shows a **median absolute error of 10% or less and a p90 of 25% or less over at least 20 rules**. A smaller catalogue can show a platform is badly off but cannot show it is good: below 20 rules the report is indicative only, and one rule that is far off moves the p90 as much as the median. Re-run it as the catalogue grows.
