---
title: JSON output
description: Read what any command did from one JSON document, in scripts, CI and agents.
moved:
  the-implementation: /docs/cli/json-output/#the-envelope
---

# JSON output

With `--json`, every command prints exactly one JSON document on stdout, even when it fails or you mistype it. Logs go to stderr.

```bash
opentide validate --json
opentide --json info --platform sentinel
```

`--json`, `--no-color`, `--debug` and `--quiet` work before or after the command. `--repo`, `--data` and `--proxy` go before it.

The document is indented in a terminal and one line otherwise. Set `OPENTIDE_JSON_INDENT` to `0` or `2` to choose.

## The envelope

Every document has these keys, next to the command's own. They keep their name, type and meaning; new information gets new keys.

| Key | Type | Meaning |
|-----|------|---------|
| `ok` | bool | `false` when the command failed |
| `status` | str | `completed`, `passed`, `issues`, `skipped` or `failed`. [A few commands add others](#other-status-values) |
| `message` | str | The outcome in one sentence |
| `error` | str | Only on a non-zero exit: the error message |
| `warnings` | list[str] | Only when there are warnings |
| `schema_version` | int | `1`. It changes only if a key changes meaning |
| `command` | str | The command that ran, such as `validate query`. Empty when none was recognised |
| `duration_ms` | int | How long it took |
| `exit_code` | int | The process exit code |
| `summary` | object | Counts, such as `files` or `errors` |
| `next_actions` | list | Commands to run next: `[{ "command": …, "reason": … }]` |
| `failure` | object or null | Why the exit code is not `0`. `null` exactly when it is `0` |

`failure` has five keys:

| Key | Meaning |
|-----|---------|
| `code` | A stable code to branch on |
| `message` | The error message |
| `argument` | The input at fault, such as `--type`; otherwise `null` |
| `suggestion` | The closest valid value; otherwise `null` |
| `crash_log` | For `internal`: the redacted crash log's path, or `null` |

### Other status values

`drift fix` reports `planned` for a dry run. `exclusions hygiene` reports `passed`, `stale`, `rearm_failed` or `error`.

## Failure codes

Branch on `failure.code`. `opentide explain <code>` prints a page for each one. [Exit codes](./exit-codes.md) explains the numbers.

### Usage errors

All exit `2`.

| Code | Meaning |
|------|---------|
| `usage_unknown_command` | No such command |
| `usage_unknown_option` | No such option for this command |
| `usage_invalid_choice` | A value outside the accepted ones, such as `--platform` or `--strategy` |
| `usage_invalid_value` | A value that cannot be used, such as a folder that does not exist |
| `usage_missing_option` | A required option or argument is missing |
| `usage_needs_input` | The command would prompt. The message names the flags to pass |
| `usage_tui_needs_tty` | `tui` needs a terminal |
| `usage_watch_needs_tty` | `validate --watch` needs a terminal |
| `usage_error` | Another usage error, such as options that cannot be combined |

### Validation and setup

| Code | Exit | Meaning |
|------|-----:|---------|
| `issues_found` | 1 | `validate`, `validate query`, `lint --strict` or `info --strict` found problems |
| `config_parse` | 1 | A configuration file does not parse. `diagnostics` has file, line and column |
| `retired_configuration_file` | 1 | A [file opentide no longer reads](../usage/configuration.md#check-your-files). Exit `2` from `drift` |
| `yaml_parse` | 1 | `deploy` or `validate query --live` read a broken rule file. `diagnostics` points at it |
| `engine_unavailable` | 1 | The query engine does not load. `advice` names the fix |
| `doctor_checks_failed` | 1 | A [`doctor`](./doctor.md) check failed. Read `checks` |
| `workspace_not_found` | 1 | No `.opentide/` or `objects/` here or above |
| `path_exists` | 1 | `new` never overwrites a file |
| `path_not_writable` | 1 | `new` cannot write there |
| `template_missing` | 1 | `new` found no template or schema |
| `reference_not_found` | 2 | `new`: `--objective` or `--threat` names nothing |
| `needs_human_decision` | 2 | `migrate vocab-scope` left values a person must place |
| `not_implemented` | 2 | A reserved command, such as `deploy metadata` |

### Deploy and query checks

| Code | Exit | Meaning |
|------|-----:|---------|
| `deploy_bulk_refused` | 2 | More rules than [`max_changed_rules`](./deploy.md#bulk-changes). `bulk` lists tenants and counts |
| `deploy_unverified` | 1 | `--strict`: a tenant does not hold a rule as sent ([verification](./deploy-results.md#verification)) |
| `verify_unreadable` | 1 | `--strict`: a written rule could not be read back |
| `query_rejected` | 1 | `validate query --live`: a tenant refused a query. See `rejected` |
| `query_check_timeout` | 1 | No answer within `--check-timeout`. See `timed_out` |
| `query_unverified` | 2 | A tenant answered with a server error or rate limit. See `unverified` |
| `no_tenant_reached` | 2 | No tenant takes the rules, so nothing was checked |
| `credential_unset` | 1 | A tenant names a variable that is not set |
| `tenant_unreachable` | 1 | A tenant did not answer. `tenant` or `unreachable_tenants` names it |
| `authentication_failed` | 1 | A tenant refused the credential or account. `tenant` or `refused_tenants` names it |

### Drift, exclusions and sync

| Code | Exit | Meaning |
|------|-----:|---------|
| `drift_found` | 1 | A tenant differs from the repository. `--allow-drift` exits `0` |
| `drift_incomplete` | 1 | Some objects could not be read back |
| `drift_unresolved` | 1 | `drift fix` could not settle some findings ([details](./drift.md#exit-codes)) |
| `drift_fix_failed` | 1 | A deploy failed. `fixes` shows what landed |
| `drift_fix_invalid` | 1 | A write-back would fail `validate`. Nothing was written or deployed |
| `exclusions_stale` | 1 | A tenant holds other [exclusions](./exclusions.md#exit-codes) than apply today |
| `exclusions_rearm_failed` | 1 | A target was not deployed again |
| `exclusion_state_unreadable` | 2 | A record under `.opentide/states/exclusions/` does not read |
| `sysdig_sync_failed`, `splunk_sync_failed` | 1 | A tenant could not be read or saved. Read `error` on each row of `tenants` |
| `sysdig_snapshot_drift`, `splunk_snapshot_drift` | 1 | `--check`: a snapshot is missing or out of date. See `changed` |

### Share

| Code | Exit | Meaning |
|------|-----:|---------|
| `share_failed` | 1 | Objects failed and none succeeded |
| `share_unreachable` | 2 | Every failure was authentication or connectivity |
| `share_partial` | 3 | Some objects succeeded and some failed |
| `scope_no_match`, `api_key_unset`, … | 1 | A preflight check failed; the code is the `preflight` value |

### Everything else

| Code | Exit | Meaning |
|------|-----:|---------|
| `command_failed` | 1 | Any other failure |
| `not_run` | non-zero | Skipped; `message` says why |
| `internal` | 1 | [A bug in opentide](#an-unexpected-error) |
| `interrupted` | 130 | Stopped, such as a [cancelled `serve` run](./serve.md#cancel) |

## A usage error

A typo exits `2` and suggests the closest value. Case and `-` or `_` do not count, so `--type RULE` suggests `rule`. Under `--json`, nothing goes to stderr.

```bash
opentide --json info rulez
opentide info rulez
```

```json output-of="opentide --json info rulez" exit=2
{
  "error": "Unknown info section: rulez. Choose rules, threats, objectives, coverage, vocab, catalog.",
  "ok": false,
  "status": "failed",
  "message": "Unknown info section: rulez. Choose rules, threats, objectives, coverage, vocab, catalog.",
  "schema_version": 1,
  "command": "info",
  "duration_ms": "...",
  "exit_code": 2,
  "summary": {},
  "next_actions": [],
  "failure": {
    "code": "usage_invalid_choice",
    "message": "Unknown info section: rulez. Choose rules, threats, objectives, coverage, vocab, catalog.",
    "argument": "section",
    "suggestion": "rules",
    "crash_log": null
  }
}
```

Without `--json`, the same error goes to stderr:

```text output-of="opentide info rulez" exit=2
error: Unknown info section: rulez. Choose rules, threats, objectives, coverage, vocab, catalog.
  help: did you mean "rules"?
```

## An unexpected error

A bug in opentide exits `1` and still prints one document, with `failure.code` `internal`.

```json illustrative
{
  "ok": false,
  "status": "failed",
  "message": "RuntimeError: index exploded",
  "exit_code": 1,
  "failure": {
    "code": "internal",
    "message": "RuntimeError: index exploded",
    "crash_log": "/home/me/.local/state/opentide/crash-20261023T110335102704Z-648.log"
  }
}
```

[Troubleshooting](../usage/troubleshooting.md#opentide-stops-with-errorinternal) says what the log holds and how to report it.

## Progress events

Set `OPENTIDE_PROGRESS=json` to follow a long command. Events arrive on stderr, one JSON object per line. Stdout stays one document.

```bash
OPENTIDE_PROGRESS=json opentide --json generate 2> events.ndjson
```

```json illustrative
{"event":"progress","step":"schemas","done":3,"total":6}
{"event":"tenant","platform":"sentinel","tenant":"prod","status":"ok","rows":120,"elapsed_ms":1800}
```

| Event | Keys | Sent |
|-------|------|------|
| `progress` | `step`, `done`, `total` (`null` when unknown) | As each step of a command finishes |
| `tenant` | `platform`, `tenant`, `status` (`ok` or `failed`), `rows`, `elapsed_ms`, sometimes `label` | By `query`, as each tenant answers |
| `rule` | `platform`, `tenant`, `id`, `status`, `action`, `reason`, `error`, and `external_id` if recorded | By `deploy`, as each rule is decided |

Log lines share stderr, so keep only lines whose `event` is one of these. Set `OPENTIDE_LOG_JSON=1` to make log lines JSON too.

Under [`opentide serve`](./serve.md), events arrive as `progress` notifications instead.

<details>
<summary>What the progress steps are, and how lines are written</summary>

- `generate`: one step per phase (`schemas`, `templates`, …).
- `validate`: `objects` in batches, ending with `done` equal to `total`, then `queries`.
- `validate query`: `queries`, then with `--live` one step per platform, such as `Microsoft Sentinel queries`.
- `deploy --dry-run`: one step per platform.

A `rule` event is sent before the next rule is, so your log keeps every new vendor id even if the run is killed. Each line is compact ASCII JSON, with other characters escaped.

</details>

## Output modes

opentide picks one mode per command. The first rule that matches wins.

| Order | Rule | Mode |
|------:|------|------|
| 1 | `mcp start`, `lsp start` or `serve` | `mcp`: stdout carries only JSON-RPC |
| 2 | `--json` | `json` |
| 3 | `OPENTIDE_OUTPUT` is `json`, `agent`, `plain` or `human` | That mode |
| 4 | A coding agent is detected | `agent` |
| 5 | stdout is not a terminal, CI, `NO_COLOR`, `FORCE_COLOR=0`, `--no-color` or `TERM=dumb` | `plain` |
| 6 | Otherwise | `human` |

- **`plain`** is `human` without colour or animation. Off a terminal, lines are never wrapped.
- **`agent`** never wraps. A command that would prompt exits `2` with `usage_needs_input`. A failure ends with `tip: add --json for machine-readable output`.
- **Agents** are found from `AI_AGENT`, `CLAUDECODE`, `CURSOR_AGENT`, `GEMINI_CLI`, `CODEX_CI`, `COPILOT_AGENT`, `COPILOT_CLI`, `OPENCODE`, `AMP_CURRENT_THREAD_ID`, `AUGMENT_AGENT` or `CLINE_ACTIVE`.

Agent detection changes only how output looks. It never skips a confirmation, `--yes` or a strategy check.

<details>
<summary>Colour and wrapping in plain mode at a terminal</summary>

At a terminal, `plain` wraps to the terminal width and keeps bold and dim text, as [NO_COLOR](https://no-color.org/) allows. Under `TERM=dumb` it writes no escape codes. All output is UTF-8.

</details>

## Human output

Without `--json`, you see warnings (`warning: …`, on stderr), then one outcome line, then up to three next steps.

```text illustrative
warning: Query validation reported warnings for sentinel
✓ Query validation passed for sentinel
```

| Line | Meaning |
|------|---------|
| `✓ …` | Done |
| `! …` | Done, with issues |
| `Skipped: …` | Nothing was done, and why |
| `error: …` | Failed (stderr), with `note:` and `help:` lines |
| `→ …` | A command to run next |

### Where a finding is

In JSON, every `validate`, `validate query` and `lint` finding has `path`, `line`, `column`, `end_line` and `end_column`. They start at 1, columns count Unicode characters, and `end_column` is one past the end. See [validate](./validate.md#diagnostic-fields) and [lint](./lint.md#json-findings).

## The backtest document

`opentide backtest` prints `window`, `results` and `summary` (the count per status), and `lints` when a query [ran too long](./backtest.md#output). The MCP tool `backtest_rule` returns the same. Each result is one rule on one tenant.

| Key | Meaning |
|-----|---------|
| `rule` | `uuid`, `name` and `path` |
| `platform`, `tenant` | Where it was measured |
| `status` | The first that applies: `skipped`, `unreachable`, `unsupported`, `would_deactivate`, `excepted`, `grandfathered`, `over`, `incomplete`, `no_data`, `within` |
| `level` | `off`, `info`, `warning` or `error`. Only `error` exits `1` |
| `alerts`, `daily_mean` | Alerts in the window, and per day |
| `daily_peak` | `date` and `alerts` of the busiest day, or `null` |
| `daily` | Alerts per day, first day first |
| `budget` | The limits applied, and `from`, the source of each |
| `breaches` | Limits breached: `daily_mean`, `daily_peak`, `max_increase` |
| `lower_bound` | Why the count may be too low: `truncated`, `aborted`, `partial`, `timed_out`, `quota_exhausted`. Empty when exact |
| `notes` | Anything else to know, [listed below](#all-result-keys) |

A report holds counts, never rows. [Output](./backtest.md#output) covers the table, Markdown and SARIF forms.

### All result keys

<details>
<summary>The other result keys, and the note values</summary>

Keys come in this order: `rule`, `platform`, `tenant`, `status`, `level`, `reason`, `fidelity`, `plan`, `window`, `schedule`, `alerts`, `daily_mean`, `daily_peak`, `daily`, `interval`, `source_events`, `lower_bound`, `notes`, `queries_sent`, `base`, `budget`, `breaches`, `exception`, `samples`, `cause`, `exclusions`.

| Key | Meaning |
|-----|---------|
| `reason` | Why `skipped`: `unchanged`, `retired` or `not_counted` |
| `fidelity` | `native`, `replayed`, `estimated` or `null` |
| `plan` | `native`, `folded`, `per_run`, `estimate` or `null` |
| `window` | The window used |
| `schedule` | `every`, `lookback`, `delay` and `runs`, or `null` |
| `interval` | For a sampled result: the 90% interval of `daily_mean` and `daily_peak`, each `{low, high}` |
| `source_events` | Events in the rule's source, or `null` |
| `queries_sent` | Queries sent for this result |
| `base` | The base version's `daily_mean` and `daily_peak`, or `null` |
| `exception` | `name`, `owner` and `expires`, or `null` |
| `samples` | With `--samples N`: up to N `{key, alerts}`. Never in Markdown or SARIF |
| `cause` | `unreachable` only: why, and the variables to set |
| `exclusions` | With `--exclusions`: each exclusion's `name`, `source`, `owner`, `expires`, `outcome` and `alerts_removed` |

`outcome` is `removes`, `removes_nothing`, `overlaps` or `unknown`. An entry also has `at_least` and `estimated`, and `overlaps_with` and `cause` when set ([what each removes](./backtest.md#what-each-exclusion-removes)).

`notes` values: `clipped`, `retention_unknown`, `sampled`, `streaming`, `retention_limit`, `self_check_mismatch`, `time_relative_query`, `state_reset`, `exception_pending`, `exception_expired`, `config_changed`, `job_may_remain`.

`budget` holds `daily_mean`, `daily_peak`, `max_increase` (`null` when not checked), `breach`, `unmeasured`, `estimated_breach` and `grandfather`. A `from` value is `[budget]`, `override <name>`, `exception <name>` or `as breach`.

Under a `<`, `<=`, `==` or `!=` trigger a cut read can also be too high. The result is then `incomplete`.

</details>

### The backtest plan

`opentide backtest --plan --format json` prints `mode: "plan"`, `selection`, `window` and `entries`, one per rule and tenant. Rules that reach no tenant are in `unrouted`.

<details>
<summary>Plan entries and their schedule</summary>

An entry's `disposition` is `measure`, `unsupported`, `retired` or `invalid`. A `measure` entry has `schedule`, `alert_model`, `retention`, `source`, `unverified` and `not_counted`.

| `schedule` key | Meaning |
|----------------|---------|
| `every` | The interval, or `null` |
| `cron` | A cron expression (Splunk, Graylog), or `null` |
| `rrule` | A recurrence rule (Datadog), or `null` |
| `zone` | Time zone of `cron` or `rrule` (`UTC` for Splunk), or `null` |
| `lookback`, `delay` | How far back a run reads, and how long before the run the read ends |
| `clock` | `event` or `ingest` |
| `streaming` | Whether the rule has no runs |

</details>

## The command tree

`opentide --json commands` describes every command: options, types, choices, defaults, environment variables and an example ([`commands`](./commands.md)).

## Output schemas

Each command in that tree has an `output_schema`, a [JSON Schema](https://json-schema.org/draft/2020-12) of the document it prints.

```bash
opentide --json commands > commands.json
jq '{"$defs": ."$defs"} + (.commands[] | select(.path == "validate") | .output_schema)' \
  commands.json > validate.schema.json
opentide --json validate > validate.json
check-jsonschema --schemafile validate.schema.json validate.json
```

The schema also accepts `CommandError`, a run that stopped early, such as on a usage error. Keys may be added at any time; a named key keeps its type.

## Placeholders

`deploy --dry-run` shows the requests a deploy would send ([payloads](./deploy-results.md#payloads)). Where a value is not known yet, it prints a placeholder.

A placeholder is `<KIND:NAME>`. `KIND` is `send-time`, `tenant-read` or `tenant`, and `NAME` is lowercase letters, digits and underscores.

It can sit inside a longer string, as in `"<send-time:minute> */2 * * *"`. Search every string with `<(send-time|tenant-read|tenant):[a-z0-9_]+>`. Do not test for a leading `<` and a trailing `>`: that also matches markup such as `<b>`.

| Placeholder | What a deploy sends in its place |
|---|---|
| `<send-time:minute>`, `<send-time:hour>` | Splunk, `frequency_scheduling = "current"`: the minute and hour when the request is sent |
| `<send-time:timestamp>` | Carbon Black Cloud: the report's send time, a number |
| `<tenant-read:watchlist_id>` | Carbon Black Cloud: the id of the watchlist the report joins |
| `<tenant-read:watchlist>` | Carbon Black Cloud: that watchlist, an object, with the report added to `report_ids` |
| `<tenant-read:version>` | Datadog: the rule's current `version`, a number, sent with a disable |
| `<tenant:url>`, `<tenant:port>`, `<tenant:app>`, `<tenant:api>`, `<tenant:customer_id>`, `<tenant:site_id>`, `<tenant:sigma_source_id>`, `<tenant:yara_source_id>`, `<tenant:org_key>` | The tenant's `setup` value of that key, when the run reaches no tenant of the platform |
| `<tenant:KEY>`, any `setup` key | `setup.KEY` when it names a variable (`$NAME` or `${NAME}`): a dry run resolves no variable |

Only a placeholder that is the whole string may stand for a number or object: `timestamp`, `version` and `watchlist`. All others stand for text.

An entry with a `<tenant:KEY>` placeholder lists its keys in `unresolved.setup`, and the reason in `unresolved.reason`.

A Datadog query that names other rules holds `<rule:UUID>` where the tenant's id goes. Match it with `<rule:[0-9a-f-]+>`.

## Related

- [Exit codes](./exit-codes.md)
- [Global options](./global-options.md)
- [`opentide serve`](./serve.md)
- [Diagnostic codes](./diagnostics.md)
