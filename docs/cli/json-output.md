---
title: JSON output
description: The JSON document every opentide command prints with --json, its envelope keys, failure codes and output modes.
---

# JSON output

With `--json`, every `opentide` command prints exactly one JSON document on stdout, whether it succeeds, fails, or was called with a typo. Logs go to stderr, at `WARNING` and above (everything with `--debug`), so `opentide --json validate 2>/dev/null` is always parseable. This page describes the keys every document shares. Each command's own keys are on its page.

`--json` works before or after the command: `opentide --json validate` and `opentide validate --json` are the same. So do `--no-color`, `--debug` and `--quiet`. Options that take a value (`--repo`, `--data`, `--proxy`) stay before the command.

```bash
opentide validate --json
opentide --json info --platform sentinel
```

The document is indented when stdout is a terminal, and one compact line otherwise: in a pipe, a file, CI or a coding agent's shell. `OPENTIDE_JSON_INDENT=0` prints one line everywhere and `OPENTIDE_JSON_INDENT=2` indents by two spaces everywhere; any other value is ignored. Either way the document ends in exactly one newline, so `opentide --json validate | jq .summary` and `json.loads` read it the same.

## The envelope

Every document carries these keys next to the command's own. From 1.0 on, the envelope's keys keep their name, type and meaning; new information is only ever added under new keys. A command's own keys follow the same promise from 1.0.

| Key | Type | Meaning |
|-----|------|---------|
| `ok` | bool | `false` when the command failed |
| `status` | str | `completed`, `passed`, `issues`, `skipped` or `failed`; `drift fix` also reports `planned` for a dry run; `exclusions hygiene` reports `passed`, `stale`, `rearm_failed` or `error` |
| `message` | str | The outcome in one sentence |
| `error` | str | On every non-zero exit: the error message, as a string (the `message` unless the command names a more specific error) |
| `warnings` | list[str] | Present when the command has warnings |
| `schema_version` | int | `1`. It changes only if an existing key ever changes meaning |
| `command` | str | The command that ran: `validate`, `validate query`, `generate docs rules`. Empty when no command was recognised |
| `duration_ms` | int | Wall time of the command |
| `exit_code` | int | The process exit code, the same as `$?` |
| `summary` | object | Counts behind the outcome, such as `files` or `errors`. Empty when the command reports none yet. A `deploy`'s counts its rules by action, `unchanged` included ([deploy](./deploy-results.md#unchanged-rules)) |
| `next_actions` | list | Commands worth running next, as a JSON reader runs them: `[{ "command": "opentide --json lint --fix", "reason": "…" }]` |
| `failure` | object or null | Why the command did not exit `0`. `null` exactly when `exit_code` is `0` |

`failure` has five keys:

| Key | Meaning |
|-----|---------|
| `code` | Stable snake_case code to branch on. See below |
| `message` | The error message (the same text as `error` on a failure) |
| `argument` | The input at fault, such as `--type`, `section` or the mistyped command; otherwise `null` |
| `suggestion` | The closest valid value, such as `validate` for `valdate`; otherwise `null` |
| `crash_log` | With `internal`: the path of the redacted crash log, or `null` if it could not be written. Otherwise `null` |

## Failure codes

| Code | Exit | Meaning |
|------|-----:|---------|
| `usage_unknown_command` | 2 | No such command. `suggestion` names the closest one |
| `usage_unknown_option` | 2 | No such option for that command |
| `usage_invalid_choice` | 2 | A value outside the accepted ones: `--platform`, `--type`, `--target`, an `info` section, a `generate` phase, a `--strategy` |
| `usage_invalid_value` | 2 | A value that cannot be used, such as the removed `--plan` or a `rules unreviewed --older-than` that is not a window |
| `usage_missing_option` | 2 | A required option or argument is missing (`--platform`, `--strategy`, `--technique`; `validate query --live` without `--platform`) |
| `usage_needs_input` | 2 | The command would prompt, but nobody can answer: `--json`, no terminal, or a coding agent. The message names the flags that answer the prompt |
| `usage_tui_needs_tty` | 2 | `opentide tui` ran outside the `human` mode or without a terminal on stdin and stdout |
| `usage_error` | 2 | Another usage error, such as options that cannot be combined, or a command group named without its subcommand (`opentide --json mcp`) |
| `usage_watch_needs_tty` | 2 | `validate --watch` under `--json`, a coding agent or `OPENTIDE_OUTPUT=agent`: it redraws a terminal until Ctrl-C, and nobody would see it |
| `no_tenant_reached` | 2 | `validate query --live` sent no query because no configured tenant takes the rules |
| `query_unverified` | 2 | `validate query --live`: no query was rejected and none timed out, but a tenant answered at least one with a server error or a rate limit, which says nothing about the query. `unverified` lists them |
| `deploy_bulk_refused` | 2 | `deploy` would change more rules on a tenant than `max_changed_rules` allows, and was not asked to ([Bulk changes](./deploy.md#bulk-changes)); `bulk` names each tenant, its count and the limit |
| `deploy_unverified` | 1 | `deploy --strict`: a rule the run wrote is not held by its tenant as sent after the verification window; `differences` on its row names the fields ([Verification](./deploy-results.md#verification)). Without `--strict` it is a warning |
| `verify_unreadable` | 1 | `deploy --strict`: a rule the run wrote could not be read back, and none was found different |
| `exclusions_stale` | 1 | `exclusions hygiene` without `--rearm`: a tenant holds other exclusions than apply today ([exclusions](./exclusions.md#exit-codes)) |
| `exclusions_rearm_failed` | 1 | `exclusions hygiene --rearm`: at least one target was not deployed again |
| `exclusion_state_unreadable` | 2 | `exclusions hygiene`, `exclusions list`: a file of `.opentide/states/exclusions/` does not read, so nothing is judged |
| `drift_found` | 1 | `drift`: at least one object on a tenant differs from what the next deploy would send ([drift](./drift.md#exit-codes)); `--allow-drift` exits `0` |
| `drift_incomplete` | 1 | `drift`: no drift was found, but some objects could not be read back; `drift fix`: some objects could not be read, so they were neither compared nor fixed |
| `drift_unresolved` | 1 | `drift fix`: some findings had no direction, conflicted, held a value the repository cannot express, or are in a state 1.0 only reports ([drift fix](./drift.md#exit-codes)) |
| `drift_fix_failed` | 1 | `drift fix`: a deploy failed; what landed is reported in `fixes`, and the rest is left as it was |
| `drift_fix_invalid` | 1 | `drift fix`: a write-back would fail `opentide validate`. Nothing was written and no deploy started |
| `query_rejected` | 1 | `validate query --live`: a tenant refused at least one query as invalid. `rejected` lists them, each with the rule's `file` and `line` |
| `credential_unset` | 1 | `validate query --live`: a tenant's setup names an environment variable that is not set |
| `tenant_unreachable` | 1 | `validate query --live`: a tenant did not answer, so nothing was checked on it. `deploy`: no rule failed and every tenant that failed could not be reached; `tenant` names the first, `unreachable_tenants` every one when several |
| `authentication_failed` | 1 | `validate query --live`: a tenant refused the check itself (its credential or the account's rights), not a query. `deploy`: no rule failed and every tenant that failed refused its credential; `tenant` names the first, `refused_tenants` every one when several |
| `query_check_timeout` | 1 | `validate query --live`: every failed check got no answer within `--check-timeout`. `timed_out` lists them |
| `needs_human_decision` | 2 | `migrate vocab-scope` left values only a person can place |
| `not_implemented` | 2 | A reserved command, such as `deploy metadata` |
| `share_unreachable` | 2 | `share`: every failure was authentication or connectivity |
| `share_partial` | 3 | `share`: some objects were shared and some failed |
| `share_failed` | 1 | `share`: objects failed and none succeeded |
| `scope_no_match`, `api_key_unset`, … | 1 | `share` preflight failures; the code is the `preflight` value |
| `reference_not_found` | 2 | `new`: `--objective` or `--threat` names no object in the catalogue |
| `workspace_not_found` | 1 | `new`, `generate`, `migrate vocab-scope`, `sync sysdig`, `sync splunk`: neither `.opentide/` nor `objects/` is in the folder or above it, so nothing is written |
| `path_exists` | 1 | `new`: the file it would write already exists; it never overwrites |
| `path_not_writable` | 1 | `new`: the folder or the file it would write cannot be written (read-only checkout, permissions) |
| `template_missing` | 1 | `new`: generation ran but wrote no template or schema for the family |
| `doctor_checks_failed` | 1 | `doctor`: at least one check failed. Read `checks` for which |
| `sysdig_sync_failed` | 1 | `sync sysdig`: a tenant could not be read (refused token, unreachable, rate limited for too long, an error answer) or its snapshot written; its snapshot is left as it was. Read each row of `tenants` for its `error` |
| `sysdig_snapshot_drift` | 1 | `sync sysdig --check`: a tenant's snapshot is missing or differs from the tenant; each drifted row of `tenants` lists the files in `changed`, and nothing is written |
| `splunk_sync_failed` | 1 | `sync splunk`: a tenant could not be read or its snapshot written; its snapshot is left as it was. Read each row of `tenants` for its `error` |
| `splunk_snapshot_drift` | 1 | `sync splunk --check`: a tenant's snapshot is missing or differs from the tenant; each drifted row of `tenants` lists the files in `changed`, and nothing is written |
| `issues_found` | 1 | The command failed on what it found: `validate` errors (or warnings under `--strict`), `validate query` errors (or warnings under `--strict`), `lint --strict` findings, `info --strict` load errors. The findings are in the document |
| `engine_unavailable` | 1 | The analysis engine compiled into opentide does not load: `validate query` offline, `lint` (its `queries` check). In `validate`, an `engine_unavailable` issue instead. `advice` names the reinstall command |
| `config_parse` | 1 | A configuration TOML file does not parse. `diagnostics` holds the file, line and column; the text modes draw it as a code frame above the `✗` line |
| `retired_configuration_file` | 1 (`drift`, `drift fix`: 2) | `.opentide/configurations/` holds a file or folder opentide no longer reads (`global.toml`, `schema.toml`, `systems/`); the message names what replaces it |
| `yaml_parse` | 1 | `deploy` or `validate query --live` read a rule file whose YAML does not parse or is not one mapping. The message starts with `path:line:column`, and `diagnostics` holds the file, line and column, as `validate` reports them |
| `not_run` | non-zero | The command was skipped and says why in `message` |
| `command_failed` | 1 | Any other failure |
| `internal` | 1 | An unexpected error: a bug in opentide. See [An unexpected error](#an-unexpected-error) |
| `interrupted` | 130 | [`opentide serve`](./serve.md#cancel): the client cancelled the run |

Exit codes are in [Exit codes](./exit-codes.md). `opentide explain <code>` prints the page for each failure code, as it does for findings ([Diagnostic codes](./diagnostics.md)).

## A usage error

A typo in a command, an option or a value exits `2` with the same document. Case and `-`/`_` do not count against a suggestion: `--type RULE` suggests `rule`. Under `--json` nothing goes to stderr. In this tutorial repository, `opentide --json info rulez` exits `2`:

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

Without `--json` the same error is one line on stderr, with the suggestion under it:

```text output-of="opentide info rulez" exit=2
error: Unknown info section: rulez. Choose rules, threats, objectives, coverage, vocab, catalog.
  help: did you mean "rules"?
```

## An unexpected error

An exception no command handles is a bug in opentide. The run exits `1` and, under `--json`, still prints one document on stdout, with `failure.code` `internal` and `failure.crash_log` naming the log written for it. The message also goes to stderr, for the person reading the terminal. No command in a healthy repository prints this, so the sample is illustrative:

```json illustrative
{
  "error": "RuntimeError: index exploded",
  "ok": false,
  "status": "failed",
  "message": "RuntimeError: index exploded",
  "command": "info",
  "exit_code": 1,
  "failure": {
    "code": "internal",
    "message": "RuntimeError: index exploded",
    "argument": null,
    "suggestion": null,
    "crash_log": "/home/me/.local/state/opentide/crash-20261023T110335102704Z-648.log"
  }
}
```

Where the log goes, what it holds and how to report the bug: [Troubleshooting](../usage/troubleshooting.md#opentide-stops-with-errorinternal).

## The implementation

Every command runs on opentide's Rust core, compiled into the package: `opentide` and `python -m opentide` hand their arguments to it in the process you started, with nothing in between, so Ctrl-C (`error: interrupted`, exit `130`) and SIGTERM reach the command itself (`opentide serve` exits `143`, `opentide mcp start` ends). The same core is the `opentide` binary of the npm package and of `cargo install opentide --features cli`.

The Python implementation each command had is gone, and the variable that chose between the two with it ([#841](https://github.com/opentidehq/opentide/issues/841)). Each command was compared with the Python release it replaced (opentide 0.23.0, and since the 0.28 catch-up opentide 0.28.1) on every documented corpus before its Python implementation went; where the two differ on purpose, the changelog says so. The documents on this site are the contract.

## Progress events

A document arrives when the command ends. To show progress while a long command runs, set `OPENTIDE_PROGRESS=json`: the command also writes one JSON object per line on stderr as it goes. Stdout is unchanged, still exactly one document, so the redirect below keeps both apart.

```bash
OPENTIDE_PROGRESS=json opentide --json generate 2> events.ndjson
```

```json illustrative
{"event":"progress","step":"schemas","done":3,"total":6}
{"event":"tenant","platform":"sentinel","tenant":"prod","status":"ok","rows":120,"elapsed_ms":1800}
```

| Event | Keys | Sent by |
|-------|------|---------|
| `progress` | `step`, `done`, `total` (`null` when unknown) | `generate` and its subcommands: one per finished phase (`schemas`, `templates`, …). `validate`: `objects` as objects are checked, in batches (about 20 per run, and always the last one, where `done` equals `total`), then `queries` once the query check ran. `validate query`: `queries` once the engine checked them offline (`done` and `total` are the number of queries); with `--live`, one step named after the platform (`Microsoft Sentinel queries`) once its tenants answered. `deploy --dry-run`: one per platform, `step` being the platform. `deploy` and the other commands with steps: one per finished step |
| `tenant` | `platform`, `tenant`, `status` (`ok` or `failed`), `rows`, `elapsed_ms`; `label` when the rule holds several queries | `query`: one per tenant and query, as each answers |
| `rule` | `platform`, `tenant` (`null` for a platform deployed as a whole), `id` (the rule's UUID), `status`, `action`, `reason` and `error` as its [result row](./deploy.md) has them; `external_id` when the deploy recorded a vendor id for it, a failed rule's included | `deploy`: one per row of `results`, as the row is decided: a sent rule as it finishes, before the next rule is sent, so a log keeps every new vendor id even when the run is killed before its document; a rule skipped or not attempted, and each rule of a platform deployed as a whole, when the run reports it |

Each event is one line of compact JSON, written whole, in ASCII: a character outside it is a `\u` escape, so the line is JSON whatever stderr's encoding. Log lines share stderr (`OPENTIDE_LOG_JSON=1` makes them JSON too), so a reader keeps the lines whose `event` is `progress`, `tenant` or `rule`. Under [`opentide serve`](./serve.md) the same events arrive as `progress` notifications instead of on stderr.

## Output modes

opentide decides once per command who is reading. The first rule that matches wins:

| Order | Rule | Mode |
|------:|------|------|
| 1 | `opentide mcp start`, `opentide lsp start` or `opentide serve` | `mcp`: stdout carries nothing but JSON-RPC |
| 2 | `--json` | `json`: one document on stdout |
| 3 | `OPENTIDE_OUTPUT` is `json`, `agent`, `plain` or `human` | that mode |
| 4 | A coding agent is detected | `agent` |
| 5 | stdout is not a terminal, `NO_COLOR`, `FORCE_COLOR=0` or `--no-color`, `TERM=dumb`, or CI | `plain` |
| 6 | Otherwise | `human` |

`OPENTIDE_OUTPUT=json` is the same as passing `--json` to every command.

`plain` is `human` without colour or animation. Off a terminal (a pipe, a file, CI), its lines are never wrapped, so a long path stays on one line, and it writes no escape codes. At a terminal, which selects `plain` with `NO_COLOR`, `FORCE_COLOR=0`, `--no-color` or `TERM=dumb`, its lines wrap at the terminal's width, as `human` lines do, and it keeps bold and dim text, as [NO_COLOR](https://no-color.org/) allows (those switches turn colour off, not emphasis); under `TERM=dumb` it writes no escape codes.

`agent` is `plain` that never wraps, at a terminal too, plus: a command that would prompt exits `2` at once with `usage_needs_input` and names the flags that answer the prompt, and a failure ends with `tip: add --json for machine-readable output`. Agents are detected from `AI_AGENT` first, then `CLAUDECODE`, `CURSOR_AGENT`, `GEMINI_CLI`, `CODEX_CI`, `COPILOT_AGENT`, `COPILOT_CLI`, `OPENCODE`, `AMP_CURRENT_THREAD_ID`, `AUGMENT_AGENT` and `CLINE_ACTIVE`. Detection changes presentation only: it never relaxes a confirmation, a `--yes` requirement or a strategy check.

## Human output

Without `--json`, a command prints its warnings first (`warning: …` on stderr), then exactly one outcome line, then at most three next steps:

```text illustrative
warning: Query validation reported warnings for sentinel
✓ Query validation passed for sentinel
```

`validate` and `lint` print each finding as a code frame before the outcome line, and their outcome line counts them (`✗ 2 errors in 1 file · 3 objects checked · 0.9s`). See [Diagnostic codes](./diagnostics.md).

In JSON, every `validate`, `validate query` and `lint` finding carries `path`, `line`, `column`, `end_line` and `end_column`: one-based, columns in Unicode code points, the span from (`line`, `column`) up to (`end_line`, `end_column`), `end_column` exclusive and on `end_line`. `end_line` equals `line` for a span on one line. An editor maps them to a range as they are ([validate](./validate.md#diagnostic-fields), [lint](./lint.md#json-findings)).

| Line | Meaning |
|------|---------|
| `✓ …` | Done |
| `! …` | Done, with issues |
| `Skipped: …` | Nothing was done, and why |
| `error: …` | Failed (stderr), followed by indented `note:` and `help:` lines |
| `→ …` | A next step: the command to run, and why |

opentide writes UTF-8 on every stream (the Windows console through its wide API): the glyphs print as shown whatever the console's code page.

## The backtest document

`opentide backtest` prints one report: `window` (`from`, `to` as RFC 3339 instants of whole UTC days, and `days`), `results` and `summary`, the number of results with each status, every status listed. The MCP tool `backtest_rule` returns the same document. A result is one rule on one tenant, its keys in this order:

| Key | Type | Meaning |
|-----|------|---------|
| `rule` | object | `uuid`, `name` and `path` of the rule's file |
| `platform`, `tenant` | str | Where it was measured |
| `status` | str | `skipped`, `unreachable`, `unsupported`, `would_deactivate`, `excepted`, `grandfathered`, `over`, `incomplete`, `no_data` or `within`: the first that applies |
| `level` | str | `off`, `info`, `warning` or `error`: what the result does to the check. Only `error` exits `1` |
| `reason` | str or null | Why a `skipped` result was skipped: `unchanged`, `retired` or `not_counted` |
| `fidelity` | str or null | `native`, `replayed` or `estimated`; `null` for a result nothing was measured for |
| `plan` | str or null | `native`, `folded`, `per_run` or `estimate` |
| `window` | object | The effective window, as above |
| `schedule` | object or null | `every` (`null` for cron and streaming), `lookback`, `delay` as `backtest.toml` writes durations, and `runs` |
| `alerts` | int | The alerts over the window |
| `daily_mean` | number | Alerts a day over the days measured, to one decimal |
| `daily_peak` | object or null | `date` and `alerts` of the busiest whole UTC day |
| `daily` | list[int] | Alerts per day, first day first |
| `interval` | object or null | A sampled result: `daily_mean` and `daily_peak`, each `{low, high}`, the 90% interval |
| `source_events` | int or null | Events in the rule's source over the window |
| `lower_bound` | list[str] | Why the count may be too low: `truncated`, `aborted`, `partial`, `timed_out`, `quota_exhausted`. Empty when it is exact. Under a `<`, `<=`, `==` or `!=` trigger a cut read can also be too high: the result is then `incomplete` and the count is no bound |
| `notes` | list[str] | What else a reader should know: `clipped`, `retention_unknown`, `sampled`, `streaming`, `retention_limit`, `self_check_mismatch`, `time_relative_query`, `state_reset`, `exception_pending`, `exception_expired`, `config_changed`, `job_may_remain` |
| `queries_sent` | int | Queries sent to the tenant for it |
| `base` | object or null | The base version's `daily_mean` and `daily_peak`, when it was measured |
| `budget` | object | The limits it was held to: `daily_mean`, `daily_peak`, `max_increase` (`null` when not checked), `breach`, `unmeasured`, `estimated_breach`, `grandfather`, and `from`, the source of each key: `[budget]`, `override <name>`, `exception <name>` or `as breach` |
| `breaches` | list[str] | The limits it breached: `daily_mean`, `daily_peak`, `max_increase` |
| `exception` | object or null | `name`, `owner` and `expires` of the exception that applies or is noted |
| `samples` | list | With `--samples N` only: up to N `{key, alerts}`, the noisiest grouping keys. Never in Markdown or SARIF |
| `cause` | str | An `unreachable` result only: why, and the variables to set. Never a secret and never what the platform answered |
| `exclusions` | list | With `--exclusions` only, but for a retired or unchanged rule: one object per exclusion that applies, with its `name`, `source`, `owner` and `expires`, the `outcome` (`removes`, `removes_nothing`, `overlaps` or `unknown`), `alerts_removed` (`null` when not known), `at_least` and `estimated`, then `overlaps_with` and `cause` when set. See [What each exclusion removes](./backtest.md#what-each-exclusion-removes) |

A report holds counts, never rows. See [Output](./backtest.md#output) for the table, Markdown and SARIF.

### The backtest plan

`opentide backtest --plan --format json` prints `mode: "plan"`, `selection`, `window` and `entries`, one per rule on each tenant it reaches (with `unrouted` for the rules that reach none). An entry's `disposition` is `measure`, `unsupported`, `retired` or `invalid`, and a `measure` entry has a `schedule`, the `alert_model` it extracts to, `retention`, `source`, the `unverified` behaviours and `not_counted`. The `schedule` object has these keys, in this order:

| Key | Type | Meaning |
|-----|------|---------|
| `every` | str or null | The period of an interval schedule, as `backtest.toml` writes durations; `null` for a cron, a recurrence and a streaming schedule |
| `cron` | str or null | A cron schedule's expression, as the block states it (Splunk, Graylog); `null` otherwise |
| `rrule` | str or null | A recurrence rule, as the block states it (Datadog `schedule.rrule`); `null` otherwise |
| `zone` | str or null | The time zone a `cron` or an `rrule` is read in (`UTC` for a Splunk cron); `null` otherwise |
| `lookback`, `delay` | str | How far back a run reads, and how long before the run the read ends |
| `clock` | str | `event` or `ingest` |
| `streaming` | bool | Whether the rule has no runs |

## The command tree

`opentide --json commands` describes every command an agent can run, with its options, types, choices, defaults, environment variables and an example. See [`opentide commands`](./commands.md).

## Output schemas

Each command in `opentide --json commands` carries `output_schema`: the [JSON Schema](https://json-schema.org/draft/2020-12) of the document it prints. It is `anyOf` the command's own results and `CommandError`, each a `$ref` into the `$defs` of the same document. `CommandError` is a run that stopped before it had a result: a usage error, or a configuration file that does not parse. To check a document against its command's schema:

```bash
opentide --json commands > commands.json
jq '{"$defs": ."$defs"} + (.commands[] | select(.path == "validate") | .output_schema)' \
  commands.json > validate.schema.json
opentide --json validate > validate.json
check-jsonschema --schemafile validate.schema.json validate.json
```

The schemas allow keys they do not name, because new keys are added without notice. A key a schema names keeps its type.

## Placeholders

A value a command cannot know when it prints is a placeholder in its place. `deploy --dry-run` writes them in the requests a deploy would send ([Payloads](./deploy-results.md#payloads)).

A placeholder is `<KIND:NAME>`, where `KIND` is `send-time`, `tenant-read` or `tenant` and `NAME` is lowercase letters, digits and underscores. It can sit anywhere inside a string, alone or among other text, as in `"<send-time:minute> */2 * * *"` or `"<tenant:url>/web/api/v2.1/cloud-detection/rules"`. Find placeholders with the pattern `<(send-time|tenant-read|tenant):[a-z0-9_]+>`, anywhere in every string. Do not test whether a whole string starts with `<` and ends with `>`: that misses the placeholders inside longer strings, and it takes a real value written as markup (a description such as `<b>`) for one.

Only a placeholder that is the whole string can stand for a value of another type: `<send-time:timestamp>` and `<tenant-read:version>` stand for a number and `<tenant-read:watchlist>` for an object. Every other placeholder stands for text.

| Placeholder | What a deploy sends in its place |
|---|---|
| `<send-time:minute>`, `<send-time:hour>` | Splunk: the minute and hour of a `frequency` schedule read from the clock as the request is sent (`frequency_scheduling = "current"`); a drawn schedule's come from the rule's UUID and are shown |
| `<send-time:timestamp>` | Carbon Black Cloud: the report's `timestamp`, the time it is sent, a number |
| `<tenant-read:watchlist_id>` | Carbon Black Cloud: the id of the watchlist the new report joins, read from the tenant |
| `<tenant-read:watchlist>` | Carbon Black Cloud: that watchlist as the tenant holds it, an object, with the report's id added to `report_ids` |
| `<tenant-read:version>` | Datadog: the `version` of the rule the tenant holds, a number, sent with a disable |
| `<tenant:url>`, `<tenant:port>`, `<tenant:app>`, `<tenant:api>`, `<tenant:customer_id>`, `<tenant:site_id>`, `<tenant:sigma_source_id>`, `<tenant:yara_source_id>`, `<tenant:org_key>` | The tenant's `setup` value of that key, when the run reaches no tenant of the platform |
| `<tenant:KEY>`, any `setup` key | The tenant's `setup.KEY` when it names an environment variable (`$NAME` or `${NAME}`): a dry run resolves no variable, set or not |

A Datadog query that names other rules in `rules` also holds `<rule:UUID>`, in the place of the id the tenant gave the rule `UUID`: match it with `<rule:[0-9a-f-]+>`.

The entry that holds a `<tenant:KEY>` placeholder lists its keys in `unresolved.setup`, with the reason in `unresolved.reason`.

## Related

- [Exit codes](./exit-codes.md)
- [Global options](./global-options.md)
