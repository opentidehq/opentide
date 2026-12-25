---
title: Exit codes
description: What each opentide exit code means, and how to gate CI on them.
---

# Exit codes

Every `opentide` command sets a process exit code so pipelines can gate on results without parsing output. Combine these with `--json` for structured detail.

opentide uses the same result semantics in human and JSON modes: presentation follows `ok` / `status`, while the process exit code is CI policy.

## Codes

| Code | Meaning | Emitted when |
|-----:|---------|--------------|
| `0` | Success | The command completed or intentionally skipped without an operational failure. Success JSON includes `"ok": true`. |
| `1` | Error | Validation/deployment errors, a [`generate` phase](./generate.md#when-a-phase-fails) that raised or logged an error, network/runtime failure, an unexpected error (`failure.code` `internal`, see [JSON output](./json-output.md#an-unexpected-error)), or `--strict` with a warning other than `platform_not_enabled`. Also stdout closed before the output was written (`opentide --json commands | head -c 1`), with no message: the reader is gone. |
| `2` | Usage error | An unknown command or option, a value outside the accepted ones (an `info` section, an `info vocab` name, a `generate` phase, `--type`, `--platform`, `share --target`), a missing required flag, a prompt nobody can answer (`setup` without a terminal, under `--json` or under a coding agent), or an explicitly unsupported command. A `deploy` that would change more rules on a tenant than `max_changed_rules` allows, before it sends anything ([Bulk changes](./deploy.md#bulk-changes)). Also the `validate query --live`, `migrate vocab-scope` and `share` cases below. |
| `3` | Partial success | `share` only: see [Share](#share). |
| `130` | Interrupted | Ctrl-C. One `error: interrupted` line on stderr, no traceback. |

With `--json`, `failure.code` tells the cases of one exit code apart: `usage_unknown_command`, `usage_invalid_choice`, `no_tenant_reached`, `query_unverified`, `share_unreachable`, `deploy_bulk_refused` and so on. `failure` is `null` exactly when the exit code is `0`. The codes are listed in [JSON output](./json-output.md#failure-codes).

Usage errors the command itself detects (an unknown `info` section, `info coverage` without `--technique`, an unknown `generate` phase, `generate docs --changed` with a scope, an invalid `--type`, an unknown `share --target`, a `setup` prompt with no terminal, `validate query` without `--live`, a `rules unreviewed --older-than` that is not a window) exited `1` before this release. They exit `2` now, like the usage errors Click detects.

[`opentide doctor`](./doctor.md#exit-codes) exits `1` when a check fails. With `--live`, that includes a tenant whose credentials are set but which refuses them or does not answer (`connectivity`); a tenant whose credentials are not set is skipped and never fails the run. `--live` with `--offline` exits `2`.

There is no soft-failure exit code. Warnings are listed under `warnings` in JSON (and printed in human mode) and only fail the process when `--strict` is set. Even then, under `validate --strict`, [`platform_not_enabled`](./validate.md#platforms-this-workspace-has-not-enabled) is reported without failing. `lint --strict` fails on every warning it reports; its `lint.toml` sets a code's severity ([Severity per code](./lint.md#severity-per-code)).

`validate query --live` also exits `2` (`failure.code` `no_tenant_reached`) when it reports `skipped` because the plan's rules reached no configured tenant, so no query was sent. That is a check that did not run, not a pass. See [Which tenants are checked](./validate-query.md#which-tenants-are-checked). It exits `2` too (`failure.code` `query_unverified`) when its only failures are queries a tenant answered with a server error or a rate limit: those say nothing about the query, so the check could not tell whether it runs. A rejected query or a timeout still exits `1`. See [Server errors and rate limits](./validate-query.md#server-errors-and-rate-limits).

[`opentide drift`](./drift.md#exit-codes) exits `1` with `drift_found` when a tenant is out of step with the repository (`--allow-drift` exits `0`), and with `drift_incomplete` when nothing drifted but some objects could not be read. Exit `1` is always a finished comparison: a run that could not compare (a configuration that does not load, a failed plan, a report that could not be written) exits `2`. [`opentide drift fix`](./drift.md#opentide-drift-fix) runs that comparison, then exits `1` with `drift_fix_failed` (a deploy failed), `drift_incomplete` (an object was not read) or `drift_unresolved` (a finding had no direction or is only reported), in that order of precedence; a dry run that planned every finding exits `0` with status `planned`.

[`opentide exclusions hygiene`](./exclusions.md#exit-codes) exits `1` with `exclusions_stale` (without `--rearm`, a tenant holds other exclusions than apply today) or `exclusions_rearm_failed`, and `2` when it could not judge.

`opentide backtest` exits `1` only for a result at level `error`: with the bundled configuration nothing is, and `breach = "error"` in `backtest.toml` turns the gate on. A usage error, a `backtest.toml` that fails validation (the failure's code is the file's own, `backtest_unknown_key` and so on) and a checkout `--changed` cannot read exit `2`, never `0`. A tenant whose credentials are unset or refused is `unreachable`, at the `unmeasured` level, not exit `2`. See [`opentide backtest`](./backtest.md#exit-codes).

`migrate vocab-scope` exits `2` (`needs_human_decision`) when values are defined under several stages and need a person to choose; `--force` makes that a success.

## How warnings vs errors work

`validate` grades a run from what it found; `deploy` records its outcome during the run:

| Signal | Set when | Affects |
|--------|----------|---------|
| A validation error | Any issue in the report, or a query a tenant rejected (`validate query --live`) | Exit `1`, `status: failed` |
| A validation warning | Any warning except [`platform_not_enabled`](./validate.md#platforms-this-workspace-has-not-enabled) | Exit `1` with `--strict`; otherwise exit `0` with warnings |
| `DEPLOYMENT_ERROR_RAISED` | Any deployment error | Exit `1`, `status: failed` |
| `DEPLOYMENT_WARNING_RAISED` | Any deployment warning | Exit `0` with warnings |

With `--json`, failures still write one complete object to stdout before exiting. In the [tutorial](../usage/tutorial.md) repository with the dangling `detection_model` from [step 7](../usage/tutorial.md#7-break-it-on-purpose), `opentide --json validate` exits `1` and prints the whole report, trimmed here to its outcome:

```json output-of="opentide --json validate" exit=1 state=dangling-reference
{
  "report": { "ok": false, "issues": ["..."] },
  "ok": false,
  "status": "failed",
  "message": "Validation failed",
  "exit_code": 1,
  "failure": { "code": "issues_found", "message": "Validation failed" }
}
```

Diagnostics use stderr. Automation should parse stdout and evaluate both `ok`/`status` and the process exit code; `exit_code` in the document is the same number.

## Gating CI

```bash
opentide validate --strict   # errors and warnings fail the job, except platform_not_enabled and the Defender advisories waiting on a tenant check
opentide validate            # errors fail; warnings are reported but exit 0
```

For finer control:

```bash
if opentide --json validate > result.json; then
  echo "validation passed"
else
  code=$?
  echo "validation failed with exit code $code"
  [ -s result.json ] && cat result.json
  exit $code
fi
```

## Share

[`opentide share`](./share.md) keeps `0` and `1`, and adds two codes. `2` on share means every object failure was authentication or connectivity (`share_unreachable`). `3` means the run both succeeded and failed (`share_partial`). Skipped objects are not failures. The global `2` usage error still applies to unknown flags, unknown `--type` values and a `--target` that names no configured block.

| Code | Meaning |
|-----:|---------|
| `0` | Nothing failed. An all-skip run exits `0`. `share push --changed` also exits `0` for an empty diff or when no block is enabled |
| `1` | Preflight (configuration, a disabled `--target`, confirmation, `--changed` outside CI or on a pull request; `failure.code` is the `preflight` value) or a non-auth object failure with no success |
| `2` | Every failure is authentication or connectivity, and nothing succeeded |
| `3` | At least one success and at least one failure |

## Related

- [`validate`](./validate.md) — `--strict` and object/query checks.
- [`deploy`](./deploy.md) — deployment errors and warnings.
- [`share`](./share.md) — MISP push, preview, status, and retract.
- [JSON output](./json-output.md) — the document every command prints, and `failure.code`.
- [CI/CD](../usage/workflows/ci-cd.md) — pipelines that gate on these codes.
