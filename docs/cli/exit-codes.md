---
title: Exit codes
description: Gate a pipeline on what an opentide command reports through its exit code.
---

# Exit codes

Every command ends with an exit code. A pipeline can gate on it without reading the output.

## The codes

| Code | Meaning | When |
|-----:|---------|------|
| `0` | Success | The command finished, or skipped on purpose. Warnings alone stay `0` |
| `1` | Failed | Validation or deployment errors, network or runtime failures, a [bug in opentide](./json-output.md#an-unexpected-error) |
| `2` | Usage error, or nothing could be checked | A wrong command, option or value, or a case [listed below](#commands-with-their-own-rules) |
| `3` | Partial success | [`share`](#share) only |
| `130` | Interrupted | Ctrl-C. Prints `error: interrupted`, with no traceback |

With `--json`, `exit_code` repeats the number, and [`failure.code`](./json-output.md#failure-codes) says which case it is. `failure` is `null` exactly when the code is `0`.

A command also exits `1`, silently, when stdout closes before the output is written, as in `opentide --json commands | head -c 1`.

### Usage errors

These exit `2`:

- An unknown command or option.
- A value outside the accepted ones, such as `--platform`, `--type` or a `generate` phase.
- A missing required flag.
- A prompt nobody can answer: `setup` without a terminal, under `--json` or under a coding agent.
- A command that is not implemented.

## Gate a pipeline

Errors fail `validate`. Warnings are reported and exit `0`:

```bash
opentide validate
```

With `--strict`, warnings fail too:

```bash
opentide validate --strict
```

`--strict` also fails a full run that finds no objects, unless you pass `--allow-empty`. Some warnings never fail it: [`platform_not_enabled`](./validate.md#platforms-this-workspace-has-not-enabled), `exclusion_expiring`, `exclusion_expired` and `leql_catalogue_not_synced`.

`lint --strict` fails on every warning it reports. Set a code's severity in [`lint.toml`](./lint.md#severity-per-code).

### Read the result in a script

A failed run still prints one complete JSON document on stdout. Parse stdout, and keep the exit code:

```bash
if opentide --json validate > result.json; then
  echo "validation passed"
else
  code=$?
  cat result.json
  exit $code
fi
```

For example, take the [tutorial](../usage/tutorial.md) repository with the broken reference of [step 6](../usage/tutorial.md#6-break-a-link-on-purpose). This run exits `1`, shown here trimmed to its outcome:

```bash
opentide --json validate
```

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

## Commands with their own rules

| Command | Exits `1` | Exits `2` |
|---------|-----------|-----------|
| [`deploy`](./deploy.md) | A deployment error. Deployment warnings stay `0` | More rules than [`max_changed_rules`](./deploy.md#bulk-changes). Nothing is sent |
| [`validate query --live`](./validate-query.md) | A refused query or a timeout | No tenant reached, or a tenant answered only with server errors or rate limits |
| [`drift`](./drift.md#exit-codes) | A tenant differs, or an object could not be read | The comparison could not run |
| [`exclusions hygiene`](./exclusions.md#exit-codes) | A tenant holds stale exclusions, or a re-arm failed | It could not judge |
| [`backtest`](./backtest.md#exit-codes) | A result at level `error` | A usage error, an invalid `backtest.toml`, or `--changed` cannot read the checkout |
| [`doctor`](./doctor.md#exit-codes) | A check failed | `--live` with `--offline` |
| `migrate vocab-scope` | A failure | A value needs a person to place it. `--force` makes this `0` |

- **`validate query --live`** with exit `2` did not check your queries. Do not read it as a pass. See [which tenants are checked](./validate-query.md#which-tenants-are-checked).
- **`drift`** exit `1` is always a finished comparison. `--allow-drift` exits `0` when tenants differ. [`drift fix`](./drift.md#opentide-drift-fix) exits `1` when it cannot settle everything.
- **`backtest`** fails on no result by default. Set `breach = "error"` in `backtest.toml` to gate on budgets. An unreachable tenant is a result, not exit `2`.

## Share

| Code | When |
|-----:|------|
| `0` | Nothing failed, including a run that skipped everything. `share push --changed` with nothing changed or nothing enabled is `0` too |
| `1` | A preflight check failed, or an object failed for a reason other than authentication, with no success |
| `2` | Every failure is authentication or connectivity, and nothing succeeded |
| `3` | At least one success and at least one failure |

Preflight covers configuration, a disabled `--target`, confirmation, and `--changed` outside CI or on a pull request. A `--target` that names no configured block is a usage error (`2`).

## Related

- [JSON output](./json-output.md)
- [validate](./validate.md)
- [CI/CD](../usage/workflows/ci-cd.md)
