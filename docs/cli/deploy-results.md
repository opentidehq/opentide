---
title: Deploy results
description: Read what a deploy printed or returned as JSON, and check that each tenant holds your rules.
moved:
  connectors-and-status-promotion: /docs/usage/concepts/statuses-and-strategies/#promotion-on-merge
---

# Deploy results

A deploy prints a plan, then one line for each rule as the tenant answers. With `--json` you get the same facts as one document.

## Output

A dry run prints the plan only. This one comes from the [tutorial](../usage/tutorial.md) repository, which has no tenant set up yet:

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all"
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  CI key used outside CI  …000000000001  status STAGING

Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete
  help: add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
warning: sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop
dry run, nothing sent
```

### Plan rows

| Row | What a deploy would do |
|-----|------------------------|
| `+ create` | Create the rule |
| `~ update` | Update the rule |
| `+ create or update` | Write the rule, whether or not the tenant has it |
| `- disable` | Turn the rule off |
| `× delete` | Delete the rule |
| `✓ unchanged` | Nothing: the tenant already holds it (dry run of a Microsoft Defender rule with credentials) |
| `○ absent` | Nothing: there is no rule to disable (Microsoft Defender with credentials) |
| `~ replace (…)` | Create a new rule and retire the old one ([Sysdig](../usage/platforms/sysdig.md)) |
| `✗ would fail` | Nothing: the rule does not [compile](#rules-that-would-fail) |

- SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps, Datadog and platform plugins assign their own rule ids. Their rows say `create` or `update`, predicted from [deployment state](../usage/concepts/deployment-state.md).
- The other platforms write by the rule's UUID or title, so their rows say `create or update`.
- Rows follow the order a real run sends them: macros and lists, then rules, then deletions.

## A real run

A real run prints the plan's header and tally, then a line for each rule as the platform answers. On a terminal, a live row shows the rule it is waiting on. This sample is illustrative, not captured output:

```text illustrative
Deploy plan · strategy PREVIEW · 1 platform, 1 tenant
Plan: 0 to create, 0 to update, 14 to create or update, 0 to disable, 0 to delete

Deploying to sentinel / contoso · 14 rules
  [ 1/14] ✓ created   CI key used outside CI                      0.4s
  [ 2/14] ✓ unchanged Staging Promote Rule                        0.3s
  [ 3/14] ✗ failed    Password spray from a single source IP      HTTP 400: Failed to parse query: syntax error near '|'
  [ 4/14] · skipped   New service installed on domain controller  not attempted after a failure
  ...
✗ sentinel · 2 deployed, 1 failed, 11 not attempted · 1.2s
✗ Deployment failed · 1 created, 1 unchanged · 1 failed, 11 not attempted · 1.2s
```

Platforms deploy one after another. Up to four tenants of a platform deploy at once, so their lines can interleave under repeated headers. A platform plugin's tenants deploy one at a time.

`--quiet` hides deployed and skipped rules, never failures.

### What each line means

| Line | Meaning |
|------|---------|
| `✓ created`, `✓ updated`, `✓ disabled`, `✓ deleted` | The platform accepted the change |
| `✓ deployed` | Accepted, on a platform where opentide cannot tell a create from an update |
| `✓ unchanged` | The tenant already held the rule, so nothing was written |
| `✗ failed` | The platform, or planning, refused the rule. The line has the message and HTTP status |
| `· skipped` | The rule was not sent. The line says why |

A `· skipped` line has one of these reasons:

| Reason | Meaning |
|--------|---------|
| `no <platform> tenant takes its status <STATUS> (<STRATEGY> strategy)` | No tenant accepts the status's strategy, often a status that promotion just wrote |
| `its tenants list names no <platform> tenant that takes its status …` | The rule's `tenants` names only unconfigured tenants, or ones that do not accept the strategy |
| `… are manual, and its tenants list does not name them` | A `manual` tenant takes a rule only when the rule names it |
| `no carbon_black_cloud query` | The rule's Carbon Black Cloud block has no `query`, so there is no report to send. `opentide validate` refuses such a block |
| `not attempted: tenant <name> failed` | The tenant failed, so the rule was never sent to it |
| `not attempted after a failure` | The run stopped, on an interrupt or a failure of the run itself |

A rule is also skipped for an `INERT` status, a Sigma rule on a YARA tenant, or a retirement that never reached the tenant.

### When a rule or a tenant fails

- **A rule the tenant refuses** is `failed`, and the other rules still deploy. A `403` on one write is such a failure.
- **A tenant that fails** stops, and the other tenants go on. A tenant fails when it cannot be reached or signed in to, or refuses the key.
- **A tenant that fails before taking anything** leaves all its rules `not attempted`. The run ends with `error: Deployment to <platform> failed on tenant <name>: …`.
- **A tenant that fails after a write may have landed** marks that rule `failed` and the rest `not attempted`. A write may have landed after a dropped connection, a `5xx` or no answer.

Examples of failing before any write are an unset credential, a refused connection, a bad certificate or a sign-in with no token.

A platform plugin sends its own requests. Once it has been called for a rule, a tenant failure counts against that rule.

### Exit codes

| Exit | When |
|------|------|
| `0` | Every rule was sent or skipped, or there was nothing to do |
| `1` | A rule or a tenant failed, or `--strict` found an unverified rule |
| `2` | A usage error, or the [bulk limit](./deploy.md#bulk-changes) stopped the run |
| `130` | You interrupted the run with Ctrl-C |

`failure.code` in `--json` says what went wrong:

| `failure.code` | Meaning |
|----------------|---------|
| `issues_found` | At least one rule failed, whatever else failed too |
| `authentication_failed` | Every failed tenant refused its credential (HTTP `401` or a refused role) |
| `tenant_unreachable` | Every failed tenant could not be reached |
| `command_failed` | Another tenant failure, or tenants that failed for different reasons |

`authentication_failed` names the first tenant in `tenant` and all of them in `refused_tenants`. `tenant_unreachable` does the same with `unreachable_tenants`. A slow tenant, an unset variable or a gateway error gives `command_failed`.

### The last line

Each platform ends with its counts, then one outcome line for the run:

```text illustrative
✓ Applied 91 rules to 1 tenant · 60 created, 31 unchanged · 0 failed, 0 not attempted · 1m56s
```

The outcome line always counts `failed` and `not attempted`, and shows the time. Splunk macros and Sysdig macros and lists are counted apart, once each: `Applied 1 rule and 2 macros to 1 tenant`.

Logs name a tenant by its `name`, and redact hosts, ids and credentials. A crash log and a pull request finding also hide the name.

## JSON output

`--json` prints one document and no line for each rule. Here is a dry run:

```bash
opentide --json deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```json output-of="opentide --json deploy --platform sentinel --dry-run --strategy PREVIEW --all"
{
  "deployed": [],
  "dry_run": true,
  "plan": { "sentinel": ["00000000-0000-4000-8003-000000000001"] },
  "payloads": {
    "sentinel": [
      {
        "uuid": "00000000-0000-4000-8003-000000000001",
        "name": "CI key used outside CI",
        "api_request": "..."
      }
    ]
  },
  "missing_tenants": {
    "sentinel": ".opentide/configurations/platforms/sentinel.toml"
  },
  "advice": "add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml",
  "ok": true,
  "status": "completed",
  "message": "Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete",
  "warnings": [
    "sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop"
  ]
}
```

| Key | What it holds |
|-----|---------------|
| `ok`, `status`, `message`, `warnings` | The outcome |
| `failure`, `failures`, `error` | What failed. A tenant entry in `failures` has `platform`, `tenant` and `error` |
| `dry_run` | `true` for a plan. A real run has `false` and no `payloads` |
| `scope` | `selected` with `--uuid` or `--file` |
| `strategies`, `plan` | The run's strategies, and the rule UUIDs for each platform |
| `changes` | The plan, one row for each rule and tenant |
| `results` | A real run's outcome, one row for each rule and tenant |
| `summary` | Counts |
| `tenants` | Dry run: the tenants a real deploy would reach, and the rules each gets |
| `unrouted` | Rules no tenant takes: `platform`, `uuid`, `reason` |
| `skipped` | Rules a status kept out: `rule`, `uuid`, `platform`, `status`, `strategy` |
| `deployed` | Platforms that were deployed |
| `unmatched` | `--uuid` or `--file` values that matched no rule |
| `bulk` | Tenants over the [bulk limit](./deploy.md#bulk-changes) |
| `retirable` | Rules to retire that need [`--prune`](./deploy-cleanup.md#deleted-rule-files) |
| `payloads`, `diagnostics` | [The requests](#payloads), and [the rules that would fail](#rules-that-would-fail) |

A rule that no tenant takes has no row in `changes`, and raises a warning.

### Rows of `changes`

| Key | Meaning |
|-----|---------|
| `action` | `create`, `update`, `upsert` (create or update), `disable`, `delete` or `adopt` (create or adopt) |
| `fails` | `true` for a rule that would fail |
| `exclusions` | The rule's [exclusions](#exclusions) for this tenant |
| `retired`, `deselected` | A [retirement](./deploy-cleanup.md#deleted-rule-files), and one for a tenant the rule dropped |
| `kept`, `reason` | A rule a pull request run leaves to production |
| `outcome`, `changed` | Microsoft Defender dry run with credentials |
| `replaces`, `replaces_name`, `policies` | Sysdig replacements and policies |

### Rows of `results`

Rows are in the order they were sent, with rules never reached last. A pipeline can post them as a summary, or retry what failed. This sample is illustrative:

```json illustrative
{
  "status": "failed",
  "message": "Deployment failed · 1 created, 1 unchanged · 1 failed, 11 not attempted · 1.2s",
  "results": [
    {
      "id": "00000000-0000-4000-8003-000000000402",
      "name": "Password spray from a single source IP",
      "platform": "sentinel",
      "tenant": "contoso",
      "action": "upsert",
      "status": "failed",
      "seconds": 0.353,
      "error": "HTTP 400: Failed to parse query: syntax error near '|'",
      "reason": null
    }
  ]
}
```

| Key | Meaning |
|-----|---------|
| `status` | `deployed`, `failed`, `skipped` or `not_attempted` |
| `action` | The planned action, or `unchanged` |
| `seconds` | Time for the rule. `0` when nothing was sent, `null` when the platform reports no per-rule time |
| `error`, `reason` | Why it failed or was skipped |
| `external_id` | The vendor id this run saved, shown as `id 4321` on the line |
| `adopted` | `true` when the rule was found on the tenant [by its marker](./deploy-cleanup.md#rules-found-by-their-marker) |
| `removed` | Splunk: saved searches deleted because an earlier rule name left them |
| `changed` | Datadog and Microsoft Defender: the properties that differed on the tenant |
| `verified`, `verification`, `differences`, `verify_reason` | Set by [verification](#verification) |

- An unchanged rule has `status` `deployed` and `action` `unchanged`.
- On Elastic, Sentinel and Microsoft Defender, a sent `upsert` reads `create` or `update`.
- A Datadog or Sysdig rule missing from the tenant is created again: `action` is `create`, and `reason` is `recreated: missing on tenant`.
- A rule found by its marker has `reason` `adopted: found on tenant by its opentide marker`.

`summary` always holds `create`, `update`, `upsert`, `disable`, `delete`, `unchanged`, `failed`, `skipped`, `not_attempted`, `seconds`, `platforms` and `tenants`. A dry run adds `adopt` and `fail`. A run that verifies adds `verification`.

## Payloads

On a dry run, `payloads` shows what a real deploy would send for each rule. Use it to review a change, or to feed your own tooling.

| Key | Meaning |
|-----|---------|
| `api_request` | The request for the first tenant the rule goes to |
| `tenant` | That tenant's name |
| `bodies` | One entry for each tenant, when the rule goes to several |
| `unresolved` | The values a dry run could not fill in |

Each tenant's request is compiled with its `[[modifiers]]`, exclusions and tags, so `bodies` can differ. The CI step summary then shows `body differs by tenant: eu, ap | us`.

A tenant that is sent no body has `null` in `bodies`. This is a rule to delete, or a rule to disable that has no saved id.

For a rule that already has a saved id, the request shown is the create's, while the deploy updates.

### Shape by platform

| Platform | `api_request` |
|----------|---------------|
| Sentinel | The ARM alert rule body, with `warnings` for changed techniques |
| Elastic | `{"payload": <Kibana rule body>, "block": <the rule's elastic block>}` |
| Sysdig | The `/api/secure/rules` body, with `policies` beside it |
| Bitdefender | The `createCustomRule` JSON-RPC body |
| Exabeam, Graylog | The create request, `{"method", "path", "body"}` |
| Google SecOps | The `rules.create` body |
| Datadog | The create request. Rules named in a query read `<rule:UUID>` |
| Microsoft Defender, SentinelOne, CrowdStrike, HarfangLab, Splunk, Carbon Black Cloud | A list of `{"method", "url", "body"}` requests, in order. `[]` means nothing is sent |

Splunk sends each body as a form, not as JSON, so numbers and booleans reach it as text. Splunk and Carbon Black Cloud look the rule up first. `api_request` is what a tenant without the rule receives.

### Placeholders

A value a dry run cannot know appears as `<KIND:NAME>`, for example `<tenant:url>` or `<send-time:minute>`. Replace each one before you send a request yourself. [Placeholders](./json-output.md#placeholders) lists them all and says how to find them.

A `setup` value that names an environment variable stays a placeholder, so a dry run prints no secret. An unset variable is only a warning.

### Rules that would fail

A rule that cannot compile for any tenant fails the dry run, which exits `1`. The plan shows a code frame above the tally:

```text
error[compile_empty_block]: 'response' is empty, so Sentinel cannot read 'alert_severity'
  ╭─▶ objects/rules/ci-key-used-outside-ci.yaml
  ╰─ help: set response.alert_severity, or configurations.sentinel.alert.severity

Plan: 0 to create, 0 to update, 0 to disable, 0 to delete, 1 would fail
dry run, nothing sent
```

In `--json`, the rule's payload has `status` `failed`, a `code`, an `error`, a `help` and a `null` `api_request`. `diagnostics` adds `severity`, `path`, `platform`, `uuid` and `name`. An error for one tenant ends with `(tenant 'name')`.

The codes are `compile_missing_field`, `compile_empty_block`, `compile_invalid_value`, `compile_invalid_rule` and `compile_failed`.

## ATT&CK techniques

Where a platform block has a technique list, the list you set is sent. Otherwise the techniques come from the rule's `detection_model`: the objective's `mitre_attack`, or else its threats'. The two are never merged, and `techniques: []` counts as unset.

| Platform | What is sent |
|----------|--------------|
| [Sentinel](../usage/platforms/sentinel.md#sentinel-techniques) | `alert.techniques` and `alert.tactics`, else the inherited ones |
| [Microsoft Defender](../usage/platforms/microsoft-defender.md#microsoft-defender-techniques) | `alert.techniques` as the alert's `tactics`, else the inherited ones |
| CrowdStrike | `details.tactic` and `details.technique`, only when set. Nothing is inherited |
| Splunk, Elastic, Google SecOps, Exabeam, Bitdefender, Graylog, Sysdig | The rule's `techniques` plus inherited ones, without duplicates |
| Datadog | The same, as `technique:` and `tactic:` tags |
| Carbon Black Cloud | Inherited techniques, as report tags |
| SentinelOne, HarfangLab | None |

## Exclusions

Deploy compiles a rule's `exclusions`, and matching entries of [`exclusions.toml`](../usage/configuration.md#exclusions), into what it sends ([per platform](../usage/concepts/exclusions.md#what-each-platform-compiles)).

- An entry applies through its `expires` date, inclusive, in UTC, read once when the run starts.
- Entries with `enabled: false`, or scoped to other `tenants`, are left out.
- On a platform that compiles none, a matching `exclusions.toml` entry fails the rule (`exclusion_unsupported`). Deletions still go ahead.

### See what applies

Each plan row says what its tenant gets:

- `excludes scanner (rule, until 2027-06-30)`
- `old expired 2026-01-01 (rule)`
- `off disabled (rule)`

In `--json`, each row of `changes` has an `exclusions` list:

| Key | Meaning |
|-----|---------|
| `name`, `reason`, `owner` | From the entry |
| `source` | `rule`, or `workspace` for `exclusions.toml` |
| `mode` | `inline` |
| `status` | `applied`, `expired` or `disabled` |
| `expires` | The date, or `null` |

### Which rules an edit of `exclusions.toml` selects

A change-based run also deploys each rule whose applicable entries changed, on the tenants where they changed. Adding or deleting the file counts. A new `reason` or `owner` selects nothing.

These rules count toward the bulk limit and are not promoted.

### What is recorded

A run that saves state writes what each tenant holds to `.opentide/states/exclusions/<uuid>.json`. Commit that folder.

- Local runs, the production job and `--persist-state-externally` runs record. Dry runs and pull request runs do not.
- Each applied entry has its `name`, `source`, `expires` and `digest`.
- A rule with no applied entry, or a deleted rule, loses its list.
- An unreadable file warns `exclusion_state_unreadable` and is replaced. A folder git ignores warns `deployment_state_ignored`.

## Verification

A platform can accept a write and still not keep it: a field is dropped, a value rewritten, or a rule created disabled. After the last write, deploy reads each written rule back and compares it, as [`opentide drift`](./drift.md) does. `--no-verify` turns this off.

- It reads rules that were created, updated, disabled or deleted, including `--prune` deletions.
- It skips failed, skipped and unchanged rules, and macros and lists.
- A deleted rule is read to see that it is gone.
- A dry run verifies nothing.

A rule that does not match yet is read again after 1, 2, 4, 8 and 15 seconds: 30 seconds for each tenant. Ctrl-C ends the wait, and rules not yet matched are `unreadable`. Verification never writes a rule again.

### Verification results

| `verification` | `verified` | Meaning |
|---|---|---|
| `verified` | `true` | The tenant holds the rule as sent, or a deleted rule is gone |
| `unverified` | `false` | The tenant did not match when the wait ended |
| `unreadable` | `null` | The read failed. `verify_reason` says why |
| `unsupported` | `null` | The platform cannot read a rule back (a plugin without an auditor) |

A rule that was not read has `verified: null` and no other verification key.

`differences` lists each field as `{path, kind, expected, observed}`, with secrets masked. For an unverified rule, `verify_reason` is one of:

| `verify_reason` | Meaning |
|-----------------|---------|
| `missing` | The rule is not there |
| `lingering` | A deleted rule is still there |
| `no_field_identified` | The platform found a difference but named no field |

A read that fails on authentication or connection stops that tenant, and its remaining rules are `unreadable`.

### Warnings and `--strict`

| Warning | With `--strict` |
|---------|-----------------|
| `deploy_unverified: <platform>/<tenant>: <name> is not held as sent: <paths>` | Exit `1`, `failure.code` `deploy_unverified` |
| `verify_unreadable: <platform>/<tenant>: <name> could not be read back: <reason>` | Exit `1`, `failure.code` `verify_unreadable` |
| `verify_unsupported: <platform>: <n> rules cannot be read back` | Never fails the run |

Without `--strict`, the exit code is the deploy's own. A failure the deploy already had keeps its code.

For `deploy_unverified`, run `opentide drift` later. A platform that applies writes slowly then shows in sync. A field that stays different is one the platform does not take. For `verify_unreadable`, give the account the right to read the rule, or pass `--no-verify`.

The text output prints `Verifying <n> rules`, then `✓`, `!` or `·` for each rule, with `differs: <paths>` below an unverified one. `--quiet` prints only the warnings. `opentide drift fix` deploys without verification.

## Unchanged rules

A `✓ unchanged` line means the tenant already held the rule as this run would write it. [Unchanged rules](./deploy.md#unchanged-rules) says which platforms compare before writing, and what happens to settings you remove.

## Two deploys of one workspace

A run that sends locks the workspace until it ends. A second deploy of the same checkout waits, warns `deployment_state_wait`, then plans from the state the first one wrote. This covers `deploy`, `drift fix`, `ship` and the MCP `deploy_rule` tool.

- Ctrl-C while waiting ends the run with `interrupted` and exit `130`, before anything is sent.
- A dry run takes no lock.
- The lock is `.opentide/cache/deploy.lock`. It is released however the run ends, and the file is safe to delete.
- If the file cannot be locked, the run warns `deployment_state_unlocked` and goes on.

The lock does not reach another clone or machine. In CI, a concurrency group keeps runs apart ([CI/CD](../usage/workflows/ci-cd.md)).

## Related

- [`opentide deploy`](./deploy.md)
- [Deleted and renamed rules](./deploy-cleanup.md)
- [JSON output](./json-output.md)
- [`opentide drift`](./drift.md)
