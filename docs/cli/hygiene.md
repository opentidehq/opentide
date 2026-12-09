---
title: opentide hygiene
description: Read each deployed rule back from its tenant, compare it with what the repository would deploy, and report the drift as JSON or Markdown.
---

# opentide hygiene

Compare the rules on each tenant with the repository, and report every difference. Hygiene never writes to a tenant.

```bash
opentide hygiene
opentide hygiene --platform sentinel --tenant prod
opentide hygiene --format markdown --output opentide-reports/hygiene.md
opentide --json hygiene --format markdown --output opentide-reports/hygiene.md > opentide-reports/hygiene.json
```

A rule is **in sync** exactly when the next `opentide deploy` would send it nothing. Hygiene builds the request a `RELEASE` and `PREVIEW` deploy would send, as [`deploy --dry-run`](./deploy.md) does, reads the rule back from the tenant, and compares the two with the same rules the deploy uses to decide that a rule is unchanged. A field the platform writes itself (ids, timestamps, versions), a default the platform fills in, a duration written another way (`PT1H` and `1h`) or a list the platform sorts is not drift.

| Option | Purpose |
|--------|---------|
| `--platform` | Only this platform. Omitted: every enabled platform |
| `--tenant` | Only this tenant. Repeatable |
| `--format` | `text` (the default), `markdown` or `json`. `markdown` and `json` print the report as the whole of stdout, or write it to `--output` |
| `--output` | Write the `markdown` or `json` report to this file; stdout keeps the command's own result |
| `--allow-drift` | Report drift but exit `0` |

The [global options](./global-options.md) apply: `--repo` picks the workspace, `--proxy` the proxy the reads go through.

## States

Each rule on each tenant it deploys to gets one state.

| State | Meaning | Drift |
|-------|---------|:-----:|
| `in_sync` | The tenant holds what the next deploy would send | |
| `drifted` | The rule is on the tenant but a field differs: an edit in the console, a rule enabled or disabled by hand, a deploy that failed part way | ✅ |
| `missing` | The repository deploys the rule but the tenant does not hold it: deleted in the console | ✅ |
| `lingering` | The rule's status asks for it to be deleted (`REMOVED`), but the tenant still holds it | ✅ |
| `not_deployed` | The deployment state records no id for the rule on this tenant, on a platform whose ids the tenant assigns: it never deployed, or its state was lost | ✅ |
| `unreadable` | The tenant answered, but refused the read or sent something hygiene could not read | |
| `not_reached` | The tenant could not be reached: a credential unset, a network failure | |
| `unsupported` | The platform has no read-back yet. Never reported as in sync | |

A drifted rule lists each field that differs: its path, `changed`, `missing` (the repository sends it, the tenant lacks it) or `added` (the tenant holds a field the repository does not send, for platforms whose deploy replaces the whole rule), and both values. Values are cut at 240 characters, and secret fields are never printed.

## Platforms

| Platform | Read-back |
|----------|-----------|
| `sentinel` | ✅ The analytics rule's ARM resource |
| `elastic` | ✅ `GET /api/detection_engine/rules?rule_id=` |
| `datadog` | ✅ `GET /api/v2/security_monitoring/rules/{id}`; only the fields opentide owns |
| The other eleven | `unsupported` |

## Exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Every compared rule is in sync |
| `0` | `skipped` | | Nothing could be compared: every platform is `unsupported` |
| `1` | `issues` | `drift_found` | At least one rule drifted, is missing, lingers or was not deployed. `--allow-drift` makes it exit `0` with `status: issues` |
| `1` | `failed` | `hygiene_incomplete` | No drift, but some rules could not be read |
| `2` | `failed` | `usage_*` | A usage error, such as `--format html` |

## JSON

`data.summary` counts each state; `data.platforms` lists each platform, whether it has a read-back and the tenants read; `data.findings` holds every rule that is not in sync. This finding is illustrative, not captured output: a real run needs a live tenant.

```json illustrative
{
  "platform": "datadog",
  "tenant": "eu",
  "uuid": "00000000-0000-4000-8051-000000000002",
  "name": "Datadog disabled on one tenant",
  "status": "DISABLED",
  "expect": "disabled",
  "remote_id": "abc-123-eu",
  "state": "drifted",
  "differences": [
    { "path": "isEnabled", "kind": "changed", "expected": false, "observed": true }
  ],
  "reason": null
}
```

## Markdown

The Markdown report starts with the line `<!-- opentide-hygiene -->`, so a job can find the issue it opened before. A title says how many rules are out of step; a table counts each state per tenant; each state then lists its rules with a table of the fields that differ. It ends by saying that nothing was written to any tenant.

## In CI

[`opentide setup ci --hygiene`](./setup.md) adds a nightly run that keeps one issue open while a tenant is out of step: see [Nightly hygiene](../usage/workflows/ci-cd.md#nightly-hygiene).
