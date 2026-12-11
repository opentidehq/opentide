---
title: opentide drift
description: Read each deployed rule back from its tenant, compare it with what the next deploy would send, and report the drift as text, JSON or Markdown.
---

# opentide drift

Compare the rules on each tenant with the repository, and report every rule that is not what the next deploy would leave there. Drift never writes to a tenant.

```bash
opentide drift
opentide drift --strategy RELEASE --platform datadog --tenant prod
opentide drift --format markdown --output opentide-reports/drift.md
opentide --json drift --strategy RELEASE --format markdown --output opentide-reports/drift.md
```

A rule is **in sync** exactly when the next `opentide deploy` would send it nothing. Drift plans every rule as [`deploy --dry-run --all`](./deploy.md) does, for the tenants of `PREVIEW` and `RELEASE` (or of `--strategy`), with `DISABLED` and `REMOVED` rules kept. It reads each rule back by the id the deploy would use, and compares the two with **the deploy's own unchanged check**, the one that decides a deploy skips the write. A field the platform writes itself (ids, timestamps, versions), a default the platform fills in, a duration written another way or tags in another order is not drift, because the deploy would not send it either.

The id comes from [deployment state](../usage/concepts/deployment-state.md) on a platform whose tenants assign ids (Datadog), and is the rule's UUID elsewhere. Drift keeps no ids of its own and writes no state.

| Option | Purpose |
|--------|---------|
| `--strategy` | Read only the tenants that accept this strategy: `PREVIEW` (staging) or `RELEASE` (production). Repeatable. Omitted: both |
| `--platform` | Only this platform. Repeatable. Omitted: every enabled platform |
| `--tenant` | Only this tenant, by name. Repeatable |
| `--format` | `text` (the default), `markdown` or `json`. `markdown` and `json` print the report as the whole of stdout, or write it to `--output` |
| `--output` | Write the `markdown` or `json` report to this file. Stdout keeps the command's own result: with `--json`, its envelope |
| `--allow-drift` | Report drift but exit `0`. A rule that could not be read still exits `1` |

The [global options](./global-options.md) apply: `--repo` picks the workspace, `--proxy` the proxy the reads go through. Drift reads each tenant with the credentials of its `setup`, as `deploy` does.

## States

Each rule on each tenant it deploys to gets one state.

| State | Meaning | Drift |
|-------|---------|:-----:|
| `in_sync` | The tenant holds what the next deploy would send | |
| `inflight` | A staging tenant holds an open pull request's version of the rule ([specification](https://github.com/opentidehq/specifications/blob/main/specs/drift.md#inflight)); counted, not reported yet | |
| `drifted` | The rule is on the tenant, but the deploy's check finds a difference: an edit in the console, a rule turned off by hand, a deploy that failed part way | ✅ |
| `missing` | The repository deploys the rule, but the tenant does not hold it: deleted in the console | ✅ |
| `lingering` | The rule's status deletes it (`REMOVED`), but the tenant still holds it | ✅ |
| `not_deployed` | Deployment state records no id for the rule on this tenant, on a platform whose tenants assign ids: it was never deployed, or its state was lost. Nothing is read | ✅ |
| `unreadable` | The tenant answered but refused the read, or sent something that is not a rule; or the rule does not compile for the tenant | |
| `not_reached` | A credential is unset, or the tenant did not answer. Once a tenant stops answering, its other rules are not asked | |
| `unsupported` | The platform has no read-back yet. Never reported as in sync | |

A rule to disable or delete that deployment state does not bind is skipped: there is nothing to find.

A drifted rule lists each path the check found different, with its kind (`changed`; `missing`: the deploy sends it and the tenant does not hold it; `added`: the tenant holds it and the deploy does not send it) and both values. Paths are at the depth the platform's check compares: a Datadog rule's owned property (`isEnabled`, `queries`). Values are cut at 240 characters. A report prints differences only, never whole rules, so what the tenant writes about people (`creator`) or itself is never printed.

## Platforms

| Platform | Read-back |
|----------|-----------|
| `datadog` | ✅ `GET /api/v2/security_monitoring/rules/{id}`, the id from deployment state, compared by the owned properties a deploy updates. A `DISABLED` rule compares `isEnabled` alone |
| The other thirteen | `unsupported` |

## Exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Every compared rule is in sync |
| `0` | `skipped` | | Nothing could be compared: every rule is `unsupported`, or there is none |
| `1` | `issues` | `drift_found` | At least one rule is `drifted`, `missing`, `lingering` or `not_deployed`. `--allow-drift` exits `0`, `status: issues` |
| `1` | `failed` | `drift_incomplete` | No drift, but some rules are `unreadable` or `not_reached` |
| `2` | `failed` | `usage_*` | A usage error, such as `--format yaml` or `--strategy PREVEW` |

## JSON

`summary` counts each state, and `rules` all of them; `platforms` lists each platform read, whether it has a read-back (`supported`) and its tenants; `findings` holds every rule that is not in sync. This finding is illustrative, not captured output: a real one needs a live tenant.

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
  "inflight": null,
  "reason": null
}
```

## Markdown

`--format markdown` writes a report ready to be an issue's body. It starts with the line `<!-- opentide-drift -->`, so a job can find the issue it opened before. A title says how many rules are out of step (or could not be read, or that the tenants are in sync); a table counts each state per tenant; each state then lists its rules with a table of the paths that differ and what to do. It ends by saying that nothing was written to any tenant.

## Related

- [`deploy`](./deploy.md): `--dry-run` shows what drift compares with; a deploy puts the repository's version back.
- [Deployment state](../usage/concepts/deployment-state.md): the ids drift reads.
- The specification: [drift-1.0](https://github.com/opentidehq/specifications/blob/main/specs/drift.md).
