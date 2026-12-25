---
title: opentide sync
description: Copy the macros, lists and policies your Sysdig and Splunk tenants hold into the repository, so validation can check them.
---

# opentide sync

`sync` saves a snapshot of what a tenant holds under `.opentide/catalogs/`, so validation and your editor can check names without a connection. It only reads the tenant.

```bash
opentide sync sysdig
opentide sync splunk --tenant prod
```

Commit the snapshot to a private repository: it holds your tenant's definitions. An unchanged tenant writes nothing, so a later `git diff` shows only real changes.

## What you get from a snapshot

| Platform | Once synced |
|----------|-------------|
| Sysdig | Macros and lists a rule names must exist in the rule or on its tenants; Falco's bundled defaults no longer count. The editor completes and checks [`policies`](./lsp.md#sysdig-policies) |
| Splunk | Backtick macro calls are checked against the tenant's macros. `deploy --retire-definitions` can check nothing calls a macro before deleting it |

`validate`, `lint`, the TUI and the editor report a name the tenant lacks as an error.

## `sync sysdig`

It reads each tenant in `.opentide/configurations/platforms/sysdig.toml`, or only those named with `--tenant` (repeatable). The snapshot goes to `.opentide/catalogs/sysdig/<tenant>/`:

| File | Holds |
|------|-------|
| `policies.json` | Runtime policies: id, name, type, whether Sysdig manages it, whether enabled |
| `rules.json` | Rule names and their ids, never a rule's condition |
| `macros.json` | Falco macros and their conditions |
| `lists.json` | Falco lists and their items |
| `meta.json` | Tenant name, URL without credentials, and when it last changed |

The [snapshot format](/docs/specifications/specs/platforms/sysdig-1.1/#tenant-snapshot) is specified. A full Sysdig catalogue takes about 1,300 requests and around 80 seconds.

## `sync splunk`

It reads the search macros of each Splunk tenant, or those named with `--tenant`, and writes `.opentide/catalogs/splunk/<tenant>/`:

| File | Holds |
|------|-------|
| `macros.json` | Macros shared in an app or globally. Private macros are left out |
| `meta.json` | Tenant name, management URL, and when it last changed |

The fields are in the [Splunk macros spec](/docs/specifications/specs/platforms/splunk-macros-1.0/).

## Check for drift in CI

`--check` writes nothing. It exits `1` when a snapshot is missing or differs, and lists the files that would change. Run it in CI to know when to sync again.

```bash
opentide --json sync sysdig --check
```

## Exit codes

| Exit | Sysdig codes | Splunk codes | When |
|------|--------------|--------------|------|
| `0` | | | Every tenant synced, or matches under `--check` |
| `1` | `sysdig_sync_failed`, `sysdig_snapshot_drift` | `splunk_sync_failed`, `splunk_snapshot_drift` | A tenant failed, or `--check` found a difference |
| `1` | `workspace_not_found` | `workspace_not_found` | No workspace |
| `2` | `usage_invalid_value` | `usage_invalid_value` | No tenant configured, or `--tenant` names none |

## When a sync fails

A tenant that refuses the token, cannot be reached, stays rate limited or returns an error fails. Its snapshot stays as it was, and the other tenants are still synced.

- A tenant is replaced all at once, so a stopped run never leaves half a snapshot. The next sync repairs any leftovers.
- A tenant name that cannot be a folder name everywhere (such as `../x`, `CON` or a trailing dot) fails, and nothing is written.
- Sysdig allows 1,000 requests per window per token. `sync` paces itself and retries `429`, `502`, `503` and `504`, up to ten minutes of waiting in total.
- A Sysdig policy list that claims to be paged fails the sync.

## JSON output

`--json` adds `platform`, `check`, `tenants` and `summary`. Each tenant row has:

| Key | Meaning |
|-----|---------|
| `tenant`, `folder` | Name and snapshot folder |
| `status` | `changed`, `unchanged`, `drift` (with `--check`) or `failed` |
| `counts` | Sysdig: `policies`, `rules`, `macros`, `lists`. Splunk: `macros`. `null` if unreadable |
| `changed` | Files written, or that differ |
| `requests`, `seconds`, `error` | Requests sent, time taken, failure |

This sample is illustrative:

```json illustrative
{
  "command": "sync sysdig",
  "status": "completed",
  "message": "Synced 1 tenant: 1 changed, 0 unchanged",
  "platform": "sysdig",
  "check": false,
  "tenants": [
    {
      "tenant": "prod",
      "folder": ".opentide/catalogs/sysdig/prod",
      "status": "changed",
      "changed": ["policies.json", "meta.json"]
    }
  ],
  "summary": { "tenants": 1, "changed": 1, "unchanged": 0, "failed": 0, "requests": 1294 }
}
```

## Related

- [Sysdig Secure](../usage/platforms/sysdig.md)
- [Splunk search macros](../usage/platforms/splunk.md#splunks-search-macros)
- [Configuration](../usage/configuration.md)
- [Exit codes](./exit-codes.md)
