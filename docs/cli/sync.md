---
title: opentide sync
description: Read a tenant's catalogue into the workspace — for Sysdig Secure, its runtime policies, macros, lists and rule names; for Splunk, its search macros — as a sorted snapshot under .opentide/catalogs/.
---

# opentide sync

Reads what a platform's tenant holds into the workspace, so validation and the editor can use it
without a connection. The language server completes and checks a rule's Sysdig `policies` against
the snapshot ([Sysdig policies](./lsp.md#sysdig-policies)). With a snapshot, the macros and lists a
Sysdig block names resolve against the block and the snapshots of the tenants it deploys to, never
the bundled Falco defaults: `opentide validate`, `lint`, the TUI and the editor report one a tenant
lacks as an error, and the editor's hover and completion show the tenants' macros and lists.
With a Splunk snapshot, a Splunk rule's backtick macro calls resolve against the tenant's macros, and `deploy --retire-definitions` can check that nothing calls a macro before it deletes it.
`sync` only reads the tenant: every request is a `GET`.

```bash
opentide sync sysdig
opentide sync sysdig --tenant prod
opentide --json sync sysdig --check
opentide sync splunk --tenant prod
```

## `sync sysdig`

For each Sysdig Secure tenant of `.opentide/configurations/platforms/sysdig.toml`, or only those
named with `--tenant` (repeatable), `sync sysdig` writes a snapshot to
`.opentide/catalogs/sysdig/<tenant>/`:

| File | Holds | Sorted by |
|------|-------|-----------|
| `meta.json` | `tenant`, `url` (scheme, host, port and path: never a user, password, query or fragment the setup's `url` holds), and `taken` (when the snapshot was taken: the sync that last changed it, UTC, RFC 3339) | |
| `policies.json` | Each runtime policy: `id`, `name`, `type`, `managed` (Sysdig manages it: its `isDefault` is true or its `templateId` is not 0, so it cannot take custom rules), `enabled` | `id` |
| `rules.json` | Each rule name: `name`, `source` (`syscall` when Sysdig names none), `ids` (every rule of that name), `tunings` (the ids among them that append to their base rule; a name with one id has none, as a tuning shares the name of the rule it tunes). When the rules of a name give different sources, the one with the lowest id wins. Never a rule's condition. A tuning's `exclusions` compile by the `source`, so a commit that changes it deploys those tunings again, as a change of `exclusions.toml` does | `name` |
| `macros.json` | Each Falco macro: `name`, `condition` (an appending definition's condition after its base's, as Falco joins them), `entries` (each entry's `id` and own `condition`, by ascending id; empty in a snapshot taken before this) | `name` |
| `lists.json` | Each Falco list: `name`, `items` (in the tenant's order, an appending definition's after its base's), `entries` (each entry's `id` and own `items`, by ascending id; empty in a snapshot taken before this) | `name` |

The format is the one [sysdig-1.1](/docs/specifications/specs/platforms/sysdig-1.1/#tenant-snapshot)
specifies. Policy names are unique only within a policy type, so a policy is identified by its
`id`.

The files are written so that the same tenant always gives the same bytes: sorted, keys in
alphabetical order, two spaces of indentation, one newline at the end. A file is written only when
its text changes, and `meta.json` only when another file changed, when its `tenant` or `url` is
not the setup's, or when it is missing. A sync of a tenant that did not change writes nothing,
`taken` included, so commit the snapshot and a later sync shows what changed on the tenant as a
git diff.

A sync writes a tenant's folder as one change: it lays the new files out in a hidden folder
beside it (the files that did not change linked or copied, so they keep their times) and puts that
folder in the old one's place. A run stopped part way leaves the snapshot as it was, never new
data beside an old `meta.json`. A run stopped between moving the old folder aside and moving the
new one in leaves the snapshot in `.<tenant>.old-<pid>`: `--check` reads it there, and the next
sync puts it back. The next sync then clears the rest of what the stopped run left (only that
tenant's own `.<tenant>.staging-<pid>` and `.<tenant>.old-<pid>` folders). A tenant whose name cannot name a
folder on every system (a path such as `../x`, a dot or space at its end, a character Windows
refuses, or a device name such as `CON` or `NUL`) fails, and nothing is written for it.

The snapshot is your tenant's data, written into your own workspace. It holds the conditions of
the macros the tenant serves you, Sysdig's published ones included: keep it in a private
repository as you would the tenant's configuration.

### Requests and rate limits

A tenant with Sysdig's catalogue takes about 1,300 requests: the policies, three summaries, one
request per macro and per list for its definitions (Sysdig's endpoint takes one name at a time),
and one per rule name that more than one rule shares, to tell its tunings apart. Sysdig allows
1,000 requests a window per token: `sync` paces itself by the tenant's `X-Ratelimit-Remaining`
and `X-Ratelimit-Reset`, waiting for the reset when 7 or fewer requests remain (at most 900 a
minute when the tenant sends no such headers), has six requests in flight at once, and waits out a
`429` (its `Retry-After`, else its `X-RateLimit-Reset`, else the 5 s Sysdig asks: read as
`deploy` reads them) or a gateway's `502`, `503` or `504` before it sends the same `GET` again,
up to 30 times for one request and ten minutes of waits for the whole sync. A tenant with
Sysdig's full catalogue syncs in about 80 seconds. A policies listing that says it is paged (a
next cursor, or a total above what it holds) fails the sync: Sysdig answers each listing whole.

A tenant that refuses the token, cannot be reached, stays rate limited or answers a request with
an error fails, and its snapshot is left as it was: nothing of a partial read is written. The
other tenants of the run are still synced.

### `--check`

`--check` reads the tenants and writes nothing. It exits `1` with `failure.code`
`sysdig_snapshot_drift` when a tenant's snapshot is missing or differs from the tenant, and lists
the files that would change; run it in CI to know when to sync again.

### Exit codes

| Exit | When |
|------|------|
| `0` | Every tenant synced, or under `--check` every snapshot matches |
| `1` | A tenant failed (`sysdig_sync_failed`), `--check` found a difference (`sysdig_snapshot_drift`), or there is no workspace (`workspace_not_found`) |
| `2` | No Sysdig tenant configured, or a `--tenant` that names none (`usage_invalid_value`, with the closest name as `suggestion`) |

### JSON

`--json` adds `platform` (`sysdig`), `check`, and `tenants`, one row per tenant: `tenant`,
`folder` (relative to the workspace), `status` (`changed`, `unchanged`, `drift` under `--check`,
or `failed`), `counts` (`policies`, `rules` (rule names), `macros`, `lists`; `null` when the tenant could not
be read), `changed` (the files written, or that `--check` found different, in the order written),
`requests` (the `GET`s sent), `seconds` and `error`. `summary` counts `tenants`, `changed`,
`unchanged`, `failed` and `requests`.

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
      "counts": { "policies": 46, "rules": 1302, "macros": 905, "lists": 385 },
      "changed": ["policies.json", "meta.json"],
      "requests": 1294,
      "seconds": 88.4,
      "error": null
    }
  ],
  "summary": { "tenants": 1, "changed": 1, "unchanged": 0, "failed": 0, "requests": 1294 }
}
```

## `sync splunk`

For each Splunk tenant of `.opentide/configurations/platforms/splunk.toml`, or only those named with
`--tenant` (repeatable), `sync splunk` reads the tenant's search macros (one listing, `count=0`, of
`servicesNS/-/-/configs/conf-macros`) and writes a snapshot to `.opentide/catalogs/splunk/<tenant>/`
([splunk-macros-1.0](/docs/specifications/specs/platforms/splunk-macros-1.0/)):

| File | Holds | Sorted by |
|------|-------|-----------|
| `meta.json` | `tenant`, `url` (`https://`, the host and the management port: the setup's `port`, else `8089`), and `taken` (the sync that last changed the snapshot, UTC, RFC 3339) | |
| `macros.json` | Each stanza shared in its app or globally: `app`, `stanza` (`name`, or `name(n)`), `name`, `args`, `definition`, `iseval`, `validation`, `errormsg`, `description`, `disabled`, `owner`, `sharing` (`app` or `global`), `removable` (false for a stanza an app ships). A private stanza is left out: no saved search of opentide's can call it | `app`, then `stanza` |

The files are written as Sysdig's are: the same bytes for the same tenant, a file written only
when its text changes, the tenant's folder replaced as one change, and nothing written for a tenant
that did not change, `taken` included. The snapshot holds the definitions of the tenant's macros:
keep it in a private repository as you would the tenant's configuration.

A tenant that refuses the token, cannot be reached or answers with an error fails
(`splunk_sync_failed`), and its snapshot is left as it was; the other tenants of the run are still
synced. `--check` reads the tenants and writes nothing, and exits `1` with `failure.code`
`splunk_snapshot_drift` when a snapshot is missing or differs from the tenant. The exit codes are
those of `sync sysdig`, with these codes and Splunk tenants.

`--json` gives the rows of `sync sysdig`, with `platform` `splunk` and `counts` holding `macros`
(the stanzas written).

```json illustrative
{
  "command": "sync splunk",
  "status": "completed",
  "message": "Synced 1 tenant: 1 changed, 0 unchanged",
  "platform": "splunk",
  "check": false,
  "tenants": [
    {
      "tenant": "prod",
      "folder": ".opentide/catalogs/splunk/prod",
      "status": "changed",
      "counts": { "macros": 412 },
      "changed": ["macros.json", "meta.json"],
      "requests": 1,
      "seconds": 1.2,
      "error": null
    }
  ],
  "summary": { "tenants": 1, "changed": 1, "unchanged": 0, "failed": 0, "requests": 1 }
}
```

See [Platforms](../usage/concepts/platforms.md) for what a Sysdig block deploys, and
[Splunk's search macros](../usage/concepts/platforms.md#splunks-search-macros) for the macros a
Splunk workspace defines.
