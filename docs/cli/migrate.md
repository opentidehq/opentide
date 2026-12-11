---
title: opentide migrate
description: Rewrite objects authored for an earlier opentide model so they validate under the current one.
---

# opentide migrate

Rewrites objects that an earlier opentide release accepted into the form the current one validates. Each subcommand is a dry run unless you pass `--apply`.

```bash
opentide migrate vocab-scope            # report what would change (default)
opentide migrate vocab-scope --apply    # rewrite the objects
opentide migrate sysdig --live          # Sysdig blocks for sysdig-1.1
```

For vendor rule ids that 0.14 and earlier kept on rules, see [`deploy migrate-state`](./deploy.md#deploy-migrate-state).

## migrate vocab-scope

Re-prefixes the values of stage-scoped vocabulary fields: `Process` becomes `Host::Process`. Since 0.14.0, `threat.surface` and `objective.signals[].entities` author `<stage>::<key>`, so an object written before then stops validating until its values carry the stage.

It applies only mechanical outcomes:

- a key defined under exactly one stage takes that stage;
- a stage whose casing drifted (`host::Process`) takes the vocabulary's casing.

A key defined under several stages (`Account` is both `Host::Account` and `Cloud::Account`) is reported with its candidates and left untouched: choose the stage by hand, then run the command again.

Values are found by their path through the document, never by key name, so a Sentinel block's own `entities` key is never touched. Each value is replaced over the exact characters its scalar occupies, so comments, block scalars, quoting, key order and line endings survive. Every rewritten file is parsed again and compared with the intended result; a file that does not match is left unchanged and reported.

### Flags

| Flag | Purpose |
|------|---------|
| `--apply` | Rewrite the objects (default: dry run) |
| `--field <name>` | Limit to one scoped field (`surface`, `entities`); repeatable. Default: every scoped field |
| `--force` | Exit `0` even when values need a human decision |

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing left to do, or `--force` |
| `1` | A file could not be rewritten safely and was left unchanged, `--field` names no scoped field, or there is no workspace: neither `.opentide/` nor `objects/` is in the folder or above it (`failure.code` `workspace_not_found`) |
| `2` | Values are defined under several stages and need a person to choose (`failure.code` `needs_human_decision`) |

## migrate sysdig

Rewrites the rules' Sysdig blocks and the Sysdig tenant file once for [sysdig-1.1](../usage/concepts/platforms.md), which names Sysdig policies by their integer id and refuses the 1.0 shapes:

```bash
opentide migrate sysdig                  # report what would change (offline)
opentide migrate sysdig --live           # also resolve policy names on the tenants
opentide migrate sysdig --live --apply   # rewrite the objects and the tenant file
```

- **Schema.** A block's `schema: platform::sysdig::1.0` becomes `platform::sysdig::1.1`. A 1.0 block is already read under 1.1's rules, so this only records what the block is.
- **Source.** `source: aws_cloudtrail` becomes `awscloudtrail`: the upstream Falco name, which Sysdig stores but never runs (`sysdig_source_unknown`).
- **Tenant policies (`--live`).** A tenant whose `[tenants.setup]` still lists `policies = ["Name", ...]` in `.opentide/configurations/platforms/sysdig.toml` gets them keyed by policy type, each `{ id, name }`, the name kept as the label: `policies = { falco = [{ id = 101, name = "opentide runtime detections" }] }`. Each name is resolved on that tenant by name, its type the matched policy's own, among the policies Sysdig does not manage; a name with no match or with several leaves the file unchanged and is reported for a person.
- **Block policies (`--live`).** Each name under a block's `policies` becomes its Sysdig policy id, with the name kept as a trailing comment (`- 101  # opentide runtime detections`). Migrate reads each Sysdig tenant's policies once and writes nothing to a tenant. A name is resolved on every tenant the block deploys to (its `tenants`, else every Sysdig tenant), by name and by the policy type of the block's source (`falco` for `syscall`), among the policies Sysdig does not manage; a managed match is skipped and reported. A name with no match, two matches on one tenant, or different ids on two tenants leaves the whole file unchanged and is reported for a person.

Offline, the schema and the source are still rewritten, and each policy name is reported with the hint to pass `--live`. Each value is replaced over the exact characters it occupies, and every rewritten file is read back and compared with the plan; a file that does not match is left unchanged and reported. Offline, a tenant file that lists names is reported with the same hint and left as it is.

### Flags

| Flag | Purpose |
|------|---------|
| `--apply` | Rewrite the objects and the tenant file (default: dry run) |
| `--live` | Resolve policy names to ids on the Sysdig tenants, with their credentials; reads only |
| `--force` | Exit `0` even when policy names are left unresolved |

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing left to do, or `--force` |
| `1` | A file could not be rewritten safely and was left unchanged, or there is no workspace (`failure.code` `workspace_not_found`) |
| `2` | Policy names could not be resolved to ids (`failure.code` `needs_human_decision`) |

`--json` reports `changed_files`, `blocked_files` (each file with what a person must decide), `failed_files`, and `policies`, each name resolved with its id.

## Source

`crates/opentide-cli/src/commands/migrate.rs` and `crates/opentide-cli/src/commands/migrate_sysdig.rs`
