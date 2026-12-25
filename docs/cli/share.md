---
title: opentide share
description: Publish your threats, objectives and rules to MISP, one Event per object.
---

# opentide share

`share` publishes objects from your repository to MISP. Use it to give your catalogue to a partner or a sharing community. It deploys nothing to any detection platform.

## Set up a destination

Add a block to `.opentide/configurations/sharing.toml`:

```toml title=".opentide/configurations/sharing.toml"
[[misp]]
name = "misp-prod"
enabled = true
url = "https://misp.example.org"
api_key = "${MISP_API_KEY}"
max_tlp = "amber"
```

Then check what would be sent, and send it:

```bash
opentide share preview
opentide share push
```

`preview` sends nothing and writes nothing, and does not need the API key set.

Each object needs a publishing organisation: its `metadata.organisation.uuid` (configure it with [`setup --org`](./setup.md#repository-and-platforms)), or the block's `organisation_uuid`. It must be the organisation of the API key.

### Block settings

| Key | Default | Meaning |
|-----|---------|---------|
| `name` | Required | Used with `--target` |
| `url`, `api_key` | Required | `api_key` is a `${VARIABLE}`. A literal key is warned about, never printed |
| `max_tlp` | Required | Highest TLP shared: `clear`, `green`, `amber`, `amber+strict` or `red` |
| `enabled` | `false` | Include the block in runs |
| `object_types` | All three | `threat`, `objective`, `rule` |
| `rule_statuses` | `["PRODUCTION"]` | Which rules are shared |
| `organisation_uuid` | From the object | Publishing organisation |
| `publish` | `false` | Publish each Event after writing it |
| `verify_ssl` | `true` | Check the server certificate |

Requests time out after 30 seconds and use your environment's proxy and CA settings. The [MISP sharing spec](/docs/specifications/specs/sharing/misp-1.0/) says how TLP maps to MISP distribution.

## Commands

| Command | Effect |
|---------|--------|
| `share` or `share push` | Create or update one Event per object |
| `share preview` | What `push` would do, with no request. Same as `push --dry-run` |
| `share status` | Compare the local record with the objects. No request |
| `share retract` | Unpublish an Event; `--delete --yes` removes it |
| `share targets` | List destinations. Keys are never printed |

`retract` also finds objects you deleted from the repository, through the local record. Use `--type` or `--uuid` for those; `--file` cannot match them.

### Options

| Flag | Commands | Purpose |
|------|----------|---------|
| `--target` | push, preview, status, retract | Block name (repeatable). Default: every enabled block |
| `--uuid`, `--type`, `--file` | push, preview, status, retract | Narrow the objects |
| `--dry-run` | push | Preview |
| `--publish` / `--no-publish` | push | Override the block's `publish`. `--publish` also publishes unchanged, unpublished Events |
| `--workers` | push, preview, retract | Parallel workers. Default `1` |
| `--changed` | push | Only objects changed by the last push |
| `--since <commit>` | push | With `--changed`: where the diff starts |
| `--delete`, `--yes` | retract | Delete the Event. `--delete` needs `--yes` |

## Which objects are shared

A rule is shared when at least one enabled platform block has a status in `rule_statuses`. The rule's top-level `status` counts only when no enabled block has one. Objects above `max_tlp` are skipped, not failed.

- Only files directly in the threat, objective and rule folders are shared. A file in a subfolder is skipped with a warning.
- Each object is validated first; one with errors fails.
- Filters only narrow the selection. They never bring back a disabled block.

### Exclusions stay private

The shared text is your file as written, comments included, except for [rule exclusions](./exclusions.md):

- An exclusion that names `tenants` is removed, with the comments above it.
- Other exclusions are shared, without their `ticket`.
- `exclusions.toml` is never shared.

<Callout type="warn" title="Comments are shared">
Do not name a customer or other private detail in comments inside an object file.
</Callout>

A rule whose exclusions cannot be removed cleanly, such as through a YAML anchor, fails with `private_exclusions` and is not sent. An Event an older opentide sent with private exclusions is replaced by the next `share push`; `--changed` replaces it only if the rule file changed.

## Share only what changed

```bash
opentide share push --changed
opentide share push --changed --since <commit-sha>
```

The diff runs from the start of the push to `HEAD`, as the production deploy sees it. It includes added and modified files; deleting a file does not retract anything.

- It runs on a push to the default branch in GitHub Actions, GitLab CI or Azure Pipelines.
- On a pull request, or elsewhere without `--since`, it fails before sending anything.
- `--since` takes a full commit SHA, a branch, `origin/<branch>` or `refs/...`. Short SHAs and `HEAD~1` are refused.
- `--since` without `--changed` exits `2`.
- Nothing changed, or no enabled block, exits `0`.

`setup ci --sharing` adds a job that runs this [after the production deploy](../usage/workflows/ci-cd-options.md#share-after-the-production-deploy).

## Local record

Creates, updates and retractions are recorded in `.opentide/states/sharing.jsonl`. It is a cache that setup adds to `.gitignore`. Do not ignore `.opentide/states/deployment/`, which [must be committed](../usage/concepts/deployment-state.md).

## Exit codes

| Code | Meaning |
|-----:|---------|
| `0` | No object failed. Skipped objects are not failures |
| `1` | A setup problem (no enabled block, invalid file), or every object failed for other reasons |
| `2` | Every failure is authentication or connectivity, and nothing succeeded |
| `3` | Some objects succeeded and some failed |

A `--target` that does not exist is a usage error: exit `2`, `usage_invalid_choice`, with the closest name. A disabled `--target` exits `1` (`scope_no_match`).

With `--json`, `records` has one entry per object and block: `action`, `reason` for skips and failures, and `remote_event_id`.

## Related

- [Configuration](../usage/configuration.md)
- [Sharing spec](/docs/specifications/specs/sharing/)
- [CI/CD](../usage/workflows/ci-cd.md)
- [Exit codes](./exit-codes.md)
