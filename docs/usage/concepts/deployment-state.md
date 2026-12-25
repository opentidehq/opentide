---
title: Deployment state
description: Keep the files that let opentide update or delete the rules it already created.
---

# Deployment state

Some platforms give each rule their own id. opentide saves those ids in files under `.opentide/states/`, and you commit them with your rules.

This applies to the platforms that keep vendor ids (SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps, Datadog, and platform plugins). On HarfangLab, only YARA rules need it. The other platforms address a rule by its UUID or title.

## Commit the files

<Callout type="warn" title="Commit .opentide/states/deployment/">
Commit it with the rules that produced it, including from CI. Without it, opentide cannot retire a rule whose file you deleted, and can create a second copy of a rule.
</Callout>

A deploy without a saved id searches the tenant for the rule by its [marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker). That search cannot help a platform plugin's rule, or a rule that carries no marker.

In CI, the production job from `opentide setup ci` does this for you:

- It reads the default branch's newest files before it deploys.
- It commits them back after every deploy, even a failed, cancelled or timed-out one.
- If a merge conflicts with the promoted rule files, it replays this run's changes onto the tip, pushes them and fails the job.

If they still cannot be pushed, the job prints them, pushes them to `refs/opentide/deployment-state/<commit>` and fails. Each new id is also in the log, as `id 4321` on the rule's line. See [Production write-back](../workflows/ci-cd-deploys.md#production-write-back).

## What lives under `.opentide/`

| Path | What it holds | Commit it? |
|------|---------------|------------|
| `states/deployment/<uuid>.json` | The vendor ids of one rule | Yes. Never ignore this folder |
| `states/exclusions/<uuid>.json` | The [exclusions](../../cli/deploy-results.md#exclusions) each tenant holds for a rule | Yes |
| `states/sysdig-falco/`, `states/splunk-macros/` | Macros and lists deployed to each tenant | Yes |
| `states/sharing.jsonl` | A cache for [`opentide share`](../../cli/share.md) | No. Safe to delete |
| `inflight/` | What [pull request runs](../../cli/deploy-state.md#pull-request-runs-the-inflight-id-record) wrote | The staging job publishes it |
| `cache/deploy.lock` | The [deploy lock](../../cli/deploy-results.md#two-deploys-of-one-workspace) | No. Safe to delete |

`opentide setup repo` adds `.opentide/states/sharing.jsonl` to `.gitignore`. If your `.gitignore` hides all of `.opentide/states/`, change that line before you deploy.

## The shard

A shard is the file for one rule, named after its `metadata.uuid`. A rule has one only after a deploy to a platform that assigns ids.

```json title=".opentide/states/deployment/00000000-0000-4000-8003-000000000010.json"
{
  "object_uuid": "00000000-0000-4000-8003-000000000010",
  "platforms": {
    "crowdstrike": {
      "falcon-prod": "c5e1b2a0e4c84f0a9d3b7e6a1c8f0d22"
    },
    "sentinel_one": {
      "contoso": "12345",
      "fabrikam": "67890"
    }
  },
  "schema": "deployment.state::1.0"
}
```

- Tenant keys are the tenant `name` from the platform file, without surrounding spaces.
- **Renaming a tenant orphans its entry**, so the next deploy creates a new rule.
- The file name is the lowercase UUID and `object_uuid` matches it exactly. Another spelling, or a second file for the rule, refuses the rule.
- Ids are JSON strings. A SentinelOne id is a plain number; an Exabeam id is a lowercase UUID.
- An empty map means no id. Keys are sorted with two-space indents, so a change is one line in review.

A platform plugin's ids sit under its identifier, such as `platforms.acme`, even when the plugin is not installed. The full format is in [the specification](/docs/specifications/specs/deployment-state/).

<details>
<summary>Sysdig entries are objects</summary>

A Sysdig entry looks like `{"id": "20482", "name": "Terminal shell in container", "policies": [103]}`. It holds the rule id, the name deployed, and the policies deploy added it to.

- A deploy joins the wanted policies and leaves recorded ones no longer wanted. A policy added by hand is left alone ([`sysdig_policy_unrecorded`](../../cli/diagnostics.md#sysdig_policy_unrecorded)).
- A tuning has `"tuning": true` and no policies.
- `replaces`, `replaces_name` and `replaces_tuning` mark a rename that is not finished. The next deploy finishes or undoes it.

`deployment_state_shape` rejects a bare id string, extra keys, a blank name, bad or repeated policies, or a `replaces` naming the entry's own id.

</details>

## Sysdig Falco definitions state

Your Sysdig [macros and lists](../platforms/sysdig.md#falco-macros-and-lists) have no UUID. Each tenant has one file, `.opentide/states/sysdig-falco/<tenant>.json`:

```json
{
  "entries": [
    {"append": false, "id": "7311", "kind": "list", "name": "ci_runners", "version": 2},
    {"append": true, "id": "7302", "kind": "macro", "name": "user_expected_terminal_shell_in_container_conditions", "version": 1}
  ],
  "schema": "sysdig.falco.state::1.0",
  "tenant": "sysdig-eu3"
}
```

- An entry is named by `kind`, `name` and `append`. A renamed entry is a new one.
- `version` is what deploy last wrote, so an edit in the console is noticed ([`sysdig_falco_changed`](../../cli/diagnostics.md#sysdig_falco_changed)).
- To adopt an entry made in the console, add `{"append": false, "id": "5120", "kind": "list", "name": "ci_runners"}` by hand.
- A removed macro or list stays recorded until [`--retire-definitions`](../../cli/deploy.md#control-the-run) retires it.

## Splunk macros state

Your Splunk [search macros](../platforms/splunk.md#splunk-search-macros) have one file for each tenant, `.opentide/states/splunk-macros/<tenant>.json`:

```json
{
  "entries": [
    {"app": "search", "arity": 1, "name": "corp_hosts", "owner": "nobody", "sharing": "global", "updated": "2026-11-02T09:14:07+00:00"}
  ],
  "schema": "splunk.macros.state::1.0",
  "tenant": "prod"
}
```

- An entry is named by `app`, `name` and `arity`. `owner` is always `nobody`, and `sharing` is `app` or `global`.
- To adopt a macro made in Splunk Web, add `{"app": "search", "arity": 1, "name": "corp_hosts", "owner": "nobody", "sharing": "global"}` by hand.
- A removed macro stays recorded until `--retire-definitions` retires it.

Both kinds of file are checked strictly: the schema, the `tenant` matching the file name, sorted and unique entries. A bad file is `deployment_state_shape`.

## What deploy does with it

For each rule and tenant, before any request:

| The rule file and state | Result |
|---|---|
| The file still has `rule_id` or `rule_id::<tenant>` | `external_id_in_rule`. Not deployed |
| A saved id | Update, or delete and remove the entry |
| No saved id | Search by [marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker), else create and save the id |
| No saved id, git ignores the folder | `deployment_state_ignored`. Nothing is called |
| No saved id, the run cannot keep one (plugin) | `deployment_state_unpersisted`. Nothing is called |
| No saved id, to delete or disable | Search by marker. None found warns `external_id_missing` |

A rule with a vendor id key on any platform block is left out of the whole deploy, dry runs and `validate query --live` included. A delete removes the tenant entry, then an empty platform, then an empty file.

A shard is also how [`--prune`](../../cli/deploy-cleanup.md#deleted-rule-files) finds a rule whose file is gone. A tenant that the shard does not name is never asked to delete.

## Errors

Each error is for one rule: the others still run, and the run exits `1`.

| Code | What it means and what to do |
|------|------------------------------|
| `external_id_in_rule` | Run `opentide deploy migrate-state` |
| `external_id_missing` | Warning only. If the tenant still has the rule, remove it by hand |
| `deployment_state_ignored` | `.gitignore` hides the folder. Creates are refused; updates of saved ids still run, with a warning |
| `deployment_state_unpersisted` | This run cannot keep a plugin rule's id. The production job creates it after merge |
| `deployment_state_write_failed` | The rule was created but not saved. Add the id in the message to the shard by hand. The rule is not rolled back |
| `deployment_state_uuid_mismatch` | Fix the file name or `object_uuid`, or remove the duplicate file |
| `deployment_state_platform` | The shard names a platform that stores no id, or an invalid name |
| `deployment_state_shape` | The file is not valid `deployment.state::1.0` |

A `deployment_state_write_failed` message that names an inflight record needs no shard edit. It says what to do.

`opentide validate` reports `external_id_in_rule` too. A full run checks every shard, including those of deleted rules. With `--file`, `--uuid` or `--type` it checks only the selected ones. A missing shard is not an error.

## Creates outside the production job

Only the production job commits shards. A pull request job still creates rules on built-in platforms:

- On a platform that assigns ids, the id goes to the inflight record, and the rule carries a marker.
- On the others, the address comes from the rule's UUID or title, and is also recorded.

A rerun finds the rule again, and [`retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) deletes it if the pull request closes. The staging job publishes its records to the default branch ([Staging records](../workflows/ci-cd-deploys.md#staging-records)).

These are the exceptions:

- A platform plugin's rules are refused (`deployment_state_unpersisted`). Updates and deletes of saved ids still run.
- A Sysdig Falco append has no name to find it by, so only a run that records it creates one.

A local run, with `CI`, `GITHUB_ACTIONS` and `TF_BUILD` unset, may create: commit the shard. If your own pipeline commits `.opentide/states/`, pass `--persist-state-externally`.

## Related

- [Deploy state commands](../../cli/deploy-state.md)
- [`opentide deploy`](../../cli/deploy.md)
- [Deleted and renamed rules](../../cli/deploy-cleanup.md)
- [Production write-back](../workflows/ci-cd-deploys.md#production-write-back)
