---
title: Deployment state
description: Where opentide keeps the vendor rule ids that SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog, and platform plugins, assign, and why the files must be committed.
---

# Deployment state

SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog give every rule
opentide creates an id of their own (HarfangLab only for a YARA file), and so do platform plugins. The next deploy has to update or delete the
remote rule by that id. opentide keeps it in a per-rule JSON file under
`.opentide/states/`, not in the rule YAML.

The normative definition is [`specs/deployment-state.md`](https://github.com/opentidehq/specifications/blob/main/specs/deployment-state.md)
(`deployment.state::1.0`) in opentidehq/specifications, accepted with RFC 0010.

## What lives under `.opentide/states/`

| Path | What it is | Commit it? |
|------|------------|------------|
| `.opentide/states/deployment/<uuid>.json` | Vendor rule id for one rule, per platform and tenant | **Yes.** Never gitignore this directory |
| `.opentide/states/exclusions/<uuid>.json` | The exclusions each tenant holds for one rule ([Exclusions](../../cli/deploy-results.md#exclusions)) | **Yes.** |
| `.opentide/states/sharing.jsonl` | Sharing cache ([`opentide share`](../../cli/share.md)) | No. Safe to delete |
| `.opentide/inflight/` | Preview overlay. Not part of `states/` | Unchanged |
| `.opentide/cache/deploy.lock` | The lock a deploy holds while it plans and sends. Not part of `states/` | No. Gitignored, safe to delete |

`opentide setup repo` writes `.opentide/states/sharing.jsonl` to `.gitignore`.
Workspaces created by older releases ignore the whole `.opentide/states/`
directory: change that line before you deploy (see [0.15.0](../releases.md#0150--16-october-2026) and [`deploy migrate-state`](../../cli/deploy-state.md#deploy-migrate-state)).

## The shard

`<uuid>` is the rule's `metadata.uuid` in lowercase canonical form, and the
file's `object_uuid` is exactly that string. A rule that has never been
deployed to one of the nine platforms that keep ids (SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog), or to a [platform plugin](../../sdk/platforms.md#platform-plugins)'s
platform, has no file. Sentinel, Splunk, Carbon Black Cloud,
Elastic and HarfangLab for its Sigma rules address rules by `metadata.uuid` or by title and never get one, and
Microsoft Defender by `opentide-<uuid>`, an id derived from it. Splunk
names a saved search after the rule's `name` and keeps no state for it: the
last line of the saved search's description, `opentide rule <uuid>`, names the
rule. After writing or retiring a rule, a deploy deletes the other saved
searches of the tenant's app that end with that line, which an earlier name of
the rule left ([Splunk's renamed rules](../platforms/splunk.md#splunks-renamed-rules)).
A saved search without that line is a person's: a deploy never replaces or
deletes it. One deployed by 0.28.1 or earlier has no such line: add it in
Splunk, or delete the saved search and deploy again.

```json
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

- Tenant keys are the tenant `name` from `.opentide/configurations/platforms/<platform>.toml`, with surrounding spaces removed. A stored key that itself has surrounding spaces (`" contoso "`) is invalid. Renaming a tenant orphans its entry, and the next deploy creates a new remote rule.
- Only the canonical spelling is read. An uppercase, unhyphenated or `.JSON` file name, or a second file for the same rule, is `deployment_state_uuid_mismatch` and the rule is refused: a case-sensitive checkout would not find such a file, and deploy would create a second remote rule.
- An empty `platforms` map, or an empty map for one platform, reads as no binding. Writers never leave one behind.
- Ids are JSON strings. SentinelOne ids are canonical decimal integers (`12345`, no sign or leading zero). Exabeam ids are a lower-case canonical UUID (`016dbc1d-a727-43df-a143-9546dcc81a5a`): deploy lower-cases the id Exabeam returns, and a shard that holds another spelling is `deployment_state_shape`. CrowdStrike and Datadog ids, and the ids a platform plugin returns, are stored exactly as the platform returned them: no source documents the format of a Datadog rule id, so none is enforced.
- A Sysdig binding is an object, not a bare id: `{"id": "20482", "name": "Terminal shell in container", "policies": [103]}`, the rule id (a canonical decimal integer), the name the rule was deployed under, and the ids of the runtime policies deploy put it in, ascending. Every deploy reconciles the rule's policies against that list: it joins the policies the block (or the tenant) wants, leaves the recorded ones no longer wanted, and records the wanted ones; a policy that holds the rule and is in neither list was joined by hand, is left alone and is named by [`sysdig_policy_unrecorded`](../../cli/diagnostics.md#sysdig_policy_unrecorded). A disabled rule, and a tuning, record no policy. A tuning's binding also says it is one, `"tuning": true`, so a delete, or a `--prune` of a rule whose file is gone, leaves no policy (they hold the tuned rule, by the same name) without reading the rule; a rule that is no tuning has no `tuning` key. `deployment_state_shape` refuses a bare id string, an object with any other key, a blank name, a policy that is not an integer of at least 1 or is listed twice, `tuning` written as anything but `true`, a tuning with policies, and a `replaces` that names the binding's own id. `replaces` and `replaces_name` (with `replaces_tuning: true` when that rule is a tuning) record the rule a replacement is retiring and its name, while that replacement is pending: Sysdig keeps a rule's name on update, so a renamed rule is created anew and the old one retired, and the next deploy finishes a replacement a failure interrupted. When the block has since changed from a tuning to a rule or back, so that finishing would retire the only one that still runs, the next deploy undoes the replacement instead: it deletes the rule the binding names, binds the old one again, and updates or replaces that.
- A platform plugin's ids sit under its identifier (`platforms.acme`). Any platform identifier that is not a built-in platform's is accepted, whether or not the plugin is installed where the shard is read.
- Keys are sorted, the indent is two spaces, and the file ends with one newline, so a deploy that touches one tenant changes one line in review.

## Sysdig Falco definitions state

The organisation's Falco macros and lists for Sysdig (the [`[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`](../platforms/sysdig.md#falco-macros-and-lists)) are tenant configuration, not objects: they have no UUID and no shard. Each Sysdig tenant that holds entries has one state file, `.opentide/states/sysdig-falco/<tenant>.json` (`sysdig.falco.state::1.0`), committed with the shards:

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

- An entry is addressed by its `kind` (`macro` or `list`), `name` and `append` flag, which appear once: a renamed entry is a new key, and nothing records a replacement.
- `id` is the Sysdig id, a canonical decimal integer in a string. `version` is the entry's version as deploy last left it, at least 1 (absent on an adopted entry until its first write): Sysdig does not check a definition's `version`, so deploy compares it before and after an update ([`sysdig_falco_changed`](../../cli/diagnostics.md#sysdig_falco_changed), [`sysdig_falco_overwritten`](../../cli/diagnostics.md#sysdig_falco_overwritten)).
- Keys are sorted, the indent is two spaces, the file ends with one newline, and a file whose last entry is removed is deleted. `deployment_state_shape` refuses a file that is not this schema, whose `tenant` is not its file name, that holds a key twice, or whose entries are not sorted by kind, name, then append (`false` first). The files are not read as shards: `.opentide/states/deployment/` holds shards only.
- To adopt an entry made in the console, write `{"append": false, "id": "5120", "kind": "list", "name": "ci_runners"}` into the tenant's file by hand; the next deploy reads it and updates it from then on. A base that left the file stays recorded until `deploy --retire-definitions` retires it, which removes its appends' entries too.
- The files are deployment state like the shards: a create of an entry in a CI run that cannot keep its id is refused before the vendor call with `deployment_state_unpersisted` (or `deployment_state_ignored` while git ignores the state), the generated production job's write-back stages and pushes `.opentide/states/sysdig-falco/` with `.opentide/states/deployment/`, and `deploy replay-state` replays a commit's changes to them entry by entry.

## Splunk macros state

The organisation's Splunk search macros (the [`[[macros]]` of `platforms/splunk.toml`](../platforms/splunk.md#splunk-search-macros)) are tenant configuration, not objects: they have no UUID and no shard. Each Splunk tenant that holds macros deploy wrote has one state file, `.opentide/states/splunk-macros/<tenant>.json` (`splunk.macros.state::1.0`), committed with the shards:

```json
{
  "entries": [
    {"app": "search", "arity": 1, "name": "corp_hosts", "owner": "nobody", "sharing": "global", "updated": "2026-11-02T09:14:07+00:00"}
  ],
  "schema": "splunk.macros.state::1.0",
  "tenant": "prod"
}
```

- An entry is addressed by its `app`, `name` and `arity` (the stanza `corp_hosts(1)`), which appear once: a renamed macro is a new key. `owner` is always `nobody`; `sharing` (`app` or `global`) and `updated` (the stanza's `updated`, from the read-back) are as deploy last left them ([`splunk_macro_changed`](../../cli/diagnostics.md#splunk_macro_changed)).
- Keys are sorted, the indent is two spaces, the file ends with one newline, entries are sorted by app, name, then arity, and a file whose last entry is removed is deleted. `deployment_state_shape` refuses a file that is not this schema, whose `tenant` is not its file name, or that holds a key twice or out of order.
- To adopt a macro made in Splunk Web, write `{"app": "search", "arity": 1, "name": "corp_hosts", "owner": "nobody", "sharing": "global"}` into the tenant's file by hand; the next deploy reads it and updates it from then on. A macro that left the file stays recorded until `deploy --retire-definitions` retires it.
- The files are deployment state like the shards: a create of a macro in a CI run that cannot keep the file is refused before the vendor call with `deployment_state_unpersisted` (or `deployment_state_ignored` while git ignores `.opentide/states/splunk-macros/`), the generated production job's write-back stages and pushes `.opentide/states/splunk-macros/` with `.opentide/states/deployment/`, and `deploy replay-state` replays a commit's changes to them entry by entry. A macro both the commit and the default branch changed keeps the commit's entry, with no `deployment_state_conflict`: a macro has no vendor id two runs could each have created, and the next deploy reports a later write as `splunk_macro_changed`.

## What deploy does with it

For each rule and tenant, before any HTTP call:

| Rule still has `rule_id`, `rule_id_bundle` or `rule_id::<tenant>` | Shard entry | Result |
|---|---|---|
| yes | any | `external_id_in_rule`. The rule is not deployed |
| no | present | Update (a disabled status is an update), or delete and remove the entry |
| no | absent | Create, then write the returned id into the shard. On a platform that adopts by marker, the rule is first looked up on the tenant by its marker: one rule found is adopted and its id written, as a create's would be ([Rules found by their marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker)) |
| no | absent, but git ignores the shard directory | `deployment_state_ignored`. Nothing is called |
| no | absent, the run cannot keep the new id, and the platform is a platform plugin's, which does not adopt by marker (see below) | `deployment_state_unpersisted`. Nothing is called |
| no | absent, status is a deletion or disablement | `external_id_missing` warning. Nothing is called (on a platform that adopts by marker, the rule is looked up first, and one rule found is disabled or deleted; a deletion in a run that cannot persist state, on a tenant that accepts `RELEASE`, is not looked up and is skipped with `deployment_state_shard_kept`, since the lookup could find the rule the default branch deploys) |

A delete removes the tenant entry, then the platform when it has no tenants
left, then the file when it is empty.

A shard is also how a deploy finds a rule whose file was deleted
([Deleted rule files](../../cli/deploy-cleanup.md#deleted-rule-files)). Every run warns
about a shard whose rule no file holds (an `--all` run reads every shard; a
change-detection run, the shards of the rule files its commits deleted), and a
`--strategy RELEASE` run with `--prune` deletes each recorded id on its tenant
and removes the entry as above. Nothing else is deleted: a tenant the shard
does not name is never asked, so a shard is the only proof a rule is
opentide's to remove.

The first row applies whatever platform is being deployed: a rule with a vendor id key on any block is left out of the whole deploy, `deploy --dry-run` and `validate query --live` included.

Refusals are per rule: the run continues with other rules, and exits `1` if any rule reported one of the error codes below. `external_id_missing` is a warning and does not fail the run.

| Code | Meaning |
|------|---------|
| `external_id_in_rule` | The rule still carries a vendor id key. Run `opentide deploy migrate-state` |
| `external_id_missing` | Warning. A deletion or disablement has no stored id for that tenant, so nothing is known to exist there and nothing is called. If a remote copy exists, remove it by hand |
| `deployment_state_ignored` | `.gitignore` hides `.opentide/states/deployment/`, so deploy refuses to create a rule. Updates and deletes that find an existing shard still run, with a warning |
| `deployment_state_unpersisted` | A CI run other than `--strategy RELEASE` on a push would create a platform plugin's rule, whose id nothing commits (a built-in platform records it in the inflight id record and finds the rule again). The create is refused before any vendor call. See [Creates outside the production job](#creates-outside-the-production-job) |
| `deployment_state_write_failed` | The vendor created the rule but the shard could not be written. The message carries the id; add it to the shard by hand. The remote rule is not rolled back. A message that names the inflight id record asks for no edit of the shard: it says what the record still holds and what to do |
| `deployment_state_uuid_mismatch` | The shard's file name is not the lowercase canonical uuid, its `object_uuid` is not exactly its file name, or another file names the same rule. No create runs for that rule |
| `deployment_state_platform` | The shard names a built-in platform that does not store vendor ids, or a name that is not a platform identifier |
| `deployment_state_shape` | The shard is not valid `deployment.state::1.0`, for example a tenant key with surrounding spaces |

`opentide validate` reports the same `external_id_in_rule`. A full-workspace
run checks every `*.json` under `.opentide/states/deployment/`, including
shards whose rule has been deleted: shards outlive their rules, and an orphan
is still the only handle on its remote rule. A run narrowed with `--file`,
`--uuid` or `--type` checks the selected rules' shards. A missing shard is not
an error.

## Two deploys at once

A deploy that sends holds an exclusive lock on the workspace's state (`.opentide/cache/deploy.lock`) from before it reads the shards to after it writes them. A second deploy of the same checkout waits for the first and then reads its shards, so the two never create the same rule twice. The lock covers one checkout; separate clones and CI runners are serialised by the pipeline's concurrency group. See [Two deploys of one workspace](../../cli/deploy-results.md#two-deploys-of-one-workspace).

## Commit the shards

A deploy that creates a rule writes the shard in the working tree. If that file
is never committed, the next deploy from a clean checkout sees no id and
creates a second live rule beside the first. Commit `.opentide/states/deployment/`
together with the rules that produced it, including from CI.

The production job written by `opentide setup ci` reads the default branch's
newest shards before it deploys, and commits the shards back to the default
branch after every deploy, including one that failed part way, was cancelled,
or timed out. If a concurrent merge conflicts with the promoted rule files, it
replays this run's shard changes onto the tip, pushes them alone and fails the
job. If the shards still cannot reach the default branch, the job prints them
and pushes them to `refs/opentide/deployment-state/<commit>` before it fails,
and every new id is in the log, on its rule's row (`id 4321`). See
[Production write-back](../workflows/ci-cd-deploys.md#production-write-back).

## Creates outside the production job

Only the generated production job commits shards. Any other CI run, such as
the pull-request staging job (`opentide deploy --strategy PREVIEW`), keeps
the id of a rule it creates only on a runner that is thrown away. Every
built-in platform finds such a rule again on the next run:

- **A platform that keeps vendor ids** writes the id to the
  [inflight id record](../../cli/deploy-state.md#pull-request-runs-the-inflight-id-record)
  instead of the shard, and writes each rule's opentide marker into what it
  sends: a rerun of the staging job reads the record, or, failing that, looks
  the rule up on the tenant by its marker
  ([Rules found by their marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker)),
  and updates the rule an earlier run created instead of creating a second
  one. Such a platform creates, updates, disables and deletes from a pull
  request as the production job does after merge.
  [`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging)
  deletes the copy once the change closes without merging, after reading it
  and checking that it is opentide's.
- **A platform that keeps no id** derives the rule's address from its UUID or
  its title, so the next run finds it by that address, and records the address
  in the inflight id record: `opentide deploy retire-staging` deletes that copy
  the same way.

The generated staging job publishes the inflight records it wrote to the
default branch ([Staging records](../workflows/ci-cd-deploys.md#staging-records)),
where the production job's fold and the staging cleanup read them.

A [platform plugin](../../sdk/platforms.md#platform-plugins) does not adopt by
marker and cannot find such a rule again. In CI, a run other than
`--strategy RELEASE` on a push refuses to create a plugin's rule that has no
shard entry, with `deployment_state_unpersisted` and before any vendor call,
and exits `1`; the production job creates the rule after merge. Updates,
disablements and deletions of a rule that already has a shard entry still run.
Sysdig's [Falco definitions](#sysdig-falco-definitions-state) and Splunk's
[search macros](#splunk-macros-state) are found again by name: a pull-request
run records them in their own inflight records and creates them as a rule, and
`opentide deploy retire-staging` deletes them once the change closes without
merging. A Falco append has no name of its own, so only a run that records in
the inflight record or commits state creates one.

Every platform opentide ships must deploy to a staging tenant from a pull or
merge request ([#4229](https://github.com/opentidehq/opentide/issues/4229)):
create there, find what an earlier run created, and retire it when the change
closes.

- A run outside CI (`CI`, `GITHUB_ACTIONS` and `TF_BUILD` unset) may create:
  commit the shard it writes.
- A pipeline that commits `.opentide/states/deployment/` itself can pass
  `opentide deploy --persist-state-externally` to write the shards, rather
  than the inflight id record, and to allow a platform plugin's create. The
  generated pipelines never pass it.
