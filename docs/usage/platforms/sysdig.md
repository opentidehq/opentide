---
title: Sysdig Secure
description: Connect Sysdig Secure, write a custom Falco rule, and deploy it with its macros, lists and policies.
---

# Sysdig Secure

A `sysdig` block becomes a custom Falco rule in Sysdig Secure, added to your runtime policies. You write the rule's Falco condition.

## At a glance

| Topic | Sysdig Secure |
|-------|---------------|
| `--platform` | `sysdig` |
| Query language | Falco condition |
| Offline query check | yes |
| Live query check (`--live`) | no |
| `opentide query` | no |
| Backtest | no |
| Exclusions | available (native) |

## Connect a tenant

```bash
opentide setup platforms --sysdig --yes
```

This writes `.opentide/configurations/platforms/sysdig.toml` with a commented example. Add a tenant, and the policies your rules may join:

```toml title=".opentide/configurations/platforms/sysdig.toml"
[[tenants]]
name = "prod"

[tenants.setup]
ssl = true
url = "https://eu1.app.sysdig.com"
api_token = "$SYSDIG_SECURE_API_TOKEN"

[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
```

| Key | What to set |
|-----|-------------|
| `url` | The base URL of your region, or your on-premises URL |
| `api_token` | A `$NAME` environment variable that holds the API token |
| `policies` | One table per policy: `id` (its Sysdig policy id), and optional `name` and `description` labels |
| `tags` | Tags added to every rule on this tenant |

The token needs a Sysdig role that can write custom rules and edit runtime policies. Among the default roles, Advanced User and Admin do, on the team that owns the policies.

Check the connection with `opentide doctor --live`. It also checks each listed policy.

<details>
<summary>Region URLs and policy entries</summary>

Region URLs: `https://secure.sysdig.com` (US East), `https://us2.app.sysdig.com`, `https://us4.app.sysdig.com`, `https://eu1.app.sysdig.com`, `https://app.eu3.sysdig.com`, `https://app.au1.sysdig.com` and `https://app.me2.sysdig.com`.

Each `id` is a different integer of 1 or more. The inline form `policies = [{ id = 101 }, { id = 102 }]` also works. Any other shape fails with `sysdig_tenant_policies`, including a table keyed by policy type.

A `name` that differs from the tenant's gives the warning `sysdig_policy_renamed`. `description` is never compared.

</details>

## Write a rule

Add a `sysdig` block to a [rule](../concepts/object-model.md):

```yaml title="objects/rules/netcat-shell-in-container.yaml"
configurations:
  sysdig:
    schema: platform::sysdig::1.1
    status: STAGING
    condition: >
      spawned_process and container
      and proc.name in (nc, ncat)
      and (proc.args contains "-e" or proc.args contains "-c")
```

Then run `opentide validate`.

| Key | What to set |
|-----|-------------|
| `condition` | A Falco condition. Required for a new rule |
| `source` | The event source. Default: `syscall` |
| `output` | A Falco output template. Default: the rule name, plus key fields for some sources |
| `priority` | A Falco priority. Default: from `response.alert_severity`, else `WARNING` |
| `exceptions` | Falco exceptions: `name`, `fields`, `comps`, `values` |
| `macros`, `lists` | Definitions only this rule uses. Deploy expands them into the condition |
| `policies` | Policy ids for this rule, instead of the tenant's list |
| `tags` | Extra Falco tags |
| `name` | The Falco rule name. Default: the rule's name. Unique across the tenant |
| `minimum_engine_version` | The lowest Falco engine version the rule needs |

Deploy takes the description and ATT&CK tags from the rule. `platform::sysdig::1.0` is still accepted and read the same way. Every key is in the [Sysdig block specification](/docs/specifications/specs/platforms/sysdig-1.1/).

### Choose the policies a rule joins

A rule with `policies` joins exactly those:

```yaml
policies:
  - 101
```

Without `policies`, it joins the tenant's listed policies of the type that matches its source. `syscall` joins `falco` policies. Every other source joins the type of its own name.

- Policies are named by id. A name, a quoted number or a repeated id is refused (`sysdig_policy_id`).
- A rule with an empty list, or that would join no policy, is refused before anything is written (`sysdig_policy_required`).
- Offline, opentide knows policy types only from a [snapshot](#copy-the-tenants-macros-lists-and-policies).

### Pick an event source

`source` is one of `syscall`, `awscloudtrail`, `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`, `guardduty` or `windows`.

Any other name is `sysdig_source_unknown`. Write `awscloudtrail`, not the Falco plugin's `aws_cloudtrail`: `opentide validate --fix` rewrites it. `observation` is reserved for Sysdig's own policies (`sysdig_source_managed_only`).

`k8s_audit`, `okta` and `github` rules take only the fields Sysdig serves. These can be fewer than the Falco plugin has.

### Tune an existing rule

`append_to_rule` adds your condition or exceptions to a Falco default rule, or a rule Sysdig manages:

```yaml
configurations:
  sysdig:
    schema: platform::sysdig::1.1
    status: STAGING
    append_to_rule: Terminal shell in container
    condition: and not proc.pname in (ci_runners)
    lists:
      - name: ci_runners
        items: [gitlab-runner, buildkite-agent]
```

A tuning sets no `output`, `priority`, `policies`, `source` or `name` (`sysdig_tuning_keys`). It joins no policy, and `DISABLEMENT` deletes it.

## Falco macros and lists

To share macros and lists between rules, add them to `sysdig.toml`. Each entry names the tenants it exists on:

```toml title=".opentide/configurations/platforms/sysdig.toml"
[[lists]]
name = "ci_runners"
tenants = ["prod"]
items = ["gitlab-runner", "buildkite-agent"]

[[macros]]
name = "user_expected_terminal_shell_in_container_conditions"
tenants = ["prod"]
append = true
condition = "or proc.pname in (ci_runners)"
```

- `append = true` adds to the definition of that name. An appended condition starts with `and` or `or`.
- `enabled = false` treats the entry as removed.
- Deploy keeps each entry's Sysdig id in `.opentide/states/sysdig-falco/<tenant>.json`. Commit these files.

A broken entry stops every Sysdig send, a dry run included. The codes are `sysdig_falco_config`, `sysdig_falco_tenant`, `sysdig_falco_duplicate`, `falco_definition_name`, `falco_append_condition` and `falco_definition_cycle`.

### What a deploy does with them

For each tenant, deploy:

1. Creates and updates entries, before any rule that names them.
2. Sends the rules. A rule naming a failed entry is not sent (`sysdig_falco_failed`).
3. Deletes appends you removed from the file.
4. With `--retire-definitions`, also deletes base definitions you removed.

A full run (`--strategy RELEASE` without `--uuid` or `--file`) matches the tenant to the file. Any other run writes only the entries its rules name, and deletes nothing.

A run that cannot save state, such as a pull request run, deletes nothing on a tenant that accepts `RELEASE`, or that reaches the same backend as one that does. The row is `skipped` with `deployment_state_shard_kept`, and the production run deletes after merge.

Renaming an entry, or changing its kind or `append`, makes a new entry. The old append is deleted, and an old base waits to be retired. Both appends apply for a moment.

### Retire a base definition

A removed base is reported as `sysdig_falco_retirable` and stays on the tenant. `opentide deploy --strategy RELEASE --retire-definitions` deletes it, with its appends, only when:

- the tenant has a committed snapshot (`sysdig_falco_unverified`);
- no rule failed in the run (`sysdig_falco_retire_skipped`);
- no rule, entry, snapshot macro or other person's append still names it (`sysdig_falco_in_use`).

### What deploy refuses to touch

| Situation | Code |
|-----------|------|
| The entry is managed by Sysdig. You can still append to it | `sysdig_falco_managed` |
| Another base definition already has the name | `sysdig_falco_name_taken` |
| An append has no base | `sysdig_falco_base_missing` |
| Someone changed the entry on the tenant since your last deploy | `sysdig_falco_changed` |
| Someone changed it while deploy was writing | `sysdig_falco_overwritten` |
| A create got no answer or a server error. It is not sent again | `sysdig_create_unconfirmed` |

An entry deleted on the tenant is created again (`sysdig_falco_recreated`). Deploy never adopts an entry it did not create. To adopt one, add `{"kind": "list", "name": "ci_runners", "append": false, "id": "5120"}` to the tenant's [state file](../concepts/deployment-state.md#sysdig-falco-definitions-state).

<details>
<summary>Macros and lists in pull requests</summary>

A pull or merge request run records new entries in `.opentide/inflight/sysdig-falco/<tenant>.json`, not in the state file. After merge, the production run takes over the entries your file defines. Two open pull requests that change one entry overwrite each other: the last run wins.

[`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) deletes entries whose changes all closed. An entry the default branch already defines is left and handed to production.

| Code | What to do |
|------|------------|
| `sysdig_falco_name_taken` | An earlier run may have created it without saving the record, as from a fork. Rerun from a branch of the repository, or delete it on staging |
| `sysdig_falco_entry_duplicated` | Several entries match. Remove the extras named in the message |
| `sysdig_falco_entry_lookup_failed` | The tenant could not be searched. Nothing was written |
| `deployment_state_write_failed` | The entry was created, but its id could not be recorded. The message names the id |
| `deployment_state_unpersisted` | The run has no change to record a create under, or is a push without `RELEASE` creating an append |

</details>

## What opentide checks

### Offline

`opentide validate`, `validate query` and the editor check the condition, exceptions, output fields and the rule's own macros and lists. No tenant is needed.

| Problem | Code |
|---------|------|
| A field the event source does not have | `falco_unknown_field` |
| A macro or list nothing defines: an error with a snapshot, a warning without | `falco_unknown_macro`, `falco_unknown_list` |
| A macro or list your file defines only for other tenants | `sysdig_falco_not_deployed` |
| `anyof`, `allof` or `oneof`, which Sysdig refuses | `falco_modifier_unsupported` |
| Under `k8s_audit`, a bare word after `in`; write `in (create)` | `falco_bare_list_operand` |

Unknown fields are only warnings for `azure_platformlogs`, and in `awscloudtrail` output. An unknown `evt.type` is a warning. A raw `.falco` file is checked as plain Falco.

A name is looked up in the block, then in your file for that tenant, then in the tenant's snapshot. Without a snapshot, opentide looks in the Falco default rules.

### No live check

Sysdig has no rule preview, so `opentide validate query --platform sysdig --live` reports `supported: false` and exits `1`.

### Copy the tenant's macros, lists and policies

```bash
opentide sync sysdig
```

[`sync`](../../cli/sync.md) reads each tenant's policies, macros, lists and rule names into `.opentide/catalogs/sysdig/<tenant>/`. It only reads. Commit the snapshot: later syncs show changes as a git diff, and `--check` fails when it is out of date.

## Deploy

Preview with `opentide deploy --dry-run --strategy PREVIEW`, which shows each request body. Sysdig assigns rule ids, and opentide keeps them in [deployment state](../concepts/deployment-state.md): commit those files.

A rule that is already up to date is not rewritten. Its policies are still brought in line.

### Checks before a rule is written

A failed check writes nothing. `opentide doctor --live` runs the policy checks too.

| Problem | Code |
|---------|------|
| A policy is not on the tenant | `sysdig_policy_missing` |
| A policy's type does not match the rule's source | `sysdig_policy_type_mismatch` |
| A policy is managed by Sysdig | `sysdig_policy_managed` |
| Another rule already has the name, Sysdig's own included | `sysdig_rule_name_taken` |
| A policy is disabled: the rule deploys but raises no event (warning) | `sysdig_policy_disabled` |

### Policies, disable, rename and delete

- **Policies.** The rule joins each wanted policy, and leaves those deploy put it in before that are no longer wanted. A policy you joined by hand is left alone (`sysdig_policy_unrecorded`).
- **Disable.** Sysdig has no disabled flag, so `DISABLEMENT` takes the rule out of its policies. A policy you joined by hand keeps running it (`sysdig_policy_unrecorded`).
- **Delete.** `DELETION`, or `--prune` for a removed file, takes the rule out of every policy that holds it, then deletes it.
- **Rename.** Deploy creates the new rule, adds it to the policies, and only then deletes the old one. The same happens when a rule becomes a tuning, or stops being one.

A dry run shows a replacement as `replace (rename)`, `replace (becomes a tuning)` or `replace (no longer a tuning)`. `--json` adds `replaces` and `replaces_name`.

A dry run also shows policy moves, such as `joins 102, 103 · leaves 101`. `by type at deploy` lists policies whose type a dry run cannot tell without a [snapshot](#copy-the-tenants-macros-lists-and-policies). `--json` has them in `policies`: `join`, `leave`, `unrecorded` and `unresolved`.

In a pull request run on a `RELEASE` tenant, a rename creates the new rule and keeps the old one. The production run retires it after merge. Such a run does not create a renamed rule that is disabled.

A replacement that stops partway leaves the old rule running (`sysdig_deploy_partial`), and the next deploy finishes it. A policy that held the old rule by hand does not get the new one.

A delete fails with `sysdig_rule_name_taken` when another rule shares the name, and with `sysdig_rule_in_use` when a policy joined meanwhile.

### Drift

In [`opentide drift`](../../cli/drift.md):

- A disabled rule is in sync only when none of its recorded policies holds it.
- A `sysdig.toml` or macro state file that deploy refuses gives one `unreadable` finding per tenant.

### When a rule already exists on the tenant

Deploy adds the tag `opentide_uuid:<uuid>` to each new rule. When it has no id for a rule, it looks for a custom rule with that name and tag.

| What it finds | What happens |
|---------------|--------------|
| No rule | A new rule is created. For `DISABLEMENT` or `DELETION`, nothing is written (`external_id_missing`) |
| One rule | opentide takes it over and records its id (`sysdig_rule_adopted`) |
| Several rules | The rule fails and nothing is written (`sysdig_rule_duplicated`) |
| The lookup fails | The rule fails and nothing is created (`sysdig_rule_lookup_failed`) |

A recorded rule that someone deleted on the tenant is looked up the same way before it is created again.

Tunings are never adopted: an unrecorded custom tuning of the same name gives `sysdig_rule_name_taken`. A rule deployed without the tag and without a recorded id is also reported as taken.

### When a request fails

| Code | What happened |
|------|---------------|
| `sysdig_rule_invalid` | Sysdig rejected the rule. The message is Sysdig's |
| `sysdig_policy_write_conflict` | A policy change did not hold after a second try |
| `sysdig_rule_write_dropped` | Sysdig accepted an update but did not apply it |
| `sysdig_deploy_partial` | Some writes landed. The message lists them, and the next deploy finishes |
| `sysdig_create_unconfirmed` | A create got no answer or a server error. It is not sent again |
| `sysdig_rate_limited` | Still limited after three retries |
| `sysdig_tenant_unauthorized`, `sysdig_tenant_unreachable` | The token was refused, or the tenant was not reached. The tenant stops |

## Good to know

- Two tenants of one Sysdig organization should use the same `api_token`, or they fail on each other's definitions. See [Two tenants of one backend](../concepts/platforms.md#two-tenants-of-one-backend).
- `sysdig_rule_shared` means another open pull request holds the rule, so your rename or removal waits. Merge or close that change, then deploy again.
- A policy that a pull request adds to production's rule is recorded. The next production run keeps it or takes the rule out.
- A `platforms/sysdig-falco.toml` file is refused (`sysdig_falco_file_moved`). Move its entries into `sysdig.toml` and delete it.
- A pull request run that cannot save state never replaces or deletes production's rule. It warns `deployment_state_shard_kept`, and the production run does it.
- In a dry run or `--json`, macro and list rows have no `uuid`. Their `id` is a key such as `list/ci_runners`.
- [`opentide drift`](../../cli/drift.md) reads Sysdig rules back, but that read is not yet verified against a tenant.

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide sync`](../../cli/sync.md)
- [`opentide deploy`](../../cli/deploy.md)
