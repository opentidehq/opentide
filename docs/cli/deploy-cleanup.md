---
title: Deleted and renamed rules
description: Remove rules from your tenants when you delete, disable or move them, or drop a pull request.
---

# Deleted and renamed rules

Deleting a rule file does not remove the rule from your tenants. This page shows how to retire a rule, and how opentide cleans up copies made by pull requests.

## Choose how to retire a rule

| You want to | Do this |
|-------------|---------|
| Turn a rule off but keep it | Set a status that maps to `DISABLEMENT` (by default `DISABLED`), then merge |
| Delete it from tenants, keep the file | Set a status that maps to `DELETION` (by default `REMOVED`), then merge |
| Delete the file | Merge, then run [`--prune`](#deleted-rule-files) |
| Stop sending it to one tenant | Drop the tenant from the block's `tenants`, then run `--prune` |
| Drop a pull request's test copy | Run [`deploy retire-staging`](#deploy-retire-staging) |

The status changes are carried out by a `--strategy RELEASE` run.

## Deleted rule files

Every run looks for deployed rules whose file is gone, and warns about them. `--json` lists them under `retirable`. Nothing is deleted until a `RELEASE` run has `--prune`:

```bash
# Show what would be deleted.
opentide deploy --strategy RELEASE --prune --dry-run
# Delete it. The generated default-branch job runs this.
opentide deploy --strategy RELEASE --prune
```

`--prune` also retires a rule from a tenant that its file no longer selects: you removed the platform block, or the tenant from `tenants`. None of these retires anything:

- A change of `status` alone.
- A tenant you made `manual`, when the rule did not name it.
- A dropped tenant that reaches the same backend as one still selected.
- A file with no `configurations`, an empty platform block, or a `tenants` that is not a list of names.
- A rule that [another workspace of the repository](#several-workspaces-in-one-repository) deploys to the same backend.

To take a rule off every platform, write `configurations: {}`. `--prune` with a `PREVIEW`-only run, `--uuid` or `--file` is a usage error (exit `2`).

### Several workspaces in one repository

A repository may hold several workspaces, such as `a/` and `b/`. Before `b/` retires a rule from a tenant, it reads the others. It keeps the rule, with a warning, when `a/` holds it and one of the tenants its file selects there reaches the same backend. This covers a rule that you moved from `b/` to `a/`, and a copy both keep.

A pull request run in `a/` can also adopt a rule that `b/` deployed, by its marker. So `a/` keeps the rule's id when `b/`'s deployment state binds it on the same backend, whether or not `b/` still holds the file. [`deploy retire-staging`](#deploy-retire-staging) keeps it too.

A copy for another backend does not count. Backends are compared by the tenants' `setup` (address, account, organization), never by tenant name.

The rule also stays when opentide cannot tell:

| The other workspace | What to do |
|---------------------|------------|
| A `setup` variable that tells the backends apart is not set in this run | Nothing, if they are one backend. Else set it in the job |
| An object file of it does not load, so it may hold any rule | Fix the file |
| Its configuration does not load | Fix it |
| Committed configuration files are not in the work tree (a sparse checkout) | Check them out |
| Its state file for the rule does not read | Fix the file |

Once `a/` has deployed a moved rule, remove the tenant's entry from `b/.opentide/states/deployment/<uuid>.json`. That ends the warning.

opentide finds the other workspaces in the checked-out commit: every folder with `.opentide/configurations/`, and the workspaces directly inside one.

#### Macros and lists in several workspaces

A Splunk search macro or a Sysdig macro or list is known by its name (Splunk) or id (Sysdig). When the state file of another workspace names it on the same backend, opentide leaves it as it is:

| Run | What happens to it |
|-----|--------------------|
| A deploy that would retire or delete it | It stays, with `deployment_state_shard_kept`. Remove the entry from this workspace's state file when the object is the other's |
| A deploy that only this workspace's inflight record would let overwrite a Splunk macro | `splunk_macro_name_taken`: rename the entry in one workspace |
| [`deploy retire-staging`](#deploy-retire-staging) | It stays, as `bound elsewhere` |

A Splunk tenant's `setup.app` does not tell backends apart here: a macro names its own app. If the other workspace's state file or configuration cannot be read, the object stays too, and `retire-staging` fails.

### What opentide can retire

opentide only deletes what it can show it deployed. It has two kinds of proof:

- **The diff.** A change-based run reads the rule files that your commits deleted or changed, as they were before.
- **[Deployment state](../usage/concepts/deployment-state.md).** Platforms that assign ids record them. An `--all` run reads every record.

An `--all` run cannot find a deleted rule on a platform that keeps no id. Run `--prune` on the push that deletes the file, or retire the rule with a `DELETION` status first.

For a block whose status is already `DELETION`, `--prune` sends the delete again, in case it failed. These repeats do not count toward the [bulk limit](./deploy.md#bulk-changes). A deleted block is retired on the tenants its status routes to, none for `INERT`. With promotion on, the tenants of the promoted status are added.

### How each platform retires a rule

| Platform | What is deleted |
|----------|-----------------|
| Sentinel, Elastic | The rule with the rule's UUID |
| Microsoft Defender | The rule `opentide-<uuid>` |
| Splunk | The saved search, and copies an earlier name left ([Splunk](../usage/platforms/splunk.md#splunks-renamed-rules)) |
| HarfangLab | A Sigma rule by UUID. A YARA file by its saved id or its marker |
| SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps, Datadog, plugins | The id recorded in deployment state |
| Carbon Black Cloud | Not supported: remove the report from the watchlist by hand |

On Splunk, a saved search with the same name that belongs to another rule, or to a person, is never deleted. On Sysdig, the rule first leaves every runtime policy that holds it ([`sysdig_rule_in_use`](./diagnostics.md#sysdig_rule_in_use)).

### Retirements in the output

Without `--prune`, each `retirable` entry has `platform`, `tenant`, `uuid`, `name`, `status` and `action`. `unsupported` or `refused` says why it cannot be retired.

With `--prune`, a retirement is a `delete` row with `"retired": true`, plus `"deselected": true` for a dropped tenant. The plan says `rule file deleted` or `tenant removed from the rule file`.

It is `skipped`, and not counted, when the tenant no longer holds the rule. The recorded id is forgotten all the same. Any other `404` fails the row and keeps the id.

### When nothing is retired

opentide warns and leaves the rule when:

- A rule with the same UUID is still in the workspace, for example moved to a subfolder or renamed `.YAML`.
- The commit has the file but your checkout does not (a sparse checkout, or an uncommitted deletion).
- The content of such a file is unknown (a partial clone, a Git LFS pointer, a submodule not checked out).
- The commit cannot be read (a damaged checkout or a SHA-256 repository).
- Any object file fails to load, or a rule has a mistyped `uuid`. `opentide validate` shows where.
- A rule file in a subfolder, or a broken link there.
- An `--all` run reads no rule at all. An empty or misplaced folder would orphan every record.
- Deployment state records a tenant that the platform file no longer configures.

An unreadable inflight record fails that rule's retirement. The rest still deploys, then the run fails.

A run that cannot read its diff fails, for example on a shallow checkout. Check out all object folders with full history in jobs that use `--prune`. To retire your last rule, set it to `DELETION`, deploy, then delete its file.

### In a pull request run

A pull or merge request run, or a push run without `RELEASE`, cannot save state. On a tenant that accepts `RELEASE`, it never deletes a rule production may own. It skips the row with `deployment_state_shard_kept`, and the production run deletes the rule after merge.

This also covers a `DELETION` status, and a `PREVIEW`-only tenant that shares a backend with production ([Two tenants of one backend](../usage/concepts/platforms.md#two-tenants-of-one-backend)).

<details>
<summary>Which rules count as production's</summary>

- A rule that deployment state records for the tenant.
- A rule at an address derived from the rule: Sentinel, Microsoft Defender, Splunk, Elastic, or a HarfangLab Sigma rule.
- A HarfangLab YARA file found by its marker.
- A rule this change alone created, while no state records it and the target branch deploys it. When the target branch cannot be read, the rule is kept.

A pull request's own copy, recorded for that change alone, is deleted. A copy another open change also lists is left for that change.

On Sentinel, Microsoft Defender, Splunk and Elastic, a rule the change added and then deleted is in no diff. Its test copy stays until the change closes. Carbon Black Cloud test copies always stay until then.

</details>

## deploy retire-staging

Deletes the test copies of pull or merge requests that closed without merging. It deploys nothing and writes no deployment state. The `staging_cleanup` job that [`setup ci`](./setup.md#setup-ci) writes runs it ([Staging cleanup](../usage/workflows/ci-cd-deploys.md#staging-cleanup)).

```bash
# Name the closed pull request.
opentide deploy retire-staging --closed-unmerged 41
# Or let the forge's answers decide.
opentide deploy retire-staging --change-states states.json
opentide --json deploy retire-staging --forge gitlab --closed-unmerged 7
```

| Option | What it does |
|--------|--------------|
| `--closed-unmerged NUMBER` | A pull request number or merge request IID that closed without merging (repeatable). Merged into another branch counts too |
| `--forge FORGE` | `github`, `gitlab` or `azure`: whose numbers these are. Default: your CI's |
| `--change-states FILE` | The forge's answers, from [`deploy change-states`](./deploy-state.md#deploy-change-states). Only `closed` retires anything |

Outside CI, `--closed-unmerged` needs `--forge` (`change_forge_unknown`). A merged pull request is never retired:

- A number that the file reports `merged` or `open` refuses the run (`change_merged`, `change_open`).
- On GitHub Actions, a number whose closing event says it merged refuses the run too.
- GitLab and Azure run no job on close, so their cleanup runs on a schedule with `--change-states`.
- A file of the wrong shape fails the run (`change_states_invalid`).

### Before you run it

- Check out the fetched tip of the default branch. Anything else fails with `staging_tip_unread`.
- Commit or discard edits to `.opentide/states/`, `.opentide/configurations/` and the rules folder.
- Give it the staging tenants' credentials.
- Afterwards, commit and push what changed under `.opentide/inflight/`.

The default branch is `OPENTIDE_DEFAULT_BRANCH`, else the one CI names, else `origin/HEAD`.

### What it deletes

It reads the [inflight id records](./deploy-state.md#pull-request-runs-the-inflight-id-record) that pull request runs wrote. It deletes a copy that no open or merged change holds, and every id listed as replaced (`displaced`) or duplicate (`duplicates`).

It leaves a copy, and says why, when:

- Deployment state or another record still points to it.
- [Another workspace of the repository](#several-workspaces-in-one-repository) on the same backend uses it: its deployment state or an inflight id record binds it. Where the id comes from the rule itself (a platform that keeps no id, or a HarfangLab Sigma rule), holding the rule is enough. For a [macro or list](#macros-and-lists-in-several-workspaces), its state file names it.
- On a `RELEASE` tenant, the default branch deploys the rule there.
- The copy does not carry this rule's marker. It is then forgotten.
- A rule file at the tip does not load, or the tip cannot be read.
- A Sysdig rename on a production tenant is not finished.

Before each delete, the platform checks that the copy is opentide's, by its marker or the rule's UUID. The [platform specifications](/docs/specifications/specs/platforms/) give each check. A platform plugin without a check keeps its copies.

When it cannot tell what another workspace uses, it keeps the record, and the run fails. The causes are a configuration that does not load or is not checked out, a state file or record that does not read, and, for an id that comes from the rule, an object file that does not load.

A delete the tenant refuses is kept for the next run (`staging_retire_failed`, exit `1`). A record or state file that cannot be read fails the run, and then no other copy is deleted. A tenant that refuses the credential fails its remaining deletes.

### Changes the forge did not answer

On a scheduled run with no forge answer, a change counts as closed once it goes stale. That means:

- Its newest record is older than the [drift policy](./drift.md)'s `inflight_max_age` (14 days by default).
- The default branch does not hold the rule at the version the change deployed.

A change still open deploys its copy again on its next run. Nothing goes stale when you pass `--closed-unmerged`, when a tip rule file does not load, or when a record cannot be read. A drift policy that cannot be read fails the run (`drift_policy_invalid`).

### Tenants that take only previews

On such a tenant, a merged change's copy is deleted once the default branch no longer routes the rule there. For example, its status became `PRODUCTION`, `DISABLED` or `INERT`. It is kept while an open change lists it.

GitHub and Azure can run the cleanup beside a production job. A rule added again and merged in those minutes can lose its copy. The next deploy creates it again.

### Macros and lists

The command also cleans up the [Sysdig Falco](../usage/platforms/sysdig.md#falco-macros-and-lists) and [Splunk macro](../usage/platforms/splunk.md#splunk-search-macros) records the same way. It keeps a macro that the state file names, that [another workspace](#macros-and-lists-in-several-workspaces) has, or that the default branch defines for a `RELEASE` tenant.

### Output

| `--json` key | Contents |
|--------------|----------|
| `staging_retired` | Each id deleted or left: `platform`, `tenant`, `id`, `changes`, `outcome`, and `reason` when left |
| `staging_retire_failed` | Failed deletes, with `message` |
| `records_unread` | Records that could not be read: `path`, `message` |
| `written`, `removed` | Record paths |
| `summary` | `deleted`, `left`, `failed`, `records_unread` |

Each entry also has `object_uuid`, or `key` for a macro or list, and `held`. It exits `0` when nothing failed, else `1`.

## Rules found by their marker

opentide writes a marker with the rule's UUID into every rule it creates on a platform that assigns ids. It is a tag, a description line or a text field. Before creating a rule that has no saved id, deploy looks for that marker:

| The tenant holds | What deploy does |
|---|---|
| No rule with the marker | Creates the rule. A disable or delete does nothing and warns `external_id_missing` |
| One | Takes it over: updates, disables or deletes it, and saves its id. It logs `<platform>_rule_adopted` |
| Several | Fails with `<platform>_rule_duplicated`, naming the ids. Nothing is written |
| The listing failed | Fails with `<platform>_rule_lookup_failed`. Nothing is written |

This works in every run: local, production or pull request. So a rule created by a pull request is updated later, not created twice. Taking a rule over is not a warning: the run can still exit `0`.

A platform plugin does not do this. A dry run shows such a rule as `adopt` (create or adopt).

A listing that may be incomplete counts as failed, so it never leads to a second rule. It is also failed when a deployment state file cannot be read. A rule that another rule's record holds is never taken over.

### When a saved id is gone

A rule with a saved id is updated by that id. When the tenant no longer holds it, deploy looks it up by marker:

- One found: it is taken over, and the new id replaces the old one.
- None found: an update creates the rule again, a delete counts as done, and a disable is skipped.
- The tenant still lists the saved id: the row fails, and the id is kept. Check what the credential may change.

A delete in a pull request run is not looked up on a `RELEASE` tenant. It could find production's rule.

| Code | Meaning |
|------|---------|
| `deployment_state_delete_undecided` | Two rules claim one id, so it is not deleted until the state is repaired |
| `deployment_state_ignored` | git ignores the state folder, so a new id could not be saved |

Some platforms match on more than the marker. See [Sysdig](../usage/platforms/sysdig.md) and [Exabeam](../usage/platforms/exabeam.md).

## Related

- [`opentide deploy`](./deploy.md)
- [Deploy state commands](./deploy-state.md)
- [Deployment state](../usage/concepts/deployment-state.md)
- [CI/CD deploys](../usage/workflows/ci-cd-deploys.md)
