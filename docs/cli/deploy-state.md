---
title: Deploy state commands
description: Follow a vendor rule id from a pull request to the default branch, and manage the records.
---

# Deploy state commands

Some platforms give each rule their own id. These records and commands make sure an id created in a pull request is not lost after the merge.

```mermaid
flowchart LR
  PR["Pull request deploy"] --> R["Inflight record"]
  R --> M["Merge"]
  M --> F["Release deploy folds it in"]
  F --> S["Shard"]
```

- A **shard** is the committed file that holds a rule's ids: [Deployment state](../usage/concepts/deployment-state.md).
- An **inflight record** is what a pull request run writes instead.
- The **fold** moves merged ids from records into shards.

The pipelines that [`setup ci`](./setup.md#setup-ci) writes run these commands for you:

| Command | When you need it |
|---------|------------------|
| [`deploy change-states`](#deploy-change-states) | Ask your forge which pull requests merged |
| [`deploy replay-state`](#deploy-replay-state) | Recover ids after a failed CI write-back |
| [`deploy migrate-state`](#deploy-migrate-state) | Once, if your rule files still hold vendor ids |
| [`deploy retire-staging`](./deploy-cleanup.md#deploy-retire-staging) | Delete copies of closed pull requests |

## Pull-request runs: the inflight id record

A pull or merge request run in CI does not write `.opentide/states/deployment/`, unless you pass `--persist-state-externally`. It writes `.opentide/inflight/deployment/<uuid>.json` instead:

| The run | What it writes |
|---|---|
| Creates a rule, or takes one over by its marker | The record stores the tenant's id and lists the pull request |
| Updates or disables through the record | The pull request is listed or refreshed |
| Deletes through the record | The id is removed, and the file once empty |
| Uses the shard's id | Nothing |

The shard wins over the record. So a rerun updates the rule that it created before.

### Where the pull request number comes from

It comes from your CI: the GitHub event file, `CI_MERGE_REQUEST_IID` and `CI_PROJECT_URL` on GitLab, or the Azure pull request variables.

- An Azure pipeline that builds a GitHub repository records the GitHub pull request number.
- One that builds any other host, such as Bitbucket or GitHub Enterprise Server, names no pull request.
- Without a number or URL, the run writes the shard, like a local run, and warns which values are missing.

The new id is logged as `external_id_recorded`.

### Platforms that keep no id

Sentinel, Microsoft Defender, Splunk, HarfangLab (Sigma rules), Carbon Black Cloud and Elastic address a rule by its UUID or title. The record keeps that address, so [`retire-staging`](./deploy-cleanup.md#deploy-retire-staging) can delete the test copy. A renamed address keeps the old one listed under `duplicates`.

On a tenant that accepts `RELEASE`, an address is recorded only when production does not deploy it there. The run checks the rule files at the tip of the target branch, so **your CI job must fetch that branch**.

<details>
<summary>When the target branch cannot be read</summary>

The run warns `derived_address_tip_unread` once and records nothing on `RELEASE` tenants. This happens when:

- There is no target branch, or it was not fetched.
- The workspace or its rules folder is outside the repository.
- The tip's configuration does not resolve.
- A tip rule's status maps to no strategy, or a modifier does not apply. One such rule stops recording for the whole run.

A tip rule file that does not load stops recording for that rule only. A copy left behind can be removed by hand. `PREVIEW`-only tenants still record.

</details>

A record that cannot be read fails its rule's deploy and its dry run. With `--persist-state-externally`, both read the shard only.

Sysdig renames and policy changes have extra rules ([Sysdig](../usage/platforms/sysdig.md)).

## Folding the inflight id records

A `RELEASE` run on a push in CI folds every record into its shard before it plans. Production then updates the rule the pull request created. Only tenants that accept `RELEASE` are folded:

| The change that holds the id | What happens |
|---|---|
| Merged, the shard has no id | The id moves into the shard (`inflight_folded`) |
| Merged, same id in the shard | Dropped from the record |
| Merged per `--change-states`, another id in the shard | The record's id wins. The old one is listed as `displaced` (`inflight_displaced`) |
| Merged by version only, another id in the shard | The shard wins. The record's id is listed as `duplicates` (`inflight_duplicate`) |
| Open, closed or unknown | Stays in the record |

`retire-staging` deletes `displaced` and `duplicates` ids later. A record left empty is deleted.

An id also stays in the record when the rule is not in the workspace for that tenant. This happens when the pull request removed the rule, or it merged after the pushed commit. `--prune` leaves it alone.

On platforms that keep no id, the address leaves the record when your workspace deploys the same one. Otherwise it moves to `duplicates`.

<Callout type="warn" title="Turn promotion off if you never promote">
If your pipeline always passes `--skip-promotion`, set `[promotion] enabled = false`. Otherwise a rule at a staging status on the default branch counts as production's. A closed pull request's edit of it is then not cleaned up.
</Callout>

A workspace rule whose status maps to no strategy, or cannot be routed, makes the fold drop every address. The run warns `derived_address_production_unread` once. Remove the leftover test copy by hand.

### How opentide knows a change merged

Without `--change-states`, a change counts as merged when the default branch holds the rule at the `metadata.version` it deployed. Such a change never displaces the shard's id. With the file, the file decides:

```json
{"github": {"41": "merged", "7": "closed"}, "gitlab": {"12": "open"}}
```

| Part | Value |
|---|---|
| Forge | `github`, `gitlab` or `azure` |
| Change | The pull or merge request number, as a string of digits from 1 |
| State | `merged` (into the default branch), `open`, or `closed` (closed unmerged, or merged elsewhere) |

A change the file does not name falls back to the version rule. A file that cannot be read, or has another forge, key or state, fails the run before anything is sent (`change_states_invalid`).

### Macros and lists

The same pass folds the [Sysdig Falco](../usage/concepts/deployment-state.md#sysdig-falco-definitions-state) and [Splunk macro](../usage/concepts/deployment-state.md#splunk-macros-state) records into their state files. These have no version. A change counts as merged only by `--change-states`, or because an earlier fold marked it so.

When every change on an entry closed, [`retire-staging`](./deploy-cleanup.md#deploy-retire-staging) deletes it. If the default branch still defines it, the next production deploy takes it over instead.

### When a record cannot be folded

The record stays, and the log says `inflight_fold_failed`. Its rule fails on every platform that saves state, so no second copy is made. Other rules deploy, and the run exits `1`.

A bad macro or list record stops the run before anything is sent, on a `RELEASE` tenant. `--json` lists bad records under `data.inflight_fold_failed`, with `code` and `message`.

A dry run folds in memory and writes nothing. It logs `inflight_would_fold`, `inflight_would_displace` and `inflight_would_duplicate`. A record that fails the deploy fails the dry run too.

## deploy change-states

Asks your forge for the state of every pull or merge request that the records name. It writes the answers to a file for `--change-states`. It deploys, deletes and commits nothing.

```bash
opentide deploy change-states --output change-states.json
opentide --json deploy change-states --forge gitlab --output change-states.json
```

| Option | What it does |
|--------|--------------|
| `--output FILE` | Required. A path inside `.opentide/` is refused (`change_states_output_refused`) |
| `--forge FORGE` | `github`, `gitlab` or `azure`. Default: your CI's. Required outside CI (`change_forge_unknown`) |

### Tokens

| Forge | Token | Other variables |
|---|---|---|
| GitHub | `GITHUB_TOKEN` | `GITHUB_REPOSITORY`, `GITHUB_API_URL` |
| GitHub repository built by Azure | `OPENTIDE_FORGE_TOKEN`, a GitHub token | `BUILD_REPOSITORY_NAME`, `GITHUB_API_URL` |
| GitLab | `OPENTIDE_FORGE_TOKEN` if set, else `CI_JOB_TOKEN` | `CI_API_V4_URL`, `CI_PROJECT_ID` |
| Azure | `SYSTEM_ACCESSTOKEN` | `SYSTEM_COLLECTIONURI`, `SYSTEM_TEAMPROJECT`, `BUILD_REPOSITORY_ID` |

The token needs read access only. After a `401` or `403`:

- GitHub: grant `pull-requests: read`.
- GitLab: set `OPENTIDE_FORGE_TOKEN` to a `read_api` token.

### What it writes

| The forge says | Written |
|---|---|
| Open | `open` |
| Merged into the default branch | `merged` |
| Merged into another branch, or closed unmerged | `closed` |
| A passing state (GitLab `locked`, Azure `notSet`) | Left out, listed in `unanswered` |
| `404` | Left out, listed in `not_found` with a `change_not_found` warning |

The default branch is `OPENTIDE_DEFAULT_BRANCH`, else your CI's, else `origin/HEAD`. Changes already marked merged are not asked again.

The file is written only when every change was answered. On any failure, no file is written, and an old file at `--output` is removed (`change_states_unanswered`, exit `1`). The cleanup then runs without it.

<details>
<summary>Limits and retries</summary>

- Requests are `GET`s with a 30 second timeout. A `429` or `5xx` is retried up to three times.
- Questions stop after 5 minutes in all, and then no file is written.
- A token is sent over `https` only, or to this machine.
- If every change answers `404`, opentide checks it can see the repository. If not, the run fails and names the token.
- A file at `--output` that is not a change-states file is left as it is.

</details>

`--json` returns `forge`, `path`, `states`, `unanswered`, `not_found` and a `summary`. It exits `0` when the file was written.

## deploy migrate-state

Moves vendor rule ids out of rule files into deployment state. Run it once if your rules still hold `rule_id`, `rule_id_bundle` or `rule_id::<tenant>`. It calls no vendor API and deploys nothing.

```bash
opentide deploy migrate-state
opentide --json deploy migrate-state
```

<Callout type="warn" title="Commit the result">
Commit the edited rules together with every new file under `.opentide/states/deployment/`. A deploy with the edited rules but without those files creates a second live rule for each.
</Callout>

It does this:

1. Stops, editing nothing, if git ignores `.opentide/states/deployment/` (`deployment_state_ignored`). Replace that line in `.gitignore` with `.opentide/states/sharing.jsonl`.
2. Scans every `.yaml` and `.yml` file under `objects/rules/`, subfolders included.
3. Saves the ids of SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog, then removes the lines from the YAML. Comments and order are kept.
4. Removes the keys of other platforms, which need no id. It warns `external_id_unused`.

A rule is left untouched, and the run exits `1`, when:

- A tenant is mapped twice, or to a different id than the shard holds (`external_id_conflict`).
- A value is not a usable id (`external_id_shape`). For example, a SentinelOne id must be a plain number, and a Graylog id 24 lower-case hex digits.

It exits `0` after a migration, or when there is nothing to move. If it stopped half way, run it again.

## deploy replay-state

Applies one commit's deployment-state changes to your checkout. The production job runs it when its [write-back](../usage/workflows/ci-cd-deploys.md#production-write-back) conflicts with a merge, so no id is lost.

Run it by hand only if that write-back failed and left a commit on `refs/opentide/deployment-state/<commit>`:

```bash
opentide deploy replay-state HEAD
opentide --json deploy replay-state "$state_commit"
```

It calls no vendor API, deploys nothing, and does not stage or commit.

### What it applies

Only what the commit changed against its first parent. Ids that other runs recorded since are kept:

- An id the commit added or changed is set. An id it removed is removed.
- If your checkout has another id for one the commit changed, the commit's id wins. It prints `deployment_state_conflict` with both ids, so you can delete the duplicate rule by hand.
- Sysdig, Splunk macro, exclusion and inflight files are replayed too.

A file that cannot be read fails the command (exit `1`); nothing is guessed.

`--json` returns `state_commit`, `written`, `removed`, `conflicts` and a `summary`. It exits `0` after a replay, conflicts included.

<details>
<summary>Which commit names it accepts</summary>

Anything that names one commit for `git rev-parse`: an id or prefix, `HEAD`, a branch, a reference, a reflog entry such as `HEAD@{1}`, `@{-1}`, `@{u}`, or a `:/message` search, each with `~1` or `^`. Ranges, files, trees and `@{push}` are refused (name `origin/<branch>` instead).

The search pattern is a Rust regular expression. The `git` program is not needed, and `GIT_DIR` and `GIT_WORK_TREE` work as for git.

</details>

<details>
<summary>How inflight records are merged</summary>

- A change the commit added joins the list. For a change on both sides, the newer version wins, and `merged` is kept.
- A change the commit removed is removed. An id still bound then moves to `duplicates`, for cleanup.
- If your checkout has a third id, the commit's wins and the other moves to `duplicates`, with `deployment_state_conflict`.
- A Splunk macro has no id. It is no longer recorded, so remove it from the tenant by hand.
- Additions and removals in `displaced`, `duplicates` and Sysdig's `joined` are replayed.

</details>

## Related

- [`opentide deploy`](./deploy.md)
- [Deleted and renamed rules](./deploy-cleanup.md)
- [Deployment state](../usage/concepts/deployment-state.md)
- [CI/CD deploys](../usage/workflows/ci-cd-deploys.md)
