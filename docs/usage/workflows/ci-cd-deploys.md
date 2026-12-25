---
title: Deploy jobs in detail
description: Find out what the generated deploy jobs commit, clean up and need permission for.
---

# Deploy jobs in detail

The pipeline that `opentide setup ci` writes deploys to staging from pull requests and to production on merge. Read this when a push fails, a rule is duplicated, or you need to set permissions.

## What the production job deploys

The production job runs on a push to the default branch. It does a dry run with `opentide deploy --dry-run --strategy RELEASE --prune`, then `opentide deploy --strategy RELEASE --prune --skip-unconfigured`.

- Rules in a `DISABLEMENT` or `DELETION` status (by default `DISABLED` and `REMOVED`) are disabled or deleted. `--drop-deprecated` turns that off.
- Changed rules still in a preview or design status are promoted first. See [promotion](../configuration.md#promotion).
- Promotion happens only on a push to the default branch, not on other branches or tags.

The generated GitHub and Azure files set `OPENTIDE_DEFAULT_BRANCH`, which wins over what the CI system reports. Regenerate, or update the variable, when you rename the default branch. GitLab provides `CI_DEFAULT_BRANCH`. On another CI system, set `CI_COMMIT_BRANCH` and `OPENTIDE_DEFAULT_BRANCH` yourself.

### Deleted rule files

With `--prune`, deleting a rule file retires the rule from its tenants. So does removing a platform or tenant from the file. The dry run lists each as a `delete` row, marked `rule file deleted` or `tenant removed from the rule file`.

- A moved or renamed file is not retired.
- Nothing is retired while any object file fails to load.
- Carbon Black Cloud reports must be removed by hand. See [Deleted rule files](../../cli/deploy-cleanup.md#deleted-rule-files) for each platform.
- Staging deploys and query checks never prune.

To only get a warning, run `opentide setup ci github --no-prune --yes` (or `gitlab`, `azure`). The file records the choice until you pass `--prune`.

Without `--prune`, the deploy says which deleted rules are still on tenants, and `--json` lists them under `retirable`. To retire them by hand, check out the push that deleted the files. Run `opentide deploy --strategy RELEASE --prune --dry-run`, then again without `--dry-run`. `--all --prune` also works for the platforms that keep vendor ids.

### Which pull requests merged

Before its dry run, the job asks GitHub, GitLab or Azure DevOps which recorded pull requests merged ([`deploy change-states`](../../cli/deploy-state.md#deploy-change-states)). A pull request that closed without merging is then never treated as merged. It uses the [same tokens](#tokens-that-read-pull-request-states) as the staging cleanup.

If the question fails, the job prints `change_states_unanswered` and continues. opentide then guesses from rule versions, and the exit code does not change.

## Production write-back

A production deploy changes files: promotion rewrites rule statuses, and new rule ids land in `.opentide/states/deployment/`. The job commits these to the default branch.

### What gets committed

The commit message is `ci: record production deployment [skip ci]`, so it starts no new pipeline. It holds:

- Deployment state: `.opentide/states/deployment/`, `sysdig-falco/`, `splunk-macros/` and `exclusions/`.
- Inflight records (ids from pull request runs) in `.opentide/inflight/deployment/`, `sysdig-falco/` and `splunk-macros/`.
- The rule files the deploy modified, but only if `opentide validate --strict --file` passes on them.

If that validation fails, the job commits the state without the rule files, says so in the log, and fails. When nothing changed, it prints `No deployment write-backs to commit`.

Commit `.opentide/states/`. Ignore only `.opentide/states/sharing.jsonl`. If `.gitignore` excludes the state folder, the job fails instead of losing ids. An ignored `.opentide/inflight/` fails the job with `inflight_record_ignored` after the push.

The job first replaces these folders with the default branch's latest copy. That way it sees ids recorded after the commit that triggered it, and does not create a rule twice.

### When the deploy fails or times out

The write-back runs whenever the real deploy started, also when it failed, was cancelled or timed out. If three rules were created and the fourth failed, the three ids are still committed. It does not run when the dry run failed.

<Callout type="warn" title="GitLab job timeouts lose ids">
GitLab skips `after_script` when a job times out, unless the runner's `RUNNER_SCRIPT_TIMEOUT` is lower than the job timeout. Keep the job timeout well above the deploy's run time.
</Callout>

If ids were lost, find them in the log. Each rule's row prints its id before the next rule is sent: `✓ created  <rule>  id 4321 · 0.4s`. Datadog sends four rules at a time and prints their rows together. With `--json`, set `OPENTIDE_PROGRESS=json` to get `rule` events with `external_id` on stderr ([progress events](../../cli/json-output.md#progress-events)).

### When the push is rejected

The job rebases and retries, up to five times. If the rebase conflicts, it replays its changes onto the new tip with [`deploy replay-state`](../../cli/deploy-state.md#deploy-replay-state).

| After the replay | Result |
|------------------|--------|
| Promoted rule files are unchanged on the tip | Rule changes are kept, the job succeeds |
| A promoted rule file changed on the tip | Rule changes are dropped, state is pushed, the job fails |
| Both runs bound the same rule to different ids | This run's id is kept, `deployment_state_conflict` prints both. Remove the duplicate on the tenant |

If the state still cannot reach the branch, the job prints the diff and pushes the commit to `refs/opentide/deployment-state/<commit>`. Record those ids before the next deploy. That extra push can also fail, so keep the log.

The write-back script needs bash. The default GitHub, Azure and GitLab images have it.

<details>
<summary>Sysdig Falco definitions and Splunk macros</summary>

Records keyed by name follow the same flow. A merged entry moves into `.opentide/states/sysdig-falco/` or `.opentide/states/splunk-macros/`. If the state holds the same Sysdig entry under another id, the old id is marked for the staging cleanup.

A closed pull request may have created an entry on a tenant that accepts `RELEASE`, and the default branch may define it too. The cleanup then leaves it on the tenant, and the next production deploy takes it over. You do nothing by hand.

An entry the default branch does not define is deleted by the cleanup.

</details>

## Deploys run one at a time

Each environment runs one deploy at a time, and a waiting deploy is kept, not cancelled. This matters because a production run deploys only its own commit's changes.

### GitHub

The deploy jobs use the `concurrency` groups `opentide-deploy-staging` and `opentide-deploy-production`, with `cancel-in-progress: false` and `queue: max`. GitHub queues up to 100 runs per group. The groups cover the whole repository, so two pull requests' staging deploys also wait for each other.

An older GitHub Enterprise Server rejects a workflow with `queue: max`. There, delete the whole `concurrency:` block from `deploy_staging`, `deploy_production` and, in the cleanup workflow, `staging_cleanup`.

- Do not delete only the `queue: max` line. GitHub would then cancel a waiting deploy when a third one arrives.
- Without the blocks, deploys can overlap and report `deployment_state_conflict`.
- Repeat the edit after each regenerate.

### GitLab

`deploy_staging` uses `resource_group: opentide-staging` and `deploy_production` uses `opentide-production`. A resource group is unordered by default. Set it to `oldest_first` once, after the first production job created it:

```bash
curl --request PUT --header "PRIVATE-TOKEN: <token>" \
  "https://<host>/api/v4/projects/<id>/resource_groups/opentide-production?process_mode=oldest_first"
```

`opentide doctor` checks this when `OPENTIDE_GITLAB_TOKEN` holds a `read_api` token ([details](../../cli/doctor.md#gitlab-resource-group)).

GitLab's **Prevent outdated deployment jobs** setting is on by default. It fails a production job that starts after a newer one deployed. Retry that job, or its rules wait until they change again.

### Azure

The pipeline sets `lockBehavior: sequential`. Add an **Exclusive lock** check to a resource the Deploy stage uses, such as an environment or agent pool. Without it, deploys can overlap.

## Environments and approvals

The deploy jobs record deployments in an environment, where you can attach protection.

| CI | Staging | Production |
|----|---------|------------|
| GitHub | `staging` | `production` |
| GitLab | `staging/mr-<id>`, one per merge request, stopped after a week | `production` |
| Azure | `staging` | `production` |

- **GitHub:** a missing environment is created unprotected. Environment secrets win over repository secrets of the same name.
- **GitHub Free:** private repositories ignore environment protection and secrets. If a job fails because of its environment, delete its `environment:` line, and again after each regenerate.
- **GitLab:** stopping a staging environment removes no rules from tenants.
- **Azure:** checks run before the whole Deploy stage. An approval on `production` is also asked on every pull request run.

With required reviewers on production:

- A rejected or expired approval drops that push's rules. They deploy only when the rule changes again.
- Approve pushes in order. Reject one only if a later push replaces its rules.
- Leave `staging` without reviewers, or every pull request waits for approval.

## Tenant configuration on pull requests

A pull request can edit `.opentide/configurations`, which names the tenant URLs your secrets are sent to. So the query check and staging deploy first replace that folder with the default branch's copy.

- A tenant `url` or `$VAR` that the pull request adds or changes never receives a secret.
- The same applies to every file in the folder, such as `deployment.toml` and `paths.toml`. New settings apply once they are on the default branch.
- On GitHub, `validate --strict` and `lint --strict` still read the pull request's own configuration. GitLab and Azure run them in a separate job that does.
- The production job replaces nothing, because it runs on the default branch.

**This protects configuration files only.** Only the repository root's `.opentide/configurations` is restored. A pull request can still edit the pipeline file itself, which runs with the same secrets, so protect your environments or variables.

### Adding your first tenant

| The default branch has | Query check | Staging deploy |
|------------------------|--------------------------|----------------|
| No `.opentide/configurations` | Exit 0, no secret used | Exit 0 |
| No tenant for the platform | Query check exits 0 and says so | Exit 0 if no platform with rules has a tenant |
| No tenant here, but one for another platform | As above | Fails with `Cannot deploy: <platform> has no tenants configured in …` |

"No tenant" means the platform file is missing, or no uncommented line mentions `tenants`. The queries are first checked live after the merge. To avoid the failure in the last row, commit the first tenant together with the platform file.

## Staging records

The staging deploy writes the ids it creates to `.opentide/inflight/`, then commits them to the default branch. The next run updates those rules instead of creating new ones, and the cleanup knows what to delete.

The commit is `ci: record staging deployment [skip ci]`, holds only `inflight/deployment/`, `sysdig-falco/` and `splunk-macros/`, and happens even after a failed deploy. A rejected push is retried up to five times.

| Code | Meaning | What to do |
|------|---------|------------|
| `staging_record_unpublished` | The records did not reach the default branch | Let the job's token push there, then rerun. The log prints the records, also pushed to `refs/opentide/deployment-state/<commit>` |
| `inflight_record_ignored` | `.gitignore` ignores `.opentide/inflight/` | Remove the rule that `git check-ignore -v .opentide/inflight/deployment/record.json` names |
| `deployment_state_conflict` | Two runs bound different ids to one rule | This run's id is kept, the other is listed under `duplicates` for the cleanup |

So this job needs push access to the default branch:

- **GitHub:** `contents: write` and `pull-requests: read`. A protected branch needs an exception. Pull requests from forks are skipped.
- **GitLab and Azure:** the same credentials as the other committing jobs (below).

A rerun finds its rules again by their [marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker) and records the same ids. A platform plugin cannot find rules by marker, so it refuses to create one outside a release push (`deployment_state_unpersisted`). The production job creates it after the merge.

## Staging cleanup

When a pull request closes without merging, its staging copies are deleted by [`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging). `--no-staging` removes the job.

| CI | Where | When |
|----|-------|------|
| GitHub | `.github/workflows/opentide-staging-cleanup.yml` | A pull request closes unmerged, daily at `37 4 * * *` (UTC), or by hand |
| GitLab | `staging_cleanup` job in `.gitlab-ci.yml` | A schedule or manual run on the default branch with `OPENTIDE_STAGING_CLEANUP=true` |
| Azure | `opentide-staging-cleanup.yml`, a pipeline you create | Daily at `37 4 * * *` (UTC) |

The job uses the staging secrets, never runs at the same time as a staging deploy, and publishes its record changes as `ci: staging cleanup [skip ci]`. A failed or cancelled cleanup still publishes what it deleted.

### What it deletes

- Copies of a pull request that closed without merging, or merged into another branch.
- Every id a record lists under `displaced` or `duplicates`.
- Copies of a stale pull request: one the CI system gives no answer for, with no run for [`inflight_max_age`](../configuration.md#the-drift-policy) (14 days) and rule versions not on the default branch. Its next run deploys them again.
- On a `PREVIEW`-only tenant, copies of rules the default branch no longer holds or targets there.

A pull request the CI system reports as open is never retired, however old. The age rule applies to scheduled and hand-started runs only.

### Tokens that read pull request states

Both deploy and cleanup jobs ask with a read-only token.

| CI | Token | Needs |
|----|-------|-------|
| GitHub | `GITHUB_TOKEN` | `pull-requests: read`, already granted |
| GitLab | `CI_JOB_TOKEN` | Read access to the project's merge requests |
| Azure | `System.AccessToken` | Read on pull requests, which the build service has |
| Azure with a GitHub repository | Secret variable `OPENTIDE_FORGE_TOKEN` | A fine-grained GitHub token with **Pull requests: Read** |

On GitLab, if the job token may not read merge requests, set a masked `OPENTIDE_FORGE_TOKEN` to a project access token with `read_api`. Never give these tokens a write scope.

<details>
<summary>When the CI system cannot answer</summary>

A refused token, a missing variable, an error after retries or five minutes of waiting prints `change_states_unanswered`. The cleanup then runs without `--change-states`, on the age rule alone. It never writes a partial answer.

A pull request in a passing state (`locked` on GitLab, `notSet` on Azure) or one that returns 404 is left out, never counted as closed. If every one returns 404 and the token cannot see the repository, the step fails.

</details>

## Tenants that accept both strategies

A tenant accepts both `PREVIEW` and `RELEASE` when `strategies` lists both, or is omitted. Then a staging deploy and a production deploy can write it at once, and the last write wins.

| CI | What `setup ci` does |
|----|----------------------|
| GitLab | Puts `deploy_staging`, `deploy_production` and `drift` in one `resource_group: opentide-deploy`, so they take turns. Set it to `oldest_first` too |
| GitHub | Keeps separate groups and warns, naming each `<platform>/<tenant>` |
| Azure | Keeps separate locks and warns, naming each `<platform>/<tenant>` |

To remove the race everywhere, use separate tenants: `strategies = ["PREVIEW"]` for staging and `strategies = ["RELEASE"]` for production.

## Pushing with a GitHub App

A protected branch that requires pull requests or checks rejects pushes made with `GITHUB_TOKEN`. Use a GitHub App instead:

```bash
opentide setup ci github --app-token --yes
```

1. Install the App on the repository with **Contents: read and write**.
2. Add it to the branch protection's bypass list.
3. Set the repository variable `OPENTIDE_APP_CLIENT_ID` to the App's client id.
4. Set the secret `OPENTIDE_APP_PRIVATE_KEY`.

The production job and the preview shard cleanup (`inflight_prune`) then push with a token limited to `contents: write`. The `inflight_shards` job still uses `GITHUB_TOKEN` and needs its own branch exception. A regenerate keeps the flag, and `--no-app-token` turns it off.

<Callout type="warn" title="Protect the private key">
A workflow on any branch can read a repository secret. Store the key as a secret of the `production` environment, limited to the default branch. Required reviewers on `production` then also hold the prune job.
</Callout>

Do not add your own `environment:` line to these jobs: a second one makes the workflow invalid.

## GitLab write-back credentials

GitLab jobs that commit push over HTTPS with the job token. That needs **Allow Git push requests to the repository** under job token permissions. With a private CA, also set [`GIT_SSL_CAINFO`](./ci-cd-options.md#behind-a-proxy-or-a-private-ca).

To push another way, set CI/CD variables. A `url.<ssh-url>.insteadOf` rewrite has no effect.

| Variable | Type | What it does |
|----------|------|--------------|
| `OPENTIDE_PUSH_URL` | Variable | Where commits are pushed, such as `git@gitlab.example.com:detections/catalogue.git`. Mask and protect it if it holds a token |
| `OPENTIDE_PUSH_SSH_KEY` | File | SSH private key, no passphrase, ending in a newline. Jobs push and sign commits with it |
| `OPENTIDE_PUSH_SSH_KNOWN_HOSTS` | File | The server's `known_hosts` lines. Required with the key |

To use a deploy key:

1. Add the public key under **Settings > Repository > Deploy keys** with write access.
2. Allow deploy keys to push under **Protected branches**.
3. Set `OPENTIDE_PUSH_URL` to the SSH URL, and set the two File variables.

Fetches still use the job token. GitLab shows deploy-key commits as *Unverified*. For *Verified* commits, use a bot user's key, added to that user for authentication and signing.

## Azure write-back credentials

By default, Azure jobs push to `origin` with the build service token. The build service needs **Contribute**, and **Bypass policies when pushing** on a protected branch.

To use a narrower credential, set the secret variable `OPENTIDE_PUSH_URL`:

```text
https://<user>:<token>@dev.azure.com/<organisation>/<project>/_git/<repository>
```

- The token needs **Code (Read & write)**. Its owner needs **Contribute** and, on a protected branch, **Bypass policies when pushing**. Use a service account.
- Percent-encode characters a URL does not allow. The user name can be anything.
- Keep the variable secret. An undefined variable falls back to `origin`.
- Pull request builds can read it too, so give it only to pipelines that need it.

An SSH URL works on a self-hosted agent whose user already has the key and `known_hosts` entry. The pipeline installs no key and signs no commits.

## Which commits an Azure push deploys

GitHub and GitLab say where a push started, so every commit in it is deployed. Azure does not. The generated pipeline therefore finds the last successful build of the branch and sets `OPENTIDE_PUSH_BASE` to its commit.

If there is none, the run reads only the last commit and warns `This push's diff starts at its last commit's parent: …`. Changes from earlier commits in the push are then skipped by deploy and the `--changed` checks. The lookup needs the build service's **View builds** permission.

To set the start yourself, set `OPENTIDE_PUSH_BASE` to an ancestor of `HEAD`. Any CI system reads it on a push. A commit that is missing or not an ancestor exits `2`; check out full history with `fetchDepth: 0`.

In a pipeline you wrote or adapted, copy the `Find this push's base commit` step from `opentide setup ci azure --stdout`. Without it, turn batching off so each commit builds alone.

## Related

- [CI/CD](./ci-cd.md)
- [Deploy state commands](../../cli/deploy-state.md)
- [Deleted and renamed rules](../../cli/deploy-cleanup.md)
- [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md)
