---
title: CI/CD
description: Gate detection content on every PR and deploy on merge — GitHub, GitLab, and Azure pipelines with staging, promotion, and secrets.
---

# CI/CD integration

The point of detection-as-code is that a machine enforces quality. A good opentide pipeline **validates every pull request**, **previews** its rules on staging tenants, and **releases** them on merge.

```mermaid
flowchart LR
  pr["Pull request"] --> validate["validate --strict + lint --strict + validate query --changed"]
  validate -->|pass| preview["deploy --strategy PREVIEW: changed PREVIEW rules to tenants accepting PREVIEW"]
  preview -->|review, merge| merge["Push to the default branch"]
  merge --> release["deploy --strategy RELEASE --prune: promotion, then changed RELEASE rules to tenants accepting RELEASE, and deleted rule files retired"]
```

Each job names the strategy it deploys. The pull request job runs `--strategy PREVIEW` and deploys the changed rules whose status maps to `PREVIEW`; the default-branch job runs `--strategy RELEASE`, deploys the changed rules whose status maps to `RELEASE`, and disables or deletes those mapping to `DISABLEMENT` or `DELETION`. Both deploy `UNIVERSAL` rules. A rule in the default `DEVELOPMENT` status is therefore deployed by the pull request job, and a tenant only receives the runs its `strategies` accept. Status names, `STAGING` and `PRODUCTION` included, never decide anything. See [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

## Scaffold with setup

The fastest start is to let opentide write the pipeline for you:

```bash
opentide setup platforms --sentinel --yes
opentide setup ci github --yes
opentide setup ci gitlab --yes
opentide setup ci azure --python-version 3.12 --yes
```

`setup ci` discovers enabled platforms from `.opentide/configurations/platforms/` — it does not take `--platform` flags (those belong on `setup platforms` or the parent `opentide setup --platform` callback). Generated pipelines pin the version that generated them once, as the pipeline variable `OPENTIDE_VERSION`, and every job installs `opentide==$OPENTIDE_VERSION`; they also set `OPENTIDE_REPO_ROOT` for every job (both in the GitHub workflow `env`, GitLab `variables` and Azure pipeline `variables`). Re-run `opentide setup ci github --yes` (or `gitlab` or `azure`) after you upgrade to pin the new release. Changing that one value is enough within a release line, but not across 1.0: a GitLab pipeline written by 0.28.1 or earlier merges its Code Quality reports with `python -m opentide.ci.codequality`, which 1.0 does not ship, so regenerate it. A GitLab project or group CI/CD variable named `OPENTIDE_VERSION` overrides the file's, as GitLab variables do; delete it once the file is regenerated. Through 0.20.1 the version was a literal in every job's install command.

<Callout type="info">
Hand-written examples below pin `pip install 'opentide==1.5.2'` so a pipeline cannot float onto an accidental `0.x.dev…` local build. `opentide setup ci` is the source of truth.
</Callout>

| Flag | Default | Purpose |
|------|---------|---------|
| `--staging` / `--no-staging` | staging on | Include the staging deploy stage |
| `--backtest` / `--no-backtest` | backtest on | One backtest step per enabled platform that can backtest, on pull requests ([Backtest on pull requests](#backtest-on-pull-requests)) |
| `--drift` / `--no-drift` | drift off | A nightly `opentide drift` run that opens one issue while a tenant is out of step and closes it when it is back in sync ([Nightly drift](#nightly-drift)); `--drift-strategy`, `--drift-platform`, `--drift-schedule`, `--drift-issue` and `--drift-fix-pr` shape it ([Drift options](#drift-options)) |
| `--exclusions` / `--no-exclusions` | exclusions off | A nightly `opentide exclusions hygiene` run ([Nightly exclusions](#nightly-exclusions)); `--exclusions-schedule`, `--exclusions-rearm`, `--exclusions-pr`, `--exclusions-issue` and `--exclusions-unused` shape it |
| `--sharing` / `--no-sharing` | sharing off | On the default branch, after the production deploy, run `opentide share push --changed` on the branch tip |
| `--promotion` / `--no-promotion` | omit (keep the repository's setting) | Whether `opentide deploy` promotes rules; `--no-promotion` writes `[promotion] enabled = false` to `.opentide/configurations/deployment.toml` |
| `--promotion-target` | omit (keep the repository's setting) | Status `deploy` promotes rules to; another status is written to the same `[promotion]` table |
| `--python-version` | `3.12` | CI Python version |
| `--variable-group` | none | Azure only, repeatable: link an Azure DevOps Library variable group (`- group: <name>`) that holds your tenant secrets; `variables:` becomes a list. Ignored with a warning on GitHub and GitLab |
| `--app-token` | off | GitHub only: the jobs that push to the default branch (production, and the in-flight prune) create a GitHub App token (`actions/create-github-app-token`, from the repository variable `OPENTIDE_APP_CLIENT_ID` and the secret `OPENTIDE_APP_PRIVATE_KEY`) and check out and push their write-backs with it instead of `GITHUB_TOKEN` (see [Pushing with a GitHub App](#pushing-with-a-github-app)). Ignored with a warning on GitLab and Azure |
| `--prune` / `--no-prune` | `--prune` | The production job's `RELEASE` preview and deploy pass `deploy --prune`, retiring the rules whose file the push deleted. `--no-prune` only warns about them; the header records it and a regenerate keeps it (see [Production write-back](#production-write-back)) |
| `--stdout` | off | Print the generated pipeline to stdout and write nothing, with no confirmation, so you can diff it against a pipeline you adapted: `opentide setup ci github --stdout \| diff - .github/workflows/opentide.yml`. Warnings still go to stderr; not with `--json` or `--plan` (exit 2) |
| `--default-branch` | `origin/HEAD`, then the checked-out branch, then `init.defaultBranch`, then `main` | Branch that deploys and receives inflight shards (GitHub, Azure; GitLab uses `$CI_DEFAULT_BRANCH`) |

Regenerating replaces the pipeline whole: `setup ci` warns, naming them, when the old file has jobs (on Azure, stages and jobs) the new one does not generate.

The one-shot `opentide setup --ci <github|gitlab|azure>` accepts the same flags. On a repository without `origin/HEAD` whose deploying branch is not checked out, pass `--default-branch`; the result warns when the detected branch is only a guess.

`--sharing` is off unless you pass it or tick "Sharing on the default branch" in the wizard. The generated job runs after the production deploy job, checks out the default branch's tip with full history (not the commit that triggered the run), and runs:

```bash
opentide share push --changed
```

The tip holds the production job's `ci: record production deployment [skip ci]` commit, which records the statuses [promotion](#production-write-back) rewrote. `--changed` diffs from where the triggering push's diff starts (the triggering commit's first parent; on GitLab `CI_COMMIT_BEFORE_SHA` when it is set and not all zeros) to that tip, so a rule merged in `STAGING` and promoted to `PRODUCTION` by this run's deploy is shared in this run. With promotion off the write-back holds only deployment state, and when the deploy has nothing to write back the tip is the triggering commit (or a later push); either way the job shares the push's own changes. A tip that already holds a later push also shares that push's changes; its own run shares them again, as an update.

| CI | Share job ordering | Runs when |
|----|--------------------|-----------|
| GitHub | `needs: [generate, deploy_production]`; checkout `ref: <default branch>` | `!cancelled() && needs.generate.result == 'success'`, `github.event_name == 'push'` and the ref is the default branch |
| GitLab | stage `share` after `deploy`; `needs: [generate, deploy_production]`, `deploy_production` with `optional: true`; script fetches `$CI_DEFAULT_BRANCH` and checks out `FETCH_HEAD` | `CI_COMMIT_BRANCH` is `CI_DEFAULT_BRANCH`, the pipeline is not a merge request, `when: always` |
| Azure | stage `Share` after `Deploy`, `dependsOn: [Generate, Deploy]`; `persistCredentials: true`, script fetches the default branch and checks out `FETCH_HEAD` | `not(canceled())`, `dependencies.Generate.result` is `Succeeded`, `Build.SourceBranch` is the default branch and `Build.Reason` is not `PullRequest` |

The share job waits for the deploy but not for its success: a failed deploy still commits what it recorded, and a share it skipped would never come back, because the next push diffs only its own commits. GitLab cannot ask for "generate passed and deploy finished", so its job runs `when: always` and starts with `opentide validate --strict` on the checkout: a broken catalogue fails the job and shares nothing. A share failure does not affect deploy. Setup does not write `.opentide/configurations/sharing.toml`. Through 0.17.2 the share job ran beside the deploy on the triggering commit, so a rule promoted by that deploy was shared only after a later push changed it; regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`, and share rules promoted before then once with `opentide share push --changed --since <commit>` or a `share push` without `--changed`.

`opentide setup ci` writes the gate from the diagram: `opentide validate --strict`, `opentide lint --strict` (`opentide lint --strict --changed` with [`setup ci --lint-changed`](../../cli/setup.md), for a catalogue that cannot pass lint on every file yet), and query validation for each supported platform. A generated live job guards only the variables that platform's enabled file under `.opentide/configurations/platforms/` references, as opentide resolves them: a tenant `setup` value that is `$VAR` or `${VAR}` as a whole (comments, literal values, including a secret that starts with `$`, and nested values do not count). If one of those variables is unset the step prints the names and exits 2. The step runs `opentide validate query --platform <platform> --live --changed`: it checks only the rule files the pull request, merge request or push changed, the files the deploy job of the same run reads ([which rules are checked](../../cli/validate.md#which-rules-are-checked)), so the jobs check out full history. Each changed rule whose status maps to `PREVIEW`, `RELEASE` or `UNIVERSAL` is checked on the tenants a deploy sends it to ([which tenants are checked](../../cli/validate.md#which-tenants-are-checked)), so a pull request that edits a rule in `PRODUCTION` status checks it on the tenants accepting `RELEASE` before it merges. On a push the production deploy will promote, a changed rule is checked with its promoted status, on the tenants the deploy sends it to; rules that map to `INERT`, `DISABLEMENT` or `DELETION` send no query. Through 0.16.1 the step checked every rule in the catalogue on every run; regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`. The CLI also exits 2 when the platform has rules but none reaches a configured tenant, so no query was sent. Exit 0 means queries were sent and passed, no changed rule has a block for the platform, or the default branch has no `.opentide/configurations` or no tenant for the platform yet, so nothing was sent ([tenant configuration on pull requests](#tenant-configuration-on-pull-requests)). Exit 1 is the check's own failure. On GitLab, `generate` needs the object validate job and every query-validation job, so deploy cannot start after a failed `opentide validate query`. Every need of a job that has `rules` is `optional: true`, the query jobs and `deploy_production` included: GitLab refuses to create a pipeline whose job needs one its rules left out (`needs job ..., but it was not added to the pipeline`), so through 0.20.1 a `rules:` added to a query job stopped every pipeline. A job that is in the pipeline is still waited for, and must still succeed. Deploy jobs preview with `--dry-run`, then run `opentide deploy --strategy PREVIEW` or `--strategy RELEASE` with `--skip-unconfigured`, so a repository whose `[[tenants]]` block is still commented out exits 0 instead of failing the pipeline. The header lists every credential variable the pipeline reads: for each enabled platform, exactly the `$VAR`s its tenants name in `.opentide/configurations/platforms/`, whatever you called them, and no name that no tenant uses. Only a platform with no tenant configured yet is listed with the names its bundled platform file references. Each step maps only what it uses: a platform's live query step maps that platform's variables and no other platform's (on GitHub, one step per platform in the validate job; the object gate maps none), and the deploy steps, which reach every enabled platform, map the enabled platforms' variables. GitHub maps them from `secrets`, in the `env:` of the steps that reach a tenant (the live query, backtest, dry-run, deploy, cleanup, drift and share steps) and never on a job, so the checkout, `pip install` and the write-back do not see them. Through 1.4.1 the GitHub deploy, share and drift jobs held them for every step; regenerate the workflow. On Azure, each such step maps them from the pipeline's variables in its `env:`, because Azure gives a script no secret variable it does not map; a name the pipeline does not define stays unset. The share job maps the `$VAR`s `.opentide/configurations/sharing.toml` names the same way. A variable the runner or the job sets itself (`PATH`, `HOME`, `CI`, `GITHUB_*`, `RUNNER_*`, `ACTIONS_*`, Azure's `AGENT_*`, `BUILD_*` and `SYSTEM_*`, GitLab's `CI_*`, `OPENTIDE_*`, …) is never mapped, since a secret would replace the runner's value; `setup ci` warns the file that names one, so rename it. GitLab exports its CI/CD variables to every job they are scoped to, and to all of the job: its `before_script`, `pip install` included, sees what the deploy sees, and the generated file cannot narrow that. Masking only hides a value in the log. Limit the credentials that deploy to the `staging/*` and `production` environments, and protect the production ones. The live query and backtest jobs run in no environment, so give them a credential of their own with only the rights those checks need: the same variable name with the environment scope `*`, which GitLab uses where no narrower scope matches. Read access is enough on most platforms; Datadog's live check needs `security_monitoring_rules_write` ([validate](../../cli/validate.md)). The share job runs in no environment either, so keep the sharing keys at `*`. There is no `OPENTIDE_SECRETS` variable. Through 0.28.1 every step that reached a tenant got every platform's variables, those of platforms the repository does not enable included; regenerate the pipeline to map each step's own. Through 0.28.1 the pipelines mapped only the bundled names and Azure mapped none: regenerate with `opentide setup ci <github|gitlab|azure> --yes` after adding a tenant, renaming a variable or enabling a platform. The pipeline maps only the platforms enabled when `setup ci` ran, so until then a platform enabled later deploys without its credentials and fails with `credential_unset` (through 0.28.1 GitHub's deploy jobs mapped every bundled platform's variables).

On GitLab the file sets `workflow:rules` so that pipelines run for merge requests and for the default branch only. Every job then runs in merge request pipelines, and a push to a branch with an open merge request starts one pipeline, not a branch pipeline beside it. A branch is validated once it has a merge request, as GitHub validates pull requests: a push to a branch with no merge request starts no pipeline, so open a draft merge request to validate work in progress. Through 0.16.1 the file had no `workflow:rules`, and a GitLab job with no `rules` defaults to `except: merge_requests`: the merge request pipeline held only `deploy_staging` and `inflight_shards`, whose `needs: generate` named a job that was not added, so GitLab refused to start it (`'deploy_staging' job needs 'generate' job, but it was not added to the pipeline`) and the staging deploy never ran.

The staging job commits only its inflight records ([Staging records](#staging-records)), never a shard. On a built-in platform, the next run of the pull request finds a rule an earlier run created, through the [inflight id record](../../cli/deploy.md#pull-request-runs-the-inflight-id-record) or by the opentide marker deploy wrote into it, and updates it instead of creating a second one ([Rules found by their marker](../../cli/deploy.md#rules-found-by-their-marker)); [`opentide deploy retire-staging`](../../cli/deploy.md#deploy-retire-staging) deletes the staging copy once the change closes without merging, on the platforms it lists. On a platform plugin, a deploy in CI other than `--strategy RELEASE` on a push refuses to create a rule that has no recorded id (`deployment_state_unpersisted`, before any vendor call), because the id would be lost with the runner and the next run would create the rule again; the production job creates it after merge. Updates and deletes of rules that already have an id still run. See [Creates outside the production job](../concepts/deployment-state.md#creates-outside-the-production-job).

### Staging records

The staging deploy records the ids it creates in the inflight records, not in the shards: `.opentide/inflight/deployment/`, `.opentide/inflight/sysdig-falco/` and `.opentide/inflight/splunk-macros/` ([Inflight id record](../concepts/deployment-state.md)). The production job folds a merged change's records into the shards, and the staging cleanup deletes what a closed, unmerged change left on the staging tenants; both read the records from the default branch, so `deploy_staging` publishes them there:

1. Before its dry run, the step replaces the pull request's `.opentide/states/` and `.opentide/inflight/` folders with the default branch's, as it does `.opentide/configurations`, so the deploy reads the ids other runs recorded, not the ones the branch was cut with.
2. After the deploy, even one that failed, was cancelled or timed out once it started (on GitLab, a timed-out job runs no `after_script` unless the runner's `RUNNER_SCRIPT_TIMEOUT` is below the job timeout: see [Production write-back](#production-write-back)), the job commits those three folders, and nothing else, on top of the default branch it read, as `ci: record staging deployment [skip ci]`, and pushes the commit to the default branch.
3. A push rejected because the default branch moved is rebased and retried, up to five attempts. When another run changed the same record, the step runs [`opentide deploy replay-state`](../../cli/deploy.md#deploy-replay-state) to merge the two: each change keeps its own entry. When both runs bound a different id to the same rule and tenant, this run's id is kept, the other goes to the record's `duplicates`, where the staging cleanup deletes it, and the job fails with `deployment_state_conflict` after the push.
4. The job fails with `staging_record_unpublished`, and the cleanup cannot remove that run's staging copies, when the push is refused while the default branch had not moved (a protected branch the token cannot push to), when the retries run out, or when the replay fails. It then prints the records the run wrote and pushes their commit to `refs/opentide/deployment-state/<commit>`, as the production write-back does with its state. Rerun the job once the cause is fixed: the deploy finds its rules again by their marker and records the same ids.
5. A `.gitignore` rule that ignores `.opentide/inflight/` fails the job with `inflight_record_ignored` before it commits; remove the rule that `git check-ignore -v .opentide/inflight/deployment/record.json` names.

The job therefore pushes to the default branch on every forge. On GitHub, `deploy_staging` has `permissions: contents: write` and `pull-requests: read`, and does not run for a pull request from a fork (`github.event.pull_request.head.repo.full_name == github.repository`), which gets no secrets and cannot push; its push to a protected default branch needs the same exception as `inflight_shards`. On GitLab it pushes as the other committing jobs do ([below](#gitlab-write-back-credentials)), and on Azure through `opentide_push` ([below](#azure-write-back-credentials)), with the same credentials. The publish is a step of its own: on GitHub `Publish the inflight records`, which runs `if: always() && steps.deploy.outcome != 'skipped'`; on Azure a step whose condition is `always()` once the deploy set `OPENTIDE_DEPLOY_STARTED`; on GitLab the job's `after_script` when the deploy started and its publish never finished. The publish is gated on the deploy having started: a marker written immediately before `opentide deploy`, which every job removes first, so a job that stops earlier, during the overlay included, publishes nothing. The deploy and the publish run one at a time across pull requests, under the staging lock (`opentide-deploy-staging` on GitHub, `resource_group` on GitLab).

### Staging cleanup

A pull request that closes without merging leaves its staging copies on the staging tenants. The `staging_cleanup` job runs [`opentide deploy retire-staging`](../../cli/deploy.md#deploy-retire-staging) with the staging credentials to delete them, then publishes the records it changed as `ci: staging cleanup [skip ci]`, the way `deploy_staging` does ([Staging records](#staging-records)): only the three inflight folders, rebased and retried, with the same `staging_record_unpublished` and `inflight_record_ignored` failures. A cleanup whose retire failed still publishes what it changed, and fails with the retire's exit status. It runs on the fetched tip of the default branch, which `retire-staging` requires, under the staging lock, so it never runs at the same time as a staging deploy. `opentide setup ci` writes it with the staging job, and `--no-staging` removes it.

| Forge | Where | When |
|---|---|---|
| GitHub | `.github/workflows/opentide-staging-cleanup.yml`, a workflow of its own, so no job of the deploy pipeline runs when a pull request closes | A pull request into the default branch closed without merging (`--closed-unmerged <number>`; a merged pull request is the production job's, and a fork's never deployed to staging); every day at `37 4 * * *` (UTC); and by hand (**Run workflow**). It has `permissions: contents: write` and `pull-requests: read`, the `staging` environment, and the `opentide-deploy-staging` concurrency group |
| GitLab | The `staging_cleanup` job in `.gitlab-ci.yml` | A pipeline schedule on the default branch with the variable `OPENTIDE_STAGING_CLEANUP=true` (CI/CD > Schedules; the file's header suggests `37 4 * * *`), or a pipeline run by hand on the default branch with that variable. Such a pipeline runs that job alone; another pipeline schedule of yours runs the pipeline as before. It holds `deploy_staging`'s `resource_group`, and runs in the `staging/cleanup` environment (`action: prepare`, which records no deployment), so variables scoped to `staging/*` reach it |
| Azure | `opentide-staging-cleanup.yml`, a pipeline of its own: create it in Azure DevOps | Every day at `37 4 * * *` (UTC). A deployment job on the `staging` environment, whose Exclusive Lock check makes it wait for a staging deploy; it pushes through `opentide_push` ([below](#azure-write-back-credentials)) |

The cleanup publishes the records it changed as the staging job does ([Staging records](#staging-records)), and whenever its retire started: a step of its own after the retire on GitHub and Azure, the job's `after_script` on GitLab (which a GitLab timeout skips unless `RUNNER_SCRIPT_TIMEOUT` is set), so a retire that failed, was cancelled or timed out still publishes what it deleted. "Started" is a marker written immediately before `opentide deploy retire-staging`, after the checkout of the tip, and removed first by every job: a cleanup that stops earlier publishes nothing.

GitLab and Azure run no job when a merge request or pull request closes, so their cleanup is the schedule; on GitHub the `closed` event covers the usual case, and the daily run is the same schedule. A scheduled run names no change. It first asks the forge which recorded changes merged, are open, or closed, with [`opentide deploy change-states`](../../cli/deploy.md#deploy-change-states), and passes the answers to `retire-staging` as `--change-states`. Then, after the ownership check, it deletes:

- the staging copies of a change that closed without merging, or merged into a branch other than the default branch (a stacked pull request);
- every id a record lists under `displaced` or `duplicates`;
- the staging copies of a change gone stale: an open pull or merge request with no run for [`inflight_max_age`](../configuration.md#the-drift-policy) (14 days by default), whose rule versions are not on the default branch's tip, counts as closed. Its copies are deleted, and its next run deploys them again. Raise `inflight_max_age` to wait longer before that happens.

The forge's answer comes first: a change it answers open is never retired, however old. Only a change it did not answer (below) falls back to the age rule. The cleanup also prunes a `PREVIEW`-only tenant's copies of a rule the default branch no longer holds or no longer targets there ([#4408](https://github.com/opentidehq/opentide/issues/4408)). It does not yet read the records keyed by name, such as Falco definitions and Splunk macros, so their staging copies stay until [#4383](https://github.com/opentidehq/opentide/issues/4383).

Each question is a `GET` request, sent with a read token, the job's own where it has one:

| Forge | Token | What it needs |
|---|---|---|
| GitHub | `GITHUB_TOKEN` | `pull-requests: read`, which the workflow grants |
| GitLab | `CI_JOB_TOKEN`, sent as `JOB-TOKEN` | The job token may read its own project's merge requests (`GET /projects/:id/merge_requests/:iid`). When it may not (fine-grained job-token permissions without `READ_MERGE_REQUESTS`, or a self-managed instance that restricts it), set a masked CI/CD variable `OPENTIDE_FORGE_TOKEN` to a project access token with the `read_api` scope: it is sent as `PRIVATE-TOKEN` in the job token's place. Never give it a write scope |
| Azure | `System.AccessToken`, mapped to the step as `SYSTEM_ACCESSTOKEN` | Read on the repository's pull requests, which the build service has by default |
| Azure, for a repository GitHub hosts | The secret pipeline variable `OPENTIDE_FORGE_TOKEN`, which you set | A GitHub fine-grained token for the repository with **Pull requests: Read**: the recorded changes are GitHub's pull requests, which `System.AccessToken` cannot read. Without it the cleanup falls back to the age rule. Never give it a write permission |

When the forge cannot be asked (a token it refuses, a variable that is not set, an error once retries are spent, an answer that does not read, five minutes gone), the step writes no file, prints `change_states_unanswered` with the reason, and the cleanup runs `retire-staging` without `--change-states`. It never writes part of the answers. A change the forge holds in a passing state (a GitLab merge request that is `locked`, an Azure DevOps pull request `notSet`), or does not know (HTTP 404: deleted, or from another repository), is left out of the file; it is never written `closed`, and only the age rule (`inflight_max_age`) retires its staging copies. When every change asked answers 404, the step asks for the repository itself, so a token that cannot see the repository fails the step instead of passing with an empty file.

### Tenant configuration on pull requests

Live query validation and the staging deploy send platform credentials to the tenant URLs in `.opentide/configurations`, and a pull request can change that directory. The step that runs them therefore first deletes `.opentide/configurations`, fetches the default branch, and checks the directory out again from it. The fetch is shallow only when the checkout already is, so the full-history staging checkout stays complete and the deploy can still find the pull request's merge base. On GitLab the jobs fetch `$CI_DEFAULT_BRANCH` and install `git`. On Azure they check out with `persistCredentials: true` so the fetch can authenticate. On GitHub, `opentide validate --strict` and `opentide lint --strict` run before that step, against the pull request's own configuration; GitLab and Azure run them in a separate job that keeps it.

- A tenant `url` or `$VAR` reference that a pull request adds or changes in the repository root's `.opentide/configurations` never receives a credential.
- That pull request's live query validation and staging deploy use the default branch's tenants instead. Pipelines use the new tenant once it is on the default branch. The same holds for every other file in the directory, such as `deployment.toml` and `paths.toml`.
- When the default branch has no `.opentide/configurations` yet, as on the pull request that adds it, the step prints `The default branch has no .opentide/configurations yet, so no tenant is reviewed. Skipped without using platform credentials.` and exits 0 without running the live commands.
- When the default branch's `.opentide/configurations/platforms/<platform>.toml` has no uncommented line that mentions `tenants`, as with the commented-out `[[tenants]]` block `setup` writes, or the file is missing, the live query step for that platform prints `The default branch has no <platform> tenant yet, so no tenant is reviewed. Skipped <platform> live query validation without using platform credentials.` and exits 0 without connecting. The pull request that uncomments a platform's first tenant therefore passes the gate. Its queries are first checked live by the pipeline that runs on the default branch after the merge.
- The staging deploy of a pull request that adds a platform's first tenant reads the default branch's copy too. With `--skip-unconfigured` it exits 0 when no platform with rules to deploy has a tenant yet. When another such platform has one, it fails with `Cannot deploy: <platform> has no tenants configured in …`, as a deploy on the default branch does until the tenant is merged. Commit the first tenant with the platform's scaffold to avoid that.
- The production job restores nothing: it runs on the default branch.

The step restores only the repository root's `.opentide/configurations`. Configuration read from anywhere else in the checkout still comes from the pull request, so this closes that one configuration-file route only. A pull request can also edit the pipeline file itself (`.github/workflows/*.yml`, `.gitlab-ci.yml` or `azure-pipelines.yml`), and that file runs with the same secrets. Scope platform secrets to a protected environment: GitHub environments with required reviewers, GitLab protected variables and environments, or Azure environment approvals. Through 0.15.0 the generated jobs used the pull request's own `.opentide/configurations`. Regenerate existing pipelines with `opentide setup ci <github|gitlab|azure> --yes`.

### Production write-back

The generated production job runs `opentide deploy --strategy RELEASE`. A changed rule whose status maps to `DISABLEMENT` (default `DISABLED`) or `DELETION` (default `REMOVED`) is therefore disabled or deleted on the tenants accepting `RELEASE`, as the [deployment spec](/docs/specifications/specs/deployment/) defines; `--drop-deprecated` turns that off.

Before its preview, the production job asks the forge which recorded pull or merge requests merged, with [`opentide deploy change-states`](../../cli/deploy.md#deploy-change-states), and passes the answers to the preview and the deploy as `--change-states`, with the tokens the [staging cleanup](#staging-cleanup) uses (on GitHub the job grants `pull-requests: read` and the preview step gets `GITHUB_TOKEN`; on Azure the production step maps `SYSTEM_ACCESSTOKEN` and `OPENTIDE_FORGE_TOKEN`). The deploy's [fold of the inflight records](../../cli/deploy.md#folding-the-inflight-id-records) then goes by the forge's answer: a change that closed without merging is never folded as merged, even when the default branch reached its rule version through another change (two pull requests bump a rule to the same version, and only one merges). When the forge cannot be asked, the job prints `change_states_unanswered`, the preview and the deploy run without `--change-states`, and the fold guesses from the rule versions, as before; the job's exit code does not change.

The answers also reach the name-keyed records, Sysdig's Falco macros and lists and Splunk's search macros ([deploy: the name-keyed records](../../cli/deploy.md#folding-the-inflight-id-records)). The fold moves an entry whose change merged into the tenant's state file (`.opentide/states/sysdig-falco/` or `.opentide/states/splunk-macros/`), and where the state file holds the same Sysdig entry under another id, the former id is recorded as displaced for the staging cleanup to delete. An entry whose recorded changes all closed is the staging cleanup's to delete, unless the default branch defines it. That happens when a pull request's staging run created the entry on a tenant that accepts `RELEASE`, the pull request closed, and the same macro reached the default branch another way (a direct push or another pull request). The cleanup then leaves the entry on the tenant and keeps it in the record, handed to production, and the next production deploy, whose file defines it, takes it as its own: it updates the entry to the file's content and writes it into the tenant's state file, with no step by hand. The cleanup after that finds the state file naming the entry and drops it from the record. An entry the default branch does not define is not production's: the cleanup deletes it, and a deploy never updates it.

The production job's preview and deploy both pass `--prune` (`opentide deploy --dry-run --strategy RELEASE --prune`, then `opentide deploy --strategy RELEASE --prune --skip-unconfigured`, each with `--change-states` when the forge answered). A rule file the push deletes is therefore retired from the tenants that hold it, and a rule whose file the push takes a platform or a tenant out of is retired there: by the id `.opentide/states/deployment/` records on the platforms that keep vendor ids, and from the deleted file on Sentinel, Microsoft Defender, Splunk, Elastic and HarfangLab; Carbon Black Cloud's row says to remove the report by hand ([Deleted rule files](../../cli/deploy.md#deleted-rule-files)). The preview's plan lists each retirement as a `delete` row marked `rule file deleted` or `tenant removed from the rule file`, and the write-back commits the shard entries a retirement removes, as it does for a `DELETION` status. A file that was moved or renamed is not retired, and nothing is retired while any object file fails to load. The staging job and the live query checks never pass `--prune`: only a `RELEASE` run takes it.

To keep the warning only, generate the pipeline with `opentide setup ci <github|gitlab|azure> --no-prune --yes`: the two lines are written without `--prune`, the header's `regenerate with` line records `--no-prune`, and a later `setup ci --yes` keeps it (with the warning `keeping --no-prune from <pipeline>`) until you pass `--prune`. Pipelines generated before this release run without `--prune` and only warn: the deploy says a deleted rule is still on its tenants, and `--json` lists it under `retirable`. Regenerate with `opentide setup ci <github|gitlab|azure> --yes` to retire such rules. Without the job, retire by hand with `opentide deploy --strategy RELEASE --prune --dry-run`, then without `--dry-run`, from a checkout of the push that deleted the files, or with `--all --prune` for the platforms that keep vendor ids.

Promotion happens only on a push to the default branch: a push to another branch or a tag deploys without it. The generated Azure and GitHub pipelines set `OPENTIDE_DEFAULT_BRANCH` to the deploy branch (Azure has no default-branch variable of its own); it takes precedence over what the platform reports, so regenerate the pipeline, or update the variable, when you rename the default branch. On GitLab opentide reads `CI_DEFAULT_BRANCH`; on another CI system set `CI_COMMIT_BRANCH` and `OPENTIDE_DEFAULT_BRANCH` yourself.

A production deploy changes the checkout: promotion rewrites the `status` of the rules it deploys, and the platforms that keep vendor ids record the id each create returns, in `.opentide/states/deployment/`. The job reads the newest deployment state before it deploys and commits those changes to the default branch afterwards.

Before the dry-run, the job fetches the default branch and replaces `.opentide/states/deployment/`, the name-keyed state folders, the applied exclusions (`.opentide/states/exclusions/`) and the three inflight record folders (`.opentide/inflight/deployment/`, `.opentide/inflight/sysdig-falco/`, `.opentide/inflight/splunk-macros/`) in the checkout with the tip's copy (removing each folder first, so a file the tip deleted stays deleted, and removing it entirely when the tip has none). The fold therefore reads the records the staging job published after the triggering commit. The job checks out the commit that triggered it, and a write-back from an earlier run may have landed since: without this, a merge made before that write-back would not see the ids it recorded, and would create those rules a second time. The tip descends from the triggering commit, so it already holds that commit's state. The overlay is also recorded as a local commit (never pushed), so the write-back commit holds only this run's changes.

The write-back:

- Runs whenever the real deploy started, including when the deploy failed part way, was cancelled, or hit the job timeout. If the deploy created three SentinelOne rules and failed on the fourth, the three ids are committed; losing them would make the next run create those rules again. A failed deploy still fails the job. It does not run when the dry-run failed, because the real deploy then never started.
- Stages everything under `.opentide/states/deployment/` first, unconditionally, with the state of Sysdig's Falco macros and lists (`.opentide/states/sysdig-falco/`), of Splunk's search macros (`.opentide/states/splunk-macros/`), the applied exclusions (`.opentide/states/exclusions/`), and the inflight records the fold edited (`.opentide/inflight/deployment/`, `.opentide/inflight/sysdig-falco/`, `.opentide/inflight/splunk-macros/`: a binding moved into a shard leaves its record, a displaced shard id is listed there for the staging cleanup). The overlay before the deploy and the diff printed on a terminal failure cover the same seven folders.
- Then runs `opentide validate --strict --file …` on exactly the rule files the deploy modified (tracked files in the rules folder, read from the workspace configuration when `setup ci` runs, `objects/rules` by default). The file list is read NUL-delimited (`git diff -z`), so a name with a quote, backslash, tab or newline reaches `--file` as itself, and `opentide validate` fails when any `--file` matches no object. When validation passes the rule files are staged too. When it fails the log says `opentide validate --strict failed on the deployed rule files: committing the deployment state only, not the rule files.`, the state is still committed and pushed, and the step then fails. Nothing else in the checkout is committed.
- When nothing changed it prints `No deployment write-backs to commit` and commits nothing.
- The commit message is `ci: record production deployment [skip ci]`, so it starts no new pipeline.
- A push rejected because the branch moved is rebased onto the new tip and retried, up to five attempts, the same loop the inflight job uses.
- A rebase that conflicts (a concurrent merge edited a promoted rule, the same shard, or a record a staging run published) does not lose the state. The job resets to the new tip and replays this run's deployment-state and inflight record changes per platform and tenant, and per entry and change, onto the tip's shards and records ([`opentide deploy replay-state`](../../cli/deploy.md#deploy-replay-state)): a change another run added to a record stays. When the tip has not changed a promoted rule file since this run's base, the rule write-back is kept and the job succeeds. Otherwise it drops the rule write-back, pushes the state, and then fails so the dropped rule write-back is visible. When both runs changed the same binding, this run's id is kept and `deployment_state_conflict` prints both ids so the duplicate remote rule can be removed.
- Once the state commit exists, any failure that leaves it off the default branch (every push attempt rejected, a fetch that fails, a replay that fails) prints the deployment-state diff to the log and pushes the commit to `refs/opentide/deployment-state/<commit>` before the job fails. Record those ids before the next deploy. The side-ref push is best effort: a CI identity that cannot push at all still leaves the diff in the log.
- `.opentide/states/deployment/` must be committed, not ignored. If `.gitignore` still excludes `.opentide/states/`, staging the shards fails and the job fails rather than discarding vendor ids; ignore only `.opentide/states/sharing.jsonl`. An ignored `.opentide/inflight/` never blocks the state commit: the records already tracked there are committed with it, a record the fold created there is left out, and the job fails with `inflight_record_ignored` after the push.

The write-back script needs bash (`read -d ''`). GitHub `run:` steps and Azure `script:` steps use bash on Linux, and GitLab uses it when the image has it, as the default `python:<version>-slim` image does.

Deploys run one at a time per environment, and a queued deploy is never dropped:

- **GitHub**: `deploy_staging` and `deploy_production` each have a `concurrency` group of their own, `opentide-deploy-staging` and `opentide-deploy-production`, with `cancel-in-progress: false` and `queue: max`. A deploy that has started is never cancelled, and the runs that arrive meanwhile wait in order. Without `queue: max`, GitHub keeps one run pending per group and cancels it when a third arrives. The production job deploys only its own commit's diff, so the cancelled run's rules would never deploy, and that is why opentide needs the queue. GitHub queues up to 100 runs per group. The groups cover the repository, not one branch or pull request, so two pull requests' staging deploys also wait for each other. Through 1.0.0-rc.5 the deploy jobs had no group: overlapping production runs were tolerated, and two runs that both created the same new rule reported `deployment_state_conflict` with both ids. The write-back still does that for a run that overlaps one started by an older pipeline file.
- **GitHub Enterprise Server**: `queue: max` is a GitHub.com and GitHub Enterprise Cloud option. A GitHub Enterprise Server version without it rejects the workflow file, and no job runs. On such a server, delete the four-line `concurrency:` block (`concurrency:`, `group:`, `cancel-in-progress:`, `queue:`) from `deploy_staging` and `deploy_production`, and from `staging_cleanup` in `.github/workflows/opentide-staging-cleanup.yml`, which holds the staging group. Delete the whole block, not only the `queue: max` line: a group without the queue cancels a pending deploy when a third run arrives, and the production job's cancelled push would then never deploy. Without a group, deploys overlap as they did through 1.0.0-rc.5, and the write-back reports two runs that created the same rule as `deployment_state_conflict`. `opentide setup ci github --yes` writes the blocks again, so repeat the edit after each regenerate; `opentide setup ci github --stdout` shows what a regenerate would write.
- **GitLab**: `deploy_production` has `resource_group: opentide-production`, and `deploy_staging` has `resource_group: opentide-staging`, so each environment runs one deploy at a time. When a tenant accepts both strategies, both jobs (and the drift job) have `resource_group: opentide-deploy` instead, so a pull-request deploy never writes the tenant while a production deploy does, at the cost of a staging deploy waiting behind a production one ([Tenants that accept both strategies](#tenants-that-accept-both-strategies)). A resource group is `unordered` by default, so two queued jobs can run newest first; set its process mode to `oldest_first` once, with the API (`curl --request PUT --header "PRIVATE-TOKEN: <token>" "https://<host>/api/v4/projects/<id>/resource_groups/opentide-production?process_mode=oldest_first"`, after the first production job has created the group), and production deploys run in pipeline order. `opentide doctor` checks it: with `OPENTIDE_GITLAB_TOKEN` set (a `read_api` token), its `gitlab_resource_group` row warns while the mode is not `oldest_first` ([details](../../cli/doctor.md#gitlab-resource-group)); it never sets it. That matters more now that the job records a deployment (see below): GitLab's **Prevent outdated deployment jobs** setting, on by default, fails a production job that starts after a newer pipeline's has deployed, and that older push's rules are then not deployed until it is retried or a later change touches them.

On GitLab the deploy jobs record deployments, so the project's **Operate > Environments** page holds their history, the environments can be protected (required approvals, variables scoped to an environment) and production deployments count in the DORA metrics. `deploy_production` deploys to `production` (`deployment_tier: production`). `deploy_staging` deploys to `staging/mr-$CI_MERGE_REQUEST_IID` (`deployment_tier: staging`), one environment per merge request, so the staging job of one merge request is never failed as outdated because another merge request deployed after it; nothing undeploys a staging environment's rules, so GitLab marks it stopped after a week (`auto_stop_in`). Through 0.20.1 neither job had an `environment:`.
- **Azure**: a YAML pipeline cannot serialise a job on its own. The pipeline sets `lockBehavior: sequential`; add an **Exclusive lock** check to a protected resource the Deploy stage uses (for example an environment or the agent pool), and runs then queue in order. Without that check, Azure deploys, staging and production alike, can overlap.

On GitHub and Azure the deploy jobs record deployments too (as GitLab's do), so there is a deployment history, and the environment is something to attach protection to. Through 1.1.0 neither had one.

- **GitHub**: `deploy_staging` has `environment: staging` and `deploy_production` has `environment: production`, under the **Environments** page and the repository's **Deployments** list. A secret an environment holds is read before a repository secret of the same name, so existing repository secrets keep working. An environment that does not exist is created, with no protection, the first time a job names it. Environment protection rules and environment secrets are available for private repositories only on GitHub Pro, Team and Enterprise plans; GitHub ignores an environment's protection rules and secrets on a private repository on GitHub Free, so there they do nothing; if a job fails there because of its environment, delete that job's `environment:` line; `opentide setup ci github --yes` writes it back, so repeat the edit after each regenerate.
- **Azure**: both are `deployment:` jobs (`strategy: runOnce`) with `environment: staging` and `environment: production`, so each run is in the environment's deployment history; an environment that does not exist is created the first time. The steps are the same as before, behind a step that downloads no artifacts (`download: none`). The environment is also what the **Exclusive lock** check above attaches to. Azure evaluates an environment's checks before the *stage* that uses it, not before the job: the Deploy stage holds both jobs, so an approval on `production` is asked on every run of that stage, a pull request's too, although the production job then skips itself. Put an approval on `production` only if you accept that, or keep approvals to checks that do not wait for a person (branch control, an exclusive lock).

Required reviewers on an environment hold a deploy until someone approves it, and each deploy still runs for its own commit's diff only:

- A reviewer who rejects a production deploy (or lets it time out) drops that push's rules, as a cancelled run does: they deploy only when the rule changes again, as with `[skip deploy]`. Approve the pushes in order, and reject only one whose rules a later push supersedes.
- On GitHub the runs behind a waiting one stay in the `queue: max` queue, so they wait for it. A run skipped by `[skip deploy]` or the skip-deploy label never reaches the environment, so it asks for no approval.
- Leave `staging` without required reviewers: it runs on every pull request, and each run would wait for an approval before it reviews the tenants.

The job runs only on the default branch. On GitHub the deploy is a step with `id: deploy` and the write-back step has `if: ${{ always() && steps.deploy.outcome != 'skipped' }}`; `always()` is what lets a step run after a cancellation. The job carries `permissions: contents: write`. On GitLab, whose script stops at the first failing line, the deploy and the write-back share one script block that runs the write-back after a failed deploy and then exits with the deploy's status. A GitLab job cancelled during the deploy runs the same write-back from `after_script`. GitLab does not run `after_script` for a job that hits its timeout, unless the runner's `RUNNER_SCRIPT_TIMEOUT` is set below the job timeout; a timed-out GitLab deploy therefore loses the ids it recorded, apart from the rule rows in its log, each of which names the id it recorded (`✓ created  <rule>  id 4321 · 0.4s`). Keep the GitLab job timeout well above the deploy's run time. On Azure the deploy step sets `OPENTIDE_DEPLOY_STARTED` just before the real deploy, the write-back step has `condition: and(always(), eq(variables['OPENTIDE_DEPLOY_STARTED'], 'true'))`, and the checkout uses `persistCredentials: true`, so the build service needs **Contribute** on the repository; to push with another credential, see [Azure write-back credentials](#azure-write-back-credentials). GitLab installs `git` in the job and, by default, pushes with `CI_JOB_TOKEN`, which needs the project's job-token push access, as for the inflight job; see [GitLab write-back credentials](#gitlab-write-back-credentials) to push over SSH or with another token. Branch protection on the default branch must let that CI identity push.

Every new vendor id is also on its rule's row, which the deploy prints as the rule finishes, before the next rule is sent (`✓ created  <rule>  id 4321 · 0.4s`), so the CI log carries it whatever happens to the runner. Datadog deploys four rules at a time: their rows are printed together once the four answered, before the next four are sent. A `--json` deploy prints its document only at the end: run it with `OPENTIDE_PROGRESS=json` and each finished rule writes a `rule` event on stderr with the id as `external_id` ([progress events](../../cli/json-output.md#progress-events)). The `external_id_recorded` event is logged at info level, under `--debug`; it is not a warning.

Through 0.14.2 the production job dropped `DISABLED` and `REMOVED` rules before the `PRODUCTION` allow-list was consulted, and discarded the write-backs, so promoted statuses never landed and every later deploy of a Defender, SentinelOne or CrowdStrike rule created a duplicate remote rule. Regenerate existing pipelines with `opentide setup ci <github|gitlab|azure> --yes`.

An Azure pipeline from **0.8.0** sets `pool.vmImage` to `ubuntu-latest` and triggers on every branch, so a topic-branch push still validates. Azure Repos Git ignores `pr:`. Add a build validation policy on the default branch so a pull request sets `Build.Reason` to `PullRequest`. Staging deploy stays gated on that reason. The pipeline file cannot create the policy.

### Tenants that accept both strategies

A tenant accepts both `PREVIEW` and `RELEASE` when its platform file lists both in `strategies`, or lists none (the default). The staging deploy of a pull request and the production deploy both write it, and the nightly drift job reads it. Each job holds a lock of its own, so they can overlap, and the last write wins.

| Provider | What `setup ci` writes for such a tenant |
|----------|------------------------------------------|
| GitLab | `deploy_staging`, `deploy_production` and the `drift` job in one `resource_group: opentide-deploy`. A staging deploy waits behind a production deploy, and the reverse. Set the group's process mode to `oldest_first` as for `opentide-production` above (the API path ends in `resource_groups/opentide-deploy`). |
| GitHub | Each deploy job keeps its own `concurrency` group, and `setup ci` warns once, naming each `<platform>/<tenant>`. |
| Azure Pipelines | Each environment keeps its own lock, and `setup ci` warns once, naming each `<platform>/<tenant>`. An Exclusive Lock check protects one resource, so two environments cannot share it from YAML. |

The shared group and the warning apply only when a second job reaches the tenant: the staging deploy (`--staging`, the default), or a drift run with `--drift-strategy PREVIEW`. To remove the race on any provider, list one strategy in each tenant, `strategies = ["PREVIEW"]` for a staging tenant and `strategies = ["RELEASE"]` for a production one, and give each strategy its own tenant.

### Pushing with a GitHub App

The production job pushes the deployment state and the promoted rule files to the default branch. With `GITHUB_TOKEN` that push fails on a branch whose protection requires pull requests or checks, and it starts no workflow. `opentide setup ci github --app-token` makes the jobs that push to the default branch (the production job, and with inflight on, `inflight_prune`) push as a GitHub App instead. Each starts with

```yaml
- name: Create GitHub App token
  id: app-token
  uses: actions/create-github-app-token@v3
  with:
    client-id: ${{ vars.OPENTIDE_APP_CLIENT_ID }}
    private-key: ${{ secrets.OPENTIDE_APP_PRIVATE_KEY }}
    permission-contents: write
```

and `actions/checkout` takes `token: ${{ steps.app-token.outputs.token }}`, so the job's fetches and pushes use it. The token is limited to **Contents: write** (`permission-contents`) on this repository. Install the App on the repository with **Contents: read and write**, add it to the branch's bypass list when the branch is protected, and set the repository **variable** `OPENTIDE_APP_CLIENT_ID` (the App's client id) and the **secret** `OPENTIDE_APP_PRIVATE_KEY`; the workflow's header lists both. Without the flag the workflow is the same as before.

**Protect the key.** A repository secret is readable by a workflow on any branch, so anyone who can push a branch can write a workflow that mints the App's token and pushes past the branch protection. Store `OPENTIDE_APP_PRIVATE_KEY` as an **environment secret** instead, on the `production` environment, whose deployment branches you limit to the default branch. The generated workflow already names it: `deploy_production` has `environment: production`, and with `--app-token` so does `inflight_prune`, the other job that mints the token (so the key is visible to both and to no other job). The environment's protection rules therefore apply to the prune job too: it is recorded as a deployment of `production`, and required reviewers on `production` hold it until someone approves. If that is not what you want for the prune, leave the key as a repository secret and accept the exposure above. Do not add `environment:` to these jobs yourself: a second key makes the workflow invalid.

`inflight_shards` runs on pull requests and keeps `GITHUB_TOKEN`: its shard pushes to a protected default branch need their own exception in the branch protection.

The header's `regenerate with` line records the flag. Regenerating without it keeps it and warns `keeping --app-token from .github/workflows/opentide.yml`; `--no-app-token` turns it off. GitLab and Azure ignore `--app-token` and warn.

### Backtest on pull requests

`setup ci --backtest` (the default for a new pipeline) adds one step per enabled platform that can backtest, in the validate job, beside the live query step and on pull requests only:

```bash
opentide backtest --changed --platform <platform> --format markdown --output opentide-reports/backtest-<platform>.md
```

Each step restores the trusted configuration from the default branch first, as the live query step does, so a pull request cannot change which tenants or budgets apply; it maps only that platform's credential variables, and `[skip deploy]` (or the `skip-deploy` label) leaves it out. It runs with the validate job's read-only permissions and can deploy nothing.

| Provider | Where the report goes |
|----------|-----------------------|
| GitHub | appended to the step summary by a following step that runs even when the backtest failed |
| GitLab | a note on the merge request, updated in place on a rerun, posted with the CI/CD variable `OPENTIDE_BACKTEST_TOKEN` (a masked project access token with the `api` scope; the job token cannot write notes). Give the token the least-privileged role that can post merge request notes (Reporter on the project), use a project access token rather than a personal one, and rotate it on a schedule. Anyone who can edit `.gitlab-ci.yml` in a merge request can print a variable that is not protected, so mark it protected as well as masked where your workflow allows (a protected variable reaches only pipelines on protected branches, which merge request pipelines of unprotected branches are not) A note that cannot be posted (a refused token, a timeout) is logged and never fails the job; without it the job logs that no note is posted and keeps the report as an artifact |
| Azure | a build summary |

The step fails on any non-zero exit code: `1` when a result is at `error`, `2` for a usage error or a `backtest.toml` with an error. There is no credential guard that skips the step: a tenant whose credential variables are unset (a fork's pull request, or the first run before secrets exist), or whose credentials are refused, is `unreachable`, and the report names the variables to set. That fails the step only once the gate is on (`breach = "error"`; the bundled `breach = "warning"` fails nothing), and `unmeasured = "warning"` reports unreachable tenants without failing. A backtest tenant may use a read-only credential of its own (`[tenants.backtest]`).

The one run that exits `0` without measuring is a default branch with no `.opentide/configurations` yet: the restore finds no reviewed tenant and stops before any credential is used.

Generated pipelines add no scheduled backtest job: `--calibrate` and `--all` are commands a team schedules itself. `--no-backtest` removes the steps; the flag is recorded in the header's `regenerate with` line once a pipeline has a step, so a regenerate keeps it. A platform with no backtest (HarfangLab, Sysdig, Bitdefender) gets no step.

### Nightly drift

A rule edited in the console, enabled or disabled by hand, or deleted on the tenant drifts from the repository without any push. `setup ci --drift` adds a nightly run of [`opentide drift`](../../cli/drift.md), which reads each rule back and compares it with what the next deploy would send:

```bash
opentide --json drift --format markdown --output opentide-reports/drift.md > opentide-reports/drift.json
```

| Provider | Where | Schedule | Issue |
|----------|-------|----------|-------|
| GitHub | `.github/workflows/opentide-drift.yml`, `schedule` and `workflow_dispatch` only, `environment: production` (`staging` for `--drift-strategy PREVIEW`), `permissions: contents: read, issues: write, actions: read` (`contents: write` and `pull-requests: write` with `--drift-fix-pr`, no `issues` with `--no-drift-issue`), the default branch only, with `workflow_dispatch` inputs `platform` and `tenant` (the strategy is fixed when the file is generated); in either scope, asks the Actions jobs API and waits up to 30 minutes until no `Deploy Production` job on the default branch and no `Deploy Staging` job on any branch is queued, waiting for an approval or in progress (a run with no jobs yet counts) before it reads a tenant, and fails (leaving the issue alone) if one still is | `17 3 * * *` (UTC) | `gh`: one open issue labelled `opentide-drift`; drift (exit `1` with the report written) edits it and adds a comment, a run with status `passed` closes it. A run that compared nothing (`skipped`) leaves it alone. On GitHub and GitLab the job edits and closes only an issue whose text starts with the report's marker, `<!-- opentide-drift -->`, so an issue you file under the label is left alone |
| Azure | `opentide-drift.yml`, `trigger: none`, `pr: none`, a `schedules` entry with `always: true` on the default branch; a deployment job on the `production` environment (`staging` for `--drift-strategy PREVIEW`), so an Exclusive Lock check you add to that environment, which the matching deploy job also holds, makes the run wait for a deploy; runtime parameters `platform` (several, separated by spaces) and `tenant` for a manual run, empty by default (the generated scope) and passed through the environment | `17 3 * * *` (UTC) | none: the run fails, logs an error and publishes the reports as the `opentide-drift` artifact |
| GitLab | a `drift` job in `.gitlab-ci.yml` | a pipeline schedule you create on the default branch (or a pipeline run from the web there) with the variable `OPENTIDE_DRIFT=true`, which the pipeline's workflow rules admit and every other job excludes; `OPENTIDE_DRIFT_PLATFORM` and `OPENTIDE_DRIFT_TENANT` narrow it | the GitLab issues API with the CI/CD variable `OPENTIDE_DRIFT_TOKEN` (a project access token with `api`); without it the job only fails |

The run reads tenants with the production credentials and never writes to them (`--drift-fix-pr` writes to the repository only, on a branch). The job fails on drift (`drift_found`) and on objects it could not read (`drift_incomplete`), so the schedule shows red, and on a run that could not compare (exit `2`, or exit `1` with no report), which never reaches the issue; the Markdown report is the issue body and the job summary, and both reports are kept as an artifact. On GitLab, `--drift` also keeps every other job out of scheduled pipelines and out of a pipeline run by hand with `OPENTIDE_DRIFT` set: through this release a schedule on the default branch ran the whole pipeline, the production deploy included. Platforms without a read-back are listed as `unsupported`, never as in sync.

#### Drift options

| Option | Default | Effect |
|--------|---------|--------|
| `--drift-strategy RELEASE\|PREVIEW` | `RELEASE` | `RELEASE`: production tenants. `PREVIEW`: staging tenants, which hold a pull request's preview, after `opentide generate inflight prune` (in the job's own workspace, committing nothing; what it removes never reaches the fix pull request). One job holds one environment's credentials and one deploy lock, so the strategy is fixed when the file is generated (no input or variable changes it) and **`all` is a usage error**; check the other strategy with `opentide drift --strategy …`. The job takes the environment of its strategy: GitHub `production` or `staging`, Azure the `production` or `staging` environment, GitLab `environment: production` and `resource_group: opentide-production`, or `staging/drift` and `opentide-staging` |
| `--drift-platform PLATFORM` | every enabled platform | Repeatable. The run passes `--platform` for each, and the drift job maps only those platforms' credentials. A manual run's `platform` input or parameter, or `OPENTIDE_DRIFT_PLATFORM`, narrows it to the platforms it lists, separated by spaces (each must be a platform id, or the run stops with exit `2`) |
| `--drift-schedule CRON` | `17 3 * * *` | Five fields, UTC. GitHub and Azure write it into the file; on GitLab it is the cron to give the project's pipeline schedule |
| `--drift-issue` / `--no-drift-issue` | on | Off: no issue is opened, updated or closed; the run fails on drift and keeps its reports. GitHub drops `issues: write`. Azure never files an issue: `--no-drift-issue` warns that it has no effect there and is not recorded |
| `--drift-fix-pr` / `--no-drift-fix-pr` | off | After a comparison that found drift, runs `opentide drift fix --only repository --yes` on the same scope, which writes back only the findings whose [drift policy](../../cli/drift.md) says `repository` (the others stay in the issue), pushes them to a branch `opentide/drift-fix-<date>` and opens one pull request (GitLab: merge request) labelled `opentide-drift-fix`, or updates the open one. `--no-drift-fix-pr` turns a recorded `--drift-fix-pr` off. It never commits to the default branch. An exit `1` of the fix (`drift_unresolved`) keeps the pull request; any other failure fails the job |

<Callout type="warn">
`--drift-fix-pr` runs `opentide drift fix --only repository --yes`, so `OPENTIDE_VERSION` must be a release that has it. It also needs rights: on GitHub the workflow takes `contents: write` and `pull-requests: write`, and the repository setting *Allow GitHub Actions to create and approve pull requests* must be on (a pull request opened with `GITHUB_TOKEN` starts no workflow); on GitLab `OPENTIDE_DRIFT_TOKEN` also needs `write_repository`; on Azure Pipelines the build service needs Contribute, Create branch and Contribute to pull requests on the repository.
</Callout>

<Callout type="info">
A tenant that accepts both strategies is written by both deploy jobs ([Tenants that accept both strategies](#tenants-that-accept-both-strategies)). On GitLab the drift job holds the same group as the deploy jobs, so it cannot read such a tenant halfway through a write. On GitHub and Azure Pipelines the deploy jobs hold no common lock ([#3680](https://github.com/opentidehq/opentide/issues/3680)): the drift job can read such a tenant while the other strategy's deploy writes it, so it can show a finding that a later run clears; a write-back of it is a pull request a person reviews. On GitHub the job waits for any `Deploy Production` job on the default branch and any `Deploy Staging` job on any branch, in either scope, which narrows that window and does not close it.
</Callout>

Each option is recorded in the `regenerate with` line of the generated header, and a regenerate keeps it, as `--prune` is kept (`keeping --drift-strategy PREVIEW … from .github/workflows/opentide.yml`): a flag given again replaces its value, `--no-drift-fix-pr` and `--drift-issue` turn those two back, and `--no-drift` followed by `--drift` starts over with the defaults. A default value is not recorded.

### Nightly exclusions

An [exclusion](../concepts/exclusions.md) that expired keeps applying on a tenant until the rule is deployed again, and no push happens on the day it ends. `setup ci --exclusions` adds the nightly job `opentide-exclusions`, which runs [`opentide exclusions hygiene`](../../cli/exclusions.md) on the default branch:

1. **Re-arm**: the stale targets are deployed from the branch's tip (`--rearm`), and the deployment state is committed back as the production job does.
2. **Warn**: one issue labelled `opentide-exclusions` lists, by owner, the entries about to expire, those further away than `max_lifetime`, and the targets that were not deployed. It is updated by each run and closed when nothing is left. The job edits and closes only an issue whose text starts with its marker, `<!-- opentide-exclusions -->`, so an issue you file under the label is left alone.
3. **Clean up**: one pull request on `opentide/exclusions-expired` removes the expired entries. A person merges it, or renews an entry instead; the job [leaves a branch with a person's commits alone](../../cli/exclusions.md#the-clean-up-branch).
4. **Report**: the Markdown report is the job summary, kept with the `--json` document as an artifact. The job fails when a target could not be deployed.

| Provider | Where | Schedule | Issue and pull request |
|----------|-------|----------|------------------------|
| GitHub | `.github/workflows/opentide-exclusions.yml`, `schedule` and `workflow_dispatch`, `environment: production`, in the production job's concurrency group | `30 0 * * *` (UTC) | `gh`, with the workflow's token |
| Azure | `opentide-exclusions.yml`, a `schedules` entry; a deployment job on the `production` environment | `30 0 * * *` (UTC) | no issue (the run fails while something needs a person); the pull request through the Azure DevOps API with `System.AccessToken` |
| GitLab | an `opentide-exclusions` job in `.gitlab-ci.yml`, in the production deploy's `resource_group` | a pipeline schedule you create with the variable `OPENTIDE_EXCLUSIONS=true` | the GitLab API with the CI/CD variable `OPENTIDE_EXCLUSIONS_TOKEN` (`api`, and `write_repository` for the merge request) |

The job deploys with the production credentials. A required reviewer on the `production` environment makes a person approve each run, and an expired exclusion keeps applying until they do. With `--no-exclusions-rearm` the job holds no credential, environment or lock and only reports. On GitHub, the clean-up pull request needs the repository setting *Allow GitHub Actions to create and approve pull requests*, and one opened with `GITHUB_TOKEN` starts no workflow.

With `--exclusions-unused 30d` the job also backtests the deployed rules over the last 30 days, and the issue lists the [exclusions that removed nothing](../../cli/exclusions.md#exclusions-that-removed-nothing) as candidates for deletion. The issue then stays open while there is one. On Azure they are a warning in the run, which they do not fail. The job maps the tenants' [backtest credentials](../configuration.md#a-read-only-credential-for-backtests) too, and it holds the production deploy's lock while it measures: `[backtest] timeout` in `backtest.toml` (30 minutes by default) is the most it takes.

Each option is recorded in the `regenerate with` line of the generated header, and a regenerate keeps it.

### Your own jobs: the user-owned region

Every generated pipeline ends its jobs with an empty region:

```yaml
  # Your own jobs between the markers below survive `opentide setup ci github --yes`;
  # opentide replaces everything else in this file.
  # opentide:user-begin
  # opentide:user-end
```

(GitHub's `jobs:` at two spaces, GitLab's top level at none, Azure's `stages:` at two spaces, where a stage of your own goes.) Put jobs (on Azure, stages) of your own between the markers, at the indentation of the pipeline's own. A regenerate copies what is between them from the old file verbatim, so `opentide setup ci <provider> --yes` no longer removes them, and they are not named in the warning about dropped jobs. Everything outside the markers is still replaced. A file whose markers cannot be read (an end marker missing, a second region, a marker line inside a `run: |` block) is not replaced: `setup ci` keeps it as it is and writes nothing, as it does for a file that is not opentide's, and warns (`--plan` lists it as `skip`; `--stdout` still prints, with no region). A pipeline written before the region existed has none: add the two marker lines **around your jobs first** (at the end of the pipeline's jobs, at their indentation), then regenerate. Regenerating first replaces your jobs, and the warning names what it dropped.

### Skipping deploys for a catalogue-wide change

A migration, a bulk rename or a reformat changes every rule file. Its pull or merge request would staging-deploy every rule that maps to `PREVIEW` and live-check every query, and its merge would promote every such rule and redeploy the catalogue. Mark the change instead, and the generated pipeline runs no live query check, no deploy and no share for it; object validation, `lint`, `generate`, the documentation and the inflight shards still run:

| CI | Pull or merge request | Default branch, after the merge |
|----|-----------------------|---------------------------------|
| GitLab | `[skip deploy]` in the merge request title or in its latest commit message, or the label `skip-deploy` | `[skip deploy]` in the pushed commit's message |
| GitHub | `[skip deploy]` in the pull request title, or the label `skip-deploy` | `[skip deploy]` in the pushed commit's message |
| Azure | `[skip deploy]` in the pull request's source commit message (Azure exposes no labels to a pipeline) | `[skip deploy]` in the built commit's message |

The default-branch run reads the merged commit's message, not the label. GitLab's default merge and squash commit messages and GitHub's merge commit message carry the request's title, and an Azure Repos merge is `Merged PR <n>: <title>`, so putting `[skip deploy]` in the title skips both runs; with a fast-forward or rebase merge, put it in the last commit's message. A label or title change on GitHub takes effect on the next push to the pull request, not on a re-run, which replays the original event.

Use it only for a change that leaves what each rule deploys unchanged. The next push to the default branch deploys only its own changes, so a skipped rule change reaches the tenants only when that rule changes again, or with `opentide deploy --strategy RELEASE --all` run by hand. Promotion is skipped too: rules merged in a `PREVIEW` status keep it. On GitLab the skipped jobs are left out of the pipeline (`rules: ... when: never`), and every `needs` on them is optional, so the pipeline still starts; on GitHub they show as skipped. On Azure the jobs start and their first step stops them, with exit 0 and a line saying why: Azure fills `Build.SourceVersionMessage` only inside a running step, so a job or stage `condition:` cannot read the commit message.

### GitLab write-back credentials

The GitLab jobs that commit (`deploy_production`, its `after_script`, `deploy_staging`, `staging_cleanup`, `inflight_shards` and `inflight_prune`) push to an explicit URL, not to `origin`:

```bash
git push "${OPENTIDE_PUSH_URL:-https://gitlab-ci-token:${CI_JOB_TOKEN}@${CI_SERVER_HOST}/${CI_PROJECT_PATH}.git}" "HEAD:$CI_DEFAULT_BRANCH"
```

Without any variable they push over HTTPS with the job token, which needs **Settings > CI/CD > Job token permissions > Allow Git push requests to the repository** and, on a private CA, `GIT_SSL_CAINFO` ([below](#behind-a-proxy-or-a-private-ca)). The runner checks the repository out from a token-less `https://<host>/…` `origin` and rewrites that prefix itself, so a `url.<ssh-url>.insteadOf` set by the project has no effect; set these CI/CD variables instead, and leave the generated file as it is:

| Variable | Type | What it does |
|----------|------|--------------|
| `OPENTIDE_PUSH_URL` | Variable | Where the write-backs push: any URL `git push` takes, for example `git@gitlab.example.com:detections/catalogue.git` or `ssh://git@gitlab.example.com:2222/detections/catalogue.git`. A URL that carries a token must be a **masked** and **protected** variable |
| `OPENTIDE_PUSH_SSH_KEY` | File | A private SSH key without a passphrase, ending with a newline. The jobs install `openssh-client`, push with it (`core.sshCommand`, `IdentitiesOnly=yes`) and sign their commits with it (`gpg.format ssh`, `commit.gpgsign`) |
| `OPENTIDE_PUSH_SSH_KNOWN_HOSTS` | File | The server's `known_hosts` lines (`ssh-keyscan -p <port> <host>`, checked against the fingerprints the instance publishes). Required with the key: host keys are always checked, and a job with a key and no known hosts fails before it pushes |

To push with a deploy key: generate a key pair, add the public key under **Settings > Repository > Deploy keys** with write access, allow deploy keys to push to the default branch under **Protected branches**, then set `OPENTIDE_PUSH_URL` to the project's SSH URL and the two File variables. The fetches still go through `origin` with the job token, which only needs read access. A commit signed with a deploy key shows as *Unverified*: GitLab verifies an SSH signature only against a user's signing keys, so use a bot user's key, added to that user as an authentication and signing key, for *Verified* commits. The key is never printed; the log says only that the key is used.

### Azure write-back credentials

The Azure steps that commit (the production write-back, the staging deploy, the staging cleanup, `inflight_shards` and `inflight_prune`) push through a small function the step defines, `opentide_push`. With no pipeline variable it pushes to `origin`, with the build service token the checkout keeps (`persistCredentials: true`): the build service needs **Contribute**, and on a default branch protected by a branch policy it needs **Bypass policies when pushing** too, a permission broader than these jobs need. Set the secret pipeline variable `OPENTIDE_PUSH_URL` to push with a credential of your own instead:

| Variable | Type | What it does |
|----------|------|--------------|
| `OPENTIDE_PUSH_URL` | Secret variable | Where the write-backs push: any URL `git push` takes. For a personal access token, `https://<user>:<token>@dev.azure.com/<organisation>/<project>/_git/<repository>` (the user name can be anything; percent-encode a character that is not allowed in a URL). The token needs the **Code (Read & write)** scope. The identity that owns it needs **Contribute** and, on a protected branch, **Bypass policies when pushing**. Use a service account, not a person |

The variable must be **secret** (the lock in the pipeline's **Variables** dialog, or a variable group's): Azure then masks it in logs and passes it to a script only when the step maps it, which the generated steps do (`env: OPENTIDE_PUSH_URL: $(OPENTIDE_PUSH_URL)`). The generated file holds the variable's name, never a value. A step that finds the variable undefined (Azure leaves the text `$(OPENTIDE_PUSH_URL)`) unsets it and pushes to `origin`, as before, so a pipeline without the variable is unchanged.

Only the pushes use it. The fetches (the overlay of the deployment state, the retry after a rejected push) still go through `origin` with the build service token, which only needs read access. The checkout stores that token as an HTTP header for `origin`'s URL, and git sends it whatever credentials the pushed URL carries, so the push resets the header for that one command; without the reset a personal access token would be ignored and the push would fail as the build service. The side ref `refs/opentide/deployment-state/<commit>` is pushed to the same URL.

`inflight_shards` runs on pull requests, so a build of a pull request has the variable as it has the build service token: both can push to the default branch. Give the variable only to the pipelines that need it.

An SSH URL (`git@ssh.dev.azure.com:v3/<organisation>/<project>/<repository>`) works on a self-hosted agent whose user already has an SSH key and a `known_hosts` entry for the host. The generated file does not install a key, and does not sign the commits it pushes, as the GitLab key variables do.

### Behind a proxy or a private CA

The generated file sets no proxy and no certificate: both belong to the runner's network. Set them as GitLab CI/CD variables (project or group) or Azure pipeline variables, which every job receives as environment variables, or in the runner's own environment (a self-hosted GitHub runner reads its `.env` file). Nothing in the generated file needs editing.

| Variable | Read by |
|----------|---------|
| `HTTP_PROXY`, `HTTPS_PROXY` | `pip` and opentide (either spelling) |
| `http_proxy`, `https_proxy` | `apt-get`, which installs `git` in the GitLab jobs, and `git` itself (lowercase only for plain HTTP) |
| `NO_PROXY`, `no_proxy` | Every tool above: hosts reached directly |
| `OPENTIDE_PROXY` | opentide only, the same as `opentide --proxy`: platform and lookup calls, not `pip` or `git` |

Set both spellings to the same values. A proxy defined only in capitals leaves `apt-get` without one, and the GitLab jobs that install `git` fail before opentide runs.

**A cloud tenant through the proxy and an internal one without it.** List the internal tenant's host in `NO_PROXY` and `no_proxy`, for example `NO_PROXY=splunk.internal.example,.internal.example`. opentide's platform clients honour it, so one deploy job reaches Sentinel through the proxy and Splunk directly. Sent through the proxy, a request for an internal tenant gets the proxy's HTML error page back where the Splunk client expects XML. There is no need to split the deploy per platform, and the generated file does not: the production job is the only one that commits deployment state, once per run ([production write-back](#production-write-back)).

To send only opentide's platform calls through the proxy while `pip` and `git` go direct, set `OPENTIDE_PROXY` instead of the four proxy variables. `NO_PROXY` still applies to it.

**A private certificate authority.** Point each tool at the CA bundle rather than turning verification off. In GitLab, a variable of type *File* holds the bundle and is exported as the path to it:

| Variable | Read by |
|----------|---------|
| `GIT_SSL_CAINFO` | `git` fetch and push in the generated jobs |
| `PIP_CERT` | `pip install` |
| `REQUESTS_CA_BUNDLE`, `SSL_CERT_FILE` | opentide's platform clients and lookups |

On GitLab, `CI_SERVER_TLS_CA_FILE` holds the CA the runner trusts for the GitLab server when the runner sets `tls-ca-file`, so `GIT_SSL_CAINFO: $CI_SERVER_TLS_CA_FILE` reuses it. `GIT_SSL_NO_VERIFY` also gets `git` past a private CA, but it turns certificate checks off for the fetch and for the push that carries the job token, so anyone between the runner and GitLab can read that token. The generated file never sets it.

### A slow tenant: the query check timeout

Each query the live check sends to a tenant may take 120 seconds. A query with no answer by then fails its own check with `query_check_timeout`, and the generated query validation fails with it: the step **Validate splunk queries on reviewed tenants** on GitHub, the job `validate_query_splunk` on GitLab, **Validate query (splunk)** on Azure (each named for its platform). When the tenant is up and only slow, raise the timeout instead of editing the job: set `OPENTIDE_QUERY_CHECK_TIMEOUT` to a number of seconds, the same as `opentide validate query --live --check-timeout` ([Slow queries and timeouts](../../cli/validate.md#slow-queries-and-timeouts)). It applies to the query validation only; the other validate steps, lint and the deploy jobs do not read it. A blank value counts as unset, and anything else that is not a positive number fails the job with exit `2` before a query is sent. Keep the job's own time limit above it: a run that checks many rules may wait this long on each.

| CI | Where to set it |
|----|-----------------|
| GitLab | A CI/CD variable of the project or group (**Settings → CI/CD → Variables**), which every job receives as an environment variable. Leave **Protect variable** off: merge request pipelines run on unprotected branches, and a protected variable is not exported to them |
| Azure | A pipeline variable (not a secret one), or one in a [variable group](#library-variable-groups); each script step receives it as an environment variable |
| GitHub | The workflow's `env:`. A job sees only what the workflow names, so a repository variable alone changes nothing: read it there, as the file reads `OPENTIDE_REPO_ROOT` |

On GitHub, add one line to the `env:` block at the top of the generated workflow, and set the repository variable (**Settings → Secrets and variables → Actions → Variables**) to the seconds. While the variable is unset the line is blank, which opentide reads as the default:

```yaml
env:
  OPENTIDE_REPO_ROOT: ${{ github.workspace }}
  OPENTIDE_QUERY_CHECK_TIMEOUT: ${{ vars.OPENTIDE_QUERY_CHECK_TIMEOUT }}
```

`opentide setup ci` writes no timeout, on any CI, and replaces the workflow whole when you run it again ([setup ci](../../cli/setup.md#setup-ci)): the line is a hand edit, so add it again after a regenerate. A variable on GitLab or Azure survives it, being no part of the file.

## Stage 1 — validate every pull request

This is the non-negotiable gate. Object validation needs no secrets. The live query check sends each changed rule's queries to its tenants, so it needs the platform credentials, and `--changed` diffs from the pull request's merge base, so the checkout needs full history. The sketches below are minimal: `opentide setup ci` is the source of truth. Among other things, it replaces `.opentide/configurations` with the default branch's copy before any step that uses a credential ([tenant configuration on pull requests](#tenant-configuration-on-pull-requests)), which these sketches do not.

```yaml
# .github/workflows/validate.yml
name: validate
on: pull_request
jobs:
  validate:
    runs-on: ubuntu-latest
    env:
      OPENTIDE_REPO_ROOT: ${{ github.workspace }}
    steps:
      - uses: actions/checkout@v7
        with: { fetch-depth: 0 }
      - uses: actions/setup-python@v7
        with: { python-version: "3.12" }
      - run: pip install 'opentide==1.5.2'
      - run: opentide validate --strict
      - run: opentide validate query --platform sentinel --live --changed
        env:
          AZURE_TENANT_ID: ${{ secrets.AZURE_TENANT_ID }}
          AZURE_SUBSCRIPTION_ID: ${{ secrets.AZURE_SUBSCRIPTION_ID }}
          AZURE_CLIENT_ID: ${{ secrets.AZURE_CLIENT_ID }}
          AZURE_CLIENT_SECRET: ${{ secrets.AZURE_CLIENT_SECRET }}
          AZURE_WORKSPACE_ID: ${{ secrets.AZURE_WORKSPACE_ID }}
```

## Stage 2 — preview on the pull request (`--strategy PREVIEW`)

`--strategy PREVIEW` deploys the pull request's changed rules whose status maps to `PREVIEW` (the default `DEVELOPMENT`, `IMPROVING`, `STAGING` and `ACCEPTANCE`) or `UNIVERSAL`, to the tenants whose `strategies` accept `PREVIEW`. In a pull request pipeline it reads the request's diff from its merge base, so the job checks out full history. Add the job to the same workflow:

```yaml
  deploy-staging:
    needs: validate
    if: github.base_ref == 'main'      # only pull requests into the default branch
    runs-on: ubuntu-latest
    environment: staging
    env:
      OPENTIDE_REPO_ROOT: ${{ github.workspace }}
    steps:
      - uses: actions/checkout@v7
        with: { fetch-depth: 0 }
      - uses: actions/setup-python@v7
        with: { python-version: "3.12" }
      - run: pip install 'opentide==1.5.2'
      - run: opentide deploy --strategy PREVIEW --dry-run   # preview in logs
      - run: opentide deploy --strategy PREVIEW
        env:
          AZURE_TENANT_ID: ${{ secrets.AZURE_TENANT_ID }}
          AZURE_SUBSCRIPTION_ID: ${{ secrets.AZURE_SUBSCRIPTION_ID }}
          AZURE_CLIENT_ID: ${{ secrets.AZURE_CLIENT_ID }}
          AZURE_CLIENT_SECRET: ${{ secrets.AZURE_CLIENT_SECRET }}
          AZURE_WORKSPACE_ID: ${{ secrets.AZURE_WORKSPACE_ID }}
```

A rule whose status maps to `RELEASE` is not deployed here: it is released on merge.

## Stage 3 — release on merge (`--strategy RELEASE`)

`--strategy RELEASE` on a push to the default branch reads the pushed commit's diff. When promotion is enabled (the default), it first rewrites the status of each changed rule whose status maps to `INERT`, `PREVIEW` or `UNIVERSAL` to `promotion_target` (`PRODUCTION`), so merging a rule releases it. It then deploys the rules mapping to `RELEASE` or `UNIVERSAL` to the tenants whose `strategies` accept `RELEASE`, and disables or deletes those mapping to `DISABLEMENT` or `DELETION` there. Gate it behind a protected environment.

```yaml
# .github/workflows/deploy.yml
name: deploy
on:
  push:
    branches: [main]
jobs:
  deploy-production:
    runs-on: ubuntu-latest
    environment: production          # require reviewers on this environment
    env:
      OPENTIDE_REPO_ROOT: ${{ github.workspace }}
    steps:
      - uses: actions/checkout@v7
        with: { fetch-depth: 0 }
      - uses: actions/setup-python@v7
        with: { python-version: "3.12" }
      - run: pip install 'opentide==1.5.2'
      - run: opentide deploy --strategy RELEASE --dry-run
      - run: opentide deploy --strategy RELEASE
        env:
          AZURE_TENANT_ID: ${{ secrets.AZURE_TENANT_ID }}
          AZURE_SUBSCRIPTION_ID: ${{ secrets.AZURE_SUBSCRIPTION_ID }}
          AZURE_CLIENT_ID: ${{ secrets.AZURE_CLIENT_ID }}
          AZURE_CLIENT_SECRET: ${{ secrets.AZURE_CLIENT_SECRET }}
          AZURE_WORKSPACE_ID: ${{ secrets.AZURE_WORKSPACE_ID }}
```

Promotion rewrites rule files, and the platforms that keep vendor ids record each new rule's id under `.opentide/states/deployment/`. This sketch leaves both on the runner; the generated production job commits them back to the default branch ([production write-back](#production-write-back)).

## Secrets

Never commit platform credentials. Inject them as CI secrets and reference them from your platform TOML with `${VAR}` — see [Configuration → credentials](../configuration.md#credentials).

| Where | How |
|-------|-----|
| **GitHub** | Repository/environment secrets → the `env:` of the step that uses them (`X: ${{ secrets.X }}`), not the job's, so other steps do not see them |
| **GitLab** | CI/CD variables (masked, protected, limited to an environment) → env vars for the whole job, `pip install` included |
| **Azure** | Pipeline variables / variable groups (secret) → each step's `env:` (`X: $(X)`); a secret variable reaches a script only when the step maps it |

Scope production secrets to a protected environment so PR builds from forks cannot read them.

### OpenID Connect instead of a client secret

A Sentinel or Microsoft Defender tenant can sign in with the job's own OpenID Connect token instead of a stored client secret ([Configuration → Microsoft Entra ID](../configuration.md#microsoft-entra-id-a-client-secret-or-openid-connect)). On GitHub the job needs `permissions: id-token: write`, and the tenant sets `auth = "oidc"` with the two variables GitHub gives such a job:

```yaml
jobs:
  deploy_production:
    permissions:
      contents: write
      id-token: write
    steps:
      - run: opentide deploy --strategy RELEASE
        env:
          AZURE_TENANT_ID: ${{ vars.AZURE_TENANT_ID }}
          AZURE_CLIENT_ID: ${{ vars.AZURE_CLIENT_ID }}
          # ACTIONS_ID_TOKEN_REQUEST_URL and ACTIONS_ID_TOKEN_REQUEST_TOKEN are set by the runner
```

The ids are not secrets, so they can be repository variables. `setup ci` does not write `id-token: write` or this mapping yet, so add them to the job; a regenerate rewrites the generated jobs, so apply them again after one, or run the deploy from a job of your own in [the user-owned region](#your-own-jobs-the-user-owned-region). The runner sets the two `ACTIONS_ID_TOKEN_*` variables itself, so the pipeline never maps them from secrets. `setup ci` warns that a tenant names them, and that the job needs `id-token: write`, instead of its "rename the variable" warning for other runner variables. A pull request from a fork gets no token, as it gets no secrets. GitLab CI gives a job an `id_tokens` variable to set `federated_token` from, and Kubernetes a token file for `federated_token_file`.

## GitLab CI

```yaml
# .gitlab-ci.yml
workflow:
  rules:
    - if: $CI_PIPELINE_SOURCE == "merge_request_event"
    - if: $CI_COMMIT_BRANCH == $CI_DEFAULT_BRANCH

stages: [validate, deploy]

variables:
  OPENTIDE_REPO_ROOT: $CI_PROJECT_DIR
  GIT_DEPTH: "0"

default:
  image: python:3.12
  before_script:
    - pip install 'opentide==1.5.2'

validate:
  stage: validate
  script:
    - opentide validate --strict
    - opentide validate query --platform sentinel --live --changed

deploy-staging:
  stage: deploy
  rules:
    - if: $CI_PIPELINE_SOURCE == "merge_request_event" && $CI_MERGE_REQUEST_TARGET_BRANCH_NAME == $CI_DEFAULT_BRANCH
  script:
    - opentide deploy --strategy PREVIEW

deploy-production:
  stage: deploy
  rules:
    - if: $CI_COMMIT_BRANCH == $CI_DEFAULT_BRANCH
  script:
    - opentide deploy --strategy RELEASE
```

Without `workflow:rules`, a GitLab job with no `rules` (here `validate`) is left out of merge request pipelines.

## Azure Pipelines

```yaml
# azure-pipelines.yml
trigger: [main]
pool: { vmImage: ubuntu-latest }
variables:
  OPENTIDE_REPO_ROOT: $(Build.SourcesDirectory)
steps:
  - checkout: self
    fetchDepth: 0
  - task: UsePythonVersion@0
    inputs: { versionSpec: '3.12' }
  - script: pip install 'opentide==1.5.2'
  - script: opentide validate --strict
  - script: opentide validate query --platform sentinel --live --changed
  - script: opentide deploy --strategy RELEASE
    # A custom condition replaces the default succeeded(): keep it, or a failed check still deploys.
    condition: and(succeeded(), eq(variables['Build.SourceBranch'], 'refs/heads/main'))
```

### Which commits an Azure push deploys

GitHub and GitLab name the commit a branch held before a push, so a push of several commits deploys the rules each of them changed. Azure Pipelines names none itself: when `OPENTIDE_PUSH_BASE` is unset, a run on a push reads only its last commit, against that commit's first parent. The generated pipeline sets `OPENTIDE_PUSH_BASE` (below), so this applies to a pipeline you adapted, to one written before the step existed, and to a run where the step finds no earlier successful build. A rule an earlier commit of the same push changed is not in the diff, so `opentide deploy`, `opentide validate query --changed` and `opentide lint --changed` skip it, and the run warns `This push's diff starts at its last commit's parent: …`. In the build summary the warning is an Azure issue (`##vso[task.logissue type=warning]`, from `deploy`); `--json` carries it in the document's warnings.

The diff is exact for a push of one commit, and for a merge a pull request completed on the target branch (the merge commit's first parent is then the branch's previous tip). Without `OPENTIDE_PUSH_BASE` the run cannot tell those from a merge commit that is not (batched builds, a `git pull` merge then a direct push, a fast-forward to a branch that merged the target), so it warns for every Azure push. Build every commit (a branch policy, or batching off), or name the base.

Name where a push's diff starts with `OPENTIDE_PUSH_BASE`, a commit that is an ancestor of `HEAD` (any provider reads it, on a push). A value that is not a commit of the checkout, or not an ancestor of `HEAD`, stops the run with exit `2` (the checkout is shallow when it says so: use `fetchDepth: 0`), and a run that reads it does not warn.

The generated pipeline sets it. On a CI push (`Build.Reason` is `IndividualCI` or `BatchedCI`), each job that reads a push's changed files (the production deploy, each live query check, `share`, and the `validate` job's `lint --changed` with `--lint-changed`) has a step, `Find this push's base commit`, before the step that runs opentide. The step asks the Azure DevOps REST API for this pipeline's last successful build of the same branch:

```text
GET $(System.CollectionUri)$(System.TeamProject)/_apis/build/builds?definitions=$(System.DefinitionId)&branchName=$(Build.SourceBranch)&resultFilter=succeeded&statusFilter=completed&queryOrder=finishTimeDescending&$top=1&api-version=7.1
```

It authenticates with `$(System.AccessToken)`, which the step maps into its `env:`. When that build exists and its `sourceVersion` is an ancestor of `HEAD` (`git merge-base --is-ancestor`), the step exports it with `##vso[task.setvariable variable=OPENTIDE_PUSH_BASE]`, and the push deploys every commit since that build. Otherwise (no earlier successful build, an API error, or a commit that is not an ancestor, as after a force push) it sets nothing, and opentide falls back to the last commit and its warning. The step has `continueOnError: true` and `curl` timeouts (10 s to connect, 30 s in all), so a failure of the lookup never skips a deploy: the run falls back as above. The token goes to `curl` on stdin, not in its arguments. The jobs that carry the step check out with `fetchDepth: 0`, so the base is in the checkout; in the `share` job the check runs after the checkout of the branch tip, the commit it shares. The project's **build service** identity needs read access to builds, which it has by default (**View builds**); a project that removed it gets the fallback. Pull requests are not touched: they diff from the target branch's merge base.

A pipeline you adapted, or one written before the step existed, can add the same step; `opentide setup ci azure --stdout` prints it.

### Library variable groups

A project that keeps its tenant secrets (`AZURE_CLIENT_ID` and the rest) in an Azure DevOps **Library** variable group links that group in `variables:`, and Azure accepts a `- group:` entry only in the list form of `variables:`, never beside map keys. Pass the group to `setup ci`, once per group:

```bash
opentide setup ci azure --variable-group opentide-tenants --yes
```

The pipeline then writes

```yaml
variables:
  - group: opentide-tenants
  - name: OPENTIDE_REPO_ROOT
    value: $(Build.SourcesDirectory)
  - name: OPENTIDE_VERSION
    value: "1.5.2"
```

and its header's `regenerate with` line records the groups (and `--app-token` on GitHub, not the other flags). Regenerating without `--variable-group` keeps the groups the old pipeline links and says so; pass the option again to replace them. Regenerating also removes any stage or job the run does not generate, including one you added by hand; the run names each in a warning.

## Annotations, summaries and reports

In a GitHub Actions, GitLab CI or Azure Pipelines job (`GITHUB_ACTIONS`, `GITLAB_CI` or `TF_BUILD` is set), opentide adds to its usual output. Nothing has to be configured; `--json` turns all of it off, because stdout then holds the JSON document.

| Provider | Each finding of `validate` and `lint` | Job summary |
|----------|----------------------------------------|-------------|
| GitHub Actions | A workflow command on stdout, which GitHub shows on the line of the pull request's diff: `::error file=objects/rules/sentinel-kql-rule.yaml,line=8,endLine=8,col=8,endColumn=13,title=vocab_unknown::Value "clearr" is not a valid "tlp::1.0" vocabulary entry%0Ahelp: did you mean "clear"?` | Markdown appended to `$GITHUB_STEP_SUMMARY` |
| GitLab CI | None inline: GitLab shows the Code Quality report in the merge request widget on every tier, and on the lines of the diff on GitLab Ultimate | Markdown appended to `opentide-reports/summary.md` in the checkout, kept as an artifact |
| Azure Pipelines | `##vso[task.logissue type=error;sourcepath=…;linenumber=8;columnnumber=8;code=vocab_unknown;]…` (notes have no Azure level and are not sent) | A Markdown file attached with `##vso[task.uploadsummary]` |

On GitHub, which shows 10 annotations of each level per step, opentide writes the errors first, then the warnings, then the notices, 10 of each, and one notice counting the rest; the job summary and code scanning have them all.

The summary of `validate` and `lint` is the outcome line and a table of findings (severity, code linked to its [explanation](../../cli/diagnostics.md), location, message), at most 100 rows. `deploy` adds its plan: the strategies, and the rules per platform and tenant. A dry run (the pull-request job's) lists each rule as `Name (uuid)`; a real deploy lists the UUIDs alone, and a failed rule's name is in the failures table. `validate query` adds the queries sent per tenant. A `deploy` that found no rule to deploy adds a run warning on GitHub and Azure. Paths are relative to the checkout (`GITHUB_WORKSPACE`, `CI_PROJECT_DIR`, `BUILD_SOURCESDIRECTORY`), so they stay right when the workspace is a folder of the repository.

`validate` and `lint` also write their findings as a report file for the provider's code-quality view:

```bash
opentide validate --strict --format sarif --output opentide-reports/validate.sarif
opentide lint --strict --format codequality --output opentide-reports/lint.codequality.json
```

`--format sarif` is SARIF 2.1.0 for GitHub code scanning; each code is a rule whose help is its `opentide explain` page, and a vocabulary typo carries its fix. `--format codequality` is the Code Climate JSON GitLab reads from `artifacts:reports:codequality`. The report is written whatever the outcome, an empty one included, so a fixed finding closes its alert. Findings that name no file (two objects with the same id, for example) are left out of both formats, which need one; the log and the summary still show them. Without `--output` the report is the whole of stdout, with no code frames or annotations. With `--json`, `--output` is required.

`opentide setup ci` writes these into the validate job:

| Provider | Validate job |
|----------|--------------|
| GitHub Actions | `--format sarif` reports, uploaded as the `opentide-reports` artifact, and on a public repository sent to code scanning by a `code_scanning` job that needs `validate`, downloads the artifact and runs `github/codeql-action/upload-sarif@v4`. That job holds only `security-events: write`, so the token that writes alerts never sits next to the platform secrets. The alerts are in the categories `opentide/validate/` and `opentide/lint/` (each SARIF run's `automationDetails.id`); a failed upload never fails the run. Code scanning on a private repository needs GitHub Advanced Security: once it is on, remove `!github.event.repository.private` from the job's `if` |
| GitLab CI | `--format codequality` reports, one per command, merged by `after_script` into `opentide-reports/codequality.json`, the one file `artifacts:reports:codequality` declares; `opentide-reports/` is exposed in the merge request as "opentide reports". The query, staging and production jobs keep `opentide-reports/summary.md` |
| Azure Pipelines | `--format sarif` reports published as the `CodeAnalysisLogs` artifact, which the SARIF SAST Scans Tab extension reads |

Regenerate an existing pipeline with `opentide setup ci <github|gitlab|azure> --yes` to get them.

GitLab Runner uploads a Code Quality report as a single file and fails a job that declares more (`failed to copy content to form: only one file can be sent as raw`, seen on Runner 18.9). The generated validate job therefore writes `validate.codequality.json` and `lint.codequality.json`, and its `after_script` merges them into `opentide-reports/codequality.json` with a short Python script written into the pipeline, which runs on the job's `python` image:

```bash
python3 - opentide-reports/codequality.json \
  opentide-reports/validate.codequality.json opentide-reports/lint.codequality.json <<'PY'
# … reads each report, keeps each fingerprint once, writes the first path
PY
```

`after_script` runs after a failed command too, so the merge request shows the findings of the command that failed. A report that is missing (`lint` never ran because `validate` failed), empty, or cut short by a crash is skipped with a note in the log, so the merged file is always a valid report; an issue whose fingerprint is already in it is kept once. Through 0.20.1 the job declared both files, and on GitLab Runner 18.9 it failed after both commands had passed; regenerate it with `opentide setup ci gitlab --yes`.

## JSON output for gates

Every command accepts `--json` and writes exactly one JSON document to stdout — successes carry `"ok": true`, failures carry `"ok": false` plus `status`, `message`, and the full report. Diagnostics go to stderr. Gate on the process exit code, the `ok`/`status` fields, or both. Under `--json` opentide writes no annotation and no job summary.

```bash
opentide --json validate --strict
```

See [CLI → JSON output](../../cli/index.md) and [exit codes](../../cli/exit-codes.md).

## Documentation in CI

```bash
opentide generate docs --flavor github
```

The generated pipelines run `opentide generate docs --output docs` in a `document` job on the default branch and keep the pages as the `opentide-docs` artifact: `artifacts:paths` on GitLab, `actions/upload-artifact` on GitHub, `PublishBuildArtifacts` on Azure. Download it from the pipeline run, or add a job that publishes it (the pages are Markdown, so a static-site step must render them first). Through 0.20.1 the job rendered the pages and kept nothing, a few minutes of runner time per default-branch pipeline for no output.

The pages preview open pull and merge requests from the inflight shards on the default branch. A preview whose object fails its model check, or whose references stop resolving, is left out with a warning naming its shard, its pull or merge request and the error, and the committed object's page is written: one broken change never fails the job. The `inflight_shards` job checks each changed object the same way before it writes a shard, so an invalid object fails its own pull or merge request's pipeline, with the error, and never reaches the default branch. A job that fails or is cancelled leaves the previous run's pages as they were: `generate` moves its files into place only when a phase succeeds.

The flavor adapts to where the docs are read: `--flavor` if given, else the CI platform running the job (`GITHUB_ACTIONS` → `github`, `GITLAB_CI` → `gitlab`, `TF_BUILD` → `azure_devops`), else the host of the repository's `origin` remote (GitHub, GitLab or Azure DevOps, self-hosted included when the host name says so), else `[flavor] default` in `documentation.toml`, plain CommonMark (`generic`) out of the box. Another CI (Jenkins, CircleCI) no longer selects GitLab. See [`generate docs`](../../cli/generate.md).
