---
title: CI/CD
description: Gate detection content on every PR and deploy on merge — GitHub, GitLab, and Azure pipelines with staging, promotion, and secrets.
moved:
  a-slow-tenant-the-query-check-timeout: /docs/usage/workflows/ci-cd-options/#a-slow-tenant-the-query-check-timeout
  annotations-summaries-and-reports: /docs/usage/workflows/ci-cd-options/#annotations-summaries-and-reports
  azure-write-back-credentials: /docs/usage/workflows/ci-cd-deploys/#azure-write-back-credentials
  backtest-on-pull-requests: /docs/usage/workflows/ci-cd-nightly/#backtest-on-pull-requests
  behind-a-proxy-or-a-private-ca: /docs/usage/workflows/ci-cd-options/#behind-a-proxy-or-a-private-ca
  documentation-in-ci: /docs/usage/workflows/ci-cd-options/#documentation-in-ci
  drift-options: /docs/usage/workflows/ci-cd-nightly/#drift-options
  gitlab-write-back-credentials: /docs/usage/workflows/ci-cd-deploys/#gitlab-write-back-credentials
  nightly-drift: /docs/usage/workflows/ci-cd-nightly/#nightly-drift
  nightly-exclusions: /docs/usage/workflows/ci-cd-nightly/#nightly-exclusions
  production-write-back: /docs/usage/workflows/ci-cd-deploys/#production-write-back
  pushing-with-a-github-app: /docs/usage/workflows/ci-cd-deploys/#pushing-with-a-github-app
  skipping-deploys-for-a-catalogue-wide-change: /docs/usage/workflows/ci-cd-options/#skipping-deploys-for-a-catalogue-wide-change
  staging-cleanup: /docs/usage/workflows/ci-cd-deploys/#staging-cleanup
  staging-records: /docs/usage/workflows/ci-cd-deploys/#staging-records
  tenant-configuration-on-pull-requests: /docs/usage/workflows/ci-cd-deploys/#tenant-configuration-on-pull-requests
  tenants-that-accept-both-strategies: /docs/usage/workflows/ci-cd-deploys/#tenants-that-accept-both-strategies
  which-commits-an-azure-push-deploys: /docs/usage/workflows/ci-cd-deploys/#which-commits-an-azure-push-deploys
  your-own-jobs-the-user-owned-region: /docs/usage/workflows/ci-cd-options/#your-own-jobs-the-user-owned-region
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
Hand-written examples below pin `pip install 'opentide==1.5.1'` so a pipeline cannot float onto an accidental `0.x.dev…` local build. `opentide setup ci` is the source of truth.
</Callout>

| Flag | Default | Purpose |
|------|---------|---------|
| `--staging` / `--no-staging` | staging on | Include the staging deploy stage |
| `--backtest` / `--no-backtest` | backtest on | One backtest step per enabled platform that can backtest, on pull requests ([Backtest on pull requests](./ci-cd-nightly.md#backtest-on-pull-requests)) |
| `--drift` / `--no-drift` | drift off | A nightly `opentide drift` run that opens one issue while a tenant is out of step and closes it when it is back in sync ([Nightly drift](./ci-cd-nightly.md#nightly-drift)); `--drift-strategy`, `--drift-platform`, `--drift-schedule`, `--drift-issue` and `--drift-fix-pr` shape it ([Drift options](./ci-cd-nightly.md#drift-options)) |
| `--exclusions` / `--no-exclusions` | exclusions off | A nightly `opentide exclusions hygiene` run ([Nightly exclusions](./ci-cd-nightly.md#nightly-exclusions)); `--exclusions-schedule`, `--exclusions-rearm`, `--exclusions-pr`, `--exclusions-issue` and `--exclusions-unused` shape it |
| `--sharing` / `--no-sharing` | sharing off | On the default branch, after the production deploy, run `opentide share push --changed` on the branch tip |
| `--promotion` / `--no-promotion` | omit (keep the repository's setting) | Whether `opentide deploy` promotes rules; `--no-promotion` writes `[promotion] enabled = false` to `.opentide/configurations/deployment.toml` |
| `--promotion-target` | omit (keep the repository's setting) | Status `deploy` promotes rules to; another status is written to the same `[promotion]` table |
| `--python-version` | `3.12` | CI Python version |
| `--variable-group` | none | Azure only, repeatable: link an Azure DevOps Library variable group (`- group: <name>`) that holds your tenant secrets; `variables:` becomes a list. Ignored with a warning on GitHub and GitLab |
| `--app-token` | off | GitHub only: the jobs that push to the default branch (production, and the in-flight prune) create a GitHub App token (`actions/create-github-app-token`, from the repository variable `OPENTIDE_APP_CLIENT_ID` and the secret `OPENTIDE_APP_PRIVATE_KEY`) and check out and push their write-backs with it instead of `GITHUB_TOKEN` (see [Pushing with a GitHub App](./ci-cd-deploys.md#pushing-with-a-github-app)). Ignored with a warning on GitLab and Azure |
| `--prune` / `--no-prune` | `--prune` | The production job's `RELEASE` preview and deploy pass `deploy --prune`, retiring the rules whose file the push deleted. `--no-prune` only warns about them; the header records it and a regenerate keeps it (see [Production write-back](./ci-cd-deploys.md#production-write-back)) |
| `--stdout` | off | Print the generated pipeline to stdout and write nothing, with no confirmation, so you can diff it against a pipeline you adapted: `opentide setup ci github --stdout \| diff - .github/workflows/opentide.yml`. Warnings still go to stderr; not with `--json` or `--plan` (exit 2) |
| `--default-branch` | `origin/HEAD`, then the checked-out branch, then `init.defaultBranch`, then `main` | Branch that deploys and receives inflight shards (GitHub, Azure; GitLab uses `$CI_DEFAULT_BRANCH`) |

Regenerating replaces the pipeline whole: `setup ci` warns, naming them, when the old file has jobs (on Azure, stages and jobs) the new one does not generate.

The one-shot `opentide setup --ci <github|gitlab|azure>` accepts the same flags. On a repository without `origin/HEAD` whose deploying branch is not checked out, pass `--default-branch`; the result warns when the detected branch is only a guess.

`--sharing` is off unless you pass it or tick "Sharing on the default branch" in the wizard. The generated job runs after the production deploy job, checks out the default branch's tip with full history (not the commit that triggered the run), and runs:

```bash
opentide share push --changed
```

The tip holds the production job's `ci: record production deployment [skip ci]` commit, which records the statuses [promotion](./ci-cd-deploys.md#production-write-back) rewrote. `--changed` diffs from where the triggering push's diff starts (the triggering commit's first parent; on GitLab `CI_COMMIT_BEFORE_SHA` when it is set and not all zeros) to that tip, so a rule merged in `STAGING` and promoted to `PRODUCTION` by this run's deploy is shared in this run. With promotion off the write-back holds only deployment state, and when the deploy has nothing to write back the tip is the triggering commit (or a later push); either way the job shares the push's own changes. A tip that already holds a later push also shares that push's changes; its own run shares them again, as an update.

| CI | Share job ordering | Runs when |
|----|--------------------|-----------|
| GitHub | `needs: [generate, deploy_production]`; checkout `ref: <default branch>` | `!cancelled() && needs.generate.result == 'success'`, `github.event_name == 'push'` and the ref is the default branch |
| GitLab | stage `share` after `deploy`; `needs: [generate, deploy_production]`, `deploy_production` with `optional: true`; script fetches `$CI_DEFAULT_BRANCH` and checks out `FETCH_HEAD` | `CI_COMMIT_BRANCH` is `CI_DEFAULT_BRANCH`, the pipeline is not a merge request, `when: always` |
| Azure | stage `Share` after `Deploy`, `dependsOn: [Generate, Deploy]`; `persistCredentials: true`, script fetches the default branch and checks out `FETCH_HEAD` | `not(canceled())`, `dependencies.Generate.result` is `Succeeded`, `Build.SourceBranch` is the default branch and `Build.Reason` is not `PullRequest` |

The share job waits for the deploy but not for its success: a failed deploy still commits what it recorded, and a share it skipped would never come back, because the next push diffs only its own commits. GitLab cannot ask for "generate passed and deploy finished", so its job runs `when: always` and starts with `opentide validate --strict` on the checkout: a broken catalogue fails the job and shares nothing. A share failure does not affect deploy. Setup does not write `.opentide/configurations/sharing.toml`. Through 0.17.2 the share job ran beside the deploy on the triggering commit, so a rule promoted by that deploy was shared only after a later push changed it; regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`, and share rules promoted before then once with `opentide share push --changed --since <commit>` or a `share push` without `--changed`.

`opentide setup ci` writes the gate from the diagram: `opentide validate --strict`, `opentide lint --strict` (`opentide lint --strict --changed` with [`setup ci --lint-changed`](../../cli/setup.md), for a catalogue that cannot pass lint on every file yet), and query validation for each supported platform. A generated live job guards only the variables that platform's enabled file under `.opentide/configurations/platforms/` references, as opentide resolves them: a tenant `setup` value that is `$VAR` or `${VAR}` as a whole (comments, literal values, including a secret that starts with `$`, and nested values do not count). If one of those variables is unset the step prints the names and exits 2. The step runs `opentide validate query --platform <platform> --live --changed`: it checks only the rule files the pull request, merge request or push changed, the files the deploy job of the same run reads ([which rules are checked](../../cli/validate-query.md#which-rules-are-checked)), so the jobs check out full history. Each changed rule whose status maps to `PREVIEW`, `RELEASE` or `UNIVERSAL` is checked on the tenants a deploy sends it to ([which tenants are checked](../../cli/validate-query.md#which-tenants-are-checked)), so a pull request that edits a rule in `PRODUCTION` status checks it on the tenants accepting `RELEASE` before it merges. On a push the production deploy will promote, a changed rule is checked with its promoted status, on the tenants the deploy sends it to; rules that map to `INERT`, `DISABLEMENT` or `DELETION` send no query. Through 0.16.1 the step checked every rule in the catalogue on every run; regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`. The CLI also exits 2 when the platform has rules but none reaches a configured tenant, so no query was sent. Exit 0 means queries were sent and passed, no changed rule has a block for the platform, or the default branch has no `.opentide/configurations` or no tenant for the platform yet, so nothing was sent ([tenant configuration on pull requests](./ci-cd-deploys.md#tenant-configuration-on-pull-requests)). Exit 1 is the check's own failure. On GitLab, `generate` needs the object validate job and every query-validation job, so deploy cannot start after a failed `opentide validate query`. Every need of a job that has `rules` is `optional: true`, the query jobs and `deploy_production` included: GitLab refuses to create a pipeline whose job needs one its rules left out (`needs job ..., but it was not added to the pipeline`), so through 0.20.1 a `rules:` added to a query job stopped every pipeline. A job that is in the pipeline is still waited for, and must still succeed. Deploy jobs preview with `--dry-run`, then run `opentide deploy --strategy PREVIEW` or `--strategy RELEASE` with `--skip-unconfigured`, so a repository whose `[[tenants]]` block is still commented out exits 0 instead of failing the pipeline. The header lists every credential variable the pipeline reads: for each enabled platform, exactly the `$VAR`s its tenants name in `.opentide/configurations/platforms/`, whatever you called them, and no name that no tenant uses. Only a platform with no tenant configured yet is listed with the names its bundled platform file references. Each step maps only what it uses: a platform's live query step maps that platform's variables and no other platform's (on GitHub, one step per platform in the validate job; the object gate maps none), and the deploy steps, which reach every enabled platform, map the enabled platforms' variables. GitHub maps them from `secrets`, in the `env:` of the steps that reach a tenant (the live query, backtest, dry-run, deploy, cleanup, drift and share steps) and never on a job, so the checkout, `pip install` and the write-back do not see them. Through 1.4.1 the GitHub deploy, share and drift jobs held them for every step; regenerate the workflow. On Azure, each such step maps them from the pipeline's variables in its `env:`, because Azure gives a script no secret variable it does not map; a name the pipeline does not define stays unset. The share job maps the `$VAR`s `.opentide/configurations/sharing.toml` names the same way. A variable the runner or the job sets itself (`PATH`, `HOME`, `CI`, `GITHUB_*`, `RUNNER_*`, `ACTIONS_*`, Azure's `AGENT_*`, `BUILD_*` and `SYSTEM_*`, GitLab's `CI_*`, `OPENTIDE_*`, …) is never mapped, since a secret would replace the runner's value; `setup ci` warns the file that names one, so rename it. GitLab exports its CI/CD variables to every job they are scoped to, and to all of the job: its `before_script`, `pip install` included, sees what the deploy sees, and the generated file cannot narrow that. Masking only hides a value in the log. Limit the credentials that deploy to the `staging/*` and `production` environments, and protect the production ones. The live query and backtest jobs run in no environment, so give them a credential of their own with only the rights those checks need: the same variable name with the environment scope `*`, which GitLab uses where no narrower scope matches. Read access is enough on most platforms; Datadog's live check needs `security_monitoring_rules_write` ([validate](../../cli/validate.md)). The share job runs in no environment either, so keep the sharing keys at `*`. There is no `OPENTIDE_SECRETS` variable. Through 0.28.1 every step that reached a tenant got every platform's variables, those of platforms the repository does not enable included; regenerate the pipeline to map each step's own. Through 0.28.1 the pipelines mapped only the bundled names and Azure mapped none: regenerate with `opentide setup ci <github|gitlab|azure> --yes` after adding a tenant, renaming a variable or enabling a platform. The pipeline maps only the platforms enabled when `setup ci` ran, so until then a platform enabled later deploys without its credentials and fails with `credential_unset` (through 0.28.1 GitHub's deploy jobs mapped every bundled platform's variables).

On GitLab the file sets `workflow:rules` so that pipelines run for merge requests and for the default branch only. Every job then runs in merge request pipelines, and a push to a branch with an open merge request starts one pipeline, not a branch pipeline beside it. A branch is validated once it has a merge request, as GitHub validates pull requests: a push to a branch with no merge request starts no pipeline, so open a draft merge request to validate work in progress. Through 0.16.1 the file had no `workflow:rules`, and a GitLab job with no `rules` defaults to `except: merge_requests`: the merge request pipeline held only `deploy_staging` and `inflight_shards`, whose `needs: generate` named a job that was not added, so GitLab refused to start it (`'deploy_staging' job needs 'generate' job, but it was not added to the pipeline`) and the staging deploy never ran.

The staging job commits only its inflight records ([Staging records](./ci-cd-deploys.md#staging-records)), never a shard. On a built-in platform, the next run of the pull request finds a rule an earlier run created, through the [inflight id record](../../cli/deploy-state.md#pull-request-runs-the-inflight-id-record) or by the opentide marker deploy wrote into it, and updates it instead of creating a second one ([Rules found by their marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker)); [`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) deletes the staging copy once the change closes without merging, on the platforms it lists. On a platform plugin, a deploy in CI other than `--strategy RELEASE` on a push refuses to create a rule that has no recorded id (`deployment_state_unpersisted`, before any vendor call), because the id would be lost with the runner and the next run would create the rule again; the production job creates it after merge. Updates and deletes of rules that already have an id still run. See [Creates outside the production job](../concepts/deployment-state.md#creates-outside-the-production-job).

## Stage 1 — validate every pull request

This is the non-negotiable gate. Object validation needs no secrets. The live query check sends each changed rule's queries to its tenants, so it needs the platform credentials, and `--changed` diffs from the pull request's merge base, so the checkout needs full history. The sketches below are minimal: `opentide setup ci` is the source of truth. Among other things, it replaces `.opentide/configurations` with the default branch's copy before any step that uses a credential ([tenant configuration on pull requests](./ci-cd-deploys.md#tenant-configuration-on-pull-requests)), which these sketches do not.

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
      - run: pip install 'opentide==1.5.1'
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
      - run: pip install 'opentide==1.5.1'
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
      - run: pip install 'opentide==1.5.1'
      - run: opentide deploy --strategy RELEASE --dry-run
      - run: opentide deploy --strategy RELEASE
        env:
          AZURE_TENANT_ID: ${{ secrets.AZURE_TENANT_ID }}
          AZURE_SUBSCRIPTION_ID: ${{ secrets.AZURE_SUBSCRIPTION_ID }}
          AZURE_CLIENT_ID: ${{ secrets.AZURE_CLIENT_ID }}
          AZURE_CLIENT_SECRET: ${{ secrets.AZURE_CLIENT_SECRET }}
          AZURE_WORKSPACE_ID: ${{ secrets.AZURE_WORKSPACE_ID }}
```

Promotion rewrites rule files, and the platforms that keep vendor ids record each new rule's id under `.opentide/states/deployment/`. This sketch leaves both on the runner; the generated production job commits them back to the default branch ([production write-back](./ci-cd-deploys.md#production-write-back)).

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

The ids are not secrets, so they can be repository variables. `setup ci` does not write `id-token: write` or this mapping yet, so add them to the job; a regenerate rewrites the generated jobs, so apply them again after one, or run the deploy from a job of your own in [the user-owned region](./ci-cd-options.md#your-own-jobs-the-user-owned-region). The runner sets the two `ACTIONS_ID_TOKEN_*` variables itself, so the pipeline never maps them from secrets. `setup ci` warns that a tenant names them, and that the job needs `id-token: write`, instead of its "rename the variable" warning for other runner variables. A pull request from a fork gets no token, as it gets no secrets. GitLab CI gives a job an `id_tokens` variable to set `federated_token` from, and Kubernetes a token file for `federated_token_file`.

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
    - pip install 'opentide==1.5.1'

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
  - script: pip install 'opentide==1.5.1'
  - script: opentide validate --strict
  - script: opentide validate query --platform sentinel --live --changed
  - script: opentide deploy --strategy RELEASE
    # A custom condition replaces the default succeeded(): keep it, or a failed check still deploys.
    condition: and(succeeded(), eq(variables['Build.SourceBranch'], 'refs/heads/main'))
```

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
    value: "1.5.1"
```

and its header's `regenerate with` line records the groups (and `--app-token` on GitHub, not the other flags). Regenerating without `--variable-group` keeps the groups the old pipeline links and says so; pass the option again to replace them. Regenerating also removes any stage or job the run does not generate, including one you added by hand; the run names each in a warning.

## JSON output for gates

Every command accepts `--json` and writes exactly one JSON document to stdout — successes carry `"ok": true`, failures carry `"ok": false` plus `status`, `message`, and the full report. Diagnostics go to stderr. Gate on the process exit code, the `ok`/`status` fields, or both. Under `--json` opentide writes no annotation and no job summary.

```bash
opentide --json validate --strict
```

See [CLI → JSON output](../../cli/index.md) and [exit codes](../../cli/exit-codes.md).
