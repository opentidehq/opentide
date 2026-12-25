---
title: CI/CD
description: Check every pull request and deploy on merge with a pipeline opentide writes for GitHub, GitLab or Azure.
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
  scaffold-with-setup: /docs/usage/workflows/ci-cd/#set-up-the-pipeline
  stage-1--validate-every-pull-request: /docs/usage/workflows/ci-cd/#what-runs-when
  stage-2--preview-on-the-pull-request---strategy-preview: /docs/usage/workflows/ci-cd/#what-runs-when
  stage-3--release-on-merge---strategy-release: /docs/usage/workflows/ci-cd/#what-runs-when
  openid-connect-instead-of-a-client-secret: /docs/usage/workflows/ci-cd-options/#sign-in-with-openid-connect-instead-of-a-secret
  gitlab-ci: /docs/usage/workflows/ci-cd/#your-ci-system
  azure-pipelines: /docs/usage/workflows/ci-cd/#your-ci-system
  library-variable-groups: /docs/usage/workflows/ci-cd-options/#azure-library-variable-groups
  json-output-for-gates: /docs/usage/workflows/ci-cd-options/#gate-on-json-output
---

# CI/CD

`opentide setup ci` writes a pipeline for GitHub Actions, GitLab CI or Azure Pipelines. It checks every pull request, deploys changed rules to staging tenants, and releases them when you merge.

## Set up the pipeline

You need a repository (see [Repository setup](../repository-setup.md)) and at least one tenant (one instance of a platform).

<Steps>

<Step>

### Add a platform and a tenant

```bash
opentide setup platforms --sentinel --yes
```

Uncomment the `[[tenants]]` block in `.opentide/configurations/platforms/sentinel.toml` and fill it in. Write each secret as a variable name, such as `"$AZURE_CLIENT_SECRET"`, never as its value. See [credentials](../configuration.md#credentials).

</Step>

<Step>

### Write the pipeline

```bash
opentide setup ci github --yes
```

Use `gitlab` or `azure` for the others. The pipeline reads exactly the variables your tenants name, and lists them at the top of the file.

Re-run `opentide setup ci github --yes` after you add a platform or a tenant, rename a variable, or upgrade opentide.

</Step>

<Step>

### Set the secrets

Add each variable from the top of the file to your CI system's secret store. See [your CI system](#your-ci-system) below, and [Secrets](#secrets) for who can read them.

</Step>

<Step>

### Open a pull request

Commit the pipeline and push a branch. The pull request is checked, then deployed to your staging tenants.

</Step>

<Step>

### Merge

The merge deploys the changed rules to production tenants. It also commits what the deploy recorded, such as rule ids, back to your default branch.

</Step>

</Steps>

<Callout type="info" title="Your first tenant">
Pull requests are checked against the tenants on the default branch, not on the branch. The pull request that adds your first tenant passes without contacting it.
</Callout>

## What runs when

```mermaid
flowchart LR
  pr["Pull request"] --> check["Validate"] --> staging["Staging deploy"]
  staging -->|"review and merge"| prod["Production deploy"]
```

| Job | Runs on | Command | Needs |
|-----|---------|---------|-------|
| Validate | Pull requests, default branch | `opentide validate --strict`, `opentide lint --strict` | Nothing |
| Query check | Pull requests, default branch | `opentide validate query --platform <p> --live --changed` | Platform secrets |
| Backtest | Pull requests | `opentide backtest --changed` | Platform secrets |
| Generate | After validation | `opentide generate` | Nothing |
| Staging deploy | Pull requests into the default branch | `opentide deploy --strategy PREVIEW` | Platform secrets, push access |
| Production deploy | Push to the default branch | `opentide deploy --strategy RELEASE --prune` | Platform secrets, push access |
| Preview shards | Pull requests, default branch | `opentide generate inflight`, then `inflight prune` after merge | Push access |
| Documentation | Default branch | `opentide generate docs` | Nothing |
| Staging cleanup | Closed pull requests, daily | `opentide deploy retire-staging` | Staging secrets, push access |

On GitHub, the query check and backtest are steps of the Validate job. "Push access" means the job commits to your default branch. Preview shards are files under `.opentide/inflight/` that let the documentation show open pull requests.

- A deploy reads only the rule files the pull request or push changed.
- The staging and production jobs run a dry run first, then the deploy.
- While your tenants are still commented out, both deploy jobs pass without deploying.
- On GitHub, a pull request from a fork gets no secrets and is not deployed to staging.

### Which rules each deploy sends

A rule's `status` decides its strategy. These are the default statuses:

| Status | Pull request (`PREVIEW`) | Merge (`RELEASE`) |
|--------|--------------------------|-------------------|
| `DEVELOPMENT`, `IMPROVING`, `STAGING`, `ACCEPTANCE` | Deployed | Promoted to `PRODUCTION`, then deployed |
| `PRODUCTION` | Not deployed | Deployed |
| `DISABLED`, `REMOVED` | Not touched | Disabled or deleted |
| `DESIGN` | Not deployed | Promoted, then deployed |

New rules start in `DEVELOPMENT`, so a new rule reaches staging on its pull request and production on merge. A tenant receives a run only if its `strategies` accept it. `--no-promotion` turns promotion off. See [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

The production deploy also retires rules whose file you deleted (`--prune`). See [Production write-back](./ci-cd-deploys.md#production-write-back).

## Your CI system

<Tabs items={['GitHub', 'GitLab', 'Azure']} groupId="ci">

<Tab value="GitHub">

```bash
opentide setup ci github --yes
```

It writes `.github/workflows/opentide.yml` and `opentide-staging-cleanup.yml`.

- **Secrets:** repository or environment secrets, under **Settings > Secrets and variables > Actions**.
- **Environments:** the deploy jobs use `staging` and `production`. Add required reviewers to `production` if a person must approve releases.
- **Protected default branch:** the deploy jobs push commits. Use [a GitHub App](./ci-cd-deploys.md#pushing-with-a-github-app) if branch protection rejects `GITHUB_TOKEN`.
- **GitHub Enterprise Server:** an older server may reject the workflow. See [Deploys run one at a time](./ci-cd-deploys.md#deploys-run-one-at-a-time).

</Tab>

<Tab value="GitLab">

```bash
opentide setup ci gitlab --yes
```

It writes `.gitlab-ci.yml`. Pipelines run for merge requests and the default branch only, so open a draft merge request to check work in progress.

- **Secrets:** CI/CD variables under **Settings > CI/CD > Variables**, masked, and protected for production.
- **Push access:** turn on **Settings > CI/CD > Job token permissions > Allow Git push requests to the repository**, or see [other credentials](./ci-cd-deploys.md#gitlab-write-back-credentials).
- **Cleanup:** create a pipeline schedule with `OPENTIDE_STAGING_CLEANUP=true`, such as daily at `37 4 * * *`.
- **Backtest notes:** set `OPENTIDE_BACKTEST_TOKEN` to get the [report on the merge request](./ci-cd-nightly.md#where-the-report-goes).
- **Deploy order:** set the resource groups to `oldest_first`. See [Deploys run one at a time](./ci-cd-deploys.md#deploys-run-one-at-a-time).

</Tab>

<Tab value="Azure">

```bash
opentide setup ci azure --yes
```

It writes `azure-pipelines.yml` and `opentide-staging-cleanup.yml`.

- **Secrets:** secret pipeline variables or variable groups. [Link a variable group](./ci-cd-options.md#azure-library-variable-groups) with `--variable-group`.
- **Cleanup:** create a second pipeline from `opentide-staging-cleanup.yml`.
- **Pull requests:** on Azure Repos, add a build validation policy on the default branch. Without it no pull request is deployed to staging.
- **Push access:** the build service needs **Contribute** on the repository. See [other credentials](./ci-cd-deploys.md#azure-write-back-credentials).
- **Deploy order:** add an **Exclusive lock** check, or deploys can overlap.

</Tab>

</Tabs>

## Secrets

Never commit platform credentials. Store them in your CI system and reference them from the platform file as `$VAR` or `${VAR}`.

- Give production secrets to a protected environment only.
- A pull request can edit the pipeline file, which runs with the same secrets. Protect environments, not just variables.
- A pull request cannot send a secret to a tenant it added or changed. See [Tenant configuration on pull requests](./ci-cd-deploys.md#tenant-configuration-on-pull-requests).
- Sentinel and Microsoft Defender can [sign in with OpenID Connect](./ci-cd-options.md#sign-in-with-openid-connect-instead-of-a-secret) instead of a stored secret.

Exactly which variables each step receives is in [Customise the pipeline](./ci-cd-options.md#which-secrets-each-step-gets).

## Turn on more jobs

Add a flag to `setup ci`.

| Flag | Default | Adds |
|------|---------|------|
| `--drift` | Off | A [nightly check](./ci-cd-nightly.md#nightly-drift) for rules changed by hand on a tenant |
| `--exclusions` | Off | A [nightly job](./ci-cd-nightly.md#nightly-exclusions) that applies and cleans up expired exclusions |
| `--sharing` | Off | [Publishing to MISP](./ci-cd-options.md#share-after-the-production-deploy) after each merge |
| `--explorer-pages` | Off | A catalogue explorer on GitHub Pages |
| `--no-backtest` | Backtest on | Removes the [backtest on pull requests](./ci-cd-nightly.md#backtest-on-pull-requests) |
| `--no-staging` | Staging on | Removes the staging deploy and its cleanup |

A re-run keeps your drift, exclusions and backtest choices. Pass `--sharing`, `--explorer-pages` and `--no-staging` every time, or they are lost. See [every flag](../../cli/setup.md#setup-ci).

## Related

- [Deploy jobs in detail](./ci-cd-deploys.md): what each deploy commits, and what to do when a push fails.
- [Backtest and nightly jobs](./ci-cd-nightly.md)
- [Customise the pipeline](./ci-cd-options.md): your own jobs, proxies, skipping deploys.
- [Troubleshooting](../troubleshooting.md)
