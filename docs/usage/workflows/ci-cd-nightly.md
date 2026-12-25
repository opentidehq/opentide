---
title: Backtest and nightly jobs
description: The nightly drift and exclusions jobs, and the backtest on pull requests.
---

# Backtest and nightly jobs

## Backtest on pull requests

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

## Nightly drift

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

### Drift options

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
A tenant that accepts both strategies is written by both deploy jobs ([Tenants that accept both strategies](./ci-cd-deploys.md#tenants-that-accept-both-strategies)). On GitLab the drift job holds the same group as the deploy jobs, so it cannot read such a tenant halfway through a write. On GitHub and Azure Pipelines the deploy jobs hold no common lock ([#3680](https://github.com/opentidehq/opentide/issues/3680)): the drift job can read such a tenant while the other strategy's deploy writes it, so it can show a finding that a later run clears; a write-back of it is a pull request a person reviews. On GitHub the job waits for any `Deploy Production` job on the default branch and any `Deploy Staging` job on any branch, in either scope, which narrows that window and does not close it.
</Callout>

Each option is recorded in the `regenerate with` line of the generated header, and a regenerate keeps it, as `--prune` is kept (`keeping --drift-strategy PREVIEW … from .github/workflows/opentide.yml`): a flag given again replaces its value, `--no-drift-fix-pr` and `--drift-issue` turn those two back, and `--no-drift` followed by `--drift` starts over with the defaults. A default value is not recorded.

## Nightly exclusions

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
