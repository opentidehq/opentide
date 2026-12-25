---
title: Backtest and nightly jobs
description: Estimate alert volume on pull requests, catch changes made on a tenant and apply expired exclusions every night.
---

# Backtest and nightly jobs

`opentide setup ci` can add three checks to the basic pipeline. The backtest is on by default; the two nightly jobs are off until you ask for them.

| Job | Turn on or off | What it tells you |
|-----|----------------|-------------------|
| Backtest | `--backtest` (default), `--no-backtest` | How many alerts a changed rule would raise |
| Drift | `--drift`, `--no-drift` | Which rules on a tenant no longer match the repository |
| Exclusions | `--exclusions`, `--no-exclusions` | Which exclusions expired or are about to |

## Backtest on pull requests

Each enabled platform that can backtest gets one step in the validate job, run on pull requests only:

```bash
opentide backtest --changed --platform splunk --format markdown --output opentide-reports/backtest-splunk.md
```

It reads tenants and deploys nothing. Like the query check, it uses the default branch's configuration, so a pull request cannot change tenants or [budgets](../concepts/alert-budgets.md). `[skip deploy]` leaves it out.

HarfangLab, Sysdig and Bitdefender have no backtest, so they get no step.

### Where the report goes

| CI | Report |
|----|--------|
| GitHub | The run's step summary |
| GitLab | A note on the merge request, updated on each run, and a job artifact |
| Azure | A build summary |

On GitLab, the note needs the variable `OPENTIDE_BACKTEST_TOKEN`: a masked project access token with the `api` scope. Without it, or if posting fails, the report stays an artifact and the job does not fail for that.

<details>
<summary>Protect the GitLab note token</summary>

Use a project access token, not a personal one, with the lowest role that can comment (Reporter), and rotate it. Anyone who edits `.gitlab-ci.yml` in a merge request can print an unprotected variable. A protected one does not reach merge requests from unprotected branches.

</details>

### When the step fails

It fails on any non-zero exit: `1` for a result at `error`, `2` for a usage error or a broken `backtest.toml`.

A tenant with unset or refused credentials is `unreachable`, and the report names the variables to set. This happens on pull requests from forks. It fails the step only when your budget sets `breach = "error"`. The default, `"warning"`, fails nothing, and `unmeasured = "warning"` reports unreachable tenants without failing.

A backtest can use [its own read-only credential](../configuration.md#a-read-only-credential-for-backtests). When the default branch has no `.opentide/configurations` yet, the step exits `0` without measuring.

The generated pipelines schedule no backtest. Run `opentide backtest --calibrate` or `--all` on your own schedule.

## Nightly drift

A rule edited, disabled or deleted in the console differs from the repository until someone deploys it again. `--drift` adds a nightly [`opentide drift`](../../cli/drift.md) run that finds these:

```bash
opentide setup ci github --drift --yes
```

The run reads tenants with the production credentials and never writes to them. It fails on drift (`drift_found`), on rules it could not read (`drift_incomplete`) and when it could not compare at all. Platforms that cannot be read back are listed as `unsupported`. The Markdown report is the job summary and, with the JSON report, an artifact.

### Where it runs

| CI | File | Starts | Where you see drift |
|----|------|--------|---------------------|
| GitHub | `.github/workflows/opentide-drift.yml` | `17 3 * * *` (UTC), or by hand | One issue labelled `opentide-drift`, closed once in sync |
| GitLab | `drift` job in `.gitlab-ci.yml` | A pipeline schedule you create with `OPENTIDE_DRIFT=true` | One issue, if `OPENTIDE_DRIFT_TOKEN` is set; else the job only fails |
| Azure | `opentide-drift.yml` | `17 3 * * *` (UTC), or by hand | No issue: the run fails and publishes `opentide-drift` |

`OPENTIDE_DRIFT_TOKEN` is a GitLab project access token with the `api` scope. opentide edits and closes only issues it wrote (they start with `<!-- opentide-drift -->`), so your own issues under that label are safe. A run that compared nothing leaves the issue alone.

For a manual run you can narrow the scope: inputs `platform` and `tenant` on GitHub and Azure, or `OPENTIDE_DRIFT_PLATFORM` and `OPENTIDE_DRIFT_TENANT` on GitLab.

<details>
<summary>How it avoids reading a tenant during a deploy</summary>

On GitHub the job waits up to 30 minutes for queued or running deploy jobs, then fails if one is still running. On Azure, add an **Exclusive lock** check to the environment, which the matching deploy job also holds. On GitLab it shares the deploy's resource group.

With [a tenant that accepts both strategies](./ci-cd-deploys.md#tenants-that-accept-both-strategies), GitHub and Azure can still read it mid-deploy. A later run clears such a finding.

</details>

### Drift options

| Option | Default | Effect |
|--------|---------|--------|
| `--drift-strategy` | `RELEASE` | `RELEASE` compares production tenants, `PREVIEW` staging tenants |
| `--drift-platform <id>` | All enabled | Repeatable. Only these platforms, and only their secrets |
| `--drift-schedule` | `17 3 * * *` | Five cron fields, UTC. On GitLab, the cron to enter in the schedule |
| `--no-drift-issue` | Issue on | Never open, update or close an issue |
| `--drift-fix-pr` | Off | Open a pull request with tenant changes to keep |

- The strategy is fixed when the file is written, so `all` is refused. Check the other one by hand with `opentide drift --strategy PREVIEW`.
- A `PREVIEW` run first prunes preview shards the default branch already holds, without committing anything.
- A platform the repository does not enable, or a bad cron, is a usage error.
- Azure files no issue, so `--no-drift-issue` has no effect there.

The file records these options and a regenerate keeps them. Give a flag again to change it. `--no-drift` then `--drift` returns to the defaults.

### Keep changes made on a tenant

`--drift-fix-pr` runs `opentide drift fix --only repository --yes`. Findings whose [drift policy](../../cli/drift.md) says `repository` go to a branch `opentide/drift-fix-<date>`, with one pull request labelled `opentide-drift-fix`. It never commits to the default branch. `drift_unresolved` keeps the pull request; other failures fail the job. `--no-drift-fix-pr` turns it off.

<Callout type="warn" title="The fix needs write access">
GitHub: allow Actions to create pull requests in the repository settings. GitLab: `OPENTIDE_DRIFT_TOKEN` also needs `write_repository`. Azure: the build service needs Contribute, Create branch and Contribute to pull requests.
</Callout>

A pull request opened with `GITHUB_TOKEN` starts no workflow.

## Nightly exclusions

An [exclusion](../concepts/exclusions.md) that expired stays on the tenant until the rule is deployed again. `--exclusions` adds a nightly `opentide-exclusions` job that runs [`opentide exclusions hygiene`](../../cli/exclusions.md#hygiene):

1. It deploys the rules whose exclusions changed, and commits the deployment state.
2. It keeps one issue labelled `opentide-exclusions`, by owner: entries about to expire, entries beyond `max_lifetime` and rules it could not deploy.
3. It opens one pull request on `opentide/exclusions-expired` that removes expired entries. Merge it, or renew an entry instead.
4. It writes a report. The job fails when a rule could not be deployed.

It leaves a [clean-up branch with your commits](../../cli/exclusions.md#the-clean-up-branch) alone. It edits and closes only issues it wrote.

### Where it runs

| CI | File | Starts | Issue and pull request |
|----|------|--------|------------------------|
| GitHub | `.github/workflows/opentide-exclusions.yml` | `30 0 * * *` (UTC), or by hand | Both, with the workflow's token |
| Azure | `opentide-exclusions.yml` | `30 0 * * *` (UTC) | No issue (the run fails instead); pull request with `System.AccessToken` |
| GitLab | Job in `.gitlab-ci.yml` | A pipeline schedule you create with `OPENTIDE_EXCLUSIONS=true` | Both, with `OPENTIDE_EXCLUSIONS_TOKEN` (`api` and `write_repository`) |

The job uses the production credentials and environment. **A required reviewer on `production` must approve each run, and the expired exclusion keeps applying until then.**

With `--no-exclusions-rearm` the job only reports, and holds no credential. On GitHub, the pull request needs the setting *Allow GitHub Actions to create and approve pull requests*, and it starts no workflow.

### Find exclusions that do nothing

`--exclusions-unused 30d` also backtests deployed rules over 30 days and lists [exclusions that removed nothing](../../cli/exclusions.md#exclusions-that-removed-nothing). The issue stays open while there is one. On Azure they are only a warning.

It needs the tenants' backtest credentials and holds the production deploy's lock while measuring, for at most `[backtest] timeout` (30 minutes by default).

`--exclusions-schedule`, `--exclusions-rearm`, `--exclusions-pr` and `--exclusions-issue` change the job. The file records them and a regenerate keeps them.

## Related

- [CI/CD](./ci-cd.md)
- [`opentide drift`](../../cli/drift.md)
- [`opentide exclusions`](../../cli/exclusions.md)
- [Alert budgets](../concepts/alert-budgets.md)
