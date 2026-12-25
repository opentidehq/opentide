---
title: Statuses, strategies and tenants
description: Predict which rules a deploy sends, and to which tenants.
---

# Statuses, strategies and tenants

A rule is deployed to a tenant when its status maps to a strategy that the run deploys, and the tenant accepts that strategy. A tenant is one instance of a platform.

```mermaid
flowchart LR
  R["rule block<br/>status: DEVELOPMENT"] -->|"deployment.toml<br/>[[statuses]]"| S["strategy: PREVIEW"]
  S --> Q{"run has<br/>--strategy PREVIEW?"}
  Q -->|no| X["not deployed"]
  Q -->|yes| T{"tenant strategies<br/>include PREVIEW?"}
  T -->|no| X2["not sent to this tenant"]
  T -->|yes| D["deployed to this tenant"]
```

## Statuses

A status is the `status:` label on a rule's platform block. You define the statuses in `deployment.toml`, and each maps to a strategy. A rule's root `status` is for information only.

| Default status | Maps to strategy |
|----------------|------------------|
| `DESIGN` | `INERT` |
| `DEVELOPMENT` | `PREVIEW` |
| `IMPROVING` | `PREVIEW` |
| `STAGING` | `PREVIEW` |
| `ACCEPTANCE` | `PREVIEW` |
| `PRODUCTION` | `RELEASE` |
| `DISABLED` | `DISABLEMENT` |
| `REMOVED` | `DELETION` |

**Status names have no special meaning.** Use your own, and deploy follows the strategy. Your list replaces the default one, so include every status your rules use, and name the one that rules get on merge:

```toml title=".opentide/configurations/deployment.toml"
[[statuses]]
name = "CANARY"
description = "Limited rollout"
strategy = "PREVIEW"

[[statuses]]
name = "LIVE"
description = "In production"
strategy = "RELEASE"

[promotion]
promotion_target = "LIVE"
```

## Strategies

The strategies are fixed:

| Strategy | What it means | Deployed by |
|----------|---------------|-------------|
| `INERT` | Not deployed anywhere | no run |
| `PREVIEW` | Deploy for review, from pull or merge requests | `--strategy PREVIEW` |
| `RELEASE` | Deploy for real, from the default branch | `--strategy RELEASE` |
| `UNIVERSAL` | Deploy from both | `--strategy PREVIEW` and `--strategy RELEASE` |
| `DISABLEMENT` | Keep the rule on the tenant, turned off | `--strategy RELEASE` |
| `DELETION` | Remove the rule | `--strategy RELEASE` |

`--strategy` and a tenant's `strategies` take only `PREVIEW` and `RELEASE`. `--strategy STAGING` fails, and the message says which strategy that status maps to.

## Which rule files a run reads

A deploy reads the rule files your commits changed, not the whole catalogue:

| Where the run is | Rule files read |
|------------------|-----------------|
| Pull or merge request pipeline | Those the request changed, from its merge base |
| Push pipeline | Those the push changed |
| Outside CI | Those the last commit changed, as they are on disk now |
| Any of these, with `--all` | Every rule file |

- Only files directly in the rules folder are read.
- A deleted file is not read. To retire it, see [Deleted and renamed rules](../../cli/deploy-cleanup.md).
- A change to `exclusions.toml` also [selects rules](../../cli/deploy-results.md#exclusions).
- `--all` leaves out rules mapping to `DISABLEMENT` or `DELETION`. Add `--keep-deprecated` to include them.

### Which commits a push covers

A push is compared with the commit the branch held before it, so several commits are all covered. GitHub gives it as `before`, GitLab as `CI_COMMIT_BEFORE_SHA`. A push that creates a branch reads every file of the pushed commit.

The generated Azure pipeline sets `OPENTIDE_PUSH_BASE` from the last successful build of the branch ([details](../workflows/ci-cd-deploys.md#which-commits-an-azure-push-deploys)).

Sometimes there is no such commit: after a force push, on a manual or scheduled GitLab pipeline, or on Azure with the variable unset. The run then compares with the last commit's parent. It warns `This push's diff starts at its last commit's parent`.

If that push held several commits, pass `--all`, or set `OPENTIDE_PUSH_BASE`. It must be an ancestor of `HEAD` (else exit `2`).

Check out the full history. A shallow checkout that lacks a needed commit fails with `Could not find git commit <sha>: the checkout is shallow`.

## Tenants

Each tenant lists the strategies it accepts:

```toml title=".opentide/configurations/platforms/splunk.toml"
# Reviewed changes land here first.
[[tenants]]
name = "splunk-test"
strategies = ["PREVIEW"]

# Merged changes, disables and deletes.
[[tenants]]
name = "splunk-prod"
strategies = ["RELEASE"]

# Only rules that name it.
[[tenants]]
name = "splunk-lab"
manual = true

# No `strategies`: accepts both.
[[tenants]]
name = "splunk-shared"
```

- A rule whose platform block lists `tenants` reaches only those tenants.
- A `manual` tenant receives only the rules that list it.
- Both are still filtered by `strategies`.

A tenant that accepts only `PREVIEW` keeps its test copy of a rule you retire. Remove it by hand, or give the tenant `RELEASE` too.

## The two generated jobs

`opentide setup ci` writes these two deploy jobs. The job names are CI ids, not statuses.

| Job | Runs on | Command |
|-----|---------|---------|
| `deploy_staging` | Pull or merge request | `opentide deploy --strategy PREVIEW` |
| `deploy_production` | Push to the default branch | `opentide deploy --strategy RELEASE --prune` |

The production job also disables or deletes changed rules that map to `DISABLEMENT` or `DELETION`. It retires rules whose file the push deleted ([Deleted rule files](../../cli/deploy-cleanup.md#deleted-rule-files)).

## Promotion on merge

Promotion is on by default. A `RELEASE` run on a push to the default branch rewrites some statuses before deploying. So merging a `DEVELOPMENT` rule deploys it as `PRODUCTION`.

- Promoted: changed rules whose status maps to `INERT`, `PREVIEW` or `UNIVERSAL`.
- Left alone: statuses that map to `RELEASE`, `DISABLEMENT` or `DELETION`.
- Never promotes: other branches, tags, pull requests, `--all`, `--skip-promotion` and runs outside CI.
- `--dry-run` shows the promoted plan and writes nothing.

The new status is `promotion_target` under `[promotion]`, `PRODUCTION` by default. Turn promotion off with `opentide setup --no-promotion` ([configuration](../configuration.md#promotion)).

<Callout type="warn" title="Debug mode promotes every rule">
With `--debug` or `OPENTIDE_DEBUG=1`, the run promotes every file in the rules folder, not only changed ones, and deploys them. A plain `DEBUG` variable does not do this.
</Callout>

### When a run does not promote

The run warns `status promotion skipped` when it cannot tell which branch is which:

- The pushed branch comes from `GITHUB_REF`, `CI_COMMIT_BRANCH` or `BUILD_SOURCEBRANCH`.
- The default branch comes from `OPENTIDE_DEFAULT_BRANCH`, else GitHub's event file or GitLab's `CI_DEFAULT_BRANCH`.

On another CI system, set `CI_COMMIT_BRANCH` and `OPENTIDE_DEFAULT_BRANCH`. Azure has no default-branch variable, so the generated pipelines set it. If you rename your default branch, regenerate the pipeline. A run warns when the variable disagrees with GitHub.

### What happens to your files

Each `status` is replaced in place, keeping line endings and permissions. A rule that reaches no tenant is put back as it was, so no status is committed that was never deployed (`rule_promotion_undone`).

A rule that reached one tenant and failed on another stays promoted. Fix the tenant, then send it again:

```bash
opentide deploy --uuid <uuid> --strategy RELEASE
```

A status written as an anchor, an alias, under a merge key, or with some block-scalar comments is not rewritten (`rule_not_promoted`).

<details>
<summary>Failures and interrupted runs</summary>

- A rewrite that cannot be done, such as a file that is not YAML, fails before anything is written (exit `1`). `--skip-promotion` deploys without it.
- A file edited during the run is left as it is, and the run exits `1`. A file deleted during the run stays deleted.
- A file that cannot be put back fails the run. `failures` gives its `path`: set the status back by hand before you commit.
- Ctrl-C puts the files back. A killed process (`SIGKILL`, or a lost CI runner) puts nothing back.
- `SIGTERM` puts them back with the `opentide` binary on Linux and macOS, and with `pip install` on Linux. It does not with the pip script on macOS, on Windows, or with the npm package. `SIGHUP` does only on Linux.
- A rule with two platform blocks stays promoted in both when either reached a tenant.

</details>

## Worked examples

These use the default statuses and the four Splunk tenants above. "Test" is `splunk-test` and `splunk-shared`; "prod" is `splunk-prod` and `splunk-shared`.

| Change in the pull request | Pull request run | After merge, promotion off | Promotion on (default) |
|----------------------------|------------------|----------------------------|------------------------|
| New rule, `DEVELOPMENT` | test | nothing | promoted, prod |
| Edit a `STAGING` rule | test | nothing | promoted, prod |
| `ACCEPTANCE` to `PRODUCTION` | nothing | prod | prod |
| Edit a `PRODUCTION` rule | nothing | prod | prod |
| `PRODUCTION` to `DISABLED` | nothing | disabled on prod | disabled on prod |
| Edit a `DESIGN` rule | nothing | nothing | promoted, prod |
| Edit a `PRODUCTION` rule listing `tenants: [splunk-lab]` | nothing | `splunk-lab` | `splunk-lab` |

## See why a rule was left out

A dry run lists the tenants each rule would reach:

```bash
opentide --json deploy --dry-run --strategy PREVIEW
# Every rule file.
opentide --json deploy --dry-run --strategy RELEASE --all
```

A run also counts the rules a status kept out, and names the statuses that would deploy. `--json` lists them under `skipped`. With `--debug`, the log shows each choice (`rule_skipped_for_strategy`, `skipping_tenant`).

## Live query checks follow the same rules

`opentide validate query --live` checks each rule on the tenants a deploy would send it to. Without `--strategy` it checks `PREVIEW` and `RELEASE` rules. See [which rules are checked](../../cli/validate-query.md#which-rules-are-checked).

## Moving from deployment plans (0.16 and earlier)

Deployment plans are gone. `--plan`, `DEPLOYMENT_PLAN` and the tenant `deployment` key fail with a message naming the replacement.

| Before | Now |
|--------|-----|
| `opentide deploy --plan STAGING` | `opentide deploy --strategy PREVIEW` |
| `opentide deploy --plan PRODUCTION` | `opentide deploy --strategy RELEASE` |
| `opentide deploy` or `--plan FULL` | `opentide deploy --strategy PREVIEW --strategy RELEASE --all` |
| `DEPLOYMENT_PLAN=...` | unset it, and pass `--strategy` |
| `validate query --live --changed --plan FULL` | `validate query --live --changed` |
| tenant `deployment = "STAGING"` | `strategies = ["PREVIEW"]` |
| tenant `deployment = "PRODUCTION"` | `strategies = ["RELEASE"]` |
| tenant `deployment = "ALWAYS"` | remove the key |
| tenant `deployment = "MANUAL"` | `manual = true` |

Then regenerate your pipeline with `opentide setup ci <github|gitlab|azure>`.

## Related

- [Configuration](../configuration.md#deployment-statuses-and-strategies)
- [`opentide deploy`](../../cli/deploy.md)
- [CI/CD](../workflows/ci-cd.md)
- [Deployment specification](/docs/specifications/specs/deployment/)
