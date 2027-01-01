---
title: opentide deploy
description: Preview what your rules would change on each tenant, then send them.
moved:
  a-real-run: /docs/cli/deploy-results/#a-real-run
  attck-techniques: /docs/cli/deploy-results/#attck-techniques
  carbon-black-cloud-reports: /docs/usage/platforms/carbon-black-cloud/#carbon-black-cloud-reports
  connectors-and-status-promotion: /docs/usage/concepts/statuses-and-strategies/#promotion-on-merge
  deleted-rule-files: /docs/cli/deploy-cleanup/#deleted-rule-files
  deploy-change-states: /docs/cli/deploy-state/#deploy-change-states
  deploy-migrate-state: /docs/cli/deploy-state/#deploy-migrate-state
  deploy-replay-state: /docs/cli/deploy-state/#deploy-replay-state
  deploy-retire-staging: /docs/cli/deploy-cleanup/#deploy-retire-staging
  exclusions: /docs/cli/deploy-results/#exclusions
  falco-macros-and-lists: /docs/usage/platforms/sysdig/#falco-macros-and-lists
  folding-the-inflight-id-records: /docs/cli/deploy-state/#folding-the-inflight-id-records
  microsoft-defender-rules: /docs/usage/platforms/microsoft-defender/#microsoft-defender-rules
  microsoft-defender-techniques: /docs/usage/platforms/microsoft-defender/#microsoft-defender-techniques
  output: /docs/cli/deploy-results/#output
  payloads: /docs/cli/deploy-results/#payloads
  pull-request-runs-the-inflight-id-record: /docs/cli/deploy-state/#pull-request-runs-the-inflight-id-record
  rules-found-by-their-marker: /docs/cli/deploy-cleanup/#rules-found-by-their-marker
  sentinel-techniques: /docs/usage/platforms/sentinel/#sentinel-techniques
  splunk-search-macros: /docs/usage/platforms/splunk/#splunk-search-macros
  splunks-renamed-rules: /docs/usage/platforms/splunk/#splunks-renamed-rules
  two-deploys-of-one-workspace: /docs/cli/deploy-results/#two-deploys-of-one-workspace
  verification: /docs/cli/deploy-results/#verification
---

# opentide deploy

`opentide deploy` sends your detection rules to tenants (a tenant is one instance of a platform). Run [`opentide validate`](./validate.md) first, then preview with `--dry-run`.

## Preview a deploy

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all"
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  CI key used outside CI  …000000000001  status STAGING

Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete
  help: add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
warning: sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop
dry run, nothing sent
```

A dry run writes nothing and needs no credentials. `--strategy PREVIEW` picks the rules that are in review, and `--all` reads every rule file.

Here no tenant is set up yet, so the plan says how to add one.

In a plan, `+` creates a rule, `~` updates it, `-` disables it and `×` deletes it. [Deploy results](./deploy-results.md#output) lists every row.

## Deploy from CI

Most teams deploy from the pipeline that [`opentide setup ci`](./setup.md#setup-ci) writes:

| When | Command | What it does |
|------|---------|--------------|
| Pull or merge request | `opentide deploy --strategy PREVIEW` | Sends changed preview rules to tenants that accept `PREVIEW` |
| Merge to the default branch | `opentide deploy --strategy RELEASE --prune` | Sends changed release rules, and disables or deletes retired ones |

A real run needs:

- The platform enabled in `.opentide/configurations/platforms/<id>.toml`.
- At least one `[[tenants]]` block in that file.
- Credentials, usually environment variables that the file names ([Configuration](../usage/configuration.md#credentials)).

<Callout type="warn" title="Commit .opentide/states/">
Some platforms give each rule their own id, and opentide saves it under `.opentide/states/`. Commit that folder after a real run. Without it, a later run can create duplicates or fail to delete a rule. See [Deployment state](../usage/concepts/deployment-state.md).
</Callout>

## Which rules are sent

A rule reaches a tenant when all three of these match:

1. **The rule's `status` maps to a strategy** in `deployment.toml`. By default `DEVELOPMENT`, `IMPROVING`, `STAGING` and `ACCEPTANCE` map to `PREVIEW`, and `PRODUCTION` maps to `RELEASE`.
2. **The run deploys that strategy.** A `RELEASE` run also disables or deletes rules mapping to `DISABLEMENT` or `DELETION`.
3. **The tenant accepts it.** A tenant's `strategies` list says which runs reach it. By default it takes both.

A run reads only the rule files your commits changed, unless you pass `--all`, `--uuid` or `--file`. [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md) has examples.

## Options

`--json` and the other [global options](./global-options.md) go before `deploy`.

### Choose the rules

| Flag | What it does |
|------|--------------|
| `--strategy` | Required, repeatable: `PREVIEW` or `RELEASE`. A status name such as `STAGING` is refused, and an empty value reads as no flag |
| `--platform` | Deploy to one platform. Without it, every platform your workspace enables |
| `--all` | Read every rule file, not only the changed ones |
| `--uuid` | Read the rule with this `metadata.uuid` (repeatable, any letter case) |
| `--file` | Read this rule file (repeatable): a file name, or a path from the current directory or the workspace |
| `--wide` | Send rules whatever their status, `INERT` included, to tenants accepting the run's strategies |
| `--keep-deprecated` / `--drop-deprecated` | Include or leave out rules to disable or delete. Default: included, but left out with `--all` |

`--wide` does not change what happens to rules mapping to `DISABLEMENT` or `DELETION`: `--keep-deprecated` still decides.

### Control the run

| Flag | What it does |
|------|--------------|
| `--dry-run` | Print the plan and compile each rule. Nothing is written |
| `--prune` | With `--strategy RELEASE`: delete deployed rules whose file is gone ([Deleted rule files](./deploy-cleanup.md#deleted-rule-files)) |
| `--retire-definitions` | With `--strategy RELEASE`: delete the macros and lists you removed from a platform file |
| `--skip-promotion` | Do not [promote statuses](../usage/concepts/statuses-and-strategies.md#promotion-on-merge) |
| `--verify` / `--no-verify` | Read each written rule back and compare it ([Verification](./deploy-results.md#verification)). On by default |
| `--strict` | Exit `1` when a written rule is unverified or cannot be read back |
| `--skip-unconfigured` | Exit `0` when every platform with rules to deploy has no `[[tenants]]` block |
| `--allow-bulk` | Allow more changes on a tenant than the [bulk limit](#bulk-changes) |

`--prune` and `--retire-definitions` cannot be combined with `--uuid` or `--file` (exit `2`).

`--retire-definitions` covers [Sysdig Falco macros and lists](../usage/platforms/sysdig.md#falco-macros-and-lists) and [Splunk search macros](../usage/platforms/splunk.md#splunk-search-macros). Without it, they are only reported as `retirable`.

### CI state files

| Flag | What it does |
|------|--------------|
| `--change-states FILE` | Read which pull requests merged, from [`deploy change-states`](./deploy-state.md#deploy-change-states) |
| `--persist-state-externally` | Make a CI run other than the production job write `.opentide/states/` |

The generated production job passes `--change-states` for you. A file that cannot be read fails the run (`change_states_invalid`).

Pass `--persist-state-externally` only if your pipeline commits `.opentide/states/` itself. It also allows a [platform plugin](../sdk/platforms.md#platform-plugins) to create rules from such a run.

## Selecting rules

`--uuid` and `--file` deploy the rules you name instead of the changed ones. An editor's "preview this rule" button runs this, here for the [tutorial](../usage/tutorial.md) rule:

```bash
opentide --json deploy --dry-run --strategy PREVIEW --uuid 00000000-0000-4000-8003-000000000001
```

The `plan` and `payloads` hold only that rule, and `scope` says `selected`:

```json output-of="opentide --json deploy --dry-run --strategy PREVIEW --uuid 00000000-0000-4000-8003-000000000001"
{
  "scope": "selected",
  "dry_run": true,
  "plan": { "sentinel": ["00000000-0000-4000-8003-000000000001"] }
}
```

- Both flags repeat and add up.
- No git diff is read, and a `RELEASE` run does not promote statuses.
- Statuses and tenant `strategies` still apply. Add `--wide` to ignore the status.
- With `--all`, either flag is a usage error: exit `2`, `usage_error`.
- A value that matches no rule exits `1` before anything is planned, and `unmatched` lists it.
- Only files directly in the rules folder can be selected.

## Bulk changes

A rename or reformat of many rule files could redeploy your whole catalogue. A run therefore stops when one tenant would get more than 50 rule changes. It sends nothing and exits `2` with `deploy_bulk_refused`.

The message names each tenant and its count, and `--json` lists them under `bulk`. This sample is illustrative, not captured output:

```json illustrative
{
  "ok": false,
  "status": "failed",
  "message": "Nothing was sent. sentinel tenant 'prod' would change 120 rules (the limit is 50). …",
  "exit_code": 2,
  "failure": { "code": "deploy_bulk_refused", "message": "…", "argument": "--allow-bulk" },
  "bulk": { "limit": 50, "tenants": [{ "platform": "sentinel", "tenant": "prod", "changes": 120 }] }
}
```

To go on, check the diff, then pass `--allow-bulk` or set `OPENTIDE_ALLOW_BULK` to `1`, `true`, `yes` or `on`. In CI, set it from something a reviewer chose, such as a merge request label. The generated pipelines do not set it.

Change the limit, or turn it off with `0`:

```toml title=".opentide/configurations/deployment.toml"
[deployment]
max_changed_rules = 50
```

- Every rule the plan sends counts, including `--prune` deletions and rules that turn out unchanged.
- `--all` is exempt, because you asked for every file. The deletions of `--all --prune` still count.
- A dry run warns that a real run would stop, lists `bulk`, and keeps its exit code.

## Unchanged rules

A deploy does not rewrite a rule the tenant already holds as this run would write it. Its row reads `✓ unchanged`, with or without `--all`.

On Elastic, Sentinel, Splunk, Microsoft Defender, Google SecOps, CrowdStrike, Sysdig, Datadog and Carbon Black Cloud, deploy reads the rule first. It writes only when something opentide sends differs. The other platforms get every selected rule:

| Platform | Why it is always written |
|----------|--------------------------|
| SentinelOne, Bitdefender, Exabeam | Updates go by the stored id with no comparison, so a changed rule is never missed |
| Graylog | Graylog adds ids and defaults to what it stores, so opentide does not compare |
| HarfangLab | Sigma rules are written without a lookup, YARA files at their stored id or by their marker |

### Settings you remove from a rule

| Platform | On the next deploy |
|----------|--------------------|
| Sentinel | The rule is replaced, so the setting is removed |
| Elastic | The rule is replaced, so the setting returns to Kibana's default |
| Microsoft Defender | The property returns to its default or to empty, [with exceptions](../usage/platforms/microsoft-defender.md) |
| Splunk | A setting removed from `advanced` keeps its value on the tenant. Clear it in Splunk |
| Google SecOps | A `run_frequency` you removed keeps its value on the tenant |
| CrowdStrike | Removing the schedule's `end` deletes the rule and creates it again, with a new id |

On Elastic, a rule with no `actions` or `exceptions` table keeps what was set in Kibana. A change of rule type deletes and recreates the rule ([Elastic](../usage/platforms/elastic.md)).

## Troubleshooting

For an authentication error, see [Troubleshooting](../usage/troubleshooting.md#deploy-fails-with-an-authentication-error). Each [platform page](../usage/concepts/platforms.md) covers its own errors.

### A rule was not deployed

Check these in order:

1. **Status.** A `PREVIEW` run skips `PRODUCTION`, a `RELEASE` run skips `DEVELOPMENT` unless it is promoted, and `INERT` never deploys.
2. **Tenant.** A tenant with `strategies = ["RELEASE"]` never receives a `PREVIEW` run.
3. **Commit.** Outside CI, deploy reads the last commit only. Commit the rule, or pass `--all`.
4. **Folder.** The file must sit directly in `objects/rules/`.
5. **Platform.** It must be enabled. The log says `system_disabled_for_deploy`, and `opentide validate` warns `platform_not_enabled`.

The run counts the rules a status kept out, and `--json` lists them under `skipped`. With `--debug`, the log names each status and tenant it skipped.

### Nothing was deployed

| Message | What to do |
|---------|------------|
| `No rule file changed in this run's commits; …` | Pass `--all` to deploy every rule. The run exits `0` |
| `No rule this run read has a status that maps to its strategies` | Change a status, or run the other `--strategy` |
| `HEAD names no commit yet …` | Commit the rules, or pass `--all`, `--uuid` or `--file` |
| `N uncommitted object files are not in scope (…)` | Commit them, or deploy them with `--file` |
| `rule file(s) in subfolders of objects/rules are not deployed` | Move the files up into `objects/rules/` |
| `… needs a git checkout` | Run inside the repository, or pass `--all` |
| `HEAD names no commit that can be read` | The clone is damaged, or its objects are elsewhere. Clone again, or pass `--all` |
| `… uses SHA-256 object names` or `… the reftable reference format, which opentide cannot read` | Run in a SHA-1 clone with the files reference format, or pass `--all` |

A new repository with no rules yet reports `skipped` with exit `0`.

### The command is refused

| Message | What to do |
|---------|------------|
| `--strategy "STAGING" is not a deployable strategy` | Pass `PREVIEW` or `RELEASE`. The message says which strategy the status maps to |
| `--plan was removed` or `DEPLOYMENT_PLAN was removed` | Pass `--strategy` instead ([mapping](../usage/concepts/statuses-and-strategies.md#moving-from-deployment-plans-016-and-earlier)) |
| `the tenant key 'deployment' was removed …` | Replace the key with `strategies` or `manual`, as the message says |

A real run with rules for a platform that has no `[[tenants]]` block exits `1` and names the file to edit.

### CI cannot find the changes

| Message | What to do |
|---------|------------|
| `No Source Commit Found`, or `the checkout is shallow` | Fetch full history (GitLab: `GIT_DEPTH: "0"`) |
| `This push's diff starts at its last commit's parent` | See [Which rule files a run reads](../usage/concepts/statuses-and-strategies.md#which-rule-files-a-run-reads) |
| `status promotion skipped: …` | See [Promotion on merge](../usage/concepts/statuses-and-strategies.md#promotion-on-merge) |

Other diff errors name the CI variables that are missing, such as `GITHUB_BASE_REF` or `CI_COMMIT_SHA`. Run deploy in a pipeline type that sets them.

### A rule failed or has a warning

| Code | What to do |
|------|------------|
| `external_id_in_rule` | Run [`deploy migrate-state`](./deploy-state.md#deploy-migrate-state) and commit the result |
| `external_id_missing` | Nothing was found to disable or delete. If the tenant still has the rule, remove it by hand |
| `<platform>_rule_duplicated` | Several rules on the tenant carry this rule's marker. Delete all but one, then deploy again |
| `<platform>_rule_lookup_failed` | Listing the tenant's rules failed, so nothing was created. Fix access and deploy again |
| `deployment_state_ignored` | `.gitignore` hides `.opentide/states/deployment/`. Ignore `.opentide/states/sharing.jsonl` instead |
| `deployment_state_unpersisted` | This CI run could not save the new id. The production job creates the rule after merge |
| `deployment_state_shard_kept` | A pull request run left a rule that production may own. The production run handles it after merge. Or a run left a macro or list that [another workspace](./deploy-cleanup.md#macros-and-lists-in-several-workspaces) has |
| `exclusion_unsupported` | The platform or rule kind takes no exclusions. Remove the exclusion or change its targets |
| `deploy_unverified`, `verify_unreadable` | See [Verification](./deploy-results.md#verification) |
| `bitdefender_yara_rule_limit` | The tenant is at its YARA rule limit ([Bitdefender](../usage/platforms/bitdefender.md)) |
| `sysdig_rule_shared` | Another open pull request holds the rule ([Sysdig](../usage/platforms/sysdig.md)) |

[Deployment state](../usage/concepts/deployment-state.md#errors) lists the other `deployment_state_*` codes. Compile errors (`compile_*`) are under [Payloads](./deploy-results.md#rules-that-would-fail).

## Other subcommands

| Command | What it does |
|---------|--------------|
| [`deploy migrate-state`](./deploy-state.md#deploy-migrate-state) | Moves vendor ids out of rule files |
| [`deploy change-states`](./deploy-state.md#deploy-change-states) | Asks your forge which pull requests merged |
| [`deploy replay-state`](./deploy-state.md#deploy-replay-state) | Recovers state after a failed CI write-back |
| [`deploy retire-staging`](./deploy-cleanup.md#deploy-retire-staging) | Deletes the copies of pull requests closed without merging |

### deploy metadata

This command is reserved and hidden from `--help`. It deploys nothing and exits `2`, so do not use it to push lookup tables.

```bash
opentide deploy metadata --platform splunk
opentide --json deploy metadata --platform splunk
```

```text output-of="opentide deploy metadata --platform splunk" exit=2
error: Metadata deployment is not implemented for splunk
```

```json output-of="opentide --json deploy metadata --platform splunk" exit=2
{
  "error": "Metadata deployment is not implemented for splunk",
  "ok": false,
  "status": "failed",
  "message": "Metadata deployment is not implemented for splunk"
}
```

## Deploy from Python or an agent

```python
from opentide import Workspace

ws = Workspace.open(".")
# A dry run for one rule: nothing is sent.
plan = ws.deploy_plan(uuids=[uuid], platform="sentinel", strategies=["PREVIEW"])
```

- **Python:** [`Workspace.deploy_plan`](../sdk/workspace.md#plan-a-deploy) is the dry run. For a real deploy, call `ws.run_json(["deploy", "--uuid", uuid, "--platform", "sentinel", "--strategy", "RELEASE"])`.
- **Verification:** `run_json` verifies as the CLI does. `Connection.deploy` writes one rule and reads nothing back.
- **MCP:** `deploy_rule(uuid, platform, dry_run=True)` deploys one rule, and is a dry run by default. It uses the strategy of the rule's status.

## Related

- [Deploy results](./deploy-results.md)
- [Deleted and renamed rules](./deploy-cleanup.md)
- [Deploy state commands](./deploy-state.md)
- [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md)
