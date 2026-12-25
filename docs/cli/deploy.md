---
title: opentide deploy
description: Deploy the changed rules whose status maps to a strategy, to the tenants that accept it.
moved:
  a-real-run: /docs/cli/deploy-results/#a-real-run
  attck-techniques: /docs/cli/deploy-results/#attck-techniques
  carbon-black-cloud-reports: /docs/usage/platforms/carbon-black-cloud/#carbon-black-cloud-reports
  connectors-and-status-promotion: /docs/cli/deploy-results/#connectors-and-status-promotion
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
  unchanged-rules: /docs/cli/deploy-results/#unchanged-rules
  verification: /docs/cli/deploy-results/#verification
---

# opentide deploy

Deploy the rules a run changed whose status maps to the run's `--strategy`, to the tenants that accept that strategy.

```bash
opentide deploy --strategy PREVIEW --dry-run          # pull or merge request job
opentide deploy --strategy RELEASE --platform splunk  # default-branch job
opentide deploy --strategy PREVIEW --strategy RELEASE --all --dry-run   # every rule file
opentide --json deploy --dry-run --strategy PREVIEW --uuid <uuid>   # one rule
```

Three things decide what is sent:

1. **The rule's status maps to a strategy** in `deployment.toml`. With the default statuses, `DEVELOPMENT`, `IMPROVING`, `STAGING` and `ACCEPTANCE` map to `PREVIEW`, and `PRODUCTION` maps to `RELEASE`. Status names never matter, only the strategy they map to.
2. **The run deploys a strategy.** `--strategy PREVIEW` deploys rules mapping to `PREVIEW` or `UNIVERSAL`. `--strategy RELEASE` deploys rules mapping to `RELEASE` or `UNIVERSAL`, and disables or deletes rules mapping to `DISABLEMENT` or `DELETION`.
3. **The tenant accepts the strategy.** A tenant's `strategies` (default: both) decide which runs reach it.

[Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md) walks through this with examples.

## When to use it

- In a pull or merge request pipeline, with `--strategy PREVIEW`, to deploy the changed rules to the tenants that take previews.
- On merge to the default branch, with `--strategy RELEASE`, to deploy, disable or delete the changed rules on the tenants that take releases.
- Locally with `--dry-run` to preview what a deploy would send, and to which tenants.

Always `--dry-run` first, and always [validate](./validate.md) before deploying.

## Prerequisites

A real (non-dry-run) deploy contacts the platform API, so it needs:

1. The platform **enabled** in `.opentide/configurations/platforms/<name>.toml`.
2. **Credentials** for that platform, typically via environment variables referenced from the platform TOML — see [Configuration → credentials](../usage/configuration.md#credentials).

`--dry-run` needs neither and is safe to run anywhere: it never writes. With a Microsoft Defender tenant's credentials set, it also reads each rule from that tenant, to say what a deploy would do ([Dry run with credentials](../usage/platforms/microsoft-defender.md#microsoft-defender-rules)).

## Options

| Flag | Purpose |
|------|---------|
| `--strategy` | Required, repeatable. `PREVIEW`: rules whose status maps to `PREVIEW` or `UNIVERSAL`. `RELEASE`: rules whose status maps to `RELEASE` or `UNIVERSAL`; also disables `DISABLEMENT` rules and deletes `DELETION` rules. Each rule goes to the tenants whose `strategies` accept the run's strategy. A status name such as `STAGING` is refused, and the message names the strategy it maps to |
| `--all` | Read every rule file. Without it, deploy reads the rule files the run changed: the pull or merge request (from its merge base), the push (from the commit the branch held before it; see [Troubleshooting](#troubleshooting)), or outside CI the last commit |
| `--uuid` | Read the rule with this `metadata.uuid` instead of the changed rules (repeatable, case-insensitive). See [Selecting rules](#selecting-rules) |
| `--file` | Read this rule file instead of the changed rules (repeatable), matched as [`validate --file`](./validate.md) matches: a file name, or a path relative to the current directory or the workspace |
| `--platform` | Target platform (see [platforms](../usage/concepts/platforms.md)) |
| `--wide` | Deploy the rule files read whatever their status strategy, `INERT` included, to the tenants accepting the run's strategies. `DISABLEMENT` and `DELETION` still follow `--keep-deprecated` |
| `--dry-run` | Simulate deployment without writes. `--json` lists the tenants each rule would reach. With a Microsoft Defender tenant's credentials set, each Defender rule is read from the tenant and its row says `create`, `update`, `unchanged` or `absent` ([Dry run with credentials](../usage/platforms/microsoft-defender.md#microsoft-defender-rules)). On a push to the default branch a `RELEASE` deploy promotes, the plan shows the changed rules promoted, as the deploy will send them, with a warning saying so; nothing is written |
| `--keep-deprecated` / `--drop-deprecated` | Include rules whose status maps to `DISABLEMENT` or `DELETION`, so a `RELEASE` run disables or deletes them. Default: on, off with `--all` |
| `--verify` / `--no-verify` | Read each rule the run wrote back from its tenant, once all the writes are done, and check the tenant holds it as sent ([Verification](./deploy-results.md#verification)). Default: on; `--no-verify` skips the read-back, and so the extra requests and the wait. A dry run never verifies |
| `--strict` | Fail the run (exit `1`) when a rule the run wrote is unverified or could not be read back (`deploy_unverified`, `verify_unreadable`). Without it they are warnings and the exit code is the run's own |
| `--skip-promotion` | Skip the promotion step of a `RELEASE` run on a push to the default branch |
| `--skip-unconfigured` | Exit 0 when every platform with rules to deploy has no `[[tenants]]` block |
| `--prune` | With `--strategy RELEASE`: retire (delete) the rules deployed earlier whose rule file is gone, or no longer selects a tenant they were deployed to, shown first in the dry run's plan. Without it, deploy only warns about them. Not with `--uuid` or `--file`. See [Deleted rule files](./deploy-cleanup.md#deleted-rule-files) |
| `--retire-definitions` | With `--strategy RELEASE`, not with `--uuid` or `--file`: also delete the Falco macros and lists (bases) that left the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, once the checks of [Retiring a base](../usage/platforms/sysdig.md#falco-macros-and-lists) hold on the tenant, and the Splunk search macros that left the `[[macros]]` of `platforms/splunk.toml`, once the checks of [Splunk search macros](../usage/platforms/splunk.md#splunk-search-macros) hold. Without it such a base or macro is only reported `retirable`. A run that is not a `RELEASE` run, or is narrowed, is a usage error (exit `2`) |
| `--persist-state-externally` | In CI, make a run other than `--strategy RELEASE` on a push write `.opentide/states/deployment/` as the production run does, rather than the [inflight id record](./deploy-state.md#pull-request-runs-the-inflight-id-record), and allow the creates it would refuse as `deployment_state_unpersisted` (a [platform plugin](../sdk/platforms.md#platform-plugins)'s rules). Pass it only when the pipeline commits `.opentide/states/` itself; see [Creates outside the production job](../usage/concepts/deployment-state.md#creates-outside-the-production-job) |
| `--change-states FILE` | What the forge says of each pull or merge request, for the fold of a `RELEASE` run on a push ([Folding the inflight id records](./deploy-state.md#folding-the-inflight-id-records)), and for reading the Sysdig Falco and Splunk macros records for ownership in a run that can persist state. The production job that [`setup ci`](./setup.md#setup-ci) writes runs [`deploy change-states`](./deploy-state.md#deploy-change-states) before its preview and passes the file to the preview and the deploy; when the forge cannot be asked it passes none, and the fold falls back to the rule versions ([Production write-back](../usage/workflows/ci-cd-deploys.md#production-write-back)). A file that cannot be read or is not of its shape fails the run (`change_states_invalid`) |
| `--allow-bulk` | Deploy even when a tenant would have more rules changed than `max_changed_rules` allows (50 by default; see [Bulk changes](#bulk-changes)). `OPENTIDE_ALLOW_BULK=1` does the same, for CI. `--all` needs neither |

### Bulk changes

A migration, a bulk rename or a reformat changes every rule file, and a merge request that holds one would stage-deploy every `PREVIEW` rule, and its merge would redeploy the catalogue. A deploy that would create, update, disable or delete more rules on one tenant than `max_changed_rules` allows stops before it sends anything, with exit `2` and `failure.code` `deploy_bulk_refused`. The message names each tenant, the number of rules it would change and the limit, and `failure.argument` is `--allow-bulk`. With `--json`, the document's `bulk` lists them too (abridged here, since the golden repository has no rule count that trips the guard):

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

The limit is `max_changed_rules` under `[deployment]` in `.opentide/configurations/deployment.toml`, 50 by default; `0` turns the guard off:

```toml
# .opentide/configurations/deployment.toml
[deployment]
max_changed_rules = 50
```

To go on, check the diff, then pass `--allow-bulk` or set `OPENTIDE_ALLOW_BULK=1` (`1`, `true`, `yes` or `on`). In CI, set the variable from something a reviewer chose, such as a label on the merge request; the pipelines `opentide setup ci` writes do not set it. The guard counts every rule the plan sends to a tenant, a `--prune` retirement included, and a rule that turns out unchanged at the tenant still counts. It covers `deploy` only: `validate query --live --changed` reads, and sends nothing a tenant keeps. `--all` is exempt, since it asks for every rule file; the retirements of `--all --prune` are not, since a rule whose file is gone was never asked for. A `--dry-run` says the guard would stop a real run, as a warning and under `bulk`, and still plans and exits as it did.

### Selecting rules

`--uuid` and `--file` name the rules a run reads, in place of the rules the run changed: no git checkout or diff is read, and a `RELEASE` run skips status promotion, which applies to the diff. Both are repeatable and add up: `--uuid A --file b.yaml` reads both rules. The rest of the run is unchanged: each selected rule is planned on the platform blocks whose status a run strategy deploys (pass `--wide` to ignore the status), and goes to the tenants that accept the strategy. An editor's "preview deploy" of one rule is, for the [tutorial](../usage/tutorial.md)'s rule:

```bash
opentide --json deploy --dry-run --strategy PREVIEW --uuid 00000000-0000-4000-8003-000000000001
```

Its `plan` and `payloads` hold only that rule, and the document carries `"scope": "selected"`:

```json output-of="opentide --json deploy --dry-run --strategy PREVIEW --uuid 00000000-0000-4000-8003-000000000001"
{
  "scope": "selected",
  "dry_run": true,
  "plan": { "sentinel": ["00000000-0000-4000-8003-000000000001"] }
}
```

- With `--all`, either flag is a usage error: exit `2`, `failure.code` `usage_error`. `--all` reads every file; a selection reads some.
- A value that selects no rule fails the run with exit `1` before anything is planned, and `unmatched` lists each one. A usage error, such as an unknown `--strategy`, is reported first (exit `2`). Candidates are the files directly in the rules folder, as for `--all`.

`--plan` and `DEPLOYMENT_PLAN` were removed in 0.17.0. Either now fails with exit `2` and names the `--strategy` to pass: `STAGING` became `--strategy PREVIEW`, `PRODUCTION` became `--strategy RELEASE`, and `FULL` became `--strategy PREVIEW --strategy RELEASE --all`. A platform file whose tenant still sets `deployment` fails to load and names the `strategies` or `manual` line that replaces it ([migration table](../usage/concepts/statuses-and-strategies.md#moving-from-deployment-plans-016-and-earlier)).

## Subcommands

### deploy metadata

Reserved stub. Hidden from `--help`; it deploys nothing and exits `2` with “not implemented”:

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

<Callout type="warn">
`deploy metadata` is not implemented. Do not rely on it to push lookup tables.
</Callout>

## Troubleshooting

- **Authentication error** — credentials missing/wrong; see [Troubleshooting](../usage/troubleshooting.md#deploy-fails-with-an-authentication-error).
- **`AttributeError: module 'azure.mgmt.securityinsight.models' has no attribute 'AlertPropertyMapping'`** — through 0.14.2 the `sentinel` extra resolved `azure-mgmt-securityinsight` 1.0.0, which lacks that model, so every rule with `alert.dynamic_properties` failed to deploy while the dry-run still passed. Since 0.16.0 opentide calls the ARM REST API directly and no longer uses that SDK; upgrade with `pip install -U opentide`.
- **`configurations.sentinel.grouping.alert is missing`** — Sentinel deploy needs `grouping.event` and `grouping.alert`. The error names the rule UUID, and `deploy --dry-run` reports it too. Through 0.14.2 it was `AttributeError: 'NoneType' object has no attribute 'enabled'`.
- **A rule did not deploy** — check the strategy its status maps to, the run's `--strategy`, and the tenant's `strategies`. A `PREVIEW` run skips a rule in `PRODUCTION` (it maps to `RELEASE`), a `RELEASE` run skips a rule in `DEVELOPMENT` (it maps to `PREVIEW`, unless promotion rewrites it first), `INERT` rules never deploy, and a tenant with `strategies = ["RELEASE"]` never receives a `PREVIEW` run. `deploy` counts the rules a status kept out and names the statuses that would deploy (`skipped` in JSON); with `--debug`, the `rule_skipped_for_strategy` and `skipping_tenant` log lines name all three. Outside CI, deploy reads the last commit only: commit the rule, or pass `--all`. See [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md).
- **`--strategy 'STAGING' is not a deployable strategy`** — `STAGING` is a default status name (and was a deployment plan). Pass `--strategy PREVIEW`. The message names the strategy any configured status maps to.
- **`the tenant key 'deployment' was removed in 0.17.0`** — replace the tenant's `deployment` line as the message says: `STAGING` becomes `strategies = ["PREVIEW"]`, `PRODUCTION` becomes `strategies = ["RELEASE"]`, `ALWAYS` is dropped, `MANUAL` becomes `manual = true`.
- **`--plan was removed` / `DEPLOYMENT_PLAN was removed`** — use `--strategy`, and unset `DEPLOYMENT_PLAN` in your CI variables. Regenerate the pipeline with `opentide setup ci <github|gitlab|azure>`.
- **`deploy reads the rule files the last commit, push or pull request changed, which needs a git checkout`** — run inside the repository, or pass `--all`.
- **`No rule file changed in this run's commits; pass --all to deploy every rule file`** — without `--all`, `--uuid` or `--file`, deploy reads the rule files the last commit, push or pull request changed, and none did: it reports `skipped` with exit `0` and contacts no platform. Pass `--all` to deploy every rule file. When a rule file did change but no status deploys with the run's `--strategy`, the message is `No rule this run read has a status that maps to its strategies` instead.
- **`HEAD names no commit yet (a new repository or an orphan branch), so no file has changed`** — a repository fresh from `git init`, or a branch made with `git checkout --orphan`, has no last commit to read, so deploy reads no rule: it reports `skipped` with exit `0` and this warning, and contacts no platform. Commit the rules, or pass `--all` (or `--uuid`, `--file`). In CI the run's commit must be in the checkout, so there the run still fails with exit `1` (on a push whose diff base is read from `HEAD`: `The git repository at <path> has no commits yet`). Through 0.21.0 both failed with `b'HEAD'`.
- **`N uncommitted object files are not in scope (…); commit them or pass --file`** — outside CI, deploy's default scope is the rule files the last commit changed, read from disk as they are now. A rule file in the rules folder that you edited, staged or created, and that commit did not touch, is not in it, so the run names up to three of them and goes on. Commit them, or pass `--file` to deploy a file as it is on disk. A file deleted from disk is not named. CI runs never give this note.
- **`warning: … rule file(s) in subfolders of objects/rules are not deployed`** — a rule file has to sit directly in `objects/rules/`. A file in a subdirectory is outside the rule catalogue and is not deployed. Move it up into `objects/rules/` to deploy it. In CI, the warning names only the subdirectory files the change touched.
- **Platform not found**, or **`system_disabled_for_deploy`** in the log — the platform is not enabled in your workspace config. A disabled platform is never selected and its engine never loads, for every `--strategy` and with `--wide`, even when the rule's own block says `enabled: true`. The log names the command that enables it, such as `opentide setup platforms --microsoft-defender`. `opentide validate` reports such a block as a `platform_not_enabled` warning.
- **`external_id_in_rule`** — the rule still carries `rule_id`, `rule_id_bundle` or `rule_id::<tenant>` on some platform block. Deploy leaves it out for every platform, `--dry-run` included, before any HTTP call, and the run exits `1`; other rules still deploy. Run [`deploy migrate-state`](./deploy-state.md#deploy-migrate-state) and commit the result.
- **`external_id_missing`** (warning) — a deletion or disablement found no id for that tenant in `.opentide/states/deployment/` (and, on a platform that [adopts by marker](./deploy-cleanup.md#rules-found-by-their-marker), no rule on the tenant carries the rule's marker), so nothing is known to exist there and nothing is changed. The run does not fail on it: retiring a rule that never reached a tenant is normal. If a remote copy does exist, remove or disable it by hand.
- **`<platform>_rule_duplicated`** — the rule has no id for the tenant, and several of the tenant's rules carry its opentide marker ([Rules found by their marker](./deploy-cleanup.md#rules-found-by-their-marker)); the error names their ids. Nothing was written and the run exits `1`. Delete all but one of them on the tenant (or all of them), and deploy again.
- **`<platform>_rule_lookup_failed`** — the rule has no id for the tenant (or its recorded rule is gone), and the listing of the tenant's rules by marker failed: the tenant refused it, its answer did not read, it stopped at the page cap or short of the total the tenant reported, or, on Graylog, the token's user may not read every event definition; or the tenant answered that the recorded rule is gone and still lists it ([Rules found by their marker](./deploy-cleanup.md#rules-found-by-their-marker)). Nothing was created or adopted and the run exits `1`: a failed lookup never falls through to a create. Deploy again once the tenant answers; on Graylog, first grant `eventdefinitions:read` ([`graylog_rule_lookup_failed`](./diagnostics.md#graylog_rule_lookup_failed)).
- **`deployment_state_shard_kept`** (warning) — a pull or merge request run, or a push run without `RELEASE`, would delete a rule that `.opentide/states/deployment/` binds on a tenant that accepts `RELEASE` (or names no strategies), whether its status is `DELETION` or `--prune` retires it. The same holds for an address the default branch may deploy there that nothing binds (deployment 1.20): an address derived from the rule (Sentinel, Microsoft Defender, Splunk, Elastic, Carbon Black Cloud, a HarfangLab Sigma rule's UUID), or a rule found by its marker (a HarfangLab YARA file, or any platform that adopts by marker), which is not looked up; the reason names that address (the rule's UUID for a HarfangLab Sigma rule; a dry run of another derived address says `its derived address`, and a rule nothing binds on a platform that adopts by marker `its marker`). A record binding the record lists for another pull or merge request, with this one or without it, is kept with this warning, its reason naming the id; one of an id the tenant gave the change's own copy, which the record lists for this change alone, is deleted. The row is `skipped`, and the delete does not count toward `max_changed_rules`; a dry run shows it `kept` (`kept: true` and its `reason` on the `--json` row, whose `action` stays `delete`), and with `--persist-state-externally` plans the delete, as the run sends it. Only the run that commits the shards deletes it and removes its binding, so nothing was sent; the production run deletes it after merge. On a tenant that accepts only `PREVIEW`, such a run deletes it, unless another tenant that accepts `RELEASE` reaches, or may reach, the same backend: the reason then names that tenant ([Two tenants of one backend](../usage/concepts/platforms.md#two-tenants-of-one-backend)). So is a Falco append that left `sysdig.toml`, and, with `--retire-definitions`, a Falco base or a Splunk macro that left its file, when the tenant's state file names it: the dry run shows its `delete` or `retire` row `kept`. A Sysdig rename in such a run ([Output](./deploy-results.md#output): Sysdig keeps a rule's name on update) creates the rule under its new name and adds it to its policies, but keeps the rule the shard binds where it is, in its policies and undeleted, and records nothing as replacing it: the row is `deployed`, with this warning, and the production run retires the old rule after merge. A rerun, and that production run, find the new rule by its `opentide_uuid` tag and take it (`sysdig_rule_adopted`) rather than create another. A renamed rule under `DISABLEMENT` with no such rule under its new name is not created by such a run at all: nothing is written, and the production run retires the old rule after merge. So is a tuning under `DISABLEMENT` (a tuning's disable is its removal, a `DELETION` the production run makes), unless the change puts it back under the name of the tuning its binding's replacement names, which the run takes back. Such a row is `skipped` with why and is not counted as disabled, and its `changes` row names no `replaces`; a dry run shows it `kept`, without `replaces`, `replaces_name` or `policies`, and does not count it under `disable` (`action` stays `disable`). The dry run looks nothing up on the tenant: a rule there under the new name that carries the rule's `opentide_uuid` tag is one the run takes and disables, and reports so. That is why such a row, unlike a kept delete, counts toward `max_changed_rules`.
- **`sysdig_rule_shared`** (warning) — a pull or merge request run put a renamed Sysdig rule back under the name of the rule `.opentide/states/deployment/` binds, but the rule the change had created in its place is also listed by another open change, named in the message. That rule is left for the other change, which `deploy retire-staging` retires once the last change holding it closes, and only this change leaves the record's binding. The same warning says that a block was renamed again while another open change lists that rule: nothing was written and no rule was created under the new name. So it says of a rename that would take the place of another open change's own rule in the record. And, while no state binds the rule yet (or its state was lost) and production deploys it, of any block whose name, or kind (a tuning or not), is not the one of the rule the open changes share, also one that takes the former name back: the record binds one rule, so the cleanup could delete another change's. To deploy the new name on that tenant, wait until the other change merges or closes, or close it, then run the deploy again; the production run after this change merges makes the rename in any case.
- **`deployment_state_unpersisted`** — a CI run other than `--strategy RELEASE` on a push (the pull-request `PREVIEW` job, for example) would create a rule of a [platform plugin](../sdk/platforms.md#platform-plugins), which does not [adopt by marker](./deploy-cleanup.md#rules-found-by-their-marker), or a Sysdig Falco append, which has no name to be found by, in a run that does not record in the inflight record, and nothing would commit the id it returns. A pull or merge request run whose CI metadata names no change refuses a Falco definition or Splunk search macro create with the same code, since it cannot record it. The create was refused before any vendor call and the run exits `1`; updates and deletes of rules that already have an id still ran. The production job creates the rule after merge. Pass `--persist-state-externally` only if your pipeline commits `.opentide/states/deployment/` itself.
- **`deployment_state_ignored`** — `.gitignore` hides `.opentide/states/deployment/`, so deploy will not create a rule on a platform that keeps vendor ids, whose id git would never see. Ignore `.opentide/states/sharing.jsonl` instead. See [Deployment state](../usage/concepts/deployment-state.md) for the other `deployment_state_*` codes.
- **`bitdefender_yara_rule_limit`** — GravityZone holds at most 50 YARA rules per company (bitdefender-1.0). When the YARA rules `.opentide/states/deployment/` records on a Bitdefender tenant plus those the run creates would pass 50, deploy refuses each YARA create on that tenant before sending anything, and names the counts; updates, deletions and custom detection rules go on. Retire YARA rules (a status that maps to deletion) in one run, then create in the next: a deletion in the same run makes no room, since rules are sent in plan order. The count is per tenant, each with its own `company_id`. It reads each recorded rule's kind from the workspace as it is now, and leaves out a rule the workspace no longer holds or whose block does not read, and any YARA rule created outside opentide.
- **`skipped` with no rules in a new repository** — git does not keep empty folders, so a fresh clone has no `objects/rules/` until the first rule is committed. Deploy treats the missing folder as an empty catalogue: it reports `skipped` with exit `0`, an empty `plan`, and the `dry_run` flag, and contacts no platform.
- **No tenants** — `setup repo` enables a platform and leaves the `[[tenants]]` example commented out. A real `deploy` of rules for that platform exits `1` before any engine loads, and names the file to edit. `--dry-run` still previews the payloads and warns that a real deploy would stop.
- **GitLab `No Source Commit Found`** — a merge request pipeline whose `CI_MERGE_REQUEST_DIFF_BASE_SHA` is missing or not in the checkout exits `1` with that sentence. (A push pipeline whose `CI_COMMIT_BEFORE_SHA` the checkout does not hold falls back with a warning instead; see the next entry.) Fetch full history (`GIT_DEPTH: "0"`), as the generated jobs do. Through 0.6.1 the same case crashed with `'Repo' object has no attribute 'lookup_ref'`.
- **`status promotion skipped: …`** — a `RELEASE` run on a push promotes only on the default branch. opentide reads the pushed branch from `GITHUB_REF`, `CI_COMMIT_BRANCH` or `BUILD_SOURCEBRANCH`, and the default branch from `OPENTIDE_DEFAULT_BRANCH`, else GitHub's event payload or GitLab's `CI_DEFAULT_BRANCH`. Where one is missing (Azure Pipelines has no default-branch variable; another CI system sets neither; GitHub has no event file), the run deploys without promoting and the warning names what to set. On another CI system, set `CI_COMMIT_BRANCH` to the pushed branch and `OPENTIDE_DEFAULT_BRANCH` to the default branch; or regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`. When `OPENTIDE_DEFAULT_BRANCH` differs from GitHub's own default branch and the push is to GitHub's, a second warning names both values: the variable is stale, for instance after the branch was renamed.
- **Which commits a push deploys** — a push diffs from the commit the branch held before it: GitHub's push event `before`, GitLab's `CI_COMMIT_BEFORE_SHA`. So a push of several commits deploys the rules each of them changed. A push that created the branch (an all-zero `before`, as on the first push of a new repository) reads every file of the pushed commit. Azure Pipelines names no such commit itself (the generated Azure pipeline sets `OPENTIDE_PUSH_BASE` from the pipeline's last successful build of the branch, see [CI/CD](../usage/workflows/ci-cd-deploys.md#which-commits-an-azure-push-deploys)), so there when `OPENTIDE_PUSH_BASE` is unset, and on GitHub or GitLab when the commit is missing (no push event, a `before` the checkout does not hold after a force push, a manual or scheduled GitLab pipeline, whose `CI_COMMIT_BEFORE_SHA` is all zeros), the run diffs from the last commit's first parent and warns `This push's diff starts at its last commit's parent: … pass --all to deploy every rule file`. Pass `--all` when that push held several commits, or set `OPENTIDE_PUSH_BASE` to the commit the diff starts at (any provider, on a push: it must be an ancestor of `HEAD`, else the run exits `2`, and the run does not warn). On Azure the warning is also an issue in the build summary (`##vso[task.logissue type=warning]`); `validate query --changed` and `lint --changed` give it too. A shallow checkout (`fetch-depth: 1`) that lacks the `before` commit or the pushed commit's parent fails with `Could not find git commit <sha>: the checkout is shallow, …` (a push that creates its branch needs neither, so it still works); check out the full history, as the generated pipelines do. A repository's first commit has no parent: every file it holds counts as added. Through 0.16.1 an all-zero `CI_COMMIT_BEFORE_SHA` failed with `No Source Commit Found`.
- **GitHub pull request diff without pull-request refs** — the failure names `GITHUB_HEAD_REF` and `GITHUB_BASE_REF`. Through 0.6.1 it asked for Azure `SYSTEM_PULLREQUEST_SOURCEBRANCH` and `SYSTEM_PULLREQUEST_TARGETBRANCHNAME`, then `KeyError`.
- **Other CI diff failures** — a missing tip SHA names `CI_COMMIT_SHA`, `GITHUB_SHA`, or `BUILD_SOURCEVERSION`. An Azure pull request without its pull-request variables names those variables before fetching. A ref that is not on `origin` names `origin/<name>`. A one-parent GitLab merged result keeps the tip SHA.
- **GitHub production deploy skipped** — through 0.6.3 the generated production job needed `deploy_staging`, which runs only on a pull request, so a push to the default branch skipped production. 0.6.4 needs `generate` and still runs only on that push. Regenerate with `opentide setup ci github --yes`.
- **`DISABLED` or `REMOVED` rule never retired** — through 0.14.2 `--keep-deprecated` defaulted to off, so the default-branch deploy dropped those rules. A `RELEASE` run now keeps them by default; pass `--drop-deprecated` for the old behaviour. With `--all` they are left out unless you pass `--keep-deprecated`.
- **Default-branch deploy empty or wrong after a merge commit** — the GitHub and Azure push diff runs from HEAD's first parent (`HEAD^1`), the default branch before the merge. Through 0.14.2 the base was the second commit by date, which on a merge commit is usually the merged branch's head: the rules the merge changed were not deployed, and a pull-request job on the synthetic merge ref reported `skipped`. GitLab uses `CI_COMMIT_BEFORE_SHA` and was not affected.
- **Shallow checkout** — deploy jobs fetch full history. A missing parent commit is named. Through 0.6.3 a depth-1 checkout exited `1` with the parent SHA and no sentence.

- **`deploy_unverified`** (warning, or exit `1` with `--strict`) — the tenant accepted the write and did not hold the rule as sent when the [verification](./deploy-results.md#verification) window ended. `differences` names the fields. Run [`opentide drift`](./drift.md) later: a platform that applies a write slowly (more than 30 seconds) shows up as in sync; one that drops a field keeps showing it, and the field is one the platform does not take.
- **`verify_unreadable`** (warning, or exit `1` with `--strict`) — the read-back failed; `verify_reason` or the warning says why. The write was accepted. Fix the read (a role that may read the rule) or pass `--no-verify`.

## Per-rule deployment via SDK or MCP

```python
from opentide import Workspace

ws = Workspace.open(".")
plan = ws.deploy_plan(uuids=[uuid], platform="sentinel", strategies=["PREVIEW"])  # nothing sent
```

`Workspace.deploy_plan` is `deploy --dry-run` for those rules ([Workspace](../sdk/workspace.md#plan-a-deploy)); a real deploy is `ws.run_json(["deploy", "--uuid", uuid, "--platform", "sentinel", "--strategy", "RELEASE"])`. A real deploy verifies by default, so `run_json` of `deploy` reads each rule back; pass `--no-verify` to skip it (`Connection.deploy`, the SDK's per-rule call, writes one rule and reads nothing back). MCP: `deploy_rule(uuid, platform, dry_run=True)` (defaults to dry-run) deploys one rule by the run strategies that deploy the strategy its block's status maps to, to the tenants that accept them. On the command line, `deploy --uuid` does the same for one rule or several, with the dry run's rendered `payloads` ([Selecting rules](#selecting-rules)).

## Source

`crates/opentide-cli/src/commands/deploy.rs`, `crates/opentide-cli/src/commands/deploy_send.rs`, `crates/opentide-cli/src/commands/deploy_promote.rs`, `crates/opentide-cli/src/commands/migrate_state.rs`, `crates/opentide-compile/` (compile and plan), `crates/opentide-connectors/` (the platforms)
