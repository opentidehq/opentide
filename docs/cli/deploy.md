---
title: opentide deploy
description: Deploy the changed rules whose status maps to a strategy, to the tenants that accept it.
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

`--dry-run` needs neither and is safe to run anywhere: it never writes. With a Microsoft Defender tenant's credentials set, it also reads each rule from that tenant, to say what a deploy would do ([Dry run with credentials](#microsoft-defender-rules)).

## Options

| Flag | Purpose |
|------|---------|
| `--strategy` | Required, repeatable. `PREVIEW`: rules whose status maps to `PREVIEW` or `UNIVERSAL`. `RELEASE`: rules whose status maps to `RELEASE` or `UNIVERSAL`; also disables `DISABLEMENT` rules and deletes `DELETION` rules. Each rule goes to the tenants whose `strategies` accept the run's strategy. A status name such as `STAGING` is refused, and the message names the strategy it maps to |
| `--all` | Read every rule file. Without it, deploy reads the rule files the run changed: the pull or merge request (from its merge base), the push (from the commit the branch held before it; see [Troubleshooting](#troubleshooting)), or outside CI the last commit |
| `--uuid` | Read the rule with this `metadata.uuid` instead of the changed rules (repeatable, case-insensitive). See [Selecting rules](#selecting-rules) |
| `--file` | Read this rule file instead of the changed rules (repeatable), matched as [`validate --file`](./validate.md) matches: a file name, or a path relative to the current directory or the workspace |
| `--platform` | Target platform (see [platforms](../usage/concepts/platforms.md)) |
| `--wide` | Deploy the rule files read whatever their status strategy, `INERT` included, to the tenants accepting the run's strategies. `DISABLEMENT` and `DELETION` still follow `--keep-deprecated` |
| `--dry-run` | Simulate deployment without writes. `--json` lists the tenants each rule would reach. With a Microsoft Defender tenant's credentials set, each Defender rule is read from the tenant and its row says `create`, `update`, `unchanged` or `absent` ([Dry run with credentials](#microsoft-defender-rules)). On a push to the default branch a `RELEASE` deploy promotes, the plan shows the changed rules promoted, as the deploy will send them, with a warning saying so; nothing is written |
| `--keep-deprecated` / `--drop-deprecated` | Include rules whose status maps to `DISABLEMENT` or `DELETION`, so a `RELEASE` run disables or deletes them. Default: on, off with `--all` |
| `--verify` / `--no-verify` | Read each rule the run wrote back from its tenant, once all the writes are done, and check the tenant holds it as sent ([Verification](#verification)). Default: on; `--no-verify` skips the read-back, and so the extra requests and the wait. A dry run never verifies |
| `--strict` | Fail the run (exit `1`) when a rule the run wrote is unverified or could not be read back (`deploy_unverified`, `verify_unreadable`). Without it they are warnings and the exit code is the run's own |
| `--skip-promotion` | Skip the promotion step of a `RELEASE` run on a push to the default branch |
| `--skip-unconfigured` | Exit 0 when every platform with rules to deploy has no `[[tenants]]` block |
| `--prune` | With `--strategy RELEASE`: retire (delete) the rules deployed earlier whose rule file is gone, shown first in the dry run's plan. Without it, deploy only warns about them. Not with `--uuid` or `--file`. See [Deleted rule files](#deleted-rule-files) |
| `--retire-definitions` | With `--strategy RELEASE`, not with `--uuid` or `--file`: also delete the Falco macros and lists (bases) that left the `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, once the checks of [Retiring a base](#falco-macros-and-lists) hold on the tenant, and the Splunk search macros that left the `[[macros]]` of `platforms/splunk.toml`, once the checks of [Splunk search macros](#splunk-search-macros) hold. Without it such a base or macro is only reported `retirable`. A run that is not a `RELEASE` run, or is narrowed, is a usage error (exit `2`) |
| `--persist-state-externally` | In CI, make a run other than `--strategy RELEASE` on a push write `.opentide/states/deployment/` as the production run does, rather than the [inflight id record](#pull-request-runs-the-inflight-id-record), and allow the creates it would refuse as `deployment_state_unpersisted` (a [platform plugin](../sdk/platforms.md#platform-plugins)'s rules). Pass it only when the pipeline commits `.opentide/states/` itself; see [Creates outside the production job](../usage/concepts/deployment-state.md#creates-outside-the-production-job) |
| `--change-states FILE` | What the forge says of each pull or merge request, for the fold of a `RELEASE` run on a push ([Folding the inflight id records](#folding-the-inflight-id-records)). No generated CI job writes it: a pipeline that passes it writes it from its forge's API. A file that cannot be read or is not of its shape fails the run (`change_states_invalid`) |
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

## Output

A dry-run in the [tutorial](../usage/tutorial.md) repository prints the plan: each rule on each tenant with what a deploy would do (`+ create`, `~ update`, `+ create or update`, `- disable`, `× delete`, for a Microsoft Defender rule read from its tenant `✓ unchanged` or `○ absent`, and for a Sysdig rule a deploy replaces `~ replace (rename)`), then the tally as the outcome line:

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all"
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  Sentinel KQL Rule  …000000000001  status STAGING

Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete
  help: add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
warning: sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop
dry run, nothing sent
```

SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog (and platform plugins) keep vendor ids in `.opentide/states/deployment/`, so their rows say `create` or `update`. The other platforms write a rule whether it exists or not, by its UUID or, on Splunk, by its title, and opentide does not claim either: their rows say `create or update`. Once sent, an Elastic, Sentinel or Microsoft Defender rule's row says what the vendor did (`created` or `updated`); a Sentinel, Microsoft Defender, Google SecOps or CrowdStrike rule the tenant already held as sent reads `unchanged`. See [Splunk's renamed rules](#splunks-renamed-rules) for how a Splunk deploy removes the saved search a rule's earlier name left. Sysdig keeps a rule's name on update, so a deploy replaces a Sysdig rule whose Falco rule name differs from the name its binding in `.opentide/states/deployment/` records, or whose block becomes a tuning (`append_to_rule`) or stops being one: the dry run's row reads `~ replace (rename)` for an update, or, under the same name, `~ replace (becomes a tuning)` or `~ replace (no longer a tuning)` (a rule to disable keeps `- disable`), and its status names the old name and the new one (`replaces 'Old name' with 'New name'`). In `--json`, a dry run's row and a real run's alike keep their `action` and add `replaces`, the id of the rule the deploy retires, and `replaces_name`, the name it was deployed under; a real run decides it before it sends anything. The dry run reads no tenant: it compares the body it compiled with the binding's `name` and `tuning`. A bound rule the tenant lost (`404`) is created again (`sysdig_rule_recreated`), not replaced, which only the tenant knows. A Sysdig rule's row also says which runtime policies a deploy would move it between: in `--json`, `policies` has `join` (the policy ids it would be added to: the block's `policies`, else the tenant's listed policies of the type the rule's source joins, minus those the binding in `.opentide/states/deployment/` already records), `leave` (the recorded ones no longer wanted; for a rule to disable, every recorded or named one, and no `join`) and `unrecorded`, always empty in a dry run, which reads no tenant. The tenant's listed policies are picked by type from the tenant's own policy listing, so a dry run names them only when the tenant has a committed snapshot (`opentide sync sysdig`); without one they are in `unresolved`, which a deploy resolves, and not in `join`. A tuning moves none. The plan prints `joins 102 (Runtime Policy), 103 · leaves 101 · by type at deploy 7`, with the names the snapshot gives them. A tenant's rows are in the order a real run sends them: the Falco macros and lists a run creates or updates first, then the rules, then what it deletes. A dry run ends with `dry run, nothing sent` after the tally and any next steps. A real run reports each rule as it is sent and ends with a counted outcome line; see [A real run](#a-real-run). Before anything is sent, which rules will be created and which updated is a prediction from `.opentide/states/deployment/` and each rule's status; after the send, only Elastic's, Sentinel's and Microsoft Defender's rows report what the vendor did. `--json` returns the same plan under `changes`, its tally under `summary`, and the selection:

```bash
opentide --json deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```json output-of="opentide --json deploy --platform sentinel --dry-run --strategy PREVIEW --all"
{
  "deployed": [],
  "dry_run": true,
  "plan": { "sentinel": ["00000000-0000-4000-8003-000000000001"] },
  "payloads": {
    "sentinel": [
      {
        "uuid": "00000000-0000-4000-8003-000000000001",
        "name": "Sentinel KQL Rule",
        "api_request": "..."
      }
    ]
  },
  "missing_tenants": {
    "sentinel": ".opentide/configurations/platforms/sentinel.toml"
  },
  "advice": "add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml",
  "ok": true,
  "status": "completed",
  "message": "Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete",
  "warnings": [
    "sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop"
  ]
}
```

### Payloads

`plan` lists the rule UUIDs selected for each platform, and `strategies` the run's strategies. On a dry-run, `tenants` maps each platform to the tenants a real deploy would reach and the rules each would receive. A rule that no tenant takes is in `unrouted`, one entry per platform block (`platform`, `uuid`, `reason`, the reason a real deploy reports it `skipped` with: see [A real run](#a-real-run)), with a warning; it has no row in `changes`, and `unrouted` is absent when every rule has a tenant. `payloads` is present on dry-runs only; each rule's `api_request` (elided here) is the request a live deploy would send to the first tenant the run sends the rule to, and the entry's `tenant` names that tenant. On every platform, a rule compiled for a tenant is compiled as the deploy sends it to that tenant: with the platform's `[[modifiers]]` for that tenant applied.

When the run sends the rule to more than one tenant, the entry's `bodies` holds what each one receives, keyed by tenant name in the run's order, in the shape `api_request` has. Tenants whose exclusions, tags, handles or modifiers differ get different bodies, and `bodies` shows each, where `api_request` shows only the first's: `api_request` is `bodies` of `tenant`. `bodies` is absent when the run reaches no tenant of the platform. A tenant that is sent no body has `null` there: a rule to delete, which a deploy sends as a `DELETE` with none, or a rule to disable on a platform that records its ids when the deployment state holds none for that tenant, which a deploy skips (`changes` says `delete` or `disable` either way). On the platforms whose `api_request` is a list, the writes show it: a `DELETE` with a `null` body, or `[]` for nothing. A deploy compiles nothing for such a rule, so a tenant that could not take it does not fail the dry run. A rule to disable is shown as it is sent where the body shows it: Datadog turns the rule off and nothing else, so its entry is the `PUT` of `{"isEnabled": false, "version": "<tenant-read:version>"}`, the `version` read from the tenant as it sends; most other platforms send the compiled rule with `enabled` switched off. Two disables change more than the body: a Graylog rule is updated with `schedule=false`, and a Sysdig rule also leaves its runtime policies. Where the deployment state records an id, a deploy updates the rule, and the request shown is the create's. A rule that fails to compile on any tenant fails the dry run, and its `error` ends with the tenant it failed for, `(tenant 'name')`. The plan's step summary in CI says, under each rule, when its tenants receive different bodies (`body differs by tenant: eu, ap | us`) and which are sent nothing.

- **Sentinel**: the ARM alert-rule body, with `warnings` (the text of each technique it changes) when it changes any; see [Sentinel techniques](#sentinel-techniques). It is compiled for every tenant the run sends the rule to, with the exclusions scoped to that tenant, and `bodies` has each one's. With no tenant, no exclusion scoped to a tenant applies.
- **Elastic**: `{"payload": <the Kibana rule body>, "block": <the rule's elastic block>}`. The block is what the Elasticsearch checks read before the rule is written, and the SDKs' `deploy` takes this body as it is. It is compiled for every tenant the run sends the rule to, with that tenant's modifiers and `setup`, and `bodies` has each one's. A rule that does not compile is shown as its block, with the model's defaults filled in, without the `null` of an optional field the block does not set, and without `enabled` and `name` when the block does not write them.
- **Sysdig**: the `/api/secure/rules` body. Beside it, `policies` lists the runtime policies a block that names its own joins instead of the tenant's. It is compiled for every tenant the run sends the rule to, with that tenant's `tags`, and `bodies` has each one's. With no tenant, the tenant's tags are left out.
- **Bitdefender**: the `createCustomRule` JSON-RPC body. **Exabeam** and **Graylog**: the create request, `{"method", "path", "body"}`. **Google SecOps**: the `rules.create` body with the run state the deploy sets, compiled for every tenant the run sends the rule to, with that tenant's modifiers. **Datadog**: the create request, compiled for every tenant the run sends the rule to, so a tenant that lacks a notification alias the rule names fails the dry run; a query's `rules` show each named rule's id as `<rule:UUID>`, which the deploy reads from deployment state.
- **Microsoft Defender, SentinelOne, CrowdStrike, HarfangLab, Splunk and Carbon Black Cloud**: the requests a deploy sends to each tenant the run sends the rule to, in order, each `{"method", "url", "body"}`; `api_request` is the first tenant's, and `bodies` has each one's. Each `url` is the whole URL the deploy sends to: Splunk's create goes to `https://<url>:<port>/servicesNS/nobody/<app>/saved/searches/` (port `8089` and app `search` when the tenant names none), with the trailing slash, and each update to the saved search's percent-encoded name after it; Carbon Black's URLs start with the tenant's `url`. Splunk sends each body as a form (`application/x-www-form-urlencoded`), not as JSON, so a number or a boolean shown in it (`"is_scheduled": 1`, `"alert.severity": 5`) reaches the tenant as its text (`1`, `5`). `[]` means nothing is sent: a rule to disable or delete that the deployment state has no id for. The rule is compiled for every tenant the run sends it to, so a tenant that cannot take it (a Carbon Black tenant with no watchlist, a SentinelOne tenant with neither `site_id` nor `account_id`) fails the dry run, and the error names it.

SentinelOne and CrowdStrike create a rule, or update or delete the id `.opentide/states/deployment/` records for the tenant, as `changes` says. Microsoft Defender addresses each rule by `opentide-<uuid>`, its Defender rule id, and keeps no deployment state ([Microsoft Defender rules](#microsoft-defender-rules)): `api_request` is the rule's first request, the `PATCH` of `detectionRules/opentide-<uuid>` that creates, updates or disables it, or the `DELETE` that retires it. HarfangLab writes a Sigma rule by its UUID (a `PUT` the tenant answers `404` is sent again as a create). It creates a YARA file with a `POST` and then addresses it by the id the tenant gave, which deployment state records; a rule with no recorded id is first looked up [by its marker](#rules-found-by-their-marker). Splunk and Carbon Black Cloud look the rule up on the tenant as they send, and `api_request` is what a tenant that does not hold it yet receives:

- a Splunk tenant that holds the saved search gets the same updates without the create, and a rule to delete is deleted there (`[]` here); after the writes, or the delete, a deploy sends one `GET` listing the saved searches that name the rule and a `DELETE` for each copy an earlier name of it left, and, once per tenant and only when the listing holds a copy owned by another user, one `GET /services/authentication/current-context` to read the user the token signs in as ([Splunk's renamed rules](#splunks-renamed-rules)): none of them is in `api_request`, since only the tenant knows its saved searches and its user;
- a Carbon Black report titled with the rule's name is replaced in place, its IOC the rule's alone, unless the tenant already holds it as sent ([Unchanged rules](#unchanged-rules)), and a rule to retire has its report deleted (`[]` here). Each rule is its own report: a report other rules shared before 1.4 has the rule's IOC taken out on the rule's next deploy, and is deleted once empty ([Carbon Black Cloud reports](#carbon-black-cloud-reports)).

A value the dry run cannot know is a placeholder in `api_request`, `<KIND:NAME>`, anywhere inside a string ([Placeholders](./json-output.md#placeholders) has the grammar and the full list): look for the pattern `<(send-time|tenant-read|tenant):[a-z0-9_]+>` in every string, not for a string that starts with `<` and ends with `>`. Only a placeholder that is the whole string stands for a number or an object.

| Placeholder | What a deploy sends |
|---|---|
| `<send-time:minute>`, `<send-time:hour>` | Splunk: the minute and hour of a `frequency` schedule read from the clock as the request is sent (a tenant's `frequency_scheduling = "current"`), as in `"cron_schedule": "<send-time:minute> */2 * * *"`. A schedule opentide draws (`random`, the default) is shown as the deploy sends it: its minute and hour come from the rule's UUID |
| `<send-time:timestamp>` | Carbon Black Cloud: the report's `timestamp`, the time it is sent (a number, where the placeholder is a string) |
| `<tenant-read:watchlist_id>`, `<tenant-read:watchlist>` | Carbon Black Cloud: the id of the watchlist the new report joins, and that watchlist as the tenant holds it (an object, where the placeholder is a string), sent back with the report's id added to `report_ids` |
| `<tenant-read:version>` | Datadog: the `version` of the rule the tenant holds, a number, sent with a disable |
| `<rule:UUID>` | Datadog: the id the tenant gave the rule `UUID` that a query's `rules` names, read from deployment state as the deploy sends |
| `<tenant:KEY>` | The tenant's `setup.KEY`: when the run reaches no tenant of the platform (`url`, `port`, `app`, `api`, `customer_id`, `site_id`, `sigma_source_id`, `yara_source_id`, `org_key`), or when the value names an environment variable (`$NAME`, `${NAME}`), which a dry run never resolves, set or not, so it needs no credential and prints no secret. The entry's `unresolved` lists the keys in `setup` and says why in `reason`. With no tenant, the requests are compiled for a tenant whose `setup` sets nothing else, with no exclusion or modifier scoped to a tenant, and SentinelOne's scope is shown as `siteIds` (a tenant with `account_id` gets `accountIds`) |

A setting the deploy reads as it is written, not as a variable (Splunk's `enterprise_security`), still fails the dry run when it names one, as it fails the deploy.

A vendor's rule id is not a placeholder: an update or a delete addresses the id the deployment state records, and a create carries none, since the platform gives it. Replace each placeholder before you send `api_request` yourself; a real deploy sends its value. A rule that would fail to deploy (a Sentinel rule with an unparseable duration, a missing `grouping` or `grouping.alert`, or an empty `response` block with no `alert.severity`; a CrowdStrike rule whose `details.trigger` the platform does not take, such as `event`, even when no tenant is configured; a tenant that cannot take the rule) is listed with `"status": "failed"`, a `code`, an `error` naming the cause, a `help`, and a null `api_request`. `diagnostics` holds one entry per such rule (`code`, `severity`, `message`, `help`, a workspace-relative `path`, `platform`, `uuid`, `name`), and the dry-run reports `failed` and exits `1`. The plan prints each one as a [code frame](./validate.md), like `validate` and `lint`, above its tally, which keeps no glyph:

```text
error[compile_empty_block]: 'response' is empty, so Sentinel cannot read 'alert_severity'
  ╭─▶ objects/rules/sentinel-kql-rule.yaml
  ╰─ help: set response.alert_severity, or configurations.sentinel.alert.severity

Plan: 0 to create, 0 to update, 0 to disable, 0 to delete, 1 would fail
dry run, nothing sent
```

The rule's row in the plan reads `✗ would fail` instead of its action, and the tally counts it apart (`N would fail`, `summary.fail`; each such entry of `changes` has `"fails": true`), since a rule that cannot compile is created or updated nowhere.

The codes are `compile_missing_field`, `compile_empty_block`, `compile_invalid_value`, `compile_invalid_rule` and `compile_failed`. A dry run sends nothing, so an unset `$VARIABLE` in a tenant's setup is a warning there (`a real deploy would need $AZURE_CLIENT_SECRET, which is unset`), not an error. The [tutorial](../usage/tutorial.md) scaffold leaves `[[tenants]]` commented out, so this dry-run previews the payload, leaves `deployed` empty, and warns that a real deploy would stop. After you uncomment a tenant, `deployed` lists the platform and the warning is gone. A real deploy returns the same envelope with `"dry_run": false` and no `payloads`. Non-zero [exit codes](./exit-codes.md) signal deployment errors.

#### ATT&CK techniques

**A block's own technique list is sent; otherwise the rule's objective's is.** On a platform whose block holds a technique list, the block's list is sent when it sets one, and only then are the techniques resolved from the rule's `detection_model` (its objective's `mitre_attack`, otherwise its threats') sent instead. An empty list counts as unset, so `techniques: []` inherits. The two are never merged: explicit beats inherited. Two platforms have such a list:

| Platform | Block field | Sent as |
|---|---|---|
| Sentinel | `alert.techniques`, `alert.tactics` | `techniques`, `subTechniques`, `tactics` ([below](#sentinel-techniques)) |
| Microsoft Defender | `alert.techniques` | the alert template's `tactics` ([below](#microsoft-defender-techniques)) |

**CrowdStrike is the exception.** Its block's `details.tactic` and `details.technique` each hold one value, so they are sent only when set and never inherited: picking one of an objective's several techniques would be arbitrary. The rule's `techniques` are not sent to CrowdStrike either.

The other platforms have no block field. Splunk (the correlation search's `mitre_attack` annotation), Elastic (`threat`), Google Security Operations (`meta`), Exabeam, Bitdefender, Graylog and Sysdig send the rule's own `techniques` together with those it inherits, de-duplicated in order; Carbon Black sends the inherited ones as report tags; SentinelOne and HarfangLab send none.

#### Sentinel techniques

**The block's `alert.techniques` is sent; otherwise the objective's.** `alert.tactics` is sent when the block sets it, even when the techniques come from the objective; otherwise the tactics are those of the techniques that are sent. An empty `alert.techniques` or `alert.tactics` counts as unset. Whatever is sent is held to ATT&CK v18 below.

In a Sentinel body, `techniques` holds parent technique ids and `subTechniques` the sub-technique ids: an objective mapped to `T1556.009` is sent as `"techniques": ["T1556"]` and `"subTechniques": ["T1556.009"]`, because ARM rejects a sub-technique in `techniques`. A sub-technique listed in `alert.techniques` is split the same way. Sentinel is aligned to ATT&CK v18, and ARM rejects an id it does not know, so each id Sentinel does not take is changed (an objective's, since `alert.techniques` takes v18 ids only), and each change earns a `technique_newer_than_sentinel_attack` warning that names the rule, the id and what is sent instead (in the log, and in the dry run's `warnings` on the rule's entry in `payloads`):

- an id newer than v18 is sent as the v18 id or ids it replaced (`T1685.002` as `T1562.008`); with none, a sub-technique sends its v18 parent (`T1027.018` as `T1027`), and anything else is left out. The warning for a newer parent also lists where its sub-techniques go (`Its sub-techniques map to ATT&CK v18 as T1685.001 → T1562.002, T1685.002 → T1562.008, …`), as deploy sends them, so the objective can name the v18 id instead;
- a retired id is sent as the id or ids that replaced it, or left out;
- an id that is not an ATT&CK v18 id Sentinel knows (a typo) is left out.

The ids are de-duplicated, and the parents (and the tactics, when the block sets none) are taken from the ids that are sent. When none can be sent, no `techniques` are sent, and `alert.tactics` is still sent when the block sets it. `alert.techniques` takes ATT&CK v18 ids only ([A technique fails only under the Sentinel block](../usage/troubleshooting.md#a-technique-fails-only-under-configurationssentinelalerttechniques)). The rule's own `techniques` field is not sent. `opentide generate extract sentinel` lists each imported sub-technique in `alert.techniques` in place of its parent, so the rule redeploys with the same ids.

Deploy writes the alert rule with ARM api-version `2025-10-01-preview`, because NRT rules exist only in the preview versions. The stable api-versions do not return `subTechniques`, so a `GET` of the rule with one looks as though the field was dropped: read it with a preview version to see what was sent.

#### Microsoft Defender techniques

A Microsoft Defender block's `alert.techniques` (technique and sub-technique ids such as `T1528` and `T1059.001`) is sent as the alert template's `tactics`: each technique under the tactics the `att&ck` vocabulary gives it, each sub-technique under its parent, with Stealth and Defense Impairment sent as `DefenseEvasion`. A block that sets none, or an empty list, sends the rule's objective's techniques instead. An id outside Enterprise ATT&CK (Mobile and ICS ids), or one the vocabulary does not know, is left out with a `technique_not_enterprise_left_out` warning in the log naming the rule and the id. When no technique is left, the alert template has no `tactics`. The rule's own `techniques` field is not sent. Defender takes the `att&ck` vocabulary's ids as they are: the Sentinel v18 mapping does not apply. `opentide generate extract defender` imports the tenant's tactics tree into `alert.techniques`, so an extracted rule redeploys with the same ids.

#### Microsoft Defender rules

Microsoft Defender rules are custom detections on the Graph **beta** API, `https://graph.microsoft.com/beta/security/rules/detectionRules` ([`platform::microsoft_defender::1.0`](/docs/specifications/specs/platforms/microsoft-defender-1.0/)). The Defender rule id is `opentide-` followed by the rule's `metadata.uuid` in lowercase canonical form (`opentide-8f3c4a7e-…`, 45 characters), so a deploy reads no deployment state and writes none. Graph refuses a rule id that begins with a digit, which a bare UUID does ten times in sixteen; the prefix also marks the rule as opentide's in the portal and in Graph:

| Change | Requests | The tenant's answer |
|---|---|---|
| create or update | `GET detectionRules/opentide-<uuid>`, then `PATCH detectionRules/opentide-<uuid>` with the rule unless the tenant already holds it ([Unchanged rules](#unchanged-rules)) | `404` on the `GET` or the `PATCH`: `POST detectionRules` with the rule and its `id`; that create's `409`: one more `PATCH`, which updates the rule when another run created it first, and fails the rule with `microsoft_defender_rule_conflict` when it answers `404` too (another rule most likely holds the display name or the alert title) |
| disable (`DISABLED`) | `GET detectionRules/opentide-<uuid>`, then `PATCH detectionRules/opentide-<uuid>` with the rule and `status: disabled` unless the tenant already holds it so | `404`: the rule is skipped, `not on the tenant: nothing to disable`, with the `microsoft_defender_rule_absent` warning |
| delete (`REMOVED`, `--prune`) | `DELETE detectionRules/opentide-<uuid>` | `404`: skipped, `no rule opentide-<uuid> on the tenant` |

The plan counts each active rule as `create or update`; the row of `results` says which it was: `create`, `update` or `unchanged`. Any answer to the `GET` other than `200` or `404` (a `403`, or a `5xx` after retries) fails the rule with `tenant_refused` and writes nothing. When a deploy writes a rule the tenant held, the `microsoft_defender_rule_updated` event names, in `changed`, the paths in Graph's names where the stored rule differed (`changed=schedule.frequency, detectionAction.alertTemplate.entityMappings`), so a change made in the portal is seen before the deploy replaces it. A dry run writes nothing and shows the `PATCH`, which a real run sends only when the stored rule differs; with the tenant's credentials it also reads each rule, as below. A rule that fails with `microsoft_defender_rule_conflict` has the code before its message in the row's `error` (`microsoft_defender_rule_conflict: Graph refused to create …`). Any other answer fails the rule with `tenant_refused`, the status and Graph's message. A deleted rule file is retired by `opentide-<uuid>`, so `--prune` deletes only a rule opentide deployed.

A rule an earlier release created is not under that id: 1.0.0 deployed under the bare uuid (only a uuid that begins with `a` to `f`; Graph refused the others), and 0.x under ids of its own. Deploy does not touch those rules. Before the first deploy with this release, delete them in the Defender portal, or rename both their name and their alert title (deleting is simpler): Graph refuses the create of `opentide-<uuid>` while another rule holds its display name, alert title or id, and keeps them reserved for a disabled rule too, so disabling is not enough. The rule then fails with `microsoft_defender_rule_conflict`. A rule to disable or delete that only exists under its bare uuid reads `not on the tenant: nothing to disable`, or `no rule opentide-<uuid> on the tenant`: that rule may still run under the bare uuid, so delete it in the portal.

**Dry run with credentials.** When every `$NAME` a Microsoft Defender tenant's `setup` names is set, `deploy --dry-run` signs in to that tenant and sends `GET detectionRules/opentide-<uuid>` for each rule it would create, update or disable there, one at a time, and never a write (`PATCH`, `POST` or `DELETE`). It compares the answer with the update the plan shows, as a deploy does ([Unchanged rules](#unchanged-rules)), and the rule's row says what a deploy would do:

| Answer to the `GET` | Active rule | Rule to disable |
|---------------------|-------------|-----------------|
| `404` | `+ create` | `○ absent` (a deploy skips it: nothing to disable) |
| `200`, the tenant holds the rule as sent | `✓ unchanged` | `✓ unchanged` |
| `200`, the rule differs | `~ update`, then `changes <paths>` | `- disable`, then `changes <paths>` |

In `--json`, the row of `changes` has `outcome` (`create`, `update`, `disable`, `unchanged` or `absent`) and, for an update or a disable, `changed`: the paths in Graph's names that a write would replace, as the deploy's `changed` names them. A rule to delete, and a `--prune` retirement, are not read. The tally still counts the plan's actions. The read needs the same app permission as the deploy (`CustomDetection.ReadWrite.All`), and is retried after a transient answer, as every `GET` is.

A read that fails writes nothing and does not fail the dry run: the rule's row keeps its plan (`+ create or update`, `- disable`) with no `outcome`, and a warning says why: `microsoft_defender_rule_unread: Graph refused to read detection rule opentide-<uuid> on tenant lab: HTTP 403 (…); the plan shows the write without what it would change`. A sign-in that fails warns once for the tenant, and none of its rules is read. Without the credentials the dry run makes no call, and warns that a real deploy would need them.

When no rule the run read has a status mapping to its strategies, the command reports `skipped` with exit `0`. The reserved `deploy metadata` command is hidden and returns a non-zero “not implemented” result rather than reporting false success.

## A real run

A real run prints the plan's header and tally, then one line for each rule as the platform answers, so a CI log shows progress while a platform is slow, and the last line says which rule it is waiting on. The lines are append-only: no spinner and no carriage return unless stdout is a terminal, where the running rule is also shown on a live row that its result line replaces. Platforms deploy one after another; a platform's tenants deploy up to four at once (a platform plugin's one at a time), so the lines of tenants deploying at the same time may interleave: a rule's line that follows another tenant's comes under its own `Deploying to <platform> / <tenant>` header again. The `--json` document lists the rows in the plan's order whatever order they ended in. The samples below are illustrative, not captured output: a real run needs a live tenant.

```text illustrative
Deploy plan · strategy PREVIEW · 1 platform, 1 tenant
Plan: 0 to create, 0 to update, 14 to create or update, 0 to disable, 0 to delete

Deploying to sentinel / contoso · 14 rules
  [ 1/14] ✓ created   Sentinel KQL Rule                           0.4s
  [ 2/14] ✓ unchanged Staging Promote Rule                        0.3s
  [ 3/14] ✗ failed    Password spray from a single source IP      HTTP 400: Failed to parse query: syntax error near '|'
  [ 4/14] · skipped   New service installed on domain controller  not attempted after a failure
  ...
✗ sentinel · 2 deployed, 1 failed, 11 not attempted · 1.2s
✗ Deployment failed · 1 created, 1 unchanged · 1 failed, 11 not attempted · 1.2s
```

| Line | Meaning |
|------|---------|
| `✓ created`, `✓ updated`, `✓ disabled`, `✓ deleted` | The platform accepted the rule. Elastic's and Sentinel's word is what the platform did (`created` or `updated`; Sentinel reads the rule first); a platform that keeps vendor ids shows the planned action; any other platform that writes a rule by its UUID says `deployed`, since opentide cannot tell a create from an update |
| `✓ unchanged` | The tenant already held the rule as this run would write it, so nothing was written (Elastic, Sentinel, Splunk, Microsoft Defender, Datadog, Sysdig and Google SecOps, below) |
| `✗ failed` | The platform, or planning, refused the rule. The line carries the platform's own message and its HTTP status when it has one, so the cause is readable without a traceback. A long message continues on the lines below it on a terminal and stays on one line in a log |
| `· skipped` | The rule was not sent, with the reason: an `INERT` status, a Sigma rule on a YARA tenant, a retirement of a rule that never reached the tenant (`external_id_missing`) |
| `· skipped … not sent: no <platform> tenant takes its status <STATUS> (<STRATEGY> strategy)` | No tenant accepts the strategy the rule's status maps to (often a status a `RELEASE` push's promotion just wrote). The row has no tenant |
| `· skipped … not sent: its tenants list names no <platform> tenant that takes its status …` | The block's `tenants` names only tenants that are not configured or do not accept that strategy |
| `· skipped … not sent: the <platform> tenants that take its status … are manual, and its tenants list does not name them` | Only `manual` tenants accept the strategy, and a manual tenant receives a rule only when its `tenants` names it |
| `· skipped … not attempted: tenant <name> failed` | The tenant failed, so this rule was never sent to it; the other tenants go on. A tenant that failed before any rule (its credentials, its connection or its sign-in) has every rule listed this way; one that failed on a rule has its other rules listed right after that `✗ failed` line |
| `· skipped … not attempted after a failure` | The run stopped (an interrupt, or a failure of the run itself) before this rule. Every rule and platform the run never reached is listed |

A rule the tenant refuses is `failed`, and the rules after it are still deployed. A failure of the tenant itself stops that tenant, and the other tenants go on.

- **Before any rule.** Each tenant's credentials are resolved once, before its first rule, and a platform with a sign-in of its own (Sentinel, Microsoft Defender, CrowdStrike, Exabeam, Google SecOps) signs in then. On the other platforms the first rule's own requests are the first the tenant gets. When the tenant fails before it has taken anything (an unset or refused credential, a refused connection, an unknown host, a refused certificate, a sign-in that gets no token, a setup value that cannot be used, a gateway's error on a lookup), no rule was sent: every rule of the tenant is `not attempted`, and `failures` holds the tenant's own entry (`platform`, `tenant` and `error`, no rule). The tenant has taken nothing while no write the first rule sent may have landed: a sign-in and a read-only check (Elasticsearch's, Graylog's query check, Google SecOps' `verifyRuleText`) are not writes, and a write the tenant refused with a `4xx` was not taken. The run ends with `error: Deployment to <platform> failed on tenant <name>: …` in place of the outcome line, and exits `1` when no rule failed. `failure.code` is `authentication_failed` when every tenant that failed refused its credential (an HTTP `401`, or a role the tenant refuses, on any platform): `tenant` names the first, and `refused_tenants` every one when several refused, as `validate query --live` reports it. It is `tenant_unreachable` when every tenant that failed could not be reached (a refused or dropped connection, an unknown host, a proxy, a certificate it does not trust, on any platform), with `tenant` and `unreachable_tenants` in the same way. Any other tenant failure (a tenant that answered too slowly, an unset variable, a setup value that cannot be used, a gateway's error), and a run in which tenants failed for different causes (one refused its credential and another could not be reached), is `command_failed`.
- **On a rule.** When the tenant fails once a write may have landed (it was accepted, or it got no answer, a dropped connection or a `5xx`), or after an earlier rule of the tenant was sent, the rule it came on is `failed` and the tenant's other rules are `not attempted`. A platform plugin sends its requests itself, so opentide cannot tell what reached the tenant: once the plugin was called for a rule, a failure of its tenant is that rule's.

A tenant fails when it cannot be reached or signed in to (a refused or dropped connection; on Elastic, a gateway's `502`, `503` or `504` in front of Kibana on a rule lookup or a delete, once retried, as from a proxy or Elastic Cloud's front end with Kibana down; an unset or refused credential, a sign-in Entra ID or CrowdStrike answers without a token), when it refuses the key on a rule where the platform says so (SentinelOne's `401`, Bitdefender's, Graylog's and Elastic's refused key), or when a platform's own check of the tenant fails (Graylog's version); the SDKs report the same failures with `scope` `tenant`. A `401` from Splunk or HarfangLab refuses the token, so it fails the tenant too. On the other platforms, a refusal of a request made once the tenant is signed in is the rule's (a Graylog `403`, which can be scoped to one stream, among them). The run exits `1` after any failed rule, with `failure.code` `issues_found`, whatever else failed with it: a rule the tenant refuses (a `403` on a write, a role without the right to write it) is such a rule, not `authentication_failed`.

Graylog saves an event definition that notifies an id it does not hold, so before a create or an update deploy reads each notification the rule names (`GET /api/events/notifications/<id>`) and fails the rule with `graylog_definition_invalid` when Graylog answers "doesn't exist", with nothing written. That read needs `eventnotifications:read`, which the least-privilege token ([`graylog_forbidden`](diagnostics.md#graylog_forbidden)) does not need for anything else, so the check is optional: a notification the token cannot read (a `403`), a `404` that is not Graylog's "doesn't exist", or a `5xx` does not fail the rule, and deploy never skips it silently. It warns `graylog_notification_unchecked`, once for each rule that names such a notification (a run of many rules on a token without the permission warns once per rule), naming each id and the HTTP status (a `403` names the missing permission) and saying that Graylog will not check it. The warning is raised, so the result carries `Some rules reported deployment warnings`; a disablement reads no notification.

Every run ends with the platform's counts and one outcome line, passed or failed. The outcome line always counts `failed` and `not attempted` and ends with the elapsed time; it counts an action only when some rule had it:

```text illustrative
✓ Applied 91 rules to 1 tenant · 60 created, 31 unchanged · 0 failed, 0 not attempted · 1m56s
```

Splunk search macros and Sysdig Falco macros and lists are not rules: the outcome line counts them apart, each once whatever the number of tenants it went to (`Applied 1 rule and 2 macros to 1 tenant`, `Applied 3 Falco definitions to 2 tenants`), while the counts after it (`created`, `updated`) take every row. The `--json` `summary` is unchanged: it counts every row, macros and definitions included.

`--quiet` hides the lines of rules that were deployed or skipped, never a failure. With `--json`, stdout is still one document and nothing is printed for each rule: the document carries `results`, one entry for each rule and tenant of the plan, in the order they were sent, with the rules a failure never reached last, so a pipeline can post a job summary or retry only what failed:

```bash
opentide --json deploy --strategy PREVIEW --platform sentinel
```

```json illustrative
{
  "status": "failed",
  "message": "Deployment failed · 1 created, 1 unchanged · 1 failed, 11 not attempted · 1.2s",
  "error": "Deployment to sentinel failed on Password spray from a single source IP: HTTP 400: Failed to parse query: syntax error near '|'",
  "results": [
    {
      "id": "00000000-0000-4000-8003-000000000001",
      "name": "Sentinel KQL Rule",
      "platform": "sentinel",
      "tenant": "contoso",
      "action": "create",
      "status": "deployed",
      "seconds": 0.412,
      "error": null,
      "reason": null
    },
    {
      "id": "00000000-0000-4000-8003-000000000402",
      "name": "Password spray from a single source IP",
      "platform": "sentinel",
      "tenant": "contoso",
      "action": "upsert",
      "status": "failed",
      "seconds": 0.353,
      "error": "HTTP 400: Failed to parse query: syntax error near '|'",
      "reason": null
    },
    {
      "id": "00000000-0000-4000-8003-000000000403",
      "name": "New service installed on domain controller",
      "platform": "sentinel",
      "tenant": "contoso",
      "action": "upsert",
      "status": "not_attempted",
      "seconds": 0,
      "error": null,
      "reason": "not attempted after a failure"
    }
  ]
}
```

`status` is `deployed`, `failed`, `skipped` or `not_attempted`; `removed`, on a Splunk row and only when not empty, lists the saved searches the deploy deleted because an earlier name of the rule left them ([Splunk's renamed rules](#splunks-renamed-rules)), including on a `failed` row whose cleanup stopped part way; `action` is the plan's (`create`, `update`, `upsert`, `disable`, `delete`, `adopt`), except that an `upsert` the platform reports as a create or an update once sent reads `create` or `update` (Elastic, Sentinel and Microsoft Defender), and counts as one in the tally, a Datadog or Sysdig `update` whose recorded rule was gone from the tenant, so the deploy created it again (`datadog_rule_recreated`, `sysdig_rule_recreated`), reads `create`, with `reason` `recreated: missing on tenant` (`reason` is otherwise `null` on a `deployed` row), and a rule the tenant already held as the run would write it reads `unchanged` (its `status` is `deployed`, and on a Splunk row `removed` can still list renamed copies the deploy deleted). `changed`, on a Datadog or Microsoft Defender row and only when not empty, lists the rule's properties that differed on the tenant and that the update sent (Datadog: `name`, `isEnabled`, `queries`, `cases`, `thirdPartyCases`, `options`, `schedulingOptions`, `calculatedFields`, `message`, `tags`, `groupSignalsBy`, `hasExtendedTitle`, and a disable lists `isEnabled`; Microsoft Defender: the paths of the fields that differed, such as `schedule.frequency`), so a reviewer can see why a rule was updated. `external_id`, only on a row whose deploy recorded a vendor id in deployment state (a create, or a rule created again), is that id, as the shard keeps it; the human row prints it as `id 4321` before the time, and the reason after it. `adopted`, only on a row whose rule had no recorded id (or, on Sysdig, was renamed) and was found on the tenant by its opentide marker ([Rules found by their marker](#rules-found-by-their-marker)), is `true`: its `action` is what the deploy did to the rule it found (`update`, `disable` or `delete`; a planned `adopt` that created the rule reads `create`, and one that failed or was skipped stays `adopt`), its `reason` is `adopted: found on tenant by its opentide marker`, and its `external_id` is the id it found, recorded as a create's is. `seconds` is how long the rule took, `0` when nothing was sent, and `null` for a platform whose engine does not report its rules one at a time (the rules count as deployed). The envelope's `summary` holds every count, present even when it is `0`: `create`, `update`, `upsert`, `disable`, `delete` (rules sent with that action), `unchanged` (rules the tenant already held, nothing written), `failed`, `skipped` (one per skipped result row, per platform and tenant, plus one per rule a status left out that has no such row), `not_attempted`, `seconds`, `platforms` and `tenants`. `results` is absent on a dry run. A run that [verifies](#verification) adds `verified`, `verification`, `differences` and `verify_reason` to the rows it read back, and `verification` to the summary.

### Verification

A platform may accept a write and not keep what it was sent: a field it drops, a value it rewrites, a rule it creates disabled. After the last write of a run, `deploy` reads back each rule it wrote and compares what the tenant holds with what the run sent. The comparison is the one [`opentide drift`](./drift.md) makes, so a rule that `deploy` reports verified is one `drift` finds in sync, and the other way round. It is on by default; `--no-verify` turns it off.

**What is read.** Every rule row with status `deployed` and the action `create`, `update`, `upsert`, `disable` or `delete`, `--prune` retirements included, on a platform that can read a rule back (every built-in platform; a platform plugin may not). A rule that failed, was skipped or was `unchanged` is not read, nor are Falco macros and lists and Splunk search macros. A deleted rule is read to see that it is gone, by the vendor id the deployment state held before the run forgot it. A `--dry-run` never verifies.

**When.** The reads start after every write of the run, and each tenant gets one `begin_run` pass first, so what an earlier read cached is not trusted. A read that finds the rule as sent is final. A rule that the tenant does not hold as sent (`drifted`, `missing`, or a deleted rule still `lingering`) is read again, because some platforms apply a write a moment after they accept it: after 1, 2, 4, 8 and 15 seconds, a window of 30 seconds a tenant, and only that rule, so a run in which every rule is held as sent waits for nothing. The window is a function of the platform's id (30 seconds for each platform today). The last read decides. An interrupt (Ctrl-C) ends the wait: the rules not yet read as sent are reported `unreadable`.

**Never a second write.** Verification only reads. A rule that is unverified is reported, never written again: re-sending it could change what a person edited on the tenant in the meantime, and the next `deploy` or `drift fix` is the decision of whoever reads the report.

Each rule's row says what was found:

| `verification` | `verified` | Meaning |
|---|---|---|
| `verified` | `true` | The tenant holds the rule as sent (a deleted rule is gone) |
| `unverified` | `false` | The tenant did not hold it as sent when the window ended. `differences` lists the fields as `{path, kind, expected, observed}`, as `drift` does but without a direction, and `verify_reason` is `missing` (the rule is not there), `lingering` (a deleted rule is still there) or `no_field_identified` (the platform's comparison found it different and named no field) |
| `unreadable` | `null` | The read failed (a refused read, a tenant that stopped answering, no vendor id recorded, the run was interrupted); `verify_reason` says why. An error that stops a tenant (an authentication or connection failure) leaves the rest of that tenant's rules `unreadable` without another request, and a failed read is not retried |
| `unsupported` | `null` | The platform cannot read a rule back (a plugin without an auditor) |

A rule that was not read has `verified: null` and none of the other keys. `differences` names a path and never prints a value the run masks (a secret in a body is masked as in `drift`). The `summary` has `verification: {verified, unverified, unreadable, unsupported}` when the run read at least one rule.

**Warnings and exit codes.** A run in which a rule is not verified still exits as the deploy did, with a warning each:

- `deploy_unverified: <platform>/<tenant>: <name> is not held as sent: <paths>`
- `verify_unreadable: <platform>/<tenant>: <name> could not be read back: <reason>`
- `verify_unsupported: <platform>: <n> rules cannot be read back`

With `--strict` a run that wrote a rule that is unverified exits `1` with `failure.code` `deploy_unverified`, and one whose only problem is a rule that could not be read exits `1` with `verify_unreadable`. A failure that the deploy already had keeps its own code. `verify_unsupported` never fails a strict run: a platform that cannot be asked is not a rule that differs.

In the text modes the run prints `Verifying <n> rules`, then a line for each rule after the waits: `✓ <rule> <verb> · verified`, `! <rule> <verb> · unverified` with `differs: <paths>` below it, `! <rule> <verb> · unreadable (<reason>)` and `· <rule> <verb> · not verifiable`. While it waits it prints how many rules it reads again and in how long. `--quiet` prints only the warnings.

`opentide drift fix` runs its deploys without verification: it reads the tenant itself, and the next `opentide drift` is the check that a fix held.

### Two deploys of one workspace

A run that sends takes an exclusive lock on the workspace before it reads the deployment state and holds it until it ends: the plan, every send and the write of the shards. A second `opentide deploy` of the same workspace (this command, `drift --fix`, `ship` or the MCP `deploy_rule` tool) waits for it, prints the warning `deployment_state_wait` once, and then plans from the state the first run wrote, so a rule the first created is an update for the second, not a second create (Elastic, which keeps no id, ended with the rule twice; Graylog with a rule no shard names). Ctrl-C while it waits ends it, `failed` with the code `interrupted` and exit `130`, before anything is sent. A `--dry-run` writes nothing and takes no lock.

The lock is the operating system's advisory lock on `.opentide/cache/deploy.lock` (the folder `opentide setup` gitignores; the file holds nothing and is safe to delete), so it is released when the run ends, however it ends: a killed run leaves nothing to clear. One lock covers the whole workspace, not one platform or tenant, because a shard is a rule's file and binds it on every platform and tenant. It guards one checkout: two machines, or two clones of the repository, do not see each other's lock; CI serialises those with a concurrency group ([CI/CD](../usage/workflows/ci-cd.md)). When the file cannot be locked (a read-only folder, a file system with no locks), the run warns `deployment_state_unlocked` and goes on without it.

### Unchanged rules

A rule whose status deletes it (`REMOVED`) that the tenant does not hold is not `unchanged` (nothing was written to compare) and is not counted under `delete`: it is `skipped` with the reason `already gone from the tenant`, under `--prune` as on a status-driven delete, and its binding is forgotten. Elastic reads Kibana's `{"message": "rule_id: … not found", "status_code": 404}` as the tenant's own "no such rule", HarfangLab its REST framework's `{"detail": …}`, Splunk `404` with `Could not find object id=<name>`. Sentinel and Graylog answer the `DELETE` of a rule they do not hold with a success, so their deploy reads the rule first and sends no `DELETE` when the read says it is gone: Sentinel ARM's `404` whose code is `ResourceNotFound` or `NotFound` and whose message says `not found` and names the rule as `'<id>'` or `/<id>'`, Graylog's `404` whose message is `Event definition <id> doesn't exist`. On these five, any other `404` (a proxy page, an empty answer, a message that only quotes the request's path, a space, workspace or resource group that does not exist, a Splunk app that does not exist, which answers `Action forbidden.`) is the route's and fails the rule, as do those words under another status. CrowdStrike and SentinelOne answer the `DELETE` of a rule they do not hold with an error a route could answer too (CrowdStrike `404`, or `409` while a delete runs; SentinelOne `400` `Could not find rule with id`, a `404`, or `200` with `affected: 0`), so their deploy reads the rule back by its id, as drift reads it (`GET …?ids=<id>`): the rule is gone only when that read answers `2xx` without the rule; a read answered otherwise, or one that still lists the rule, fails the rule with the `DELETE`'s error and what the read showed, and keeps its id. CrowdStrike reads it after a `DELETE` answered `404` or `409`: a `200` whose `errors` hold only `404`s holds no rule, and one that lists the rule `deleting` (a background delete, which may still fail) is read again, three reads at most, then fails the rule. SentinelOne reads it after every `DELETE`, since a `200` may count a rule it only disabled (an `Active` one, or one still activating): a rule still listed after a `200` that matched it is deleted again, three passes at most, then fails; once a read omits it, it was deleted. Bitdefender reads GravityZone's "the rule does not exist" (`-32002`) to `deleteCustomRule`, a JSON-RPC code no route answers. Carbon Black reads a watchlist that holds no report of the rule's title (below). Datadog reads a `GET` of the stored id answered `isDeleted: true` as gone; Datadog and Exabeam answer a route with the same `404` as a rule they do not hold, so each confirms a `404` against its full listing, matched on the rule's id: Datadog a `404` to the `GET` or the `DELETE` against the org's custom rules (`GET /api/v2/security_monitoring/rules`, every page, listed after the `404`), with the `datadog_rule_missing` warning, Exabeam a `404` to the `DELETE` against the tenant's rule list (`GET /correlation-rules/v2/rules`, unfiltered, since a `--prune` delete has no name), with the `exabeam_rule_missing` warning. The rule is gone only when that listing lacks its id; a listing that still holds it, or that fails, fails the rule and keeps its id. A `DISABLEMENT`'s `404` on either is confirmed the same way before its id is forgotten. Google SecOps reads a `404` with `NOT_FOUND` in Google's error envelope, to the `DELETE` (`deletion = "delete"`) or to the archive's read and writes, with the `google_secops_rule_missing` warning, once the instance's rule list (`GET rules`, every page) answers without the rule: a project, location or instance that does not exist answers `NOT_FOUND` too, and its list fails. A list that still names the rule, or that fails, fails the rule and keeps its id, as does a `404` without Google's envelope (a proxy's page, an endpoint that is not the Chronicle API). Sysdig reads the rule before it leaves any policy: a `404`, which a route answers too, is gone only when the rule-name lookup (`GET /api/secure/rules/groups?name=`) answers a list in which no rule has its id. Then no policy is left and no `DELETE` is sent: Sysdig refuses to delete a rule a policy holds, so a policy that holds the name holds another rule of that name. A lookup that still lists the id fails the rule, as does a read or lookup that fails: nothing is written and the id is kept. A delete that first retired a pending replacement's old rule wrote, and counts as a delete. A Datadog `DELETE` a gateway answered (`502` to `504`) is sent again, and a `404` to that resend, once the listing lacks the id, is the first copy's work: the rule reads deleted. Exabeam resends a `DELETE` only after a `429` or an expired token, which Exabeam did not act on, so its `404` is confirmed as any other. Microsoft Defender skips it with its own reason ([Microsoft Defender rules](#microsoft-defender-rules)).

A deploy does not rewrite a rule the tenant already holds as the run would write it, whether the run selected the rule from the commit or with `--all`. It compares what it would send with what the lookup it makes anyway answered, field by field, on the fields opentide sends (Sentinel's replace also drops a member opentide no longer sends, so the workspace's is compared too):

| Platform | Compared | Not a difference |
|----------|----------|------------------|
| Elastic | Kibana's rule against the replace a deploy would send: every key the block sends, and every key the block can set and omits, which the replace returns to Kibana's default | the fields Kibana writes itself (`id`, `created_at`, `updated_at`, `created_by`, `updated_by`, `revision`, `version`, `execution_summary`, `rule_source`, `immutable`), the `ecs` Kibana adds to each `required_fields` entry, the `uuid` it gives each action on every write, and the default `frequency` (`summary: true`, `notifyWhen: onActiveAlert`, no throttle) of an action the block sends without one, an omitted key held empty (`null`, `""`, `[]`, `{}`) or at Kibana's default (`max_signals: 100`, `interval: 5m`, `from: now-6m`, `to: now`, `threat_indicator_path: threat.indicator`), a machine learning rule's one job held as a list (`["job"]` for the `"job"` sent), the preserved fields (`actions`, `exceptions_list`, … without the block's table for them), an empty member Kibana adds inside a sent object, `73` against `73.0`. An omitted key set by hand in Kibana (a `max_signals` of `500`, a `note`, a `false`) is a change, and the replace resets it |
| Sentinel | the rule ARM answers a `GET` of (same resource and `api-version` as the `PUT`) against the `kind` and `properties` a deploy would send. A `PUT` replaces the rule, so a member opentide no longer sends but the workspace holds is a difference too | the members ARM writes itself (`etag`, `id`, `name`, `type`, `systemData`, `lastModifiedUtc`), a member ARM answers empty (`null`, `false`, `""`, `[]`, `{}`), the trigger's defaults (`GreaterThan`, `0`), a duration in ARM's own form (`PT1H` against `PT01H00M00S`), `1` against `1.0` |
| Splunk | the saved search's settings against each setting a deploy sends (an update writes no other), the `description` with its `opentide rule <uuid>` line and the empty `alert.managedBy` among them | Splunk's `1` and `0` for `true` and `false`; an emptied setting the tenant does not answer |
| Microsoft Defender | the rule Graph answers a `GET` of against the update a deploy would send, member by member, a list item by item in order; a member the tenant holds that the update does not send is a difference too | the members Graph writes itself (`id`, `createdBy`, `createdDateTime`, `lastModifiedBy`, `lastModifiedDateTime`, `detectorId`, `isEnabled`, `lastRunDetails`, `contentProvenance`, `schedule.period`, `schedule.nextRunDateTime`, `queryCondition.lastModifiedDateTime`, and the alert template's `impactedAssets`, `category` and `mitreTechniques`), the lookback Graph fixes when the update sends none, a member missing or answered empty (`null`, `false`, `""`, `[]`, `{}`), a frequency or lookback in Graph's own form (`P1D` against `PT24H`, `PT0S` for near real time), `1` against `1.0` |
| Google SecOps | the rule's `text` (byte for byte), its `scope` (by scope id; a rule that has one the deploy does not name is a difference) and its run state, read from `GET rules/<id>` and `GET rules/<id>/deployment`: `enabled` and `alerting` as the deploy sets them, and `runFrequency` with its schedule only when the block names a `run_frequency` | the `etag`, the revision, the compilation and execution state and every other member Google writes itself; Google's omitted `false`; a schedule duration in other units (`"1800s"` and `"1800.000s"`); a `runFrequency` the block does not name |
| Carbon Black Cloud | the report the lookup `GET`s (`reports/<id>`) against the whole report the `PUT` would send back, member by member. A `PUT` replaces the report, so a member the body leaves out is a difference too | the report's `timestamp` (the deploy stamps it on every run), a member missing or answered empty (`null`, `""`, `[]`, `{}`: the `field` and `link` of an IOC), the order of `tags` and of `iocs_v2` (IOCs are matched by `id`), `8` against `8.0` |

A field opentide sent before and no longer sends is handled as each platform's write handles it:

- **Elastic.** A deploy replaces the whole rule, which drops such a field. While the tenant still holds a value in it, the rule is a change, and the replace removes the value.
- **Sentinel.** A deploy replaces the whole rule. A member the workspace still holds that opentide no longer sends (an alert title, a custom detail, an entity mapping, the trigger, the template link, a grouping or a sub-technique) is a change, and the replace removes it. Members ARM writes itself and members it answers empty are not a difference.
- **Splunk.** An update writes only the settings opentide sends, and the others keep their value on the saved search: a setting removed from the block's `advanced` table stays on the tenant, and the rule reads `unchanged` when every setting opentide sends is the same. Clear such a setting in Splunk. `disabled` is the exception: a rule whose status does not disable it sends no `disabled`, yet a saved search the tenant holds disabled (turned off by hand) is a change, and the deploy writes `disabled=false` to enable it again; a rule whose status disables it sends `disabled=true`, so a saved search someone enabled is disabled again. A saved search 0.28.1 deployed has no `opentide rule` line and may hold responders in `alert.managedBy`, which opentide now sends empty: it reads as changed, and is rewritten once.
- **Microsoft Defender.** Graph's update keeps a property the request leaves out, so an update sends every property a key of the block can set: a key you removed goes back to its default, or to empty. That is `alert.grouping` (`alertPerEvent`), `incident` (`isExcludedFromIncidentCorrelation: false`), `schedule.lookback` (the lookback Defender applies to the frequency, `PT4H` at `1H`, `PT12H` at `3H`, `PT48H` at `12H`, `PT720H` at `24H`, only when the query reads Defender XDR data), `alert.custom_details` (`{}`), `scope.device_groups` (an empty list, every device), and every entity mapping and automated action (`[]`). A rule's first deploy, which creates it, still leaves unset keys out. A removed `schedule.lookback` is not sent for a rule on Microsoft Sentinel data only, which sets its own lookback, nor at `NRT` or a custom frequency: the tenant keeps its value until you set one. A DISABLEMENT's `PATCH` is the same update, so it carries these values too. A key the update leaves out that someone set on the tenant (a removed `schedule.lookback` above) is named in `changed` on every deploy until it is removed there: deploy shows the edit, it does not undo it. Whether Graph clears a collection or dictionary an update sends empty, or merges it, is [check 3 of the tenant test plan](https://github.com/opentidehq/opentide/blob/development/docs/internal/microsoft-defender-tenant-test.md) to confirm.
- **Elastic.** An update replaces the rule (`PUT`). A block that has an `actions` or `exceptions` table is the whole truth for its fields: `actions.notify`, `actions.respond`, `actions.timeline` and `exceptions` no longer sent are left out of the update, so Kibana drops them, and a rule that still holds one reads `updated`. A block without those tables leaves what a person set in Kibana (rule actions, response actions, the Timeline, exception lists) alone, as do `throttle`, `meta`, `output_index`, `namespace`, `concurrent_searches` and `items_per_search`, which no block sets.

A Sentinel rule is read with a `GET` before it is written. A `404` is a `create`, a rule that differs is an `update`, and a read ARM refuses (a `403`, or a `5xx` after retries) fails the rule with ARM's reason and writes nothing. A deployed Sentinel rule's `action` is what ARM did (`create`, `update` or `unchanged`) in place of `upsert`; a rule that failed or was not attempted keeps the plan's. A `disable` or `delete` keeps its action.

A Google SecOps rule is read the same way, by the id deployment state keeps: `GET rules/<id>` and `GET rules/<id>/deployment`. A rule that holds the deploy's text, scope and run state, and is not archived, is not written, not even verified, so it keeps its revision (every text change is a new revision that Google re-initialises for about an hour), and its row's `action` reads `unchanged`. A disablement of an archived rule reads `unchanged` too, since a deploy leaves it as it is. A `404` is a rule the tenant lost, created again, and any other failed read fails the rule and writes nothing.

A Microsoft Defender rule is read the same way, by `GET detectionRules/opentide-<uuid>`, to disable it too ([Microsoft Defender rules](#microsoft-defender-rules)). Its row's `action` is what Graph did (`create`, `update` or `unchanged`); a disabled rule the tenant already holds disabled reads `unchanged`. A value Graph answers in a form the comparison cannot read is a difference, so the rule is written rather than left as it was.

The rename cleanup ([Splunk's renamed rules](#splunks-renamed-rules)) runs for an unchanged rule too, so a copy a failed delete left is found on the next deploy; the row reads `unchanged` and lists the copies it deleted under `removed`.

A Splunk schedule opentide draws (a `frequency` with no `custom_time`) takes its minute and hour from the rule's UUID, so it is the same on every deploy, and rules spread over the day; a `frequency_scheduling = "current"` tenant takes the deploy's time, so its rules are rewritten on every deploy.

A Sysdig rule is read with a `GET` by its stored id before it is written, and sent a `PUT` only when its text differs from the compiled body, after the normalisation of the write check ([sysdig-1.1](https://github.com/opentidehq/specifications/blob/main/specs/platforms/sysdig-1.1.md#unchanged-rules)). Its runtime policies are reconciled either way. A rule that needs no `PUT`, no policy edit and no change to the binding it records reads `unchanged`, as after a redeploy with nothing changed or a policy renamed in the console and the snapshot synced again; a rule whose policies changed (it joined or left one) reads `update`.

A Carbon Black report is read with a `GET` by its id (`reports/<id>`, found through the watchlist's `report_ids`) before it is written, and sent a `PUT` only when the report differs from the one the deploy would send back: its `description`, `tags`, `severity` and its IOCs, which are the rule's alone (`metadata.uuid`). A report that needs no `PUT` (the tenant holds it as sent) is sent nothing and reads `unchanged`, with the `rule_unchanged` event naming the report. A report the lookup does not find is created as before; a read that fails fails the rule with `tenant_refused` and writes nothing. Deleting a report the watchlist holds is never skipped. A rule to delete (`REMOVED`) whose report the watchlist does not hold, and whose IOC no other report holds, is sent nothing: it is `skipped`, `already gone from the tenant`, and not counted under `delete` (above).

A CrowdStrike rule that is updated or disabled is read with a `GET` by its stored id (`correlation-rules/entities/rules/v1?ids=<id>`) before it is written, and sent a `PATCH` only when the tenant does not already hold what it would send: the check `opentide drift` calls, which ignores the members Falcon writes itself (`id`, `rule_id`, `created_on`, `last_updated_on`, `version`, `user_id`, `user_uuid`), compares `@every` and `lookback` durations by their length and `start_on` and `stop_on` by the instant they name, and takes an empty `tactic` or `technique` for none. A rule that needs no `PATCH` is sent nothing and reads `unchanged`, with the `rule_unchanged` event, so the rule's modification time on the tenant does not move. A rule the read does not list is sent the `PATCH` as before; a read that fails fails the rule and writes nothing. A `stop_on` the tenant holds that the block no longer sets (the schedule's `end`) cannot be cleared by a `PATCH`, and CrowdStrike's own Terraform provider documents that removing a set `stop_on` takes a destroy and a create: the rule is deleted (`DELETE ?ids=`) and created again (`POST`, the rule as a create sends it), its row reads `updated` and the `crowdstrike_rule_recreated` event names the old id, the new one (`new_rule_id`) and the reason, and deployment state records the new id. The rule has a new id on the tenant. If the `DELETE` succeeds and the `POST` fails, the rule fails with a message that says it was deleted from the tenant and is to be deployed again, its id is forgotten from `.opentide/states/deployment/`, and the next run creates it. A `start_on` the tenant holds that the block no longer sets (no `start`) is not a difference: CrowdStrike requires a start, the compiler sends none for a block with no `start`, and the value the tenant holds satisfies "no start bound", so the rule is read as unchanged and the start stays. Deploy ends every CrowdStrike correlation rule's description with the line `opentide: <uuid>`. A rule with no id in `.opentide/states/deployment/` for the tenant, or whose recorded rule the tenant no longer holds, is looked up by that line over one listing of the tenant's rules per run: the one rule found is adopted (`crowdstrike_rule_adopted`), several fail the rule (`crowdstrike_rule_duplicated`), and a listing that fails writes nothing (`crowdstrike_rule_lookup_failed`).

A Datadog rule is read with a `GET` by its stored id before it is written, and updated only when a property opentide writes differs from the compiled body: its name, whether it is enabled, its queries, cases, third-party cases, options, schedule, calculated fields, message, tags (as a set), signal grouping and title setting. An update of a rule with no `schedule` sends `schedulingOptions: null` and `calculatedFields: []`, which removes a schedule the rule had. Properties Datadog adds (`id`, `version`, `defaultTags`, …) and defaults it fills in for a property the body leaves out are not differences. An unchanged rule is sent nothing and its row's `action` is `unchanged`.

A tenant's Datadog rules are deployed four at a time: the requests of up to four rules are on the wire together, and the rows of those four are printed, and their ids recorded, in plan order once all four answered. When one of the four fails its tenant, the others are already on the wire: each id a create got is still recorded, and a rule the tenant took is printed after the line that reports it `not attempted`, and takes that row's place in `results`. Every other platform sends one rule at a time. A Datadog create that gets no answer, or a `5xx`, is looked for among the org's custom rules by its `opentide_uuid:<uuid>` tag before the rule fails: none, the create is sent once more; one, its id is recorded and the row is `created`, with the warning `datadog_create_confirmed`; more than one, the rule fails `datadog_rule_duplicated`, naming them. A listing that fails keeps the rule `datadog_create_unconfirmed`. A rule with no id recorded for the tenant is looked up by that tag before any create, in the same listing (one a tenant a run): one rule holding it is adopted and its id recorded (`datadog_rule_adopted`, the row's `adopted: true`), several fail the rule (`datadog_rule_duplicated`), and a listing that fails creates nothing (`datadog_rule_lookup_failed`).

The other platforms still write each selected rule, each for its own reason:

| Platform | Why it is rewritten |
|----------|---------------------|
| SentinelOne, Bitdefender, Exabeam | An update goes by the stored vendor id, with no lookup. Comparing would need a `GET` per rule and a reading of each vendor's own form of the rule (fields it renames or computes), and a wrong `unchanged` would leave a changed rule undeployed |
| Graylog | An update is a `PUT` by the stored id, after a read of its scope, with no comparison. Graylog's form of an event definition adds ids and per-type `config` defaults. A rule with no stored id, or whose stored definition Graylog no longer holds, is looked up by its opentide marker first (the tag `opentide.<uuid>` on 7.2 and later, the description's last line `opentide: <uuid>` on every version, in the tenant's unfiltered definitions listing, once a tenant a run): one definition found is adopted and its id recorded (`graylog_rule_adopted`, the row's `adopted: true`), several fail the rule (`graylog_rule_duplicated`), a listing that fails, or a token whose user may not read every definition, creates nothing (`graylog_rule_lookup_failed`) |
| HarfangLab | A Sigma rule is a `PUT`, then a `POST` when the rule is not there (a `404`), with no lookup. A YARA file is a `PUT` at its recorded id, else it is looked up [by its marker](#rules-found-by-their-marker) and updated or created. A write counts only when the tenant's answer says it stored the rule; a refusal fails the rule with the tenant's message. After a YARA write that is not a delete, one `GET` of the Sigma rule of the same uuid: a Sigma rule of the tenant's Sigma source that a change of kind left live is the warning [`harfanglab_rule_leftover`](diagnostics.md#harfanglab_rule_leftover) (another source's is logged at information level, shown with `--debug`), and it is never deleted. After a Sigma write that is not a delete, the YARA files the run already listed (for its YARA rules; the Sigma rule never lists) that carry the rule's marker are the same warning when in the tenant's YARA source, naming the file, and an information log otherwise; it looks only when the run's YARA rules made a complete listing, so a run whose YARA rules are all already bound (written by `PUT` at their recorded ids) reports none |


### Rules found by their marker

Every built-in platform that keeps vendor ids adopts by marker, as its page in the platform specifications says (its "Pull-request staging" section); a platform plugin does not. On such a platform, deploy writes each rule's opentide marker into what it sends (its UUID, in a tag, a description line or a rule-text field, as the platform's specification says), and, before it creates a rule that has no id for the tenant in `.opentide/states/deployment/`, it lists the tenant's rules that carry the marker, whatever the run (a local one, the production job, or a pull request's staging job):

| The tenant holds | What deploy does |
|---|---|
| no rule with the marker | creates the rule and records its id; a disable or a delete writes nothing and warns `external_id_missing` |
| one | adopts it: updates it (or disables or deletes it, as the strategy says), records its id as a create's, and logs `<platform>_rule_adopted` at `WARNING` with the platform, tenant, id (`rule_id`) and rule UUID; the row has `adopted: true` |
| several | fails the rule with `<platform>_rule_duplicated`, naming their ids (`ids`), and writes nothing |
| the listing failed | fails the rule with `<platform>_rule_lookup_failed`, and writes nothing |

A listing fails when the tenant refuses it or answers something that does not read, when it reaches the platform's page cap with more to read, when it reads fewer rules than the tenant reported, and, on Graylog, when the token's user may not read every event definition (Graylog leaves those out of the listing and its total): a partial listing is never read as "none", so it never leads to a create. A deployment state file under `.opentide/states/deployment/` that cannot be read may bind the rule found, so it fails the lookup too. A rule whose id another rule's shard binds on that tenant is never adopted, whatever marker it carries. `<platform>_rule_adopted` does not raise the run's warnings: a run that adopts and raises nothing else exits `0`.

A rule with a recorded id is updated by that id with no listing. When the tenant answers that the recorded rule is gone, the rule is looked up by its marker as if it had no id, in every run, the stale id left out: one found is adopted and its id replaces the stale one; none found, an update creates the rule again, a delete counts as done (`already gone from the tenant`), and a disable warns `external_id_missing` and is skipped. Either way the stale binding is forgotten, in a run that can record it. A run that cannot record a new id (the shards are ignored by git) fails the rule with `deployment_state_ignored` instead.

Because the next run finds what this one created, every built-in platform creates in any CI run: `deployment_state_unpersisted` applies only to a platform plugin, which does not adopt, and to Sysdig's Falco definitions and Splunk's search macros, which keep it until they are looked up by name themselves. A platform's row in the registry says whether it adopts (`adopts_by_marker`); a platform plugin never does. A dry run plans such a rule's create as `adopt` (`to create or adopt`; the plan line names it only when the plan has one, and the `--json` `summary` always counts it); a disable or a delete with no id keeps its action, and drift skips it as before. Once sent, the row reads what was done.

**Sysdig** lists nothing by marker: it asks Sysdig for the rules of the block's name (`GET /api/secure/rules/groups?name=<name>`, the call the name check already sends, once a tenant and name per run), and adopts the one rule of that name that carries the tag `opentide_uuid:<uuid>` as a whole tag in exact case, is not Sysdig's own (`origin`), is not a tuning, and whose id no other rule's state binds. Deploy writes that tag last among a rule's tags on every create and update, also when the block sets `tags`, so a rule's request body gains it. A rule of the name that is not such a candidate is `sysdig_rule_name_taken`, as before. A tuning carries no tag and is never adopted: with no id recorded, or renamed, it is created unless a custom tuning of its name exists that no state binds, which is `sysdig_rule_name_taken` naming their ids. A tuning a binding names as a tuning (`"tuning": true`) shares the name: one a shard binds, this rule's own included, in every run, and one only an inflight record binds only in a pull-request run, which writes the records; an id under a record's `displaced` or `duplicates` is not bound. An adopted rule is handled as a recorded one: read, updated when it differs, joined to its policies (`sysdig_rule_adopted`), and its id and name recorded. A rename looks the new name up the same way before it creates it, so a rule an earlier run left there is taken as the new one. A create that got no answer (`sysdig_create_unconfirmed`) is not sent again in the run; the next run's lookup finds the rule by its tag and adopts it.

Exabeam's marker is the last non-empty line of the rule's `description`, `opentide: <uuid>`, compared in exact case; the lookup is one unfiltered `GET /correlation-rules/v2/rules` a tenant a run, matched on the client. A listing that holds rules and no `description`, that carries a paging member, or whose `total` or `count` is not the number of rules it lists fails the lookup (`exabeam_rule_lookup_failed`) rather than read as "none". A rule that holds the block's name but not the marker is never adopted: the create still fails `exabeam_name_conflict`. A recorded rule whose `PUT` answers `404` is looked up by its marker (its own id excluded) before it is created again: one rule is adopted and its id replaces the stale one (`exabeam_rule_adopted`), none is `exabeam_rule_recreated` and a create, several are `exabeam_rule_duplicated`.

### Pull-request runs: the inflight id record

A pull or merge request run in CI that does not persist state (no `--persist-state-externally`) never writes `.opentide/states/deployment/`: only the production run commits it. On a platform that keeps vendor ids, such a run writes each binding it makes to `.opentide/inflight/deployment/<uuid>.json` (`inflight.deployment::1.0`, the deployment-state specification's "Inflight id record") instead:

| The run | Where it writes |
|---|---|
| creates or adopts a rule | the record binds the tenant to the id, and lists the pull request (`platform`, `number`, `url`, the rule's `metadata.version`, `recorded_at`) |
| updates or disables a rule through the record's binding | the record lists the pull request on that binding, or refreshes its `version` and `recorded_at` |
| deletes a rule through the record's binding | the binding goes from the record, and the file once it holds nothing |
| goes through the shard's binding | nothing: the shard and the record are left as they were |

The run reads the record after the shard: the shard's binding for a platform and tenant wins, and the record's is used only when the shard has none (but for a renamed Sysdig rule, below), so a rerun of the pull request updates the rule it created without a lookup by marker. The pull request comes from the CI platform's metadata, as the inflight shards' `change` (GitHub's event file, GitLab's `CI_MERGE_REQUEST_IID` and `CI_PROJECT_URL`, Azure's pull request id and number, with the URL built from `SYSTEM_COLLECTIONURI`, `SYSTEM_TEAMPROJECT`, `BUILD_REPOSITORY_NAME` and the id, since Azure Pipelines defines no variable for it). An Azure pipeline that builds a GitHub repository (`BUILD_REPOSITORY_PROVIDER` is `GitHub`) records GitHub's pull request, with `platform` `github`: the number is `SYSTEM_PULLREQUEST_PULLREQUESTNUMBER`, never the pull request id, which is GitHub's internal one, and the URL is `https://github.com/<BUILD_REPOSITORY_NAME>/pull/<number>`. One that builds a repository of any other host (Bitbucket, GitHub Enterprise Server) names no pull request. A run whose metadata gives no number or URL writes the shard, as a push or local run does, and logs a warning that names the values its CI platform did not give. The id is logged as `external_id_recorded`, wherever it is written.

A Sysdig binding is read and written whole: a rerun of the pull request leaves the policies the record's binding lists. When the run renames a rule (or a tuning) the shard binds on a tenant that accepts `RELEASE`, it creates the new one, keeps the old one, and the new binding names the old one as `replaces` (`replaces_name`, and `replaces_tuning` for a tuning). A run that reads the record takes that binding over the shard's while its `replaces` is the id the shard binds, so a rerun updates the new rule and does not create it again; it never retires the old one, which a run that persists state does. A rule under a record's `displaced` or `duplicates` is not taken by its marker, so a production run that finds only such a rule under the new name fails `sysdig_rule_name_taken`, a renamed tuning's included: after a merge the run cannot confirm, it keeps the shard's rule and creates no other. [`deploy retire-staging`](#deploy-retire-staging) deletes that duplicate once its ownership check holds. A tuning another rule's binding names, or this rule's own record's (a pull request's copy), shares the name; a binding that is not a tuning's does not make a tuning of that name bound. A Datadog `from: signals` query filters on the id the named rule's record binds, when the shard binds none. A record that cannot be read refuses each of its rule's state-backed deploys, even where the shard binds the tenant, since the run cannot know whether the record binds another id.

On the six platforms that keep no id (Sentinel, Microsoft Defender, Splunk, HarfangLab, Carbon Black Cloud, Elastic), the record binds each staging tenant to the address the deploy derives for the rule (on a tenant that also accepts `RELEASE`, only an address production does not deploy there, below): the Sentinel analytics rule id and the HarfangLab Sigma, Carbon Black Cloud and Elastic rule ids (the rule's UUID), the Defender detection-rule id (`opentide-<uuid>`), and the Splunk saved-search name (with ` - Rule` for a correlation search). A HarfangLab YARA file has no derived address: HarfangLab gives it its own id, which the deployment state keeps. The binding lets the staging cleanup delete a closed change's copy there. A rerun lists the pull request on that binding again. When the address changes (a Splunk rule renamed, say), the new one is bound with this run's change only, and the old one moves to the record's `duplicates` for that tenant, so the cleanup still finds the copy left under the old name; nothing bound is dropped. Another open change that had deployed the old address binds its own again on its next run. A record whose `duplicates` lists the address it binds on the same tenant is refused. A delete in the run (a Carbon Black Cloud report whose status turns deployment off) removes the binding when it names the deleted address. On a tenant that accepts `RELEASE`, the address is recorded only when production does not deploy it there. The run reads every rule file at the tip of the target branch once (`refs/remotes/origin/<branch>`, the branch `GITHUB_BASE_REF`, `CI_MERGE_REQUEST_TARGET_BRANCH_NAME` or `SYSTEM_PULLREQUEST_TARGETBRANCH` names), routes each as a `RELEASE` run would, and collects the addresses production deploys on each tenant, under the pull request's configuration and under the tip's `.opentide/configurations` (their tenants' `[[modifiers]]` and Splunk `enterprise_security` included). The tip's configuration is resolved on its own, as the workspace's folder, with no parent instance. An address in that set is production's, whatever file holds the rule there: a rule the pull request moved to another file, and another rule that derives the same address (two Splunk rules of the same name), both record nothing. An address not in the set is the pull request's own and is recorded. An address the record already holds that production now deploys there (a rule of the same Splunk name merged since the last run) is production's: the binding is removed, with its changes, so the cleanup never deletes it. When the tip cannot be read (no target branch, the remote branch not fetched, a workspace outside its repository, a tip configuration that does not resolve, a tip rule whose status maps to no strategy or whose modifier does not apply), nothing is recorded on a tenant that accepts `RELEASE`, and the run warns `derived_address_tip_unread` once. A single tip rule that cannot be routed is enough: recording stops on every tenant that accepts `RELEASE` for the whole run, not only for that rule's address: a staging copy left behind can be removed by hand, a deleted production rule cannot. A `PREVIEW`-only tenant still records. The CI job must fetch the target branch for the comparison. A workspace in a folder of its repository reads its own folder at the tip.

The dry run of a pull or merge request run (`deploy --dry-run` in the same CI) reads the record the same way, so a rule the record binds is planned an `update` (or a `delete`), never `adopt`; a record that cannot be read fails its rule's preview, with the state's code. `--persist-state-externally` makes the dry run, as the deploy, read the shard alone.

A lookup by marker never adopts an id any record binds to another rule, as it never adopts one another rule's shard binds; nor an id under a record's `displaced` or `duplicates`, which the staging cleanup deletes, for any rule. A record that cannot be read fails the lookup (the rule's row is `failed` and names the file), as an unreadable shard does: the run cannot know the id found is not another rule's.

### Splunk's renamed rules

Splunk names a saved search after its rule's title, with ` - Rule` for a correlation search, so a renamed rule, or one that gains or loses ` - Rule`, is written under a new name. Its `search` is the block's `query` as written, with nothing appended, and its `description` is the rule's, with a last line `opentide rule <uuid>` that names the rule.

- **After each write.** Once a rule's saved search is written, the deploy lists the saved searches of the tenant's app that name the rule (one request), and deletes every one under another name that counts as opentide's: a saved search that carries the rule's marker, is in the tenant's app, and is owned by `nobody` or by the account opentide's token signs in as. opentide writes through `/servicesNS/nobody/<app>/`, but Splunk records that account (`admin`, say) as the owner of what it creates. When the listing holds a copy of another owner, the deploy asks `GET /services/authentication/current-context` once per tenant for that account (read-only, and only then); if that fails, it logs a warning and deletes `nobody`'s copies alone. A copy that another user owns, a saved search shared from another app, and one that only mentions the UUID elsewhere in its description are left alone. **A clone an analyst made in Splunk Web while signed in as the token's own account counts as opentide's** (a clone keeps the description and its marker, and is owned by whoever cloned it), so the next deploy of the rule deletes it. Give opentide's token a dedicated Splunk user if analysts' copies must survive: their clones, owned by their own users, are then never touched.
- **When a rule is retired.** A rule whose status maps to `DELETION` deletes its saved search under its name now, then the copies the same way, so a rule renamed and retired in one commit leaves nothing behind.
- **Reported.** The result row lists the deleted names under `removed`, and the dry run's note says the deletes will happen; the listing and the deletes are not in the dry run's plan, since only the tenant knows its saved searches.
- **Failures.** A copy that cannot be listed or deleted fails the rule with `splunk_renamed_search_not_deleted`, which leads the row's `error` (`splunk_renamed_search_not_deleted: saved search …`). The message says the new saved search was written, names the copy and the ones already deleted, and `removed` still lists those. The next deploy of the rule finds the copy again.
- **Saved searches from 0.28.1 and earlier** have no `opentide rule` line until they are deployed again. A rule renamed before its first deploy with this release leaves its old saved search: delete it in Splunk.
- **A deleted rule file** is retired by a `RELEASE` run with `--prune` from the run that deleted it: its saved search under its last name, then every copy that carries its marker ([Deleted rule files](#deleted-rule-files)).

### Carbon Black Cloud reports

Each Carbon Black Cloud rule is its own watchlist report: the report is titled with the rule's `name` and holds one IOC, the rule's (its id is the rule's `metadata.uuid`, its value the query). A deploy replaces the report's IOCs, description, tags and severity with the rule's; it never merges them with what the tenant holds. The block has no `report` key since 1.4: a block that still sets one fails `opentide validate` with [`carbon_black_report_removed`](./diagnostics.md#carbon_black_report_removed), and `opentide migrate carbon-black-report --apply` removes it ([migrate](./migrate.md#migrate-carbon-black-report)). Two rules that would land on one report fail [`carbon_black_report_collision`](./diagnostics.md#carbon_black_report_collision).

Through 1.3, rules could share a report. On every deploy of a rule, whatever its status, the deploy takes the rule's IOC out of any other report of its watchlist that holds it, and deletes that report once it holds no IOC. The row carries a warning naming the report: `report_ioc_removed`, or `report_auto_deleted` when it was deleted. A retired rule's own report is deleted (`report_deleted_with_rule`). Every such report is tried, after the rule's own report is written: when the tenant refuses one, the others are still cleaned and said, and the rule fails (`tenant_refused`) with one message naming each report left holding its IOC, by title and id. The next deploy tries them again.

A dry run shows the rule's own report only: the create's `POST` and the watchlist's `PUT`. It cannot read what the tenant's other reports hold, so the take-outs appear in a real deploy's warnings alone (carbon-black-cloud-1.0 1.4, "Deploy lifecycle").

When the watchlist refuses a report the deploy has just created, the deploy deletes that report again and fails the rule. If that delete fails too, the failure names the report's id: delete it in the console before deploying again.

### Deleted rule files

Deleting a rule file does not delete the rule from the tenants it reached. Every run looks for rules deployed earlier whose file is gone, and warns about them: without `--prune`, `--json` lists each one under `retirable` (one entry per rule and tenant: `platform`, `tenant`, `uuid`, `name`, the block's last `status`, `action: "delete"`, and `unsupported` with the reason where the platform cannot retire it), and nothing is sent. A `RELEASE` run with `--prune` retires them, as each platform retires a rule whose status maps to `DELETION`:

```bash
opentide deploy --strategy RELEASE --prune --dry-run   # the plan shows the retirements
opentide deploy --strategy RELEASE --prune             # the job `setup ci` generates for the default branch
```

opentide retires only what it can show it deployed, from two kinds of evidence:

- **The run's diff.** A change-detection run (no `--all`, `--uuid` or `--file`) reads the rule files its commits deleted directly in the rules folder, as the diff's base commit held them: the rule's UUID, its name and its platform blocks. A block whose status maps to `DELETION` (already retired) or `INERT` (never deployed) is left alone; any other block is retired on the tenants it reached.
- **Deployment state.** On the platforms that keep vendor ids (SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps, Datadog, and platform plugins), only the tenants and ids the rule's [shard](../usage/concepts/deployment-state.md) records are retired, then forgotten. An `--all` run reads every shard: a shard whose rule no file in the workspace holds is retired.

| Platform | Retired by |
|---|---|
| Sentinel, Elastic | A delete of the rule's UUID, from the diff |
| Microsoft Defender | A delete of `opentide-<uuid>`, the id opentide deployed the rule under, from the diff |
| Splunk | A delete of the saved search under the deleted file's name (` - Rule` for a correlation search), then of every copy whose description carries `opentide rule <uuid>` ([Splunk's renamed rules](#splunks-renamed-rules)), from the diff |
| HarfangLab | A Sigma rule: a delete of the rule's UUID, from the diff. A YARA file: a delete of its recorded id, else of the one file that carries the rule's marker; with neither, the row says it was not found by a marker |
| The platforms that keep vendor ids | A delete of the id deployment state records, by the diff or by `--all`. On Sysdig, the rule is read, then leaves every runtime policy whose rule names hold it, those its deleted block named included, since Sysdig refuses to delete a rule a policy holds ([`sysdig_rule_in_use`](diagnostics.md#sysdig_rule_in_use)); a tuning leaves none, a rule Sysdig confirms gone leaves none and is skipped ([Unchanged rules](#unchanged-rules)), and a rule whose read answers `404` while the rule-name lookup still lists it fails with nothing written |
| Carbon Black Cloud | Not supported: the row is `skipped` and says to remove the report from the watchlist by hand |

An `--all` run cannot find a deleted rule on the platforms that keep no state; only the run whose diff deleted the file can. Run `--prune` on the push that deletes rules, or retire them with a `DELETION` status before deleting the file.

A retirement is a `delete` row of `changes` and `results` with `"retired": true`, counted under `delete` in the summary; the plan view says `rule file deleted` in place of a status. A retirement the tenant no longer holds is `skipped` and not counted under `delete`: where the platform reads its own "no such rule" ([Unchanged rules](#unchanged-rules)), `already gone from the tenant`; on Microsoft Defender, whose delete takes any `404` for the rule's, a `404` (`no rule opentide-<uuid> on the tenant`, as a rule 1.0.0 deployed under the bare uuid may still run). A recorded id is forgotten all the same. On the other platforms a delete that fails with `404` met the route's, not the rule's: it fails, and the id is kept. Each retirement goes to its tenant after the platform's own rules, and a tenant that stopped on one of them is not asked.

Nothing is retired, and a warning says why, when:

- a rule with the same UUID is still in the workspace (a file moved or renamed is not deleted);
- any object file fails to load: its rule would look deleted (`opentide validate` shows where);
- an `--all` run reads no rule at all: an empty or misplaced rules folder would make every shard an orphan. To retire the last rule of a workspace, deploy it with a `DELETION` status and delete its file afterwards, or keep one other rule file (an `INERT` one) for the run;
- the run cannot read its diff. A shallow checkout or a base commit the checkout does not hold fails the run as it does without `--prune`; a push that created its branch has no deletions;
- deployment state records a tenant the platform's file no longer configures.

`--prune` with a `PREVIEW`-only run, or with `--uuid` or `--file`, is a usage error (exit `2`).

### Falco macros and lists

An organisation's Falco macros and lists for Sysdig are the top-level `[[macros]]` and `[[lists]]` of the Sysdig platform file, `.opentide/configurations/platforms/sysdig.toml`, beside its `[[tenants]]`, each naming the Sysdig `tenants` it is defined on (`append = true` adds it to the definition of that name; `enabled = false` reads it as absent). Below, "the file" is those entries. Deploy creates and updates them through `/api/secure/falco/macros` and `/api/secure/falco/lists`, and keeps each entry's Sysdig id in the tenant's state file, `.opentide/states/sysdig-falco/<tenant>.json`, keyed by kind, name and append flag ([Deployment state](../usage/concepts/deployment-state.md#sysdig-falco-definitions-state)). A file that breaks a constraint (`sysdig_falco_config`, `sysdig_falco_tenant`, `falco_definition_name`, `falco_append_condition`, `sysdig_falco_duplicate`, `falco_definition_cycle`) stops every send for Sysdig, a dry run included. A narrowed run that sends no rule to a Sysdig tenant and names no entry has nothing to send there and does not read the file, a dry run included. So does a `platforms/sysdig-falco.toml`, where opentide 1.3.0 kept the entries: it is no longer read, whatever it holds, and is refused with [`sysdig_falco_file_moved`](./diagnostics.md#sysdig_falco_file_moved) until its entries are moved into `sysdig.toml` and it is deleted.

Per tenant, a run:

1. creates and updates the entries (lists, then macros, bases before their appends, an entry after the entries it names);
2. sends the rules; a rule that names an entry that failed on the tenant is not sent (`sysdig_falco_failed`);
3. deletes the appends that left the file, and, only with `--retire-definitions`, retires the bases that did.

An entry has no status: the file says what each tenant holds. A **full run** (`--strategy RELEASE`, not narrowed with `--uuid` or `--file`) reconciles every tenant it opens with the file: an entry of the file is created or updated, an append the state file records that the file no longer holds for the tenant (removed, `enabled = false`, or the tenant dropped) is deleted, and a base is reported `sysdig_falco_retirable`. A **narrowed run** (`--uuid`, `--file`, or a strategy set without `RELEASE`) writes only the entries its rules name on the tenant, transitively, and deletes, removes and retires nothing. A renamed entry, or one that changes kind or append flag, is a new key: the new entry is created before the rules, and the old one is deleted (an append) or left retirable (a base) after them, so both appends apply for a moment.

Sysdig does not check a definition's `version`, so deploy checks it: an update reads the entry first (`sysdig_falco_changed` when its `version` is above the one the state file records) and again after (`sysdig_falco_overwritten`). An entry that already is what the file says, a condition's trailing white space ignored, is sent no write. An entry Sysdig manages is never written (`sysdig_falco_managed`; an append to one is allowed), a second base of a name is `sysdig_falco_name_taken`, an append with no base is `sysdig_falco_base_missing`, a lost entry is created again (`sysdig_falco_recreated`), and a create that got no answer or a `5xx` is never sent again (`sysdig_create_unconfirmed`). Deploy never adopts an entry by itself: write it into the state file as `{kind, name, append, id}`, and the next deploy reads it and updates it.

A base is never deleted as a side effect, because Sysdig deletes a list a macro names inside a value list, with its appends, and a tenant's rule conditions cannot be read in bulk. `--retire-definitions` deletes a base only when the tenant has a committed snapshot (`sysdig_falco_unverified`), no rule of the run failed on it (`sysdig_falco_retire_skipped`), and nothing names it: no workspace rule, no entry of the file, no macro of the snapshot, and, read just before the `DELETE`, no append someone else made (`sysdig_falco_in_use`). Retiring a base removes the state entries of its appends too, since Sysdig deletes them with it. The run sends what left the file after the rules, the ones `--prune` retires included, and retires bases in dependency order (a macro before the lists and macros it names); a base the run has already retired no longer counts as naming anything, though the snapshot, taken before the run, still shows it, so a list, a macro that names it and the rule that names the macro are retired in one run. A delete Sysdig refuses with `Undefined macro` is `sysdig_falco_in_use` too, and the next deploy tries it again.

The dry run and `--json` show one row per entry and tenant in `changes` (and in `results`, once sent), with `name`, `kind` (`macro` or `list`), `append`, `action` (`create`, `update`, `unchanged`, `delete`, `retirable` or `retire`) and, for a retirable base, `referrers`. A row has no `uuid`: its `id` is the key (`list/ci_runners`, `macro/hook/append`). A `delete` row the run sent is marked `retired`.

### Splunk search macros

An organisation's Splunk search macros are the top-level `[[macros]]` of `.opentide/configurations/platforms/splunk.toml`, beside its `[[tenants]]` ([Splunk's search macros](../usage/concepts/platforms.md#splunks-search-macros), [splunk-macros-1.0](/docs/specifications/specs/platforms/splunk-macros-1.0/)). A macro is its app, its name and its argument count: deploy writes the stanza `name(n)` (`name` with no argument) through `servicesNS/nobody/<app>/configs/conf-macros`, the app being the entry's `app`, else the tenant's (`$SPLUNK_APP` and the like read from the environment, `search` when it is empty). Deploy keeps each macro it wrote in the tenant's state file, `.opentide/states/splunk-macros/<tenant>.json` ([Deployment state](../usage/concepts/deployment-state.md#splunk-macros-state)), written after each macro. The tenant's token needs the capability `admin_all_objects` (the `admin` role or a role granted it) to write macros: a token that writes saved searches but lacks it gets a `403` on every macro write, reported as `splunk_macro_failed`. An entry the file's checks refuse (the `configuration` check's codes, or a definition that does not parse, `splunk_macro_definition`), an unreadable state file (`deployment_state_shape`) or a create the snapshot shows taken (`splunk_macro_name_taken`) refuses the whole run before anything is sent, to every platform it deploys, a dry run included. A run that does not open a Splunk tenant does not read the file: one whose `--platform` names another platform, and a narrowed run that sends no rule to a Splunk tenant and names no macro.

Per tenant, a run:

1. creates and updates the macros, a macro after the macros it calls;
2. sends the saved searches; a rule whose search calls a macro that failed on the tenant, directly or through another macro, is not sent (`splunk_macro_failed`);
3. with `--retire-definitions`, deletes the macros that left the file, a caller before the macros it calls.

A **full run** (`--strategy RELEASE`, not narrowed with `--uuid` or `--file`) reconciles every Splunk tenant it opens with the file: each enabled macro of the file for the tenant is created or updated, and a macro the state file records that the file no longer holds for the tenant (removed, `enabled = false`, the tenant dropped, or renamed: a renamed macro is a new one) is reported `splunk_macro_retirable`. A **narrowed run** (`--uuid`, `--file`, or a strategy set without `RELEASE`) writes only the macros its rules' searches call on the tenant, transitively, and retires nothing.

A macro that already is what the file says is sent no write. Before a create, deploy reads the stanza: one that exists and the state file does not record is `splunk_macro_name_taken` (adopt it by writing `{app, arity, name, owner: "nobody", sharing}` into the state file), and a create that got no answer or a `5xx` is never sent again (`splunk_macro_unconfirmed`). An update reads the stanza first (`splunk_macro_changed` when its `updated` is not the one the state file records) and again after (`splunk_macro_overwritten`); a recorded macro the tenant lost is created again (`splunk_macro_recreated`). With a committed snapshot (`opentide sync splunk`), the dry run and the deploy also refuse a file macro that would take the stanza of a macro the snapshot holds and the state file does not record (`splunk_macro_name_taken`), before any write.

A macro is never deleted as a side effect. `--retire-definitions` deletes one only when the tenant has a committed snapshot (`splunk_macro_unverified`), no rule of the run failed on it (`splunk_macro_retire_skipped`), Splunk lets it be removed (`splunk_macro_managed`), and nothing calls it: no workspace rule that deploys to the tenant, no macro of the file, no macro of the snapshot the run does not retire too, and, read just before the `DELETE`, no other stanza of the tenant (`splunk_macro_in_use`).

The dry run and `--json` show one row per macro and tenant in `changes` (and in `results`, once sent), with `kind` (`splunk_macro`), `app`, `name`, `arity`, `action` (`create`, `update`, `unchanged`, `retirable` or `retire`) and, for a macro that left the file, `callers` (what calls it, from the workspace and the snapshot: the file's macros, then the snapshot's, then the rules, a macro the file and the snapshot both hold listed once). A row has no `uuid`: its `id` is `splunk_macro/<app>/<stanza>` (`splunk_macro/search/corp_hosts(1)`).

### Folding the inflight id records

A pull or merge request run writes the ids it creates to `.opentide/inflight/deployment/<uuid>.json`, not to the shard. A `RELEASE` run on a push in CI folds every such record into its shard before it plans, so production updates the rule the pull request created instead of creating a second one (the deployment-state specification's "On merge (fold)"). For each binding of a tenant that accepts `RELEASE`:

| The change that holds it | The fold |
|---|---|
| merged, and the shard has no binding | moves the id into the shard (`inflight_folded`) |
| merged, and the shard binds the same id | drops it from the record |
| merged according to `--change-states`, and the shard binds another id | the record's id goes into the shard, and the shard's moves under the record's `displaced` (`inflight_displaced`, a warning): the staging cleanup deletes it |
| merged according to `--change-states`, a Sysdig rule whose `replaces` is the shard's id | the record's binding goes into the shard with its `replaces`, and nothing is displaced: production's next run finishes the replacement, retiring the shard's former rule (`inflight_folded`) |
| merged by the version fallback only, and the shard binds another id | the shard is kept, and the record's id moves under `duplicates` (`inflight_duplicate`, a warning); a Sysdig entry there loses its `replaces`, `replaces_name` and `replaces_tuning`, since the staging cleanup only deletes it |
| open, closed, or not known | stays in the record |

A binding of a tenant that does not accept `RELEASE` stays in the record. A record left holding nothing is deleted.

On the six platforms that keep no id, a merged change's address is dropped from the record only when the workspace the push deploys derives the same address on that tenant, routed under the strategies the push runs (`--strategy PREVIEW --strategy RELEASE` deploys `PREVIEW` rules to a tenant taking both): production owns the copy now. A workspace rule that cannot be routed counts every address as production's, so the fold drops the address rather than hand production's copy to the cleanup, and the run warns `derived_address_production_unread` once, with the reason: a staging copy left on its tenant that way is removed by hand. Otherwise (the rule was renamed, or no longer reaches that tenant) the address moves under `duplicates` (`inflight_duplicate`, a warning), and the staging cleanup deletes the pull request's copy.

**Whether a change merged.** Without `--change-states`, opentide asks no forge: a change counts as merged when the default branch holds the rule at the `metadata.version` the change deployed (the version fallback), and such a change never displaces the shard's binding. With `--change-states FILE`, the file says, and only a change it says is `merged` displaces:

```json
{"github": {"41": "merged", "7": "closed"}, "gitlab": {"12": "open"}}
```

| Key | Value |
|---|---|
| the forge | `github`, `gitlab` or `azure`: an object of that forge's changes |
| a change | its pull request number or merge request IID, a whole number from 1 written in plain digits, as a string |
| its state | `merged` (merged into the repository's default branch), `open`, or `closed` (closed without merging, or merged into another branch) |

A change the file does not name is not known: the version fallback decides, and it never displaces. A file that cannot be read, is not JSON, names another forge, or holds another key or state fails the run before anything is folded or sent (`change_states_invalid`). [`deploy retire-staging`](#deploy-retire-staging) reads the same file.

**The name-keyed records.** The same pass folds each tenant's Sysdig Falco record (`.opentide/inflight/sysdig-falco/<tenant>.json`) into `.opentide/states/sysdig-falco/<tenant>.json` and each Splunk macros record (`.opentide/inflight/splunk-macros/<tenant>.json`) into `.opentide/states/splunk-macros/<tenant>.json`, entry by entry (`inflight_folded` with the entry's `kind`, `name` and `append`, or `app`, `name` and `arity`). A change of these records is merged only by `--change-states` or an earlier fold's mark, and the generated production job does not pass `--change-states` yet, so until it does an entry it holds is not folded by that job:

| An entry, on a tenant that accepts `RELEASE` | The fold |
|---|---|
| merged, and the state file has no entry of its key | moves it into the state file |
| merged, and the state file has the same id (Sysdig) or the same key (Splunk) | drops it from the record and leaves the state file as it is: production's own deploy writes it |
| merged according to `--change-states`, a Sysdig entry, and the state file has another id | the record's id goes into the state file, and the former id under the record's root `displaced` (`inflight_displaced`, a warning): the staging cleanup deletes it |
| merged only by an earlier fold's mark, a Sysdig entry, and the state file has another id | stays in the record |
| open, or not known | stays in the record; a change `--change-states` reports closed leaves its `changes` |
| closed according to `--change-states`, every change it lists | stays in the record with its changes, none marked merged (`abandoned`): [`deploy retire-staging`](#deploy-retire-staging) deletes it |

A change of these records carries no `version`, so there is no version fallback: without `--change-states`, a change is merged only if an earlier fold marked it so. An entry of a tenant that does not accept `RELEASE` stays in the record, its changes marked, keeping its newest merged change (by `recorded_at`) and every open one. A Sysdig displacement is written in the same order as a shard's: the record as it was with the former id under `displaced`, then the state file, then the record as folded; a Splunk macro reaches the state file before the record lets go of it. A write that fails fails the run as a record that cannot be folded does; when the state file's write fails, the record keeps the former id it staged under `displaced`, so the staging cleanup still finds it.

**A record that cannot be folded** (it does not read, or its shard does not) is left as it was and logged as `inflight_fold_failed` at error. Its rule fails on every platform that keeps state, with `inflight_fold_failed`, since planning it from the shard alone could create a second copy of the rule the record binds; the other rules deploy, and the run exits `1`, even when it deploys nothing (a push that changed no rule file, a run that stops before it sends). A name-keyed record that cannot be folded (it, or its tenant's state file, does not read) is left as it was too and fails the run the same way, but no rule. `--json` lists each such record under `data.inflight_fold_failed`: `object_uuid` for an inflight id record or `record` (its path) for a name-keyed one, with `code` and `message`; a run that failed for no other reason carries the code `inflight_fold_failed`.

**The order of the writes.** When a binding displaces the shard's, the record is first saved with the shard's id listed under `displaced` (the record's own binding still there), then the shard, then the record as folded. Whichever write fails, the displaced id is bound by the shard or listed in the record, so the staging cleanup never loses track of it.

### Connectors and status promotion

A deploy that sends goes through each platform's connector, compiled into opentide ([the implementation](./json-output.md#the-implementation)): to the platform its `--platform` names or, without one, to every platform the workspace enables, in the plan's order. On a run that matched no rule, it warns the CI run.

- A log line names the tenant by its `name`, as the document does; opentide redacts the tenants' hosts, ids and credentials from every line it logs. A crash log, and a finding a pull request shows, still hide the tenant's name. Through 1.2 the log lines hid it too (`tenant: ***`).
- A credential whose `$NAME` is unset is refused before any request.
- A status promotion that cannot rewrite the push (no promotion target, a platform key that is not a string, a rule file that is not YAML or not a mapping, promoted text that does not read back) fails the run before anything is written (exit `1`); `--skip-promotion` deploys without it.

A status promotion (a `RELEASE` run on a push to the default branch in CI, without `--skip-promotion`) is the `status promotion` step: each block `status` is replaced in place, a byte-order mark, line endings and the file's permissions are kept, and the file is written atomically. A status written as an anchor, an alias or under a merge key is left as it is, with the `rule_not_promoted` warning. So is a block scalar whose header has a comment, unless it is stripped (`|- # note`, `>- # note`) and the target needs no quotes: only its text is replaced then, and the comment stays. With `--debug` (or `OPENTIDE_DEBUG=1`), the step promotes every rule file directly in the rules folder, not only the files the push changed, and the run deploys the files it promoted besides the changed ones, never the folder's other files. Before the run reports, a promoted file whose rule reached no tenant is put back as it was, so the write-back commits no status that was never deployed: a rule no tenant takes, a tenant whose credential is unset or that cannot be reached, a run skipped for want of tenants (`--skip-unconfigured`), a run that ends before it sends, and the files a promotion wrote before one of its writes failed. The `rule_promotion_undone` log line names the file. A file edited during the run is left as it is and fails the run (exit `1`), since the write-back would commit a status no tenant received; a file deleted during the run is not made again, with a warning. A file that cannot be written back also fails the run: `failures` names its `path`, and its status must be set back by hand before a commit. Ctrl-C stops the run the same way; a second Ctrl-C, or a run still stopping after the grace period, puts the files back before the process ends. SIGTERM and SIGHUP put them back, then end the process as their default does (exit status 143 or 129 in a shell). opentide takes a signal only while it still has its default action when the promotion starts: one that is ignored (`nohup`) or that another program handles (`opentide serve`, a host program's own handler) is left alone. That is read from `/proc/self/status` on Linux; elsewhere only SIGTERM is taken, and only by the `opentide` binary itself. So SIGTERM puts the files back with the `opentide` binary on Linux and macOS and with `pip install opentide` on Linux, but not with the pip console script on macOS, on Windows, or with the npm package's `opentide` on any system (Node.js handles SIGTERM itself); SIGHUP only on Linux. A rule a tenant acknowledged is kept promoted as soon as its result is recorded, so a signal in the middle of a platform puts back only the rules no tenant has acknowledged yet. A process killed outright (SIGKILL, a CI runner that loses its machine) puts nothing back. The whole file is kept or put back: a rule with two platform blocks keeps both promoted when either reached a tenant, and a rule that reached one tenant and failed on another stays promoted, as deployed. Send it again with `opentide deploy --uuid <uuid> --strategy RELEASE` once the tenant is fixed. `DEBUG`, which CI systems and other tools set for their own logging, never turns this on, nor does the terminal the run starts in.

## Subcommands

### deploy migrate-state

Moves vendor rule ids off rule files into [deployment state](../usage/concepts/deployment-state.md). Run it once, in every workspace whose rule files still carry vendor ids (`rule_id`, `rule_id_bundle` or `rule_id::<tenant>`), as an earlier release wrote them for the platforms that keep ids (SentinelOne, CrowdStrike, HarfangLab, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog). It calls no vendor API and deploys nothing.

```bash
opentide deploy migrate-state
opentide --json deploy migrate-state
```

What it does:

1. **Refuses a gitignored destination.** If git ignores `.opentide/states/deployment/` (the `.opentide/states/` line older setups wrote does), it exits `1` with `deployment_state_ignored`, names the ignore line, and edits nothing. Replace that line with `.opentide/states/sharing.jsonl`; the command does not edit `.gitignore` itself.
2. **Scans every `.yaml` and `.yml` file under `objects/rules/`, subfolders included**, for `rule_id`, `rule_id_bundle` and `rule_id::<tenant>` at the root of each platform block.
3. **Writes the ids of the platforms that keep them (SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog) to `.opentide/states/deployment/<uuid>.json` first**, flushed to disk, and only then removes the keys from the YAML. An id that is not of the platform's shape (a Graylog id is 24 lower-case hex digits) is `external_id_shape`. Comments, key order and whitespace are kept: only the id lines go.
4. **Drops the keys of every other platform.** Microsoft Defender (whose rule id is `opentide-` and the rule's UUID), Sentinel, Splunk, HarfangLab (no earlier release recorded one of its ids in a rule file), Carbon Black Cloud and Elastic have no vendor id to move, so their keys are removed and printed as `external_id_unused` (platform, tenant, value, file), not stored.
5. **Leaves a rule untouched and exits `1`** when a tenant is mapped twice or to a different id than the shard already holds (`external_id_conflict`), or when a value is not a usable id (`external_id_shape`: not a string or integer, an empty tenant or id, or a SentinelOne id that is not a plain decimal like `12345`). Other rules still migrate.

It exits `0` after a migration, after a second run with nothing left to move, and when the only findings are `external_id_unused` warnings. It exits `1` when any rule fails or git ignores the deployment state directory. If the command stopped after writing a shard and before editing the rule, the next run finds the two agree and finishes the edit.

It runs through the same deployment-state code as a deploy: the same shards, edits, warnings, document and exit codes. On a terminal its log lines are one unstyled line each.

<Callout type="warn">
The migration is done when it is committed. Commit the edited rules together with every new file under `.opentide/states/deployment/`. A deploy from a checkout that has the stripped rules but not the shards creates a second live rule for every one of them.
</Callout>

### deploy replay-state

Replays one commit's deployment-state changes onto the checkout. The production job that [`setup ci`](./setup.md#setup-ci) writes runs it in its [write-back](../usage/workflows/ci-cd.md#production-write-back): when its rule files, a shard or an inflight record conflict with a merge or a record a staging run published during the deploy, the job resets to the default branch's tip, runs `opentide deploy replay-state "$state_commit"` with the commit that recorded the deploy, commits what it changed and pushes, so no vendor id is lost. The staging job does the same with its [inflight records](../usage/workflows/ci-cd.md#staging-records) when another run changed the same record. You need it by hand only to do the same after a failed write-back left a state commit on `refs/opentide/deployment-state/<commit>`. It calls no vendor API and deploys nothing.

```bash
opentide deploy replay-state HEAD
opentide --json deploy replay-state "$state_commit"
```

`<state_commit>` is a commit in the checkout, written as `git rev-parse` reads it: its id or a prefix of it, a reference (`HEAD`, a branch, `refs/opentide/deployment-state/<commit>`), a reflog entry (`HEAD@{1}`, `main@{yesterday}`), the branch checked out before (`@{-1}`), a branch's upstream (`@{u}`, mapped through the remote's fetch refspec as git maps it) or a message search (`:/fix` from every reference, `<rev>^{/fix}` from `<rev>`; the pattern is a Rust regular expression, where `.` does not match a newline), each with parent steps if you like (`HEAD~1`, `<commit>^`). Refused: `@{push}` (name the remote branch, `origin/<branch>`), ranges (`a..b`), files (`HEAD:path`, `:path`) and trees, which name no single commit. opentide reads the repository itself, so the runner does not need the `git` program; `GIT_DIR`, `GIT_WORK_TREE` and `GIT_CEILING_DIRECTORIES` choose the checkout as they do for git. Only what it changed under `.opentide/states/deployment/` against its first parent is applied, per platform and tenant, so the ids other runs recorded since are kept (the state files of Sysdig's Falco macros and lists, `.opentide/states/sysdig-falco/`, and of Splunk's search macros, `.opentide/states/splunk-macros/`, are replayed the same way, entry by entry; `written` and `removed` list them too):

- a binding the commit added or changed is set on the checkout's shard;
- a binding the commit removed is removed, and a shard left with no binding is deleted;
- every binding the commit did not touch keeps the checkout's value.

When the checkout's shard holds another id for a binding the commit changed, the commit's id is kept and a `deployment_state_conflict <shard> <platform>/<tenant>: kept "<id>", the default branch had "<id>"` line is printed (`warnings` and `conflicts` in `--json`), so the duplicate remote rule can be removed by hand. The command stages and commits nothing.

The inflight records a pull-request run publishes (`.opentide/inflight/deployment/`, `.opentide/inflight/sysdig-falco/`, `.opentide/inflight/splunk-macros/`) are replayed too, per binding and per change, as the staging job needs when its publish meets a record another run changed (deployment-state "Concurrency"):

- a change the commit added or updated joins the checkout's list; a change on both sides keeps the newer `version`, then `recorded_at`, and stays `merged` if either side says so. A change the commit's parent held that the checkout no longer holds stays out: another run (a retire, a fold) removed it;
- a change the commit removed is removed, and a binding left with no change is removed. When the checkout still binds an id there, that id moves to `duplicates`, for the staging cleanup to delete, unless the commit itself took it out of its record (a retire deleted it). A Splunk macro has no id to move: a `deployment_state_conflict <record> <app>/<name>(<arity>)` line says it is no longer recorded, and it stays on the tenant until it is removed by hand;
- a binding the commit set to another id takes it, with the commit's changes even when another run (a fold) removed them all. When the checkout holds a third id there, the commit's is kept, the other moves to the record's `duplicates` (one already under `displaced` stays there), and a `deployment_state_conflict <record> <platform>/<tenant>: kept "<id>", the default branch had "<id>" (moved to duplicates)` line is printed; a Sysdig Falco entry names its `<kind>/<name>`. A Sysdig binding moved to `duplicates` loses its `replaces`, so the rule it was replacing (whose retire has not run or failed, as on a `PREVIEW`-only tenant) is listed there on its own, unless the kept binding is that rule or still replaces it;
- a binding the checkout set to another id since the commit's parent, which the commit did not rebind, keeps the changes that other run renewed there, even when the commit removed them (a fold of the old id): they belong to the new id;
- a binding whose id the commit kept, changing only what the record holds beside it (a Sysdig rule's policies, a Falco entry's version, a Splunk macro's sharing), takes the commit's values while the checkout binds the same id; a checkout bound to another id keeps its own, with no conflict;
- an id the commit added to `displaced` or `duplicates` is added, one it took out is taken out, and neither list keeps the id the binding holds.

A record side that does not read fails the command (exit `1`); nothing is guessed.

`--json` returns `state_commit`, `written` and `removed` (the paths of the shards and inflight records), and `conflicts`, with their counts under `summary`. It exits `0` after a replay, conflicts included, and `1` when git cannot read the commit or a shard or record does not parse. Through 1.0.0-rc.5 the command was hidden from `--help` and printed one line of text whatever the output mode.

### deploy retire-staging

Deletes the staging copies of pull or merge requests that closed without merging, from the inflight id records a pull-request run wrote ([Pull-request runs: the inflight id record](#pull-request-runs-the-inflight-id-record)), and every id a record lists under `displaced` or `duplicates`. It is the staging cleanup of the deployment-state specification ("Closed without merging"): run it with the staging tenants' credentials, then commit and push what it changed under `.opentide/inflight/`. It writes no shard and deploys nothing. The `staging_cleanup` job that [`setup ci`](./setup.md#setup-ci) writes runs it and publishes the records ([Staging cleanup](../usage/workflows/ci-cd.md#staging-cleanup)).

```bash
opentide deploy retire-staging --closed-unmerged 41
opentide deploy retire-staging --change-states states.json
opentide --json deploy retire-staging --forge gitlab --closed-unmerged 7
```

| Option | Description |
|--------|-------------|
| `--closed-unmerged NUMBER` | A pull request number or merge request IID that closed without merging (or merged into another branch); repeatable. This is the only state the command takes from a flag |
| `--forge FORGE` | `github`, `gitlab` or `azure`: the forge `--closed-unmerged` numbers belong to. Default: the CI's (GitHub Actions, GitLab CI, Azure Pipelines; `github` on an Azure pipeline that builds a GitHub repository). Outside CI, `--closed-unmerged` without it is refused (`change_forge_unknown`) |
| `--change-states FILE` | The forge's answers, in the shape [`--change-states`](#folding-the-inflight-id-records) gives `deploy`; only a change it reports `closed` counts, as `--closed-unmerged`. A change it reports `merged` or `open` is never retired, and a `--closed-unmerged` number it reports `merged` or `open` refuses the run before a record is read (`change_merged` or `change_open`, exit `1`): the flag never overrides the forge. A file that cannot be read or is not of its shape fails the run (`change_states_invalid`) |

A pull request that merged is not closed without merging: its copies may already be production's before the production job's fold reaches the tip. In GitHub Actions, a `--closed-unmerged` number whose event (`GITHUB_EVENT_PATH`) is that pull request with `merged: true` refuses the run before a record is read (`change_merged`, exit `1`). GitLab CI and Azure Pipelines run no job when a merge request closes, so their cleanup runs on a schedule with `--change-states`, which [`deploy change-states`](#deploy-change-states) writes from the forge's answers; a number given by hand on them is taken as given.

The checkout must be the fetched default-branch tip: `HEAD` must be the commit `refs/remotes/origin/<branch>` names, the branch `OPENTIDE_DEFAULT_BRANCH` or the CI names, else the one `refs/remotes/origin/HEAD` points to. Every fact the command reads (the shards, the records, the rules and the configuration) comes from that checkout, never from a pull request's merge ref. Any other checkout is refused before a record is read (`staging_tip_unread`, exit `1`), and so is a working tree whose `.opentide/states/`, `.opentide/configurations/` or rules folder differs from `HEAD` (a file changed, added or deleted, line endings aside: `uncommitted changes: <path>`). The records under `.opentide/inflight/`, which the command writes, are not compared.

Every record is read, in name order:

1. The changes that closed without merging leave every list. A change the record marks merged is kept, whatever `--closed-unmerged` says.
2. A binding no open or merged change holds is retired. So is every `displaced` and `duplicates` id, whatever any change's state, and the rule a Sysdig binding `replaces`, before the binding.
3. An id is left on its tenant, and forgotten by the record, when a shard or another record binds it on that platform and tenant, or, on a tenant that accepts `RELEASE`, when the default-branch tip deploys it there: the rule at the tip, with a block whose status a `RELEASE` run routes to that tenant, or, on a platform that keeps no id, the same address under any rule at the tip. A rule file at the tip that does not load, or a rules folder that cannot be read, leaves that unknown: nothing is deleted on such a tenant.
4. Otherwise it is deleted through the platform's connector, which first checks it: the rule read by its id carries this rule's marker (`opentide:<uuid>`), except a `displaced` id, which the shard it came from proved. A copy that fails the check is left and forgotten. One the tenant does not find counts as deleted. Each platform reads its own marker, as its specification says: GravityZone the rule's `opentide:<uuid>` tag; SentinelOne the last non-empty line of the STAR rule's description (`opentide: <uuid>`), and only a rule of the tenant's scope (its site, else its account); CrowdStrike the last non-empty line of the correlation rule's description; Google SecOps the rule text's `meta:` entry `opentide_uuid = "<uuid>"`, alone (a rule that names another `opentide_uuid` too is left); Graylog the event definition's `opentide.<uuid>` tag from Graylog 7.2, else the last line of its description (`opentide: <uuid>`), and only a definition of the `DEFAULT` scope, reading Graylog's own `404` (`Event definition <id> doesn't exist`) as gone with no `DELETE`; Datadog the rule's `opentide_uuid:<uuid>` tag, and never a default rule (`isDefault: true`), reading a rule read `isDeleted: true` as gone, and a `404`, which a route answers too, as gone only once the org's rule listing lacks the id; Exabeam the last non-empty line of the correlation rule's description (`opentide: <uuid>`), reading a `404`, which a route answers too, as gone only once the tenant's rule list lacks the id; Sysdig a custom rule (`origin` not `Sysdig`) of the binding's kind (tuning or not) and exactly its `name`, with the rule's `opentide_uuid:<uuid>` tag (a tuning carries none, so its binding alone checks it), leaving every policy that names a rule before it deletes it (only once the rule-name lookup lists no other rule of that name but tunings, since a policy holds rules by name; another fails the entry with `staging_retire_failed`, its message naming the other ids, with nothing written; a rule the lookup no longer lists is already gone, and nothing is written for it), and reading a `404`, which a route answers too, as gone only once the rule-name lookup lacks the id; Elastic the rule read by its `rule_id`, which must be the rule's uuid, carrying the whole tag `opentide` (exact, lower case: a rule tagged only `OpenTide` by an earlier release is left) and not an Elastic prebuilt rule (`immutable`, or `rule_source.type` `external`), reading Kibana's own rule-not-found as gone with no `DELETE`, and any other `404` as the route's, which fails the copy (Elastic keeps no shard, so it has no `displaced` id, and every entry needs the tag). An id not in the platform's own form, exactly as recorded, is left with nothing sent. Google SecOps disables and archives a checked copy whose delete Google refuses, and keeps its entry; a `displaced` id it cannot delete is only kept.

A tenant is opened, and read once, only when a delete is sent to it. A platform whose connector cannot yet make the check (every platform but Bitdefender GravityZone, SentinelOne, CrowdStrike Falcon, Google Security Operations, Graylog, Datadog, Exabeam, Sysdig and Elastic, for now) is never opened: its entries are kept, and logged as left with the reason `ownership check not available`, so a later run deletes them. A delete the tenant refuses, or an answer that does not read, keeps the entry (a binding with the closed change on its list) for the next run (`staging_retire_failed`, exit `1`). A record whose own retire depends on a rule that was kept stays as it was too. A record, or a shard, that cannot be read is kept as it is, and fails the run; while one is unread, or the folder of either cannot be listed, no other record's copy is deleted, since its ids are unknown. A tenant that refuses the credential fails the rest of its deletes without sending them.

Each record is written as the deletes leave it, and removed once it holds nothing. Records are handled one after another, and an id one record forgot is no longer counted as another's: two closed records that name one copy delete it once.

`--json` returns `staging_retired` (each id deleted or left: `platform`, `tenant`, `id`, `object_uuid` (a rule's) or `key` (a name-keyed entry's: `{kind, name, append}` for Sysdig, `{app, name, arity}` for Splunk, whose `id` is the macro's identity), `held` (`binding`, `displaced`, `duplicates` or `replaced`; `entry`, `displaced` or `duplicates` for a name-keyed entry), `changes`, `outcome` (`deleted` or `left`), and `reason` when left), `staging_retire_failed` (the same, with `outcome` `failed` and `message`), `records_unread` (`path`, `message`), and the record paths `written` and `removed`. `summary` counts `deleted`, `left`, `failed` and `records_unread`. Each id is also logged, as `staging_retired` (info) or `staging_retire_failed` (error), with its `change` numbers. The command exits `0` when nothing failed, `1` when a delete failed or a record could not be read or written; a run that ends with failures carries the code `staging_retire_failed`.

**A change the forge did not answer.** In a run with no `--closed-unmerged` (the schedule), when `--change-states` says nothing of a change (no token that reads the forge), it counts as closed once it has gone stale: its newest `recorded_at`, across every record that lists it, is older than `inflight_max_age` (the [drift policy](drift.md)'s, 14 days by default), and the default-branch tip does not hold its rule at the change's `version` (which would make it merged). A later run of a change still open deploys its copy again. A tip with a rule file that does not load decides no change stale, and so does a record that does not read (it may hold a newer run of the change; no change list is edited then either), and a run that names changes with `--closed-unmerged` (a closed pull request's event): it retires the named changes and leaves every other one to the schedule. An `inflight_max_age` too large to count back from now (`9223372036854775807`) means never stale. A drift policy that does not read fails the run before a record is read (`drift_policy_invalid`).

**A `PREVIEW`-only tenant's own prune.** On a tenant that does not accept `RELEASE`, a binding that only merged changes hold is the tenant's state, and is kept while the tip still routes the rule there. Once the tip no longer holds the rule, or holds it with no block a `PREVIEW` run routes to that tenant (its status now maps to `RELEASE`, or to `DISABLEMENT`, `DELETION` or `INERT`, which a `PREVIEW` run acts on nowhere: a rule disabled at the tip has its `PREVIEW`-only copies deleted, not disabled), the binding is retired as a closed one is, after the same checks: the `PREVIEW`-only equivalent of `--prune`. A binding an open change also lists is kept. Routing is the generated pipelines' (no `--wide`): a run by hand with `--wide`, which deploys a rule whatever its status, is not what the prune or the guard below protects. On a tenant that accepts `RELEASE`, such a binding is left for the production fold.

**Name-keyed records.** After the rules, the command retires each tenant's Sysdig Falco record (`.opentide/inflight/sysdig-falco/<tenant>.json`) and Splunk macros record (`.opentide/inflight/splunk-macros/<tenant>.json`) the same way: a closed change leaves every list, and an entry no open and no merged change holds is deleted on the tenant, after these checks:

- The tenant's state file (`.opentide/states/sysdig-falco/` or `.opentide/states/splunk-macros/`) names neither its key nor, for Sysdig, its id. Otherwise it is left (`bound elsewhere`).
- On a tenant that accepts `RELEASE`, the tip's `sysdig.toml` or `splunk.toml` does not define the key for that tenant. Otherwise it is left (`deployed by the default branch`). A file with an issue fails the record.
- Sysdig reads the entry by id and finds the recorded name and append flag, and an entry Sysdig does not manage. Otherwise it is left. An answer that is not that entry (no id, another id, no name) is a failure. A `404` counts as gone only when Sysdig's lookup of the name (`groups?name=`) answers and no longer lists the id; a lookup that fails or still lists it keeps the entry (failed), so a wrong URL or a proxy's `404` forgets nothing. A base is deleted after its own appends, and is kept (failed) while another append is on it.
- Splunk finds the stanza removable (one its app ships is left) and called by no saved search or macro. A called one is kept (failed) for the next run. Only Splunk's own not-found (`404`, "Could not find object") is gone; an answer with no entry for the stanza, or only another app's, is a failure.

A Sysdig `displaced` or `duplicates` id is deleted after the same ownership checks, without the `RELEASE` guard, and is left only when the state file or one of the record's entries binds that id again: the state file holding its key under another id is why the fold displaced it. Appends go before bases, entries and listed ids alike. A `PREVIEW`-only tenant's entry that only merged changes hold is pruned once the tip no longer defines it there, as a rule's binding is. A change item of a name-keyed record has no `version`, so a change the forge did not answer goes stale by its age alone.

### deploy change-states

Asks the forge for the state of every pull or merge request the inflight id records name, and writes the answers as a [`--change-states`](#folding-the-inflight-id-records) file for [`deploy retire-staging`](#deploy-retire-staging). The `staging_cleanup` job that [`setup ci`](./setup.md#setup-ci) writes runs it before the retire on its schedule ([Staging cleanup](../usage/workflows/ci-cd.md#staging-cleanup)). It deploys, deletes and commits nothing.

```bash
opentide deploy change-states --output change-states.json
opentide --json deploy change-states --forge gitlab --output change-states.json
```

| Option | Description |
|--------|-------------|
| `--output FILE` | The file to write, relative to the working directory. Required. A path inside the workspace's `.opentide/` folder (in any letter case, links resolved) is refused before anything is asked, and nothing is written or removed (`change_states_output_refused`, exit `1`) |
| `--forge FORGE` | `github`, `gitlab` or `azure`: the forge to ask. Default: the CI's (GitHub Actions, GitLab CI, Azure Pipelines; `github` on an Azure pipeline that builds a GitHub repository). Outside CI, the command without it is refused (`change_forge_unknown`) |

It reads every `changes` list of the records under `.opentide/inflight/deployment/`, `.opentide/inflight/sysdig-falco/` and `.opentide/inflight/splunk-macros/`, keeps the changes of that forge, and asks for each number once, in order. A change every record that names it marks `merged` is not asked again, so a default branch renamed since cannot make its old base read `closed`; one entry not marked merged is enough to ask it. Each request is a `GET`, sent with a read token, the job's own where it has one, and `User-Agent: opentide/<version>`:

| Forge | Request | Token | Variables |
|---|---|---|---|
| `github` | `GET {GITHUB_API_URL}/repos/{owner}/{repo}/pulls/{number}` | `GITHUB_TOKEN` (`Authorization: Bearer`) | `GITHUB_API_URL` (default `https://api.github.com`), `GITHUB_REPOSITORY` |
| `github`, on an Azure pipeline that builds a GitHub repository (`BUILD_REPOSITORY_PROVIDER` is `GitHub`) | The same | `OPENTIDE_FORGE_TOKEN` (`Authorization: Bearer`), a GitHub token that reads the repository's pull requests: the pipeline holds none of its own | `GITHUB_API_URL` (default `https://api.github.com`), `BUILD_REPOSITORY_NAME` |
| `gitlab` | `GET {CI_API_V4_URL}/projects/{CI_PROJECT_ID}/merge_requests/{iid}` | `OPENTIDE_FORGE_TOKEN` when set (`PRIVATE-TOKEN`), else `CI_JOB_TOKEN` (`JOB-TOKEN`) | `CI_API_V4_URL`, `CI_PROJECT_ID` |
| `azure` | `GET {SYSTEM_COLLECTIONURI}{SYSTEM_TEAMPROJECT}/_apis/git/repositories/{BUILD_REPOSITORY_ID}/pullrequests/{number}?api-version=7.1` | `SYSTEM_ACCESSTOKEN` (`Authorization: Bearer`) | `SYSTEM_COLLECTIONURI`, `SYSTEM_TEAMPROJECT`, `BUILD_REPOSITORY_ID` |

A token is sent over `https` only (or to this machine). Each change number is a path segment of its own, read from the record as a JSON whole number from 1; a record whose change of that forge holds anything else fails the run before a request is sent.

| Forge's answer | Written |
|---|---|
| Open (`open`, `opened`, `active`) | `open` |
| Merged (`merged`, `completed`) into the default branch | `merged` |
| Merged into another branch (a stacked pull request) | `closed` |
| Closed without merging (`closed`, `abandoned`) | `closed` |
| A passing state (GitLab `locked`, Azure DevOps `notSet`) | Left out, and reported in `unanswered` with a `change_state_unknown` warning |

The default branch is the one `deploy retire-staging` takes for the tip: `OPENTIDE_DEFAULT_BRANCH`, else the CI's, else the branch `refs/remotes/origin/HEAD` names. A forge's answer never names it. A merged change with no default branch known fails the run, and so does an answer for another number than the one asked: nothing is guessed. A change the forge answers HTTP 404 for (deleted, or a number from another repository) is left out of the file, as a passing state is, and reported in `not_found` with the record that names it and a `change_not_found` warning: it is never written `closed`, and is left to the age rule (`inflight_max_age`). When every change asked answers 404, the command first asks for the repository itself (GitHub `GET /repos/{owner}/{repo}`, GitLab `GET /projects/:id`, Azure DevOps the repository by id): a token that may not see the repository gets 404 for everything, so if that request fails too the run fails, writes no file, and names the token (and, on GitLab or an Azure pipeline that builds a GitHub repository, `OPENTIDE_FORGE_TOKEN`). Each request times out after 30 seconds. A 429 or 5xx is sent again, up to three times, after the wait its `Retry-After` asks. The questions stop after 5 minutes in all, mid-request included, and the run then writes no file.

The file is all or nothing: it is written only once every change is answered, checked against the rules of `--change-states`, and renamed into place whole. Any fault (a record that does not read, a variable that is not set, a request that fails or answers anything but HTTP 200 or 404 once its retries are spent, an answer that does not read, Ctrl-C, even after the last answer) writes no file and removes the change-states file `--output` names, so no stale answer is left (`change_states_unanswered`, exit `1`). A file there that is not a change-states file is left as it is, and the message says so. The cleanup then runs `retire-staging` without `--change-states`. An HTTP 401 or 403 says what the token needs: on GitHub, `pull-requests: read`; on GitLab, it names `OPENTIDE_FORGE_TOKEN`, a `read_api` token to set when the job token may not read merge requests; on an Azure pipeline that builds a GitHub repository, it names the same variable, there a GitHub token.

`--json` returns `forge`, `path`, `states` (number to state), `unanswered` (numbers) and `not_found` (`number`, `record`), with `summary` counting `merged`, `open`, `closed`, `unanswered` and `not_found`. It exits `0` when the file was written, `1` otherwise.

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
- **`external_id_in_rule`** — the rule still carries `rule_id`, `rule_id_bundle` or `rule_id::<tenant>` on some platform block. Deploy leaves it out for every platform, `--dry-run` included, before any HTTP call, and the run exits `1`; other rules still deploy. Run [`deploy migrate-state`](#deploy-migrate-state) and commit the result.
- **`external_id_missing`** (warning) — a deletion or disablement found no id for that tenant in `.opentide/states/deployment/` (and, on a platform that [adopts by marker](#rules-found-by-their-marker), no rule on the tenant carries the rule's marker), so nothing is known to exist there and nothing is changed. The run does not fail on it: retiring a rule that never reached a tenant is normal. If a remote copy does exist, remove or disable it by hand.
- **`<platform>_rule_duplicated`** — the rule has no id for the tenant, and several of the tenant's rules carry its opentide marker ([Rules found by their marker](#rules-found-by-their-marker)); the error names their ids. Nothing was written and the run exits `1`. Delete all but one of them on the tenant (or all of them), and deploy again.
- **`<platform>_rule_lookup_failed`** — the rule has no id for the tenant (or its recorded rule is gone), and the listing of the tenant's rules by marker failed: the tenant refused it, its answer did not read, it stopped at the page cap or short of the total the tenant reported, or, on Graylog, the token's user may not read every event definition ([Rules found by their marker](#rules-found-by-their-marker)). Nothing was written and the run exits `1`: a failed lookup never falls through to a create. Deploy again once the tenant answers; on Graylog, first grant `eventdefinitions:read` ([`graylog_rule_lookup_failed`](./diagnostics.md#graylog_rule_lookup_failed)).
- **`deployment_state_shard_kept`** (warning) — a pull or merge request run, or a push run without `RELEASE`, would delete a rule that `.opentide/states/deployment/` binds on a tenant that accepts `RELEASE` (or names no strategies), whether its status is `DELETION` or `--prune` retires it. The row is `skipped`, and the delete does not count toward `max_changed_rules`; a dry run shows it `kept` (`kept: true` and its `reason` on the `--json` row, whose `action` stays `delete`). Only the run that commits the shards deletes it and removes its binding, so nothing was sent; the production run deletes it after merge. On a tenant that accepts only `PREVIEW`, such a run deletes it. A Sysdig rename in such a run ([Output](#output): Sysdig keeps a rule's name on update) creates the rule under its new name and adds it to its policies, but keeps the rule the shard binds where it is, in its policies and undeleted, and records nothing as replacing it: the row is `deployed`, with this warning, and the production run retires the old rule after merge. A rerun, and that production run, find the new rule by its `opentide_uuid` tag and take it (`sysdig_rule_adopted`) rather than create another.
- **`deployment_state_unpersisted`** — a CI run other than `--strategy RELEASE` on a push (the pull-request `PREVIEW` job, for example) would create a rule of a [platform plugin](../sdk/platforms.md#platform-plugins), which does not [adopt by marker](#rules-found-by-their-marker), or a Sysdig Falco definition or Splunk search macro, which are not yet looked up by name, and nothing would commit the id it returns. The create was refused before any vendor call and the run exits `1`; updates and deletes of rules that already have an id still ran. The production job creates the rule after merge. Pass `--persist-state-externally` only if your pipeline commits `.opentide/states/deployment/` itself.
- **`deployment_state_ignored`** — `.gitignore` hides `.opentide/states/deployment/`, so deploy will not create a rule on a platform that keeps vendor ids, whose id git would never see. Ignore `.opentide/states/sharing.jsonl` instead. See [Deployment state](../usage/concepts/deployment-state.md) for the other `deployment_state_*` codes.
- **`bitdefender_yara_rule_limit`** — GravityZone holds at most 50 YARA rules per company (bitdefender-1.0). When the YARA rules `.opentide/states/deployment/` records on a Bitdefender tenant plus those the run creates would pass 50, deploy refuses each YARA create on that tenant before sending anything, and names the counts; updates, deletions and custom detection rules go on. Retire YARA rules (a status that maps to deletion) in one run, then create in the next: a deletion in the same run makes no room, since rules are sent in plan order. The count is per tenant, each with its own `company_id`. It reads each recorded rule's kind from the workspace as it is now, and leaves out a rule the workspace no longer holds or whose block does not read, and any YARA rule created outside opentide.
- **`skipped` with no rules in a new repository** — git does not keep empty folders, so a fresh clone has no `objects/rules/` until the first rule is committed. Deploy treats the missing folder as an empty catalogue: it reports `skipped` with exit `0`, an empty `plan`, and the `dry_run` flag, and contacts no platform.
- **No tenants** — `setup repo` enables a platform and leaves the `[[tenants]]` example commented out. A real `deploy` of rules for that platform exits `1` before any engine loads, and names the file to edit. `--dry-run` still previews the payloads and warns that a real deploy would stop.
- **GitLab `No Source Commit Found`** — a merge request pipeline whose `CI_MERGE_REQUEST_DIFF_BASE_SHA` is missing or not in the checkout exits `1` with that sentence. (A push pipeline whose `CI_COMMIT_BEFORE_SHA` the checkout does not hold falls back with a warning instead; see the next entry.) Fetch full history (`GIT_DEPTH: "0"`), as the generated jobs do. Through 0.6.1 the same case crashed with `'Repo' object has no attribute 'lookup_ref'`.
- **`status promotion skipped: …`** — a `RELEASE` run on a push promotes only on the default branch. opentide reads the pushed branch from `GITHUB_REF`, `CI_COMMIT_BRANCH` or `BUILD_SOURCEBRANCH`, and the default branch from `OPENTIDE_DEFAULT_BRANCH`, else GitHub's event payload or GitLab's `CI_DEFAULT_BRANCH`. Where one is missing (Azure Pipelines has no default-branch variable; another CI system sets neither; GitHub has no event file), the run deploys without promoting and the warning names what to set. On another CI system, set `CI_COMMIT_BRANCH` to the pushed branch and `OPENTIDE_DEFAULT_BRANCH` to the default branch; or regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`. When `OPENTIDE_DEFAULT_BRANCH` differs from GitHub's own default branch and the push is to GitHub's, a second warning names both values: the variable is stale, for instance after the branch was renamed.
- **Which commits a push deploys** — a push diffs from the commit the branch held before it: GitHub's push event `before`, GitLab's `CI_COMMIT_BEFORE_SHA`. So a push of several commits deploys the rules each of them changed. A push that created the branch (an all-zero `before`, as on the first push of a new repository) reads every file of the pushed commit. Azure Pipelines names no such commit itself (the generated Azure pipeline sets `OPENTIDE_PUSH_BASE` from the pipeline's last successful build of the branch, see [CI/CD](../usage/workflows/ci-cd.md#which-commits-an-azure-push-deploys)), so there when `OPENTIDE_PUSH_BASE` is unset, and on GitHub or GitLab when the commit is missing (no push event, a `before` the checkout does not hold after a force push, a manual or scheduled GitLab pipeline, whose `CI_COMMIT_BEFORE_SHA` is all zeros), the run diffs from the last commit's first parent and warns `This push's diff starts at its last commit's parent: … pass --all to deploy every rule file`. Pass `--all` when that push held several commits, or set `OPENTIDE_PUSH_BASE` to the commit the diff starts at (any provider, on a push: it must be an ancestor of `HEAD`, else the run exits `2`, and the run does not warn). On Azure the warning is also an issue in the build summary (`##vso[task.logissue type=warning]`); `validate query --changed` and `lint --changed` give it too. A shallow checkout (`fetch-depth: 1`) that lacks the `before` commit or the pushed commit's parent fails with `Could not find git commit <sha>: the checkout is shallow, …` (a push that creates its branch needs neither, so it still works); check out the full history, as the generated pipelines do. A repository's first commit has no parent: every file it holds counts as added. Through 0.16.1 an all-zero `CI_COMMIT_BEFORE_SHA` failed with `No Source Commit Found`.
- **GitHub pull request diff without pull-request refs** — the failure names `GITHUB_HEAD_REF` and `GITHUB_BASE_REF`. Through 0.6.1 it asked for Azure `SYSTEM_PULLREQUEST_SOURCEBRANCH` and `SYSTEM_PULLREQUEST_TARGETBRANCHNAME`, then `KeyError`.
- **Other CI diff failures** — a missing tip SHA names `CI_COMMIT_SHA`, `GITHUB_SHA`, or `BUILD_SOURCEVERSION`. An Azure pull request without its pull-request variables names those variables before fetching. A ref that is not on `origin` names `origin/<name>`. A one-parent GitLab merged result keeps the tip SHA.
- **GitHub production deploy skipped** — through 0.6.3 the generated production job needed `deploy_staging`, which runs only on a pull request, so a push to the default branch skipped production. 0.6.4 needs `generate` and still runs only on that push. Regenerate with `opentide setup ci github --yes`.
- **`DISABLED` or `REMOVED` rule never retired** — through 0.14.2 `--keep-deprecated` defaulted to off, so the default-branch deploy dropped those rules. A `RELEASE` run now keeps them by default; pass `--drop-deprecated` for the old behaviour. With `--all` they are left out unless you pass `--keep-deprecated`.
- **Default-branch deploy empty or wrong after a merge commit** — the GitHub and Azure push diff runs from HEAD's first parent (`HEAD^1`), the default branch before the merge. Through 0.14.2 the base was the second commit by date, which on a merge commit is usually the merged branch's head: the rules the merge changed were not deployed, and a pull-request job on the synthetic merge ref reported `skipped`. GitLab uses `CI_COMMIT_BEFORE_SHA` and was not affected.
- **Shallow checkout** — deploy jobs fetch full history. A missing parent commit is named. Through 0.6.3 a depth-1 checkout exited `1` with the parent SHA and no sentence.

- **`deploy_unverified`** (warning, or exit `1` with `--strict`) — the tenant accepted the write and did not hold the rule as sent when the [verification](#verification) window ended. `differences` names the fields. Run [`opentide drift`](./drift.md) later: a platform that applies a write slowly (more than 30 seconds) shows up as in sync; one that drops a field keeps showing it, and the field is one the platform does not take.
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
