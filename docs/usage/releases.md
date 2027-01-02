---
title: Releases
description: Public package versions of opentide on PyPI.
---

# Releases

Every version of the [`opentide`](https://pypi.org/project/opentide/) package, newest first. Each opens with what it does for you, then the steps to take after upgrading, then what changed, under the same headings every time: Breaking, Added, Changed, Deprecated, Removed, Fixed and Security. Pin a version in CI. [`CHANGELOG.md`](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md) records every change in full; GitHub Releases are tagged `v*` and publish to PyPI.

## 1.6.0 — 3 January 2027

Exclusions with an owner and an end date, on thirteen platforms. `opentide explain query` says what a query really does.

**Install**

```bash
pip install opentide==1.6.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If a Sentinel or Defender rule has `exclusions`, rewrite them: `opentide migrate --exclusions-owner <team> --exclusions-expire-in <n>d --apply`. Each entry needs a `name` and an `owner`, and an `expires` date when it names a tenant ([#4451](https://github.com/opentidehq/opentide/issues/4451)). The next deploy updates each rule that has an exclusion.
- Run `opentide validate --check configuration` and fix each `unknown_key`. A key that opentide does not know in a `platforms/<id>.toml` now stops every command that reads the file ([#5167](https://github.com/opentidehq/opentide/issues/5167)). Remove `identifier`, `subschema` and `flags` from an old file's `[platform]`. For a deployer plugin, move the tenant's own keys into `[tenants.setup]`.
- Run `opentide validate` and fix the queries it now refuses. Exabeam and Splunk searches that the platform refuses used to pass.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so that the pipeline commits `.opentide/states/exclusions/` ([#4453](https://github.com/opentidehq/opentide/issues/4453)) and runs the live check for HarfangLab ([#4608](https://github.com/opentidehq/opentide/issues/4608)).
- If you share rules with `opentide share`, run `opentide share push` once without `--changed`, to replace the events that carry a tenant's exclusions ([#4466](https://github.com/opentidehq/opentide/issues/4466)).
- If you use the Rust SDK and build an `analysis::Diagnostic`, set `undeclared` (`None` for none) ([#4704](https://github.com/opentidehq/opentide/issues/4704)).

**Breaking**

- **Sentinel and Defender exclusions need a `name` and an `owner`**, and an `expires` when they name a tenant ([#4451](https://github.com/opentidehq/opentide/issues/4451)). `query` and `tenant` are no longer read: write `raw` and `tenants`. `opentide validate` and deploy refuse the old form.
- **An Exabeam query that its specification refuses is an error** ([#5217](https://github.com/opentidehq/opentide/issues/5217)). An operator where a value belongs, a comma with nothing after it and the like used to pass.
- **Rust: `analysis::Diagnostic` has an `undeclared` field** ([#4704](https://github.com/opentidehq/opentide/issues/4704)). Code that builds the struct sets it to `None`.

**Added**

- **One shape for exclusions, on every platform but Bitdefender** ([#4451](https://github.com/opentidehq/opentide/issues/4451)). An entry has a name, a reason, an owner and an end date, and says what it leaves out with `match` conditions or the platform's own query text.
- **Exclusions shared by several rules live in `exclusions.toml`** ([#4454](https://github.com/opentidehq/opentide/issues/4454)). An entry targets rules by id or by flag, on the tenants and platforms you name.
- **An exclusion that could make a rule alert more is refused** ([#4740](https://github.com/opentidehq/opentide/issues/4740)). `opentide validate` and the editor say which rules take one, on which fields, and why.
- **`opentide exclusions list` and `explain` show what applies** ([#4456](https://github.com/opentidehq/opentide/issues/4456)): per tenant, until when, and the query that deploy sends.
- **`opentide exclusions hygiene` keeps them current** ([#4457](https://github.com/opentidehq/opentide/issues/4457)). The nightly job takes expired exclusions off the tenants, and lists those that removed no alert ([#4467](https://github.com/opentidehq/opentide/issues/4467)).
- **`opentide backtest --exclusions` counts the alerts that each exclusion removed** ([#4467](https://github.com/opentidehq/opentide/issues/4467)).
- **Drift reports an expired exclusion that is still on a tenant** ([#4458](https://github.com/opentidehq/opentide/issues/4458)).
- **`opentide explain query` says what a query or a rule really does** ([#4524](https://github.com/opentidehq/opentide/issues/4524)): the limits and defaults that the platform adds, what counts as one alert, and what the vendor does not document. It reads fourteen query languages and contacts no tenant.
- **`opentide validate query --live` checks HarfangLab Sigma rules on the tenant** ([#4608](https://github.com/opentidehq/opentide/issues/4608)), and stores nothing.
- **`opentide validate` finds more Splunk searches that Splunk refuses** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): wrong command arguments, and type errors in `eval` and `where`.
- **Queries and YAML in messages are syntax highlighted** ([#4888](https://github.com/opentidehq/opentide/issues/4888)).

**Changed**

- **A shared rule no longer carries a tenant's exclusions** ([#4466](https://github.com/opentidehq/opentide/issues/4466)).
- **A delete that deployment state cannot decide fails instead of being sent** ([#4756](https://github.com/opentidehq/opentide/issues/4756)). The message names the file to repair.
- **A Sentinel table that looks misspelt is a warning until you declare your tables** ([#5200](https://github.com/opentidehq/opentide/issues/5200)).
- **`opentide validate` is faster and takes less memory** ([#4806](https://github.com/opentidehq/opentide/issues/4806)), and the editor shows its first findings sooner ([#5057](https://github.com/opentidehq/opentide/issues/5057)).

**Fixed**

- **A deploy no longer creates a rule twice** when a tenant's list cannot be read in full, and no longer deletes a rule that another workspace of the repository deploys.
- **An error in a tenant's answer is never read as "the rule is gone"**, on SentinelOne, CrowdStrike and the others.
- **Valid Splunk, KQL, ES|QL, CQL and Exabeam queries are no longer refused**, and more queries that the platform refuses fail `opentide validate`.
- **Sysdig pull requests leave each other's rules alone** when one renames a rule or closes.
- **Datadog deploys no longer take over or duplicate a rule** after a create with no clear answer.
- **The first deploy to several tenants no longer fails one of them at random.**
- **The editor follows linked folders and the folders that `paths.toml` moves.**

**Security**

- **Log lines can no longer send escape sequences to your terminal** ([#4888](https://github.com/opentidehq/opentide/issues/4888)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#160--2027-01-03) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.6.0/)
- [crates.io](https://crates.io/crates/opentide/1.6.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.6.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.6.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.5.2 — 25 December 2026

Two rare deploy fixes: a CrowdStrike pull request no longer deletes production's rule to make another, and a disabled Sysdig rule no longer keeps running after a pull request renames it.

**Install**

```bash
pip install opentide==1.5.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **CrowdStrike: a pull request never deletes production's rule to make another** ([#4895](https://github.com/opentidehq/opentide/issues/4895)). On a Falcon tenant that `[[tenants]]` names twice, a pull request whose own copy was gone found production's rule by its marker. When the change removed the schedule's `end`, deploy deleted that rule and created it again. It now keeps the rule and its stop, sends the rest, and warns `deployment_state_shard_kept`. The production run creates the rule again after merge.
- **Sysdig: a pull request that renames a rule again leaves production's rule in its own policies** ([#4941](https://github.com/opentidehq/opentide/issues/4941)). It could put production's rule in a policy that no deployment state recorded, and the rule then went on running after it was disabled.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#152--2026-12-25) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.5.2/)
- [crates.io](https://crates.io/crates/opentide/1.5.2)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.5.2)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.5.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.5.1 — 24 December 2026

Two fixes: a Sysdig pull request no longer deletes production's rule after repeated renames, and the language server keeps answering under VS Code's optional WASM WASI Core host.

**Install**

```bash
pip install opentide==1.5.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **Sysdig: a pull request that renames a rule away, back and away again no longer deletes production's rule** ([#4883](https://github.com/opentidehq/opentide/issues/4883)). This happened on a tenant that production and pull requests share, while production's deployment state for the rule was not written yet. A rename that finds a rule by its marker there now keeps both rules, reports `deployment_state_shard_kept`, and leaves the one production does not deploy to `opentide deploy retire-staging`. So both can run until that job does, also after a merge.
- **The language server no longer stops answering under VS Code's WASM WASI Core host** ([#4885](https://github.com/opentidehq/opentide/issues/4885)). With the extension's `opentide.wasi.host` set to `wasm-wasi`, the 1.5.0 server hung on its first check of the workspace: that host fails to close the workspace's root folder, and the server ended on it. The extension's default host was not affected.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#151--2026-12-24) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.5.1/)
- [crates.io](https://crates.io/crates/opentide/1.5.1)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.5.1)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.5.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.5.0 — 24 December 2026

Sigma support, offline checks for SentinelOne queries, pull-request staging on every platform, and deploys that leave other people's rules alone.

**Install**

```bash
pip install opentide==1.5.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you deploy HarfangLab Sigma rules, run `opentide validate` and fix each `sigma_unknown_identifier`, `sigma_pattern_matches_none`, `sigma_unknown_modifier` and `sigma_duplicate_key` it reports (they replace `harfanglab_sigma_condition` and `harfanglab_sigma_modifier`; a rule with one fails `validate`). Fix each `sigma_unknown_field` and `sigma_unknown_logsource` too: a field HarfangLab's catalogue lists for another category, or a category the product lacks, is an error, since the tenant refuses the rule. Then read the ones `opentide lint` still reports as warnings, on names the tenant is not known to refuse. A `--strict` run fails on them.
2. If `opentide validate` reports `s1ql_legacy_operator` or another `s1ql_*` error on a SentinelOne rule, rewrite its query in S1QL 2.0: `event.type = 'Process Creation' AND src.process.name contains:anycase 'x'` for `EventType = "Process Create" AND SrcProcName ContainsCIS "x"`. `opentide explain <code>` says what each code means and how to fix it.
3. If you deploy Sigma rules to HarfangLab, run `opentide validate`. Rewrite without them each rule it now fails for `exists`, `cased`, `windash`, `wide`, `utf16` or `expand`, and give each bare `version` a comparison (`AgentVersion|gte|version: '3.2.1'`). HarfangLab's tenant refuses those rules, so they were never deployed.
4. If you deploy Sigma rules to HarfangLab, run `opentide validate` and rewrite each rule it now fails with `sigma_modifier_unsupported` or `sigma_aggregation`: HarfangLab's tenant refuses those rules, so they were never deployed.
5. If you use the Rust SDK and build a `HarfangLabSigmaSelection` with a struct literal, add `group: None` ([#4204](https://github.com/opentidehq/opentide/issues/4204)).
6. If you use the Rust SDK and read `HarfangLabSigmaLogSource.category`, handle `None` (a log source that sets only `service`); if you build the struct, set `service` (`None` for none) ([#4205](https://github.com/opentidehq/opentide/issues/4205)).
7. If a HarfangLab tenant sets `source_id`, set `sigma_source_id` to the id of the source that takes Sigma rules and `yara_source_id` to the id of the source that takes YARA files (either one alone if the tenant deploys one kind), then delete `source_id`. `opentide validate` warns with `harfanglab_source_id_deprecated` until you do; nothing breaks meanwhile, as `source_id` stays the fallback for both kinds.
8. If you have deployed HarfangLab Sigma rules, redeploy them. The Sigma document now carries the rule's references and dates, so `opentide drift` reports each rule deployed by an earlier version as `drifted` on `content` until it is redeployed.
9. If you use the Rust SDK and match on `SelectionValue` or `Shape`, add the `Null` arm, and wrap list strings in `SelectionItem::Text` ([#4220](https://github.com/opentidehq/opentide/issues/4220)).
10. If your default branch is protected and you use the generated staging job, allow the credential it pushes with (the workflow's `GITHUB_TOKEN`, GitLab's write-back credential, Azure's `OPENTIDE_PUSH_URL`) to push `[skip ci]` commits of `.opentide/inflight/` to it before you regenerate the pipeline with `opentide setup ci <forge> --yes`, as `inflight_shards` already needs: otherwise every pull request's staging job fails with `staging_record_unpublished`.
11. If you set a HarfangLab rule's confidence or level override by hand in the console, set `confidence` or `response.alert_severity` in the rule's block: the next deploy of a rule that sets neither clears the override ([#4297](https://github.com/opentidehq/opentide/issues/4297)).
12. If a HarfangLab rule's decomposed YARA block sets `meta.os`, spell each system `Windows`, `MacOS` or `Linux`, and write several as a list (`os: [Windows, Linux]`) or joined with commas and no blanks (`os: 'Windows,Linux'`) ([#4372](https://github.com/opentidehq/opentide/issues/4372)).
13. If a CI job of yours deploys to Sysdig or Splunk on a push without `--strategy RELEASE` (a `PREVIEW` run on a branch), know that it now creates a Falco base or a Splunk search macro it used to refuse with `deployment_state_unpersisted`, and records it nowhere ([#4383](https://github.com/opentidehq/opentide/issues/4383)). Its next run finds the entry by name and fails `sysdig_falco_name_taken` or `splunk_macro_name_taken`; delete it on the tenant, or deploy from a pull request, which records it in the inflight record. A Falco append is still refused in such a run, since nothing could find it again.
14. If you write a platform plugin in Rust and build an `Audit`, an `AuditError` or an `AuditRequest` with a struct literal, add `found: None` to the `Audit`, `code: None` to the `AuditError` (or build a coded one with `AuditError::coded`), and `uuid` to the `AuditRequest` (the rule's `metadata.uuid`, or `None`) ([#4389](https://github.com/opentidehq/opentide/issues/4389)).
15. If `opentide validate` or `opentide deploy` reports `carbon_black_tenant_watchlist_shared`, two of your Carbon Black Cloud tenants are one organization (the same console `url` and `org_key`) and a rule deploys to the same watchlist on both: give one of them its own watchlist (its `setup.watchlist`, or a modifier that sets the block's `watchlist` there), or limit the rule's `tenants` to one. Until then, deploy refuses that rule on both tenants.
16. To have the production job ask the forge which pull or merge requests merged before it folds the inflight records, regenerate the pipeline with `opentide setup ci <github|gitlab|azure> --yes`. A pipeline generated earlier keeps guessing from the rule versions, which can fold a change that closed without merging as merged. On GitHub the regenerated `deploy_production` job grants `pull-requests: read`. On GitLab, if the job token may not read merge requests, set the masked variable `OPENTIDE_FORGE_TOKEN` to a `read_api` project access token, as for the staging cleanup. An Azure pipeline that builds a GitHub repository needs the secret variable `OPENTIDE_FORGE_TOKEN` (a GitHub token with **Pull requests: Read**). Without either, the job still deploys, prints `change_states_unanswered` and keeps the version guess.
17. Once the production job passes the forge's answers, a Sysdig Falco macro or list, or a Splunk search macro, that only a closed pull request's staging run created on a tenant that accepts `RELEASE` is the staging cleanup's (`opentide deploy retire-staging`) to delete. If the default branch defines the same macro (it reached the branch another way), the cleanup leaves it on the tenant and hands it to production, and the next production deploy takes it as its own and writes it into the tenant's state file: nothing to do by hand.
18. If your Graylog token's user has only the `Event Definition Creator` role, or definitions shared one by one, add a role with `eventdefinitions:read`: deploy no longer creates rules without it. Check with `opentide doctor --live`.
19. If CI runs `opentide validate query`, run it once before you upgrade the pipeline and fix the hunts it rejects ([#4487](https://github.com/opentidehq/opentide/issues/4487)). To let rejected queries pass while you fix them, run `opentide validate --queries warn` instead.
20. If you use the Rust SDK and build a `ResponseSearch`, set `language` (`None` for none) ([#4490](https://github.com/opentidehq/opentide/issues/4490)).
21. Before you deploy Splunk rules, look for saved searches of yours whose description does not end with `opentide rule <uuid>`, and add that line with the rule's UUID ([#4653](https://github.com/opentidehq/opentide/issues/4653)). Two kinds lack it: those last deployed with 0.28.1 or earlier, and those whose first deploy, with 1.0.0 to 1.4.1, failed right after creating the search. Without the line the rule fails with `splunk_saved_search_name_taken`, because opentide can't tell the search from one a person made.
22. **If two `[[tenants]]` of a platform file share a name, or a name starts or ends with white space, rename them** ([#4684](https://github.com/opentidehq/opentide/issues/4684)). Give each `[[tenants]]` of a platform file its own `name`, with no white space at either end, and use that name in rules' `tenants` lists and `[[modifiers]]` conditions. `opentide validate` names the tables to change, those of a disabled platform included. A run that reads the configuration of another commit (`backtest --changed`'s base) needs the change there too: merge it first.
23. If you deploy Splunk rules with a `scheduling.schedule.frequency`, run `opentide validate` after you upgrade ([#4689](https://github.com/opentidehq/opentide/issues/4689)). A frequency Splunk refuses, such as `90m`, is now an error, so a workspace that passes today can fail. Write the schedule as `cron` instead. No rule that deploys today is refused.
24. If you deploy Splunk rules with `scheduling.type: Real Time`, check them before you upgrade ([#4701](https://github.com/opentidehq/opentide/issues/4701)). They never ran. Those that don't set `earliest` or `latest` start running with the next deploy: each holds one search slot for as long as it is enabled, and raises an alert for each matching event. Set `status: DISABLED` on a rule you don't want to start, or give it a `schedule` instead of the type.

**Breaking**

- **A HarfangLab `sigma` block is checked by the Sigma engine, and the two checks the schema made are gone** ([#1561](https://github.com/opentidehq/opentide/issues/1561)). `opentide validate`, `opentide lint` and the editor assemble the block into the Sigma document deploy sends and check it under the `harfanglab` dialect, so each finding lands on the block field it is about. The codes are renamed, and they moved from the `schema` check to the `queries` check, so a run's JSON reports them under `queries` (and `--queries warn` reports an error as a warning):
  - `harfanglab_sigma_condition`, an error at `condition`, is `sigma_unknown_identifier` (a selection the condition names and the block lacks) or `sigma_pattern_matches_none` (a `1 of` or `all of` pattern that matches none), still an error at `condition`.
  - `harfanglab_sigma_modifier`, a warning at `modifiers[j]`, is `sigma_unknown_modifier`, now an error: a word the Sigma specification does not define. A modifier the specification has and HarfangLab's list lacks (`neq`, `i`, `m`, `s`, the time modifiers) is `sigma_modifier_unsupported`, an error too.
  - New: `sigma_unknown_field` and `sigma_unknown_logsource` (against HarfangLab's catalogue of fields per category: errors where the tenant refuses the name, warnings where that is not known), `sigma_duplicate_key` (the same field with the same modifiers twice in one selection, an error), `sigma_unused_identifier`, `sigma_aggregation` and the other `sigma_*` codes.
- **`validate` refuses a SentinelOne rule body that SentinelOne refuses or never matches** ([#1562](https://github.com/opentidehq/opentide/issues/1562)). A rule's `single_event.query` and `sub_queries[].query` that pass `validate` today fail it when they hold an S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`), `= null`, a bare `*`, a `|` pipeline, a `#name` shortcut field, a backtick name, a bracketed key or an indexed array. SentinelOne accepts the 1.0 operators and never matches them; it refuses the rest on deploy or disables the rule.
- **`validate` and `validate query` refuse a SentinelOne hunt that SentinelOne refuses** ([#4106](https://github.com/opentidehq/opentide/issues/4106)). A `system: sentinel_one` search was not checked: one that holds an unknown command, `sort x desc`, `columns *` or another form SentinelOne answers with HTTP 400 passes them today and fails them now. `opentide explain <code>` says how to write it.
- **HarfangLab Sigma modifiers a 6.3.25 tenant refuses now fail `opentide validate`** ([#4196](https://github.com/opentidehq/opentide/issues/4196)). Recorded on a HarfangLab 6.3.25 tenant: `exists`, `cased`, `windash`, `wide`, `utf16` and `expand`, which HarfangLab's documentation lists, are refused as unknown, so each is now `sigma_modifier_unsupported`, an error; the dialect accepts 16 modifiers, not 22. HarfangLab's `version` alone (`AgentVersion|version`) is now `sigma_modifier_combination` as an error, since the tenant refuses it; with `lt`, `lte`, `gt` or `gte` it passes as before, and its other misuses stay warnings.
- **HarfangLab Sigma rules the tenant refuses now fail `opentide validate`** ([#4196](https://github.com/opentidehq/opentide/issues/4196)). Under the HarfangLab dialect, a modifier outside HarfangLab's list (`neq`, `i`, `m`, `s`, `minute`, `hour`, `day`, `week`, `month`, `year`) is `sigma_modifier_unsupported` as an error, and a Sigma 1 `| count()` after the condition is `sigma_aggregation` as an error; both were warnings, so `validate` passed rules HarfangLab would not store. Other aggregations stay warnings.
- **Rust: `HarfangLabSigmaSelection` has a `group` field** ([#4204](https://github.com/opentidehq/opentide/issues/4204)). Code that builds the struct sets `group` (`None` for an entry without an OR group). The JSON schema and the Python model follow: `group` is an optional string.
- **Rust: `HarfangLabSigmaLogSource.category` is an `Option<String>`, and the struct has a `service` field** ([#4205](https://github.com/opentidehq/opentide/issues/4205)). Code that reads `category` handles `None` (a log source with a `service` alone), and code that builds the struct sets `service` (`None` for none). The JSON schema and the Python model follow: `category` is no longer required, and `service` is an optional string.
- **HarfangLab: a rule needs a source of its kind on its tenant** ([#4207](https://github.com/opentidehq/opentide/issues/4207)). A Sigma rule or YARA file whose tenant sets neither its kind's key (`sigma_source_id`, `yara_source_id`) nor `source_id` now fails to compile with `compile_missing_field`, naming the key to set (a deletion, which addresses the rule by its id, needs none); before, it was sent with `source_id: null`. `opentide validate` reports `missing_field` for a tenant that sets none of the three keys, and an empty or blank key counts as unset. Set the key in the tenant's `[tenants.setup]`.
- **The Rust SDK's `SelectionValue` and `Shape` enums change for HarfangLab's selection values** ([#4220](https://github.com/opentidehq/opentide/issues/4220)). `SelectionValue` gains `Null`, and `SelectionValue::List` holds `SelectionItem`s (a string, an integer, a float or `null`) instead of `String`s. `Shape::Null` names a YAML null in conversion errors. A `match` on either enum without a wildcard arm needs the new arm, and code that reads a list's items as strings matches `SelectionItem::Text`.
- **HarfangLab: a decomposed YARA `meta.os` other than `Windows`, `MacOS` or `Linux` is refused** ([#4372](https://github.com/opentidehq/opentide/issues/4372)). A rule that deployed with `os: windows`, `os: ''`, `os: Plan9` or `os: 'Windows, Linux'` (a blank beside the comma) now fails `opentide validate` and the deploy with `harfanglab_yara_os`.
- **A platform plugin's auditor types gain fields** ([#4389](https://github.com/opentidehq/opentide/issues/4389)). Through `opentide::plugins::Platform::auditor`, the facade reaches three structs that each gain a field: `AuditRequest.uuid` (the rule's `metadata.uuid`, which `opentide drift` sets), `Audit.found` (the tenant's id of a rule found with no binding, which drift reports as `remote_id`) and `AuditError.code` (a platform's code, which drift prints as the reason; `AuditError::coded` builds one). A plugin that builds any of them with a struct literal no longer compiles; add the field, `None` where there is nothing to give.
- **Carbon Black Cloud refuses one watchlist on two tenants of one organization** ([#4434](https://github.com/opentidehq/opentide/issues/4434)). Two tenants with an equal console `url` (scheme and host compared case-insensitively; a trailing `/`, surrounding white space, the default port and a host's trailing `.` ignored) and `org_key` reach one organization, and a rule that resolves to one watchlist on both would write one report there: a pull-request run on the staging tenant would overwrite production's report, and retiring its copy would delete it. `opentide validate` reports `carbon_black_tenant_watchlist_shared` on the rule, and deploy refuses it on both tenants before any write.
- **`opentide validate query` checks hunts** ([#4487](https://github.com/opentidehq/opentide/issues/4487)). Offline, each `response.procedure.searches[]` entry whose `system` is a platform is checked as a search, as `opentide validate` already did and the documentation said. A rejected hunt now fails the run, `--platform` selects hunts by their `system`, and `queries_validated` counts them. Hunts on HarfangLab, Sysdig and Bitdefender, and Elastic ones that name no `language`, are still not checked.
- **Rust: `ResponseSearch` has a `language` field** ([#4490](https://github.com/opentidehq/opentide/issues/4490)). Code that builds the struct sets it (`None` for none). The Python model takes it as an optional keyword.
- **Rust SDK: `QueryOutcome::partial` is now `completeness`** (#4683). `QueryOutcome` holds a `Completeness` (`Complete`, or `Partial` with the reason; `#[non_exhaustive]`) and no longer implements `Default`: build one with every field, `completeness` included (a plugin that builds outcomes does this too). Replace `outcome.partial` with `!outcome.completeness.is_complete()`. The `--json` key `partial`, and the Python and Node.js results, are unchanged.

**Added**

- **Sigma support.** `.sigma` files and HarfangLab Sigma rules are checked by `validate`, `validate query`, MCP and the editor, with highlighting, hover and completion ([#1561](https://github.com/opentidehq/opentide/issues/1561)).
- **SentinelOne queries are checked offline.** Rule bodies are read as S1QL 2.0 and hunts as PowerQuery, so `validate query` no longer needs `--live` ([#1562](https://github.com/opentidehq/opentide/issues/1562)).
- **Pull requests stage rules on every platform.** A staging run creates, finds and updates its own copies, also where the vendor assigns the rule id, and records them in `.opentide/inflight/deployment/` ([#4228](https://github.com/opentidehq/opentide/issues/4228)).
- **`opentide deploy retire-staging` cleans up after a pull request.** It deletes the staging copies of a change that closed without merging. `opentide setup ci` writes the job that runs it.
- **Field names and values are checked against vendor schemas.** A misspelt name gets a suggestion: ECS values in Elastic, ASIM in Sentinel, OCSF in Datadog and SentinelOne, CIM in Splunk, the Graylog Schema, CrowdStrike event fields, and every Defender hunting table.
- **`visibility.toml` declares the custom fields of your Graylog messages** ([#4143](https://github.com/opentidehq/opentide/issues/4143)).
- **HarfangLab Sigma blocks take more.** Selections take OR groups, `null` and lists of numbers, and `logsource` takes a `service`.
- **`opentide doctor --live` checks each HarfangLab source the tenant setup names.**
- **The query inside ES|QL's `KQL("…")` and `QSTR("…")` is checked**, and an Elastic hunt can name its `language` ([#4490](https://github.com/opentidehq/opentide/issues/4490)).
- **`opentide validate` checks Splunk frequencies and Microsoft's limits on a Sentinel rule.**

**Changed**

- **HarfangLab's Sigma catalogue is what a 6.3.25 tenant accepts** ([#4197](https://github.com/opentidehq/opentide/issues/4197)).
- **`deploy --persist-state-externally` describes what it does now** ([#4229](https://github.com/opentidehq/opentide/issues/4229)).
- **A pull-request run no longer deletes a rule production deploys** ([#4228](https://github.com/opentidehq/opentide/issues/4228)).
- **A misused HarfangLab `version` modifier is a warning** ([#4303](https://github.com/opentidehq/opentide/issues/4303)).
- **Sysdig: a delete or replacement no longer detaches another rule of the same name** ([#4420](https://github.com/opentidehq/opentide/issues/4420)).
- **The Carbon Black Cloud `query` is described as a Lucene process search** ([#4495](https://github.com/opentidehq/opentide/pull/4495)).
- **`validate`, `lint`, `deploy --dry-run` and `generate docs` are faster** ([#4696](https://github.com/opentidehq/opentide/pull/4696)).
- **Large workspaces are faster in the editor** ([#4697](https://github.com/opentidehq/opentide/issues/4697)).

**Deprecated**

- **HarfangLab `source_id`** ([#4207](https://github.com/opentidehq/opentide/issues/4207)).

**Fixed**

- **A pull request no longer deletes, disables or renames production's rule.** This closes every way found on Splunk, Sysdig, CrowdStrike, Carbon Black Cloud and tenants that share a backend.
- **Deploys leave rules people made alone.** Splunk saved searches and Carbon Black Cloud reports without the opentide marker are never replaced or deleted.
- **A deploy no longer creates the same rule twice** when a tenant's answer is incomplete, or when the rule was made just before the tenant failed.
- **`deploy --prune` no longer deletes a rule whose file was moved or is only missing from the work tree.**
- **Removing a platform or a tenant from a rule file retires the rule there.**
- **Splunk `Real Time` rules run**, and `opentide backtest` replays the schedule a deploy sends.
- **Queries the platform refuses no longer pass validation**, in KQL, Kibana KQL, Lucene, ES|QL, EQL and Sigma.
- **Large workspaces are fast again**, on the command line and in the editor.

**Security**

- **Generated GitHub workflows give tenant secrets only to the steps that use them** ([#4480](https://github.com/opentidehq/opentide/issues/4480)).
- **Redacted output masks identifiers that overlap** ([#4755](https://github.com/opentidehq/opentide/issues/4755)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#150--2026-12-24) for every change. It lists all 199 fixes.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.5.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.5.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.4.1 — 19 December 2026

Browser language server answers `workspace/diagnostic` again: the VS Code extension's web host no longer stops on a workspace check.

**Install**

```bash
pip install opentide==1.4.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **The browser build of the language server answers a workspace pull again** ([#4099](https://github.com/opentidehq/opentide/issues/4099)). In 1.4.0 its first `workspace/diagnostic` in a workspace crashed it (`RuntimeError: unreachable`) and every request after failed with "recursive use of an object", which stopped the VS Code extension's web host: the check of `backtest.toml`'s exception dates read a clock the browser build had no access to. It reads the browser's clock now.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#141--2026-12-19) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.4.1/)
- [crates.io](https://crates.io/crates/opentide/1.4.1)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.4.1)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.4.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.4.0 — 19 December 2026

Drift detection on every platform that can read its rules back, Splunk search macros, objectives that reuse signals, backtesting, and deploys that verify what they wrote.

**Install**

```bash
pip install opentide==1.4.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If a Carbon Black Cloud block, or a `[[modifiers]]` entry of `platforms/carbon_black_cloud.toml`, sets `report`, run `opentide migrate carbon-black-report --apply`, then `opentide validate`. It deletes the key and nothing else, and checks that each edited file, the platform file included, reads back as the file without it. A file it cannot edit that way (a block written in flow style, `{query: …, report: …}`) is left as it is and named, and the run exits 1: remove the key there by hand.
2. If `opentide validate` reports `carbon_black_report_collision`, rename one of the rules it names, or move it to another watchlist: two rules of one name in one watchlist would deploy to one report.
3. Deploy every Carbon Black Cloud rule that shared a report. Each creates its own report and takes its IOC out of the report it shared, which is deleted once empty. A dry run does not show these take-outs, since it cannot read the tenant's reports; a real deploy reports them as `report_ioc_removed` and `report_auto_deleted` warnings. A rule that is never deployed again keeps its IOC in the shared report.
4. If a script or CI step reads `failure.code` of `opentide --json deploy` (or `ship`) and treats `command_failed` as "a tenant refused the credential", also accept `authentication_failed`: the tenant is `tenant`, and `refused_tenants` lists every one when several refused. The exit code is unchanged (`1`).
5. If a script or CI step reads `failure.code` of `opentide --json deploy` (or `ship`) and treats `command_failed` as "a tenant could not be reached", also accept `tenant_unreachable`: the tenant is `tenant`, and `unreachable_tenants` lists every one when several could not be reached. The exit code is unchanged (`1`).
6. Remove the blanks around a UUID in each quoted reference (`detection_model`, `reuse`, `parent`, `objective.threats`, `threat.chaining[].vector`) that `opentide validate` reports as `invalid_ref`.

**Breaking**

- **Rust SDK: `Objective` names `ObjectiveV1_1`, and `TideObject` has an `ObjectiveV1_1` variant** ([#587](https://github.com/opentidehq/opentide/issues/587)). `opentide::Objective` and `into_newest()` give the `objective::1.1` model, whose `objective.signals` holds `SignalEntry` values (a `Definition` or a `Binding`) instead of `DetectionSignal` values. Code that matches `TideObject` exhaustively needs the new arm. To keep reading `objective::1.0`, name `ObjectiveV1_0`, which has the same fields as before.
- **Carbon Black Cloud: each rule is its own report, and the block's `report` key is removed** ([#3619](https://github.com/opentidehq/opentide/issues/3619)). A rule's report is titled with its `name` and holds its IOC alone, so rules no longer overwrite each other's description, tags or severity. A block that still sets `report`, or a `[[modifiers]]` entry that writes it, fails `opentide validate` with `carbon_black_report_removed`.
- **`ConnectorError` has two more variants, `Forbidden` and `Unsupported`** ([#3632](https://github.com/opentidehq/opentide/issues/3632)). `Forbidden` is a request the tenant refused for the credential's privilege (HTTP 403), apart from `Authentication`, a credential it does not accept; `Unsupported` is a rule the backtester has no way to measure. A `match` over `opentide_connectors::ConnectorError` needs the two arms. The SDKs map them to the existing `authentication_failed` and `operation_unsupported` codes.
- **`ConnectorError::Authentication`, `Refused` and `Answer` carry the HTTP status the tenant answered** ([#3854](https://github.com/opentidehq/opentide/issues/3854)). Each gains `status: Option<u16>`, set where the answer becomes the error (`None` where no answer came: a missing credential file, a refusal found before any request), so `opentide drift` prints `credentials refused (HTTP 403)` for Splunk, Sentinel, Microsoft Defender, CrowdStrike, Bitdefender, Exabeam and Google SecOps from the error itself. A `match` that names every field of these variants needs `status` (or `..`), and a struct literal needs `status`. `ConnectorError::refused` and `ConnectorError::authentication` take it as a new third argument, `status: Option<u16>`, after the tenant, so `ConnectorError::refused(platform, tenant, Some(403), message, detail)`. `ConnectorError::status()` reads it, the Gateway's and Inconclusive's too, and `403` for a `Forbidden`, which a read-back now reports as `credentials refused (HTTP 403)`. The same field joins `DefenderError::Authentication` and `Refused`, Bitdefender's `ApiError`, and Datadog's and Exabeam's tenant errors. `HttpClient::last_status` and `forget_status`, `AuditError::with_answer`, `connector::audit_with_status` and `connector::with_status`, the workaround of #3855, are gone: a read-back is `Auditor::audit` again. A Python plugin's `refused` and `authentication` errors carry no status.
- **`opentide deploy` reports a refused credential as `authentication_failed`, not `command_failed`** ([#4014](https://github.com/opentidehq/opentide/issues/4014)). When no rule failed and every tenant that failed refused its credential (an HTTP `401`, or a role the tenant refuses, on any platform), `failure.code` is `authentication_failed`, as in `validate query --live`, and the JSON names the first tenant under `tenant` (and every one under `refused_tenants` when several refused). The exit code stays `1`, and each tenant keeps its entry in `failures`. A run in which a tenant failed another way too (one it cannot reach, an unset variable, a gateway's error) is still `command_failed`, and a failed rule is still `issues_found`; a tenant that cannot be reached is still `command_failed` in `deploy`. The SDKs report the key Elastic refuses (HTTP `401` or `403` on a deploy) as `authentication_failed`, as for every other platform, not `tenant_refused`.
- **`opentide deploy` reports a tenant it cannot reach as `tenant_unreachable`, not `command_failed`** ([#4014](https://github.com/opentidehq/opentide/issues/4014)). When no rule failed and every tenant that failed could not be reached (a refused or dropped connection, an unknown host, a proxy, or a certificate the tenant's TLS settings do not trust, on any platform), `failure.code` is `tenant_unreachable`, as in `validate query --live`, and the JSON names the first tenant under `tenant` (and every one under `unreachable_tenants` when several could not be reached). The exit code stays `1`, and each tenant keeps its entry in `failures`. A run in which a tenant failed another way too (one that refused its credential, one that answered too slowly, an unset variable, a gateway's error) is still `command_failed`, and a failed rule is still `issues_found`.
- **A UUID reference with blanks around it is `invalid_ref`.** A reference matches by its exact text, with ASCII letters compared without regard to case, and is never trimmed, in `validate`, coverage, the generated documentation, the MCP tools and the editor alike. A quoted `detection_model` or `reuse` with blanks around a signal's UUID named the signal and passed; now it names nothing, as it already did for an objective's UUID. In the editor, hover, go to definition, references, document highlights, document links and inlay hints show no signal or object for it ([#4071](https://github.com/opentidehq/opentide/issues/4071)).
- **Rust SDK: `ThreatVector` names `ThreatVectorV1_1`, and `TideObject` has a `ThreatV1_1` variant** ([#4073](https://github.com/opentidehq/opentide/issues/4073)). `opentide::ThreatVector` and `into_newest()` give the `threat::1.1` model, which has the fields of `threat::1.0`. Code that matches `TideObject` exhaustively needs the new arm. To keep reading `threat::1.0`, name `ThreatVectorV1_0`, which has the same fields as before.

**Added**

- **The editor completes, explains and follows a reused signal** ([#587](https://github.com/opentidehq/opentide/issues/587))
- **`objective::1.1` lets an objective reuse a signal another objective defines** ([#587](https://github.com/opentidehq/opentide/issues/587))
- **`opentide validate` checks `objective::1.1` signal bindings against the workspace** ([#587](https://github.com/opentidehq/opentide/issues/587))
- **A signal's UUID compares without regard to case, in the library and in `duplicate_id`.**
- **The signal library and `duplicate_id` agree on which use of a UUID is the first.**
- **A rule covers every objective that reuses the signals it implements** ([#588](https://github.com/opentidehq/opentide/issues/588))
- **`opentide drift` can read Carbon Black Cloud rules back** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` reads Microsoft Defender rules back**.
- **`opentide drift` reads Exabeam rules back**.
- **`opentide drift fix --to repository` writes the tenant's values back to the workspace** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift fix` resolves what drift found, toward the tenant** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` reads Google SecOps rules back** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` reads HarfangLab rules back** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` reconciles inflight shards** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`.opentide/configurations/drift.toml` is the drift policy**.
- **`opentide drift` reads Splunk saved searches back** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` reports rules that drifted on their tenants**.
- **`opentide setup ci --drift` adds a nightly drift run**.
- **`opentide drift` reads back Graylog event definitions** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide deploy` writes Splunk search macros, and `opentide sync splunk` reads them back** ([#3554](https://github.com/opentidehq/opentide/issues/3554))
- **`opentide validate` checks Splunk search macros** ([#3554](https://github.com/opentidehq/opentide/issues/3554))
- **`opentide drift` compares the Splunk search macros opentide deployed, and `drift fix` resolves them both ways** ([#3555](https://github.com/opentidehq/opentide/issues/3555))
- **`opentide setup ci --drift` takes options for the nightly run** ([#3591](https://github.com/opentidehq/opentide/issues/3591))
- **`opentide drift` reads CrowdStrike rules back, not yet qualified** ([#3580](https://github.com/opentidehq/opentide/issues/3580))
- **`opentide validate` refuses two Carbon Black Cloud rules that would share a report** ([#3619](https://github.com/opentidehq/opentide/issues/3619))
- **`opentide drift` reads Bitdefender GravityZone rules back, not yet qualified**.
- **`opentide drift` reads Sysdig rules back, not yet qualified**.
- **`opentide drift` compares Sysdig's Falco definitions, policy memberships and policy names, not yet qualified**.
- **`opentide drift` reads SentinelOne rules back, not yet qualified** ([#3599](https://github.com/opentidehq/opentide/issues/3599))
- **`opentide validate` checks `backtest.toml`** ([#3634](https://github.com/opentidehq/opentide/issues/3634))
- **`opentide validate` checks `backtest.toml` against your rules and tenants** ([#3635](https://github.com/opentidehq/opentide/issues/3635))
- **A tenant may carry `[tenants.backtest]`** ([#3646](https://github.com/opentidehq/opentide/issues/3646))
- **`plan` and `Connection.backtest` in the Node.js SDK** ([#3665](https://github.com/opentidehq/opentide/issues/3665))
- **`opentide backtest` counts the alerts a rule would raise** ([#3667](https://github.com/opentidehq/opentide/issues/3667))
- **`opentide backtest --calibrate` compares an Elastic rule with the alerts Kibana really raised** ([#3874](https://github.com/opentidehq/opentide/issues/3874))
- **`opentide backtest --calibrate` leaves out an Elastic rule whose alerts were closed in bulk** ([#3878](https://github.com/opentidehq/opentide/issues/3878))
- **`opentide deploy` reads each rule it wrote back and says whether the tenant holds it as sent**.
- **`opentide info coverage` and the MCP `coverage` and `graph` tools show indirect coverage**.
- **`threat::1.1` pins `chaining_relations::2.0`** ([#4073](https://github.com/opentidehq/opentide/issues/4073))
- **The editor schemas cap the Sentinel alert title and description.**

**Changed**

- **Every `opentide-relation` value is emitted in lower case** ([#588](https://github.com/opentidehq/opentide/issues/588))
- **`opentide deploy` leaves a Carbon Black Cloud report alone when the tenant already holds it** ([#3586](https://github.com/opentidehq/opentide/issues/3586))
- **`opentide deploy` reports a Google SecOps rule the instance already holds as `unchanged`** ([#3589](https://github.com/opentidehq/opentide/issues/3589))
- **A `backtest_rule` run that writes no result now leaves its log in the MCP server log** ([#3936](https://github.com/opentidehq/opentide/issues/3936))
- **Graylog: deploy warns when it cannot check a notification** ([#4019](https://github.com/opentidehq/opentide/issues/4019))
- **`opentide deploy` verifies by default** ([#4039](https://github.com/opentidehq/opentide/issues/4039))
- **A reference to an objective, a threat or a chaining vector compares without regard to case, as a signal's does**.
- **`--uuid` and `--rule` match a rule's UUID in any ASCII case.** ([#4071](https://github.com/opentidehq/opentide/issues/4071))

**Fixed**

- **Elastic and HarfangLab: a `REMOVED` rule the tenant no longer holds is `skipped`, not a delete or a failure**.
- **Defender: a disable no longer rewrites a rule Defender disabled itself**.
- **Drift: CrowdStrike, SentinelOne and Defender rules are no longer all `drifted` right after a clean deploy**.
- **`opentide drift fix --to repository` writes an Elastic rule's severity and risk score back**.
- **Elastic: a rule with a notify action is no longer `drifted` right after its deploy, and a deploy no longer rewrites it every run**.
- **`opentide drift` no longer reports a Graylog aggregation rule as drifted right after its deploy.**
- **Splunk: a rule that stops setting `trigger.throttling` can be deployed and drift-fixed again**.
- **`opentide drift`: a failed read says the HTTP status, on every platform** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **`opentide drift` and `drift fix` report small things the way the tenant and the deploy state have them.**
- **Drift: a `404` from Sentinel or Datadog is no longer a rule that is gone unless it says so**.
- **`drift fix --to repository`: the `no_reverse_mapping` reason says what it means.**
- **`opentide drift fix --to repository` leaves a block scalar alone when its text is unchanged apart from trailing line breaks** ([#3477](https://github.com/opentidehq/opentide/issues/3477))
- **A rule created just before its tenant fails is recorded, so the next deploy updates it instead of creating a duplicate** ([#3484](https://github.com/opentidehq/opentide/issues/3484))
- **`opentide deploy`'s outcome line no longer counts Sysdig's Falco macros and lists as rules** ([#3554](https://github.com/opentidehq/opentide/issues/3554))
- **`opentide drift` no longer passes as `skipped` when `sysdig.toml`'s Falco entries or a tenant's `.opentide/states/sysdig-falco/` state file cannot be planned** ([#3555](https://github.com/opentidehq/opentide/issues/3555))
- **A Lucene regexp with an intersection too large to check returns about three times sooner** ([#3565](https://github.com/opentidehq/opentide/issues/3565))
- **Defender: removing `alert.recommendation` now clears it on the tenant** ([#3573](https://github.com/opentidehq/opentide/issues/3573))
- **A HarfangLab YARA file is created, updated and deleted under the rule's UUID** ([#3574](https://github.com/opentidehq/opentide/issues/3574))
- **Elastic deploy clears actions, response actions, the Timeline and exception lists a block no longer sends** ([#3575](https://github.com/opentidehq/opentide/issues/3575))
- **A CrowdStrike redeploy clears a tactic or technique removed from the rule** ([#3576](https://github.com/opentidehq/opentide/issues/3576))
- **`opentide deploy` re-enables a Splunk saved search disabled by hand** ([#3577](https://github.com/opentidehq/opentide/issues/3577))
- **CrowdStrike: a deploy sends nothing for a bound rule the tenant already holds as the update would write it** ([#3580](https://github.com/opentidehq/opentide/issues/3580))
- **`opentide drift --platform` and `opentide drift fix --platform` repeat** ([#3591](https://github.com/opentidehq/opentide/issues/3591))
- **SentinelOne: a rule's cool-off is sent as `coolOffSettings`, the member SentinelOne's API names** ([#3599](https://github.com/opentidehq/opentide/issues/3599))
- **Elastic's unchanged check compares the keys a block omits, and `required_fields[].ecs` is Kibana's** ([#3600](https://github.com/opentidehq/opentide/issues/3600))
- **A Lucene one-sided range followed by more than one space or a line break gets the whole warning and its fix** ([#3604](https://github.com/opentidehq/opentide/issues/3604))
- **A Splunk saved search the tenant holds as defined is no longer rewritten on every deploy in `current` scheduling** ([#3606](https://github.com/opentidehq/opentide/issues/3606))
- **Splunk: a parameter an enabled action inherits is the tenant's own default, not Splunk's stock one** ([#3610](https://github.com/opentidehq/opentide/issues/3610))
- **Splunk: a text setting Splunk stores as `1` or `0` is no longer reported as drift** ([#3610](https://github.com/opentidehq/opentide/issues/3610))
- **A Splunk setting removed from the block is now cleared on the tenant** ([#3610](https://github.com/opentidehq/opentide/issues/3610))
- **Splunk: a setting removed from a block is now removed from the tenant, and drift reports it first** ([#3610](https://github.com/opentidehq/opentide/issues/3610))
- **`opentide backtest` found no cached measurement, ever** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest` rates a rule over the days its data covers, not the window it asked for** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic backtest: a window longer than the data is clipped to where the data starts** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic: an EQL rule's replay was refused by every cluster** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic backtest: a run at exactly the per-run cap is complete unless Kibana warned** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic: a Lucene rule's replay was refused by every cluster** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic backtest: a `[tenants.backtest]` credential is tried on the rule preview, and a refused preview falls back to a replay** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Elastic's replay reads a run's end instant, as Kibana does** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **A credential Elastic does not accept is no longer read as an unknown data start in `opentide backtest`** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **The `opentide backtest` summary line counts only results that were measured** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest --plan` shows a cron schedule's expression and zone** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **A backtest says when it could not read the tenant's retention** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`--samples` says why a throttled rule has no grouping keys** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **Backtest docs and SDK: `--plan`'s fields, where `compiled` comes from, and a path given as text** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest` applies a Graylog aggregation's `count()` condition** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest` measures a Graylog filter rule** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest` says which Graylog stream a credential may not read** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **The Splunk role a backtest needs is documented** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **A Splunk `Real Time` rule no longer backtests at 0 alerts** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **A Splunk rule with no `trigger.type` is backtested as one notable per run** ([#3632](https://github.com/opentidehq/opentide/issues/3632))
- **`opentide backtest` measures a Google SecOps (YARA-L) rule** ([#3647](https://github.com/opentidehq/opentide/issues/3647))
- **`opentide backtest` reports a schedule it has no model for as `unsupported`** ([#3647](https://github.com/opentidehq/opentide/issues/3647))
- **`opentide setup ci`: a tenant that accepts both `PREVIEW` and `RELEASE` no longer races its own deploy jobs on GitLab, and GitHub and Azure warn** ([#3680](https://github.com/opentidehq/opentide/issues/3680))
- **Carbon Black Cloud: a report the watchlist refuses is no longer left behind and created again.** ([#3682](https://github.com/opentidehq/opentide/issues/3682))
- **The command line reads a parent instance's configuration** ([#3683](https://github.com/opentidehq/opentide/issues/3683))
- **A backtest window that ends a fraction of a second past a midnight no longer loses its last day** ([#3704](https://github.com/opentidehq/opentide/issues/3704))
- **A manual drift run refuses an upper-case platform name on a macOS runner too** ([#3733](https://github.com/opentidehq/opentide/issues/3733))
- **`opentide backtest --changed` reports the tenants a change stops a rule running on** ([#3765](https://github.com/opentidehq/opentide/issues/3765))
- **A Graylog tenant's `streams` written as one string is read as that stream** ([#3782](https://github.com/opentidehq/opentide/issues/3782))
- **A Lucene regexp too large to check against Elasticsearch 9.x returns sooner** ([#3797](https://github.com/opentidehq/opentide/issues/3797))
- **`opentide backtest` skips a rule whose whole output a budget does not count** ([#3809](https://github.com/opentidehq/opentide/issues/3809))
- **A Graylog `alert: false` aggregation is `skipped` whatever its condition says** ([#3809](https://github.com/opentidehq/opentide/issues/3809))
- **`opentide backtest` counts a Graylog filter rule's bins a day at a time** ([#3811](https://github.com/opentidehq/opentide/issues/3811))
- **`opentide backtest` clips a Graylog rule's window to where its streams' data starts** ([#3818](https://github.com/opentidehq/opentide/issues/3818))
- **A Graylog start-of-data search that cannot answer is noted `retention_unknown`** ([#3818](https://github.com/opentidehq/opentide/issues/3818))
- **A Graylog rule that reads an old stream and a young one is clipped to the young one** ([#3818](https://github.com/opentidehq/opentide/issues/3818))
- **`opentide backtest` no longer treats a cut read under a `<`, `<=`, `==` or `!=` trigger as a lower bound** ([#3825](https://github.com/opentidehq/opentide/issues/3825))
- **Elastic backtest: an EQL or ES|QL rule is replayed over the whole window, not sampled** ([#3836](https://github.com/opentidehq/opentide/issues/3836))
- **CrowdStrike and SentinelOne: a `REMOVED` rule the tenant no longer holds is `skipped`, not a failure on every run** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **`drift` on CrowdStrike: a rule updated since its create, and a rule CrowdStrike reports deleted, are read right** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **SentinelOne: a rule the console only disabled is no longer forgotten as deleted** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Carbon Black Cloud, Datadog, Bitdefender and Exabeam: a `REMOVED` rule the tenant no longer holds is `skipped`, not a delete** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **`deploy --prune`: a retirement the tenant no longer holds is `skipped`, and a route's `404` no longer passes for one** ([#3910](https://github.com/opentidehq/opentide/issues/3910))
- **Datadog: a rule deleted by a `DELETE` a gateway answered is reported deleted, not already gone** ([#3911](https://github.com/opentidehq/opentide/issues/3911))
- **Sentinel and Graylog: a `REMOVED` rule the tenant no longer holds is `skipped`, not a delete** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Google SecOps: a `REMOVED` rule the instance no longer holds is `skipped`, not a delete** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Splunk: a missing saved search is only Splunk's own "no such saved search"; a `404` from a wrong app or path is an error** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Sysdig and Google SecOps: a `REMOVED` rule the tenant no longer holds is `skipped` only once the tenant confirms it gone, and Sysdig writes nothing for it** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Datadog and Exabeam: a `404` to a rule's delete or disable is taken for a gone rule only once the tenant's rule list confirms it** ([#3849](https://github.com/opentidehq/opentide/issues/3849))
- **Splunk's dry run plans the DELETE of a rule to delete** ([#3861](https://github.com/opentidehq/opentide/issues/3861))
- **A refused native Elastic backtest now says which request was refused and why** ([#3877](https://github.com/opentidehq/opentide/issues/3877))
- **Elastic backtests fall back to the replay when the credential cannot read Kibana's preview indices** ([#3877](https://github.com/opentidehq/opentide/issues/3877))
- **`opentide backtest` replays a Splunk search on an index whose name is a number** ([#3879](https://github.com/opentidehq/opentide/issues/3879))
- **Setup errors name `azure_client_secret` again** ([#3901](https://github.com/opentidehq/opentide/issues/3901))
- **`opentide deploy --dry-run` agrees with the run on a broken `sysdig.toml`** ([#3915](https://github.com/opentidehq/opentide/issues/3915))
- **`opentide backtest`: a daily or weekly recurrence could lose a run at the end of the window in a zone more than 14 hours from UTC** ([#3936](https://github.com/opentidehq/opentide/issues/3936))
- **A very complex Lucene regexp is now refused as "cannot be checked" sooner** ([#3952](https://github.com/opentidehq/opentide/issues/3952))
- **`opentide drift` no longer reports every rule deployed to Graylog 6.3 as drifted** ([#3994](https://github.com/opentidehq/opentide/issues/3994))
- **`opentide drift` and `opentide deploy` read two Elastic members the way Kibana holds them**.
- **`opentide validate query --live` refuses a Lucene query Elasticsearch cannot parse on Elastic** ([#4011](https://github.com/opentidehq/opentide/issues/4011))
- **`opentide validate` and `validate query` warn of a Splunk macro the workspace does not define** ([#4013](https://github.com/opentidehq/opentide/issues/4013))
- **Splunk: a refused token or role in `validate query --live` is `authentication_failed`** ([#4014](https://github.com/opentidehq/opentide/issues/4014))
- **`opentide backtest` of a Splunk rule that calls a macro works on Splunk 10.6** ([#4015](https://github.com/opentidehq/opentide/issues/4015))
- **Graylog: `opentide drift` no longer reports a fresh rule as drifted**.
- **Graylog: a token with only the documented permissions deploys** ([#4018](https://github.com/opentidehq/opentide/issues/4018))
- **Graylog: deploy refuses a notification Graylog does not hold** ([#4019](https://github.com/opentidehq/opentide/issues/4019))
- **`opentide backtest` reaches a Graylog 6.3** ([#4020](https://github.com/opentidehq/opentide/issues/4020))
- **Graylog: deploy never updates a definition outside the default scope** ([#4021](https://github.com/opentidehq/opentide/issues/4021))
- **`opentide explain graylog_regex_quote` shows an example that validates** ([#4022](https://github.com/opentidehq/opentide/issues/4022))
- **Two `opentide deploy` runs of one workspace no longer create the same rules twice** ([#4023](https://github.com/opentidehq/opentide/issues/4023))
- **`deploy migrate-state` keeps the ids of every platform that keeps ids** ([#4024](https://github.com/opentidehq/opentide/issues/4024))
- **A request that is safe to send twice is sent again when a proxy closes the connection it was reusing** ([#4025](https://github.com/opentidehq/opentide/issues/4025))
- **ESCU searches that call `drop_dm_object_name("…")` or `IN` with a macro no longer fail `opentide validate`** ([#4026](https://github.com/opentidehq/opentide/issues/4026))
- **`splunk_macro_managed` says why a macro an app ships is not deleted** ([#4028](https://github.com/opentidehq/opentide/issues/4028))
- **More ESCU detection searches pass `opentide validate`** ([#4030](https://github.com/opentidehq/opentide/issues/4030))
- **The last ESCU detection searches that Splunk parses now pass `opentide validate`** ([#4030](https://github.com/opentidehq/opentide/issues/4030))
- **`opentide drift` says which differences `drift fix --to repository` can write back** ([#4031](https://github.com/opentidehq/opentide/issues/4031))
- **`splunk_macro_in_use` names each caller once** ([#4032](https://github.com/opentidehq/opentide/issues/4032))
- **The editor names the signal owner `validate` names in the malformed cases `validate` reports** ([#4072](https://github.com/opentidehq/opentide/issues/4072))
- **`threat.chaining` relations are written `<stage>::<relation>`, and `preceeds` was a misspelling of `precedes`** ([#4073](https://github.com/opentidehq/opentide/issues/4073))
- **`ssl = false` connects to a server whose certificate is X.509 version 1, such as Splunk 9.4's default one**.

**Security**

- **The MCP server no longer answers with a credential it holds** ([#3707](https://github.com/opentidehq/opentide/issues/3707))
- **A secret with a control character is masked inside JSON text too** ([#3901](https://github.com/opentidehq/opentide/issues/3901))

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#140--2026-12-19) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.4.0/)
- [crates.io](https://crates.io/crates/opentide/1.4.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.4.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.4.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.3.1 — 12 December 2026

Sysdig's Falco macros and lists move into `platforms/sysdig.toml`.

**Install**

```bash
pip install opentide==1.3.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you have `.opentide/configurations/platforms/sysdig-falco.toml`, move its `[[macros]]` and `[[lists]]` tables, unchanged, to the end of `.opentide/configurations/platforms/sysdig.toml`, then delete `sysdig-falco.toml`.

**Breaking**

- **Falco macros and lists for Sysdig live in `platforms/sysdig.toml`**, as top-level `[[macros]]` and `[[lists]]` beside its `[[tenants]]`, with the same keys and checks. 1.3.0 put them in a separate `platforms/sysdig-falco.toml`, which is no longer read: while it stands, `validate`, the editor and `deploy` report `sysdig_falco_file_moved`, and deploy sends nothing for Sysdig. The state in `.opentide/states/sysdig-falco/` is unchanged ([#3560](https://github.com/opentidehq/opentide/issues/3560)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#131--2026-12-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.3.1/)
- [crates.io](https://crates.io/crates/opentide/1.3.1)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.3.1)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.3.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.3.0 — 12 December 2026

Complete Datadog support, better Defender, Sentinel and Sysdig deploys, and formal verification of the core.

**Install**

```bash
pip install opentide==1.3.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If a platform file has a `[[modifiers]]` entry, run `opentide validate` and rewrite each `modifications` table it reports, as the message says ([Modifiers](https://opentide.org/docs/usage/configuration/#modifiers)). Until then, `opentide deploy` refuses to run. A Splunk file also moves its `savedsearches.conf` keys under `advanced`, `default = true` to `fill`, and `allowed_actions` to `actions.allowed`.
2. If you deploy to Sysdig, run `opentide validate --fix`: it rewrites `source: aws_cloudtrail` to `awscloudtrail`, the name Sysdig runs. Fix each `falco_unknown_field` and `falco_modifier_unsupported` it then reports.
3. If a Sysdig block names its `policies`, replace each name with the policy's id (`policies: [101]  # opentide managed detections`) and set its `schema` to `platform::sysdig::1.1`.
4. If a Sysdig tenant in `.opentide/configurations/platforms/sysdig.toml` lists `policies = ["Name"]`, list each policy by id instead, in a `[[tenants.setup.policies]]` table with `id` and `name`. Sysdig Secure shows a policy's id in its URL.
5. If `.opentide/states/deployment/` holds a Sysdig binding written as a bare id (`"eu3": "20482"`), write it as an object: `"eu3": {"id": "20482", "name": "<rule name>", "policies": [103]}`.
6. If a `lint.toml`, a suppression or a SARIF baseline names `sysdig_source`, rename it to `sysdig_source_unknown`. If a script reads a Sysdig deploy's `failure.code`, read `sysdig_tenant_unauthorized` and `sysdig_tenant_unreachable` where it read `tenant_refused`, `tenant_unreachable` or `tenant_timeout`.
7. If you deploy to Microsoft Defender, run `opentide validate` and split each entity mapping it reports as `microsoft_defender_entity_identifier` into mappings of at most four fields.
8. If `opentide validate` reports a KQL name with "KQL names are case-sensitive", write it as the message suggests: Kusto rejects it as it stands.
9. If you deploy to Datadog, remove `detection.window` from each `anomaly` rule (or write `30m`), and fix each `datadog_full_text_in_rule`, `datadog_unescaped_colon` and `datadog_comparison_without_colon` that `opentide validate` reports.
10. If your editor theme or `semanticTokenScopes` keys on the Tide grammar's scopes, key on the YAML scopes instead: `entity.name.tag.yaml.tide` for a key, `string.unquoted.plain.out.yaml.tide` for a value.
11. If you pass Sysdig `policies` to an SDK's `deploy`, pass policy ids.
12. If you use the Rust SDK, follow the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#130--2026-12-12)'s Upgrade steps for it: `jiff = "1"`, the new Datadog fields and variants, and a wildcard arm for `ConnectorError`.

**Breaking**

- **`[[modifiers]]` edit a block through typed tables.** `set`, `fill`, `prefix`, `suffix` and `unset` replace `modifications` and its `prefix::`, `suffix::` and `NONE` markers. `validate` reports the old form as `modifier_legacy_syntax`, and `deploy` refuses to run until it is rewritten ([#2672](https://github.com/opentidehq/opentide/issues/2672)).
- **Sysdig blocks name their policies by id**, under `platform::sysdig::1.1`. A policy name is refused with `sysdig_policy_id`. Policy names are unique only per type, so deploy could join the wrong one ([#3447](https://github.com/opentidehq/opentide/issues/3447)).
- **A Sysdig tenant lists its policies by id.** `[[tenants.setup.policies]]` takes an `id` and labels; the 1.2 list of names is refused with `sysdig_tenant_policies` ([#3447](https://github.com/opentidehq/opentide/issues/3447), [#3459](https://github.com/opentidehq/opentide/issues/3459)).
- **A Sysdig binding in deployment state is an object** with the rule's id, name and policies. A bare id fails `validate` and `deploy` with `deployment_state_shape` ([#3448](https://github.com/opentidehq/opentide/issues/3448)).
- **`validate` refuses a Sysdig source or field Sysdig does not run.** `aws_cloudtrail` is `sysdig_source_unknown`, an unknown field `falco_unknown_field`, and `anyof`, `allof` and `oneof` `falco_modifier_unsupported` ([#3446](https://github.com/opentidehq/opentide/issues/3446), [#3454](https://github.com/opentidehq/opentide/issues/3454)).
- **`validate` refuses KQL names written in the wrong case**, such as `| WHERE` or `ToLower(…)`, which Kusto rejects ([#3405](https://github.com/opentidehq/opentide/issues/3405)).
- **Datadog query forms Datadog refuses are errors**: `*:term` in a rule, an unescaped `:` in a value, and an open range bound in a search ([#3412](https://github.com/opentidehq/opentide/issues/3412), [#3418](https://github.com/opentidehq/opentide/issues/3418)).
- **The Tide grammar's scopes are those of a YAML file**, so a theme that keyed on the 1.0 scopes no longer matches ([#1809](https://github.com/opentidehq/opentide/issues/1809)).
- **The Rust SDK moves to jiff 1 and grows Datadog and connector types.** `connectors::Timestamp` is jiff 1's, the Datadog block's structs gain fields, and `ConnectorError` gains `Inconclusive` ([#3356](https://github.com/opentidehq/opentide/issues/3356), [#3414](https://github.com/opentidehq/opentide/issues/3414), [#3425](https://github.com/opentidehq/opentide/issues/3425)).

**Added**

- **Sysdig deploys your Falco macros and lists.** Write them in `.opentide/configurations/platforms/sysdig-falco.toml`; `deploy` creates, updates and deletes them on each tenant, before and after the rules that use them ([#3457](https://github.com/opentidehq/opentide/issues/3457), [#3493](https://github.com/opentidehq/opentide/issues/3493)).
- **`opentide sync sysdig` saves each tenant's policies, macros, lists and rules** under `.opentide/catalogs/sysdig/`. `validate`, the editor and MCP then check rules against them ([#3452](https://github.com/opentidehq/opentide/issues/3452)).
- **The editor completes and checks Sysdig policies, macros and lists** against the synced tenants, with hover and stale-name hints ([#3453](https://github.com/opentidehq/opentide/issues/3453), [#3493](https://github.com/opentidehq/opentide/issues/3493)).
- **Datadog blocks take every rule form Datadog creates**: third-party, sequence and scheduled rules, calculated fields, and queries over other rules' signals ([#3414](https://github.com/opentidehq/opentide/issues/3414)).
- **`validate query --live` checks Datadog searches and hunts on Logs Search** ([#3416](https://github.com/opentidehq/opentide/issues/3416)).
- **`opentide lint --file` takes query files**, such as a `.datadog` search ([#3416](https://github.com/opentidehq/opentide/issues/3416)).
- **`opentide query --from` and `--to` take relative times**, such as `now-7d` ([#3416](https://github.com/opentidehq/opentide/issues/3416)).
- **Warnings on Datadog queries that Datadog accepts but never matches**: durations, CIDR blocks and regular expressions written as values ([#3417](https://github.com/opentidehq/opentide/issues/3417)).
- **`deploy --dry-run` reads each Microsoft Defender rule from the tenant** when credentials are set, and says `create`, `update` or `unchanged` ([#3437](https://github.com/opentidehq/opentide/issues/3437)).
- **A deploy's rows show the vendor id they recorded**, and `OPENTIDE_PROGRESS=json` adds a `rule` event per row ([#3455](https://github.com/opentidehq/opentide/issues/3455)).

**Changed**

- **Microsoft Defender limits Graph enforces are errors**: more than four fields in an entity mapping, 20 custom details, three title columns, or a 30-day lookback. `microsoft_defender_xdr_schedule` is retired ([#3500](https://github.com/opentidehq/opentide/issues/3500)).
- **`opentide deploy` skips a Microsoft Defender rule the tenant already holds**, and reads `unchanged` ([#3404](https://github.com/opentidehq/opentide/issues/3404)).
- **Datadog deploys four rules at a time** and says what each update changed ([#3415](https://github.com/opentidehq/opentide/issues/3415)).
- **`deploy`'s summary reads `Applied N rules`**, and log lines name the tenant ([#3415](https://github.com/opentidehq/opentide/issues/3415)).
- **Clearer messages for configuration TOML that does not parse** ([#3235](https://github.com/opentidehq/opentide/pull/3235)).

**Fixed**

- **Sysdig deploys keep policies in step**, replace a renamed rule, and check the tenant before they write ([#3448](https://github.com/opentidehq/opentide/issues/3448), [#3449](https://github.com/opentidehq/opentide/issues/3449), [#3450](https://github.com/opentidehq/opentide/issues/3450), [#3451](https://github.com/opentidehq/opentide/issues/3451)).
- **Sysdig `syscall` rules are checked as the Sysdig agent runs them**: 316 of Sysdig's own 354 rules failed `validate` before, none do now ([#3454](https://github.com/opentidehq/opentide/issues/3454)).
- **Datadog `new_value` rules deploy, and `anomaly` rules stop updating on every deploy** ([#3408](https://github.com/opentidehq/opentide/issues/3408), [#3409](https://github.com/opentidehq/opentide/issues/3409)).
- **`validate` reads KQL as Kusto does**: operator options, `take_any` columns, `typeof(…)` names and reals such as `1.` ([#3379](https://github.com/opentidehq/opentide/issues/3379), [#3439](https://github.com/opentidehq/opentide/issues/3439), [#3441](https://github.com/opentidehq/opentide/issues/3441), [#3464](https://github.com/opentidehq/opentide/issues/3464)).
- **`validate query --live` no longer reports a server error or a rate limit as a rejected query** ([#3425](https://github.com/opentidehq/opentide/issues/3425)).
- **A failed run never exits 0**, and its `--json` document always has an `error` ([#2633](https://github.com/opentidehq/opentide/issues/2633)).
- **The editor and `validate` no longer stall** on dozens of pathological ES|QL, SPL, KQL, EQL, Lucene and YARA inputs ([#2639](https://github.com/opentidehq/opentide/issues/2639), [#2737](https://github.com/opentidehq/opentide/issues/2737), [#2896](https://github.com/opentidehq/opentide/issues/2896), [#2948](https://github.com/opentidehq/opentide/issues/2948)).
- **Generated documentation no longer passes a rule's text through as HTML or Markdown** ([#2800](https://github.com/opentidehq/opentide/issues/2800), [#2820](https://github.com/opentidehq/opentide/issues/2820)).
- **A name or id of `..` no longer sends a tenant call to another path** ([#2602](https://github.com/opentidehq/opentide/issues/2602), [#2662](https://github.com/opentidehq/opentide/issues/2662)).

**Security**

- **Credentials no longer appear in debug output or error messages**: Datadog keys a tenant echoes, transport debug prints, proxy URLs, refreshed tokens and mistyped commands ([#2793](https://github.com/opentidehq/opentide/issues/2793), [#2832](https://github.com/opentidehq/opentide/issues/2832), [#2847](https://github.com/opentidehq/opentide/issues/2847), [#2933](https://github.com/opentidehq/opentide/issues/2933), [#2996](https://github.com/opentidehq/opentide/issues/2996)). Upgrade promptly if you share CI logs.
- **serde_json 1.0.157**, past RUSTSEC-2026-0649 and RUSTSEC-2026-0650 ([#3090](https://github.com/opentidehq/opentide/issues/3090)).

1.3.0 is the first release checked three new ways. Verus proves the offsets, bounds and decoders of 26 crates for every input, 33 fuzz targets run every night, and each night's new code is mutation-tested. Of the 179 issues this release fixes, 51 were found while writing the proofs, 37 by the fuzzer and one by mutation testing. Mutation testing mostly made the tests stronger: each of about 1,300 surviving mutants was killed by a new test or shown to be harmless.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#130--2026-12-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.3.0/)
- [crates.io](https://crates.io/crates/opentide/1.3.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.3.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.3.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.2.0 — 3 December 2026

Datadog Cloud SIEM support: deploy rules to Datadog, the fourteenth platform. `validate` and `deploy` catch more rules a platform would refuse.

**Install**

```bash
pip install opentide==1.2.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you run opentide on Python 3.10, install it on Python 3.11 or later: `uv tool install --python 3.12 opentide`. Write a pipeline `opentide setup ci` made for 3.10 again with `--python-version 3.12`.
2. Run `opentide doctor` and fix each key its `configuration` check names. A key of the wrong type in `deployment.toml` or a `platforms/*.toml`, such as a tenant without a `name`, now stops `deploy`.
3. If you deploy to Microsoft Sentinel, run `opentide validate` and fix each `sentinel_frequency`, `sentinel_lookback`, `kql_rule_search_star`, `kql_rule_union_star` and `kql_rule_too_long` it reports.
4. If you deploy HarfangLab Sigma rules, fix each `harfanglab_sigma_condition` that `opentide validate` reports, then check each `harfanglab_sigma_modifier` warning.
5. If you deploy to Sentinel, Graylog, Exabeam, Sysdig or Google SecOps, fix each `schema_validation` finding `opentide validate` reports on those blocks: `deploy` now refuses them.
6. If CI runs `opentide lint --strict` on Microsoft Defender rules, fix the four new Defender warnings, or set each to `"info"` under `[queries.codes]` in `.opentide/configurations/lint.toml`: `microsoft_defender_custom_details_limit`, `microsoft_defender_placeholder_limit`, `microsoft_defender_nrt_query` and `microsoft_defender_xdr_schedule`.
7. If a deploy changes more than 50 rules on one tenant, check the diff, then pass `opentide deploy --allow-bulk`, or raise `max_changed_rules` under `[deployment]` in `deployment.toml`.
8. If CI runs `opentide generate docs --changed` in a shallow clone, check out the full history (`fetch-depth: 0` on GitHub Actions).
9. If you run `opentide deploy replay-state @{push}`, name the remote branch instead: `opentide deploy replay-state origin/<branch>`.
10. If you track opentide's SARIF or GitLab Code Quality reports, dismiss or accept the schema findings once: their fingerprints change one last time.
11. If a script matches a schema finding's `message`, match its `code` and `field_path` instead.
12. If you use the Python SDK, read `Model.__tide_fields__` where you read `model_fields`, and call `model_validate(values)` where you called `model_construct(**values)`.
13. If you use the Rust SDK, follow the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#120--2026-12-03)'s Upgrade step for it: wildcard arms on `LanguageId`, `RuleConfigurations::default()`, `SchemaError::new`, no `python` feature.

**Breaking**

- **opentide needs Python 3.11 or later.** Python 3.10 reached its end of life in October 2026. pip and uv on Python 3.10 keep installing 1.1.0.
- **`validate` refuses Sentinel rules Sentinel refuses.** A schedule outside 5 minutes to 14 days, a lookback shorter than the frequency, `search *`, `union *` and queries over 10,000 characters are errors ([#1915](https://github.com/opentidehq/opentide/issues/1915), [#1916](https://github.com/opentidehq/opentide/issues/1916)).
- **`validate` refuses a HarfangLab Sigma condition naming an undefined selection**, as `harfanglab_sigma_condition`, with the nearest defined name ([#1703](https://github.com/opentidehq/opentide/issues/1703)).
- **`deploy` refuses a platform block whose shape `validate` refuses.** A Sentinel, Graylog, Exabeam, Sysdig or Google SecOps block with a missing field, an unknown key or a wrong type fails with `compile_failed` instead of deploying ([#1951](https://github.com/opentidehq/opentide/issues/1951)).
- **`deploy` stops at more than 50 rules on one tenant**, with `deploy_bulk_refused`. Go on with `--allow-bulk`, or set `max_changed_rules` ([#740](https://github.com/opentidehq/opentide/issues/740)).
- **A configuration key of the wrong type stops the run.** `deploy`, `generate docs`, `new` and `opentide query` name the file and the key ([#2494](https://github.com/opentidehq/opentide/issues/2494)).
- **Schema errors are worded by opentide**: `missing required field` for `Field required`, `unknown field` for `Extra inputs are not permitted`. Codes and field paths are unchanged; SARIF and Code Quality fingerprints change once ([#2486](https://github.com/opentidehq/opentide/issues/2486)).
- **`deploy replay-state` refuses `@{push}`.** It reads the repository without the `git` program; the other revisions git reads still work ([#1955](https://github.com/opentidehq/opentide/issues/1955)).
- **The deprecated Pydantic methods of `opentide.models` are removed**: `model_fields`, `model_construct`, `model_rebuild` and `model_post_init` ([#2486](https://github.com/opentidehq/opentide/issues/2486)).
- **The Rust SDK's types are open for growth.** `LanguageId`, `RuleConfigurations` and `SchemaError` are `#[non_exhaustive]`, the `python` and `stubs` features and `Platform::sharer()` are gone, and a deploy's configuration is typed ([#1911](https://github.com/opentidehq/opentide/issues/1911), [#2038](https://github.com/opentidehq/opentide/issues/2038), [#2494](https://github.com/opentidehq/opentide/issues/2494), [#2498](https://github.com/opentidehq/opentide/issues/2498)).

**Added**

- **Datadog Cloud SIEM support.** Deploy threshold, new value, anomaly and impossible travel rules from a `configurations.datadog` block. `validate`, `validate query --live`, `opentide query`, the editor and MCP all know Datadog's search syntax ([#1920](https://github.com/opentidehq/opentide/issues/1920)).
- **`deploy --dry-run` shows what each tenant receives**, under `bodies`, so tenants with different exclusions or modifiers can be compared ([#2095](https://github.com/opentidehq/opentide/issues/2095)).
- **MCP `graph` answers "where are we blind?"**: threats without an objective, without a rule, or without a rule in production, in one call ([#1045](https://github.com/opentidehq/opentide/pull/1045)).
- **Check a query on its own as a rule's**, with `opentide validate query --position rule --platform …` ([#1993](https://github.com/opentidehq/opentide/issues/1993)).
- **Sentinel and Microsoft Defender sign in with OpenID Connect**, with no client secret: set `auth = "oidc"` on a tenant ([#2420](https://github.com/opentidehq/opentide/issues/2420)).
- **Defender rules are checked against Microsoft's documented limits**: custom details, alert placeholders, NRT queries and the fixed Defender XDR schedules ([#1890](https://github.com/opentidehq/opentide/issues/1890)).
- **HarfangLab Sigma modifiers are checked**: a misspelt `contians` is a warning ([#1703](https://github.com/opentidehq/opentide/issues/1703)).
- **Defender's advanced hunting functions are known**: `FileProfile`, `DeviceFromIP`, `SeenBy` and `AssignedIPAddresses` get hover and completion ([#1914](https://github.com/opentidehq/opentide/issues/1914)).
- **`opentide setup mcp --claude-desktop` adds opentide to Claude Desktop** ([#1036](https://github.com/opentidehq/opentide/issues/1036)).
- **Generated CI records deployments.** GitHub and Azure deploy jobs run in `staging` and `production` environments, Azure write-backs can push with `OPENTIDE_PUSH_URL`, and `doctor` checks GitLab's production resource group ([#2297](https://github.com/opentidehq/opentide/issues/2297), [#2298](https://github.com/opentidehq/opentide/issues/2298), [#2300](https://github.com/opentidehq/opentide/issues/2300)).
- **Python 3.15 is supported.**

**Changed**

- **The editor keeps up with large workspaces.** A keystroke no longer rebuilds the workspace index, re-runs every open object's queries or rehashes every path ([#2122](https://github.com/opentidehq/opentide/issues/2122), [#1943](https://github.com/opentidehq/opentide/issues/1943), [#2002](https://github.com/opentidehq/opentide/issues/2002)).
- **`validate`, `lint` and the language server use less memory and run faster** on large workspaces ([#1595](https://github.com/opentidehq/opentide/issues/1595)).
- **`deploy` and `validate query --live` work on up to four tenants of a platform at once** ([#1940](https://github.com/opentidehq/opentide/issues/1940), [#1941](https://github.com/opentidehq/opentide/issues/1941)).
- **`setup hooks`, `setup ci`, `new`, `generate inflight` and the home screen no longer need the `git` program** ([#1955](https://github.com/opentidehq/opentide/issues/1955)).
- **`opentide deploy` reports every platform's rule outcome the same way** ([#2514](https://github.com/opentidehq/opentide/issues/2514)).

**Fixed**

- **The editor follows links, nested files and changes made while it starts**, with or without a file watcher ([#1777](https://github.com/opentidehq/opentide/issues/1777), [#2315](https://github.com/opentidehq/opentide/issues/2315), [#2320](https://github.com/opentidehq/opentide/issues/2320), [#2565](https://github.com/opentidehq/opentide/issues/2565)).
- **The editor no longer stalls** on an unterminated Falco or ES|QL string, a long run of SPL macros, or unclosed YARA-L strings ([#2377](https://github.com/opentidehq/opentide/issues/2377), [#2381](https://github.com/opentidehq/opentide/issues/2381), [#2384](https://github.com/opentidehq/opentide/issues/2384), [#2388](https://github.com/opentidehq/opentide/issues/2388)).
- **Removing a key from a Microsoft Defender rule puts the tenant back to the default** ([#1891](https://github.com/opentidehq/opentide/issues/1891)).
- **`deploy --dry-run` applies tenant-scoped `[[modifiers]]`, exclusions and tags on every platform** ([#1952](https://github.com/opentidehq/opentide/issues/1952), [#2081](https://github.com/opentidehq/opentide/issues/2081)).
- **A tenant with `strategies = "PREVIEW"` takes only that strategy** ([#2517](https://github.com/opentidehq/opentide/issues/2517)).
- **`deploy` names the field a platform block gets wrong**, and refuses a platform it does not know ([#1951](https://github.com/opentidehq/opentide/issues/1951), [#1948](https://github.com/opentidehq/opentide/issues/1948)).
- **A tenant's answer is capped at 64 MiB and can no longer hold a request forever**, and credentials no longer appear in a debug print ([#1936](https://github.com/opentidehq/opentide/issues/1936), [#1933](https://github.com/opentidehq/opentide/issues/1933)).
- **KQL accepts nine forms Kusto accepts, and flags more it refuses** ([#1650](https://github.com/opentidehq/opentide/issues/1650)).
- **VS Code suggests the opentide extension again, and serves its snippets in rules, threats and objectives** ([#2567](https://github.com/opentidehq/opentide/issues/2567), [#2569](https://github.com/opentidehq/opentide/issues/2569)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#120--2026-12-03) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.2.0/)
- [crates.io](https://crates.io/crates/opentide/1.2.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.2.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.2.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.1.0 — 26 November 2026

Microsoft Defender deploys work for every rule, and `validate` catches Defender blocks that would fail at deploy. Its breaking changes correct 1.0.0 defects.

**Install**

```bash
pip install opentide==1.1.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you deploy to Microsoft Defender, delete in the Defender portal the custom detections earlier releases created, or rename both their name and their alert title, before the next deploy. Graph refuses a new rule while another holds either, even a disabled one.
2. If you deploy to Microsoft Defender, run `opentide validate`. Add `key` (the `RegistryKey` column, returned by the query) to each `registry_values` mapping it reports as `microsoft_defender_entity_identifier`.
3. For each `microsoft_defender_column_not_in_output` or `microsoft_defender_required_columns` it reports, correct the column the block names, or add it to the query's final `project`.
4. Run `opentide lint --verbose --check queries` and end each query it reports as `microsoft_defender_unprojected_output` with the `| project` it suggests.
5. If your CI runs `opentide lint --strict` (the pipeline `opentide setup ci` generates does), fix each `microsoft_defender_impacted_asset_identifier` and `microsoft_defender_column_type` it reports: `validate --strict` passes them, `lint --strict` fails on any warning. To keep the previous result instead, make them notes under `[queries.codes]` in `.opentide/configurations/lint.toml` (`microsoft_defender_column_type = "info"`).

**Breaking**

- **Microsoft Defender rules are deployed as `opentide-<uuid>`.** Graph refuses an id that begins with a digit, so most rules failed with HTTP 400. Rules 1.0.0 deployed are not touched; one that blocks a create fails it with `microsoft_defender_rule_conflict` ([#1886](https://github.com/opentidehq/opentide/issues/1886)).
- **`validate` refuses a Defender registry value without its `key`.** Graph refused such a rule at deploy; it is now the error `microsoft_defender_entity_identifier` ([#1884](https://github.com/opentidehq/opentide/issues/1884)).
- **`validate` fails a Defender block whose columns its query does not return.** `microsoft_defender_column_not_in_output` names a column the block maps that the query lacks, and `microsoft_defender_required_columns` a column a custom detection needs ([#1885](https://github.com/opentidehq/opentide/issues/1885)).

**Added**

- **`validate` warns when a Defender device or user has no strong identifier**, as `microsoft_defender_impacted_asset_identifier`. `validate --strict` does not fail on it ([#1884](https://github.com/opentidehq/opentide/issues/1884)).
- **`lint` flags Defender queries that return columns the rule does not use**, and suggests the `| project` to end them with. It warns about an entity mapped from a `dynamic`, `datetime`, `bool` or `timespan` column ([#1885](https://github.com/opentidehq/opentide/issues/1885)).
- **Editor quick fixes for Defender columns**: replace a misspelt column, or append the suggested `| project` ([#1885](https://github.com/opentidehq/opentide/issues/1885)).

**Fixed**

- **Defender queries no longer offer Log Analytics columns** such as `TimeGenerated` and `TenantId`, which advanced hunting does not have ([#1885](https://github.com/opentidehq/opentide/issues/1885)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#110--2026-11-26) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.1.0/)
- [crates.io](https://crates.io/crates/opentide/1.1.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.1.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.1.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 1.0.0 — 25 November 2026

opentide runs on one Rust core: a far smaller install, commands that start in about 20 ms, and SDKs for Python, Rust and Node.js.

**Install**

```bash
pip install opentide==1.0.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If your code imported a library that came with opentide (`requests`, `rich`, `pyyaml`, a vendor SDK, …), add it to your own dependencies: opentide installs none. If you write or run a platform plugin, install `opentide[plugins]`.
2. Run `opentide validate` and fix what it now refuses: YAML 1.2 values (`enabled: yes`, `"42"` in an integer field, `<<: *base`), a `created` or `modified` that is not a date, a misspelt `threat.chaining` key, a folded (`>-`) query with a `//` line (write it as `|-`), a misspelt Sentinel table (`kql_table_misspelt`), CrowdStrike CQL errors, YARA-X errors, and unknown keys such as `[debug] mdr_test_uuids` or HarfangLab's `[tenants.setup] type`.
3. If you deploy to Defender for Endpoint, move each `configurations.defender_for_endpoint` block to `configurations.microsoft_defender` in its 1.0 shape. Delete the `defender_for_endpoint` entries of deployment state, and in the portal delete the rules earlier releases created, or rename both their name and their alert title: each rule is created anew under its UUID, and Graph refuses the create while another rule holds its name or alert title, even a disabled one.
4. Put any job you added to a generated pipeline between `# opentide:user-begin` and `# opentide:user-end`, then run `opentide setup ci <github|gitlab|azure> --yes`. Add each variable its header lists that your CI secret store lacks. The production deploy now retires rules whose file you deleted: pass `--no-prune` to keep only the warning.
5. If your CI is not GitHub Actions, GitLab or Azure Pipelines, set `CI_COMMIT_BRANCH` and `OPENTIDE_DEFAULT_BRANCH` for `opentide deploy --strategy RELEASE`. If it deploys on pull requests from a shallow checkout, fetch the base branch too (`fetch-depth: 0`).
6. Run `opentide setup --org "<name>"` once, then put your organisation's UUID in `.opentide/configurations/organisation.toml`: `opentide new` reads it from there only.
7. If you deploy to Splunk and a dashboard, lookup or alert reads `MDR_UUID`, `MDR_status`, the `soc_macro_auto_mdr_mapping` macro or `alert.managedBy`, give it another source before you deploy: saved searches are now your query as written.
8. If you filter Elastic rules or alerts on the tag `OpenTide`, filter on `opentide`.
9. If two HarfangLab tenants point at one manager, one for Sigma and one for YARA, keep one: each tenant now deploys both kinds.
10. If your Python code uses `Opentide.initialise()`, `opentide.validation` or `opentide.documentation`, move it to `opentide.Workspace` ([Migrating to Workspace](../sdk/migration.md)). Catch `opentide.models.ValidationError` where you caught `pydantic.ValidationError`.
11. If a script reads `--json`, read the changes under Breaking: deploy rows `unchanged`, `skipped` and `not_attempted`, `create` and `update` where Sentinel and Elastic said `upsert`, and the new exit codes.
12. If your editor runs an `opentide-lsp` from opentidehq/language-server, run `opentide lsp start` or take the binary from opentide's GitHub Release. Run `opentide --install-completion` again if you installed shell completion.
13. If an MCP client calls `get_chaining` and needs more than one hop, pass `depth`. Read template resources as YAML.
14. If you install on Alpine or another musl distribution, install a Rust toolchain first: `pip install opentide` builds from the sdist.

**Breaking**

- **The Python implementation is gone.** Every command, `opentide mcp start`, the language server, `opentide tui` and `opentide serve` run on the Rust core compiled into the package. The deprecated SDK entry points (`Opentide.initialise()`, `run_validation`, the documentation writers) and the undocumented modules are removed, with no shims ([#841](https://github.com/opentidehq/opentide/issues/841)).
- **`pip install opentide` installs no Python dependency.** Code that used `requests`, `rich`, `pydantic` or a vendor SDK through opentide declares it. A platform plugin needs `opentide[plugins]` ([#1180](https://github.com/opentidehq/opentide/issues/1180)).
- **Defender for Endpoint is now Microsoft Defender.** The platform is `microsoft_defender`, on the Graph beta custom detection API, and its block is `platform::microsoft_defender::1.0`. `defender_for_endpoint` is an unknown key and platform.
- **`validate` is stricter.**
  - Objects are read as YAML 1.2, with field types as declared.
  - CrowdStrike queries are checked as CQL, and YARA as YARA-X compiles it.
  - Dates must be dates, and `threat.chaining` keys are checked.
  - A `//` line in a folded query fails.
  - A misspelt Sentinel table is the error `kql_table_misspelt`.
  - CrowdStrike and Defender severities must be `Informational`, `Low`, `Medium`, `High` or `Critical`.
- **Generated pipelines must be regenerated.** Tenant variables are mapped per step, a 0.28.1 GitLab pipeline loses its Code Quality report, and status promotion happens only on a push to the default branch.
- **Splunk deploys your SPL as written.** No `MDR_*` eval or mapping macro is appended, and `alert.managedBy` is written empty ([#1657](https://github.com/opentidehq/opentide/issues/1657)).
- **`opentide deploy --json` reports what happened.**
  - `unchanged` for a rule the tenant already holds.
  - `skipped` for a rule no tenant takes.
  - `not_attempted` when a tenant fails before any rule.
  - `create` or `update` instead of `upsert` on Sentinel and Elastic.
  - A dry run's `api_request` is the request a deploy sends.
- **Exit codes and usage errors.** A repeated `--platform` and an empty `setup --name` exit 2, `--platform` with an `info` section exits 2, and `query` outside a workspace exits 1 with `workspace_not_found`.
- **Renamed codes.** `filename_slug` is `filename_mismatch`, and `missing_author` and `missing_organisation` are `metadata_recommended`. `validate --file` with a missing path is `file_not_found`.
- **Elastic rules are tagged `opentide`**, not `OpenTide`.
- **HarfangLab's `[tenants.setup] type` is removed**: each tenant takes Sigma and YARA rules.
- **`opentide new` takes the organisation from `organisation.toml` only**, which `setup --org` writes.
- **`deploy` on a pull request no longer fetches `origin`**: a shallow checkout needs the base branch.
- **MCP changes.** `get_chaining` returns one hop by default, template resources are YAML, a failed live tool sets `isError: true`, and `opentide://index` no longer lists the Python package's schema sources.
- **No musl builds and no Windows executables.** Alpine builds from the sdist. Windows installs from PyPI or npm.

**Added**

- **Three SDKs on one core.** Python (`opentide.Workspace`, with `async` tenant methods), Rust (the `opentide` crate) and Node.js (`@opentide/opentide`) open a workspace, validate, lint, plan a deploy, and query, check and deploy on tenants ([SDK](../sdk/index.md)).
- **One release publishes everywhere.** PyPI, crates.io (`cargo install opentide --features cli`), npm (`npx @opentide/opentide`) and the GitHub Release's Linux and macOS binaries, all at one version, attested and scanned before they publish ([#840](https://github.com/opentidehq/opentide/issues/840)).
- **`opentide tui`, a new terminal UI**, with the same tabs, keys and object page.
- **Microsoft Defender custom detections in full.** Entities, automated actions, custom details, device groups, lookback and alert grouping, with techniques sent as a tactics tree.
- **Retire a rule by deleting its file.** `opentide deploy` warns about deployed rules whose file is gone, and `--prune` removes them from the tenants. The production job `setup ci` generates passes it ([#1855](https://github.com/opentidehq/opentide/pull/1855)).
- **`opentide doctor --live` checks each tenant's connection** ([#1658](https://github.com/opentidehq/opentide/issues/1658)).
- **Redeploys skip unchanged rules** on Sentinel, Elastic and Splunk, reported as `unchanged`.
- **`opentide deploy` deploys everything it can, then reports every failure**, in `--json` and in the CI job summary.
- **More languages checked offline and in the editor:** CQL, YARA, YARA-L, the Exabeam Query Language and Graylog's Lucene.
- **Platform plugins.** A package adds a detection platform with `opentide.plugins.PlatformPlugin` ([#835](https://github.com/opentidehq/opentide/issues/835)).
- **Generated pipelines.** `setup ci --stdout` prints the pipeline, `--app-token` pushes with a GitHub App token, `azure --variable-group` links a Library group, and jobs between `# opentide:user-begin` and `# opentide:user-end` survive a regenerate.
- **`lint.toml` sets the severity of one code**, and `lint` warns when a rule was modified after its last review.
- **MCP tools have titles and behaviour hints**, so hosts can tell read-only tools from `deploy_rule`.

**Changed**

- **Commands start in about 20 ms, and large workspaces are several times faster**: a 1,100-object workspace validates in 0.43 s, with 40% less memory.
- **Every query language is parsed by opentide's own parsers.** Syntax errors say what was expected, and the editor colours queries before the language server answers.
- **Tenants are reached through opentide's own connectors**, not the vendor SDKs: errors name the platform and the HTTP status, not a Python exception.
- **Messages, `--help` and progress read differently**, with the same findings, codes and `--json` fields: each difference from 0.28.1 is in the CHANGELOG.
- **Generated pipelines run one deploy at a time per environment.**
- **The `att&ck` vocabulary follows ATT&CK 20.1.**
- **`opentide setup vscode` recommends the VS Code extension**, which runs opentide as WebAssembly.

**Deprecated**

- **`model_fields`, `model_construct`, `model_rebuild` and `model_post_init` warn on the Tide models.** Read `__tide_fields__` for the fields, and call `model_validate` where you called `model_construct`.

**Removed**

- **The `malapi` and `stakeholders` vocabularies.** No field takes their values; objects need no change.
- **`OPENTIDE_CACHE_DIR`** is no longer read.

**Fixed**

- **More than two hundred fixes since 0.28.1.** Among them:
  - Azure pushes of several commits deploy all of them.
  - Files opentide writes are replaced whole, never half-written.
  - A failed or interrupted `generate` leaves the previous output in place.
  - Deploys no longer re-send a rule creation on a server error.
  - `setup` keeps comments, layout and line endings in the files it edits.
  - KQL `search *`, graph operators and many other forms parse.

**Security**

- **Tenant tokens and API keys go only to the tenant's own host.** A redirect elsewhere fails the call, and debug output never shows them.
- **`url` is 2.5.9, for RUSTSEC-2026-0592**, and heapless 0.8 is out of the dependency tree (RUSTSEC-2026-0578 to 0582).
- **A query crafted to collide in a hash table no longer slows the parser down** ([#1616](https://github.com/opentidehq/opentide/issues/1616)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#100--2026-11-25) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/1.0.0/)
- [crates.io](https://crates.io/crates/opentide/1.0.0)
- [npm](https://www.npmjs.com/package/@opentide/opentide/v/1.0.0)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v1.0.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.28.1 — 13 November 2026

Optional fields such as `author` are notes, not warnings: `lint --strict` no longer fails on them, and `--verbose` shows them.

**Install**

```bash
pip install opentide==0.28.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If your CI runs `opentide lint --strict` to require `author` or `organisation`, set `severity = "warning"` under `[metadata]` in `.opentide/configurations/lint.toml`. Notes no longer fail `--strict`.

**Added**

- **`--verbose` prints notes.** A note is a finding worth knowing that is not wrong, such as a missing optional field. `validate`, `lint` and `validate query` hide notes by default, count them, and suggest the same command with `--verbose`. `--json` and reports always include them ([#1028](https://github.com/opentidehq/opentide/issues/1028)).
- **`opentide lint` reports a rule without `configurations` or `response` as a note.** The new `recommended` check, configured with `[recommended]` in `lint.toml` ([#1028](https://github.com/opentidehq/opentide/issues/1028)).

**Changed**

- **The analysis engine is [language-server 0.16.1](https://github.com/opentidehq/language-server/releases/tag/v0.16.1).** The editor and `opentide tui` report missing optional fields as information, and warn on Exabeam `activity_type`, `subject` and `outcome` values the CIM lacks.
- **`lint --strict` fails only on errors and warnings.** Raise a check's `severity` in `lint.toml` to gate on it ([#1028](https://github.com/opentidehq/opentide/issues/1028)).
- **`setup skills` installs the catalogue's `detection-engineering`**, and falls back to the packaged copy when it cannot download it ([#1015](https://github.com/opentidehq/opentide/pull/1015)).

**Fixed**

- **`opentide lint` reports Graylog and YARA-L query warnings**, which it dropped before ([#1015](https://github.com/opentidehq/opentide/pull/1015)).
- **The packaged authoring skills have frontmatter**, so agents find them ([#1015](https://github.com/opentidehq/opentide/pull/1015)).
- **`opentide explain` calls a warning-only YARA code a warning** ([#1015](https://github.com/opentidehq/opentide/pull/1015)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0281--2026-11-13) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.28.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.28.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.28.0 — 12 November 2026

Google Security Operations support: deploy YARA-L rules to Google SecOps, with their sections checked as you type.

**Install**

```bash
pip install opentide==0.28.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you use Google Security Operations, run `opentide setup platforms --google-secops`, then give each tenant its `project`, `location` and `instance`, and `credentials`: the environment variable that holds its service-account key.

**Added**

- **Deploy YARA-L rules to Google Security Operations.** A `configurations.google_secops` block holds the rule's sections (`events`, `outcome` and `condition` as YARA-L, `match` and `options` as YAML), and deploy builds the rule, with its `meta` taken from the opentide rule, through the Chronicle API. `PREVIEW` runs a rule without alerting, and `DELETION` archives it. Turn it on with `opentide setup platforms --google-secops` ([#997](https://github.com/opentidehq/opentide/pull/997)).
- **`validate` checks Google SecOps blocks.** It reports every `google_secops_*` and `yaral_*` code of the spec on the section and line it falls on, two enabled rules with the same name, and warns on a rule with no `$risk_score` ([#997](https://github.com/opentidehq/opentide/pull/997)).
- **YARA-L runs live.** `validate query --platform google_secops --live` compiles each rule with Google's `verifyRuleText`, which creates nothing. `opentide query --platform google_secops` runs a YARA-L search ([#997](https://github.com/opentidehq/opentide/pull/997)).

**Changed**

- **The analysis engine is [language-server 0.16.0](https://github.com/opentidehq/language-server/releases/tag/v0.16.0).** It checks YARA-L against Google's event fields and functions in Google SecOps sections, `system: google_secops` hunts and `.yaral` files, the same way in the editor, `opentide tui` and `validate` ([#997](https://github.com/opentidehq/opentide/pull/997)).
- **`google-auth` is a new dependency**, for the Google SecOps sign-in ([#997](https://github.com/opentidehq/opentide/pull/997)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0280--2026-11-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.28.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.28.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.27.0 — 12 November 2026

Exabeam New-Scale SIEM support: deploy correlation rules to Exabeam, with their queries checked as you type.

**Install**

```bash
pip install opentide==0.27.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If you use Exabeam New-Scale SIEM, run `opentide setup platforms --exabeam`, then give each tenant its `region`, `client_id` and `client_secret`.

**Added**

- **Deploy correlation rules to Exabeam New-Scale SIEM.** A `configurations.exabeam` block is one correlation rule: one or more sequences, each an Exabeam query that fires on any match or on a threshold. Turn it on with `opentide setup platforms --exabeam` ([#983](https://github.com/opentidehq/opentide/pull/983)).
- **`validate` checks Exabeam blocks.** It reports every `exabeam_*` code of the spec, and two enabled rules with the same Exabeam name. It warns on a rule that opens no case and sends no email ([#983](https://github.com/opentidehq/opentide/pull/983)).
- **Exabeam queries run live.** `validate query --platform exabeam --live` checks each sequence query with Exabeam Search. `opentide query --platform exabeam` runs a hunt and returns up to 3,000 rows ([#983](https://github.com/opentidehq/opentide/pull/983)).

**Changed**

- **The analysis engine is [language-server 0.15.0](https://github.com/opentidehq/language-server/releases/tag/v0.15.0).** It checks the Exabeam Query Language in sequence queries, `system: exabeam` hunts and `.exabeam` files, the same way in the editor, `opentide tui` and `validate` ([#983](https://github.com/opentidehq/opentide/pull/983)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0270--2026-11-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.27.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.27.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.26.0 — 12 November 2026

Graylog support: deploy rules to Graylog 6.3–7.2 as event definitions. Generated documentation is redesigned, with kill-chain maps and ATT&CK coverage.

**Install**

```bash
pip install opentide==0.26.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. Optional: regenerate your documentation in the new layout with `opentide generate docs`.

**Added**

- **Graylog event definitions deploy from opentide.** A `configurations.graylog` block (`platform::graylog::1.0`) is one Filter & Aggregation event definition: a query in Graylog's search syntax, and optionally an aggregation condition (`count() >= 3 OR card(parent_image_lc) >= 2`), streams and notifications by tenant alias, a schedule, event fields, a summary and remediation. Deploy reads the server version once per tenant and builds every request for Graylog 6.3, 7.0, 7.1 or 7.2, checks the query with `/api/search/validate` before every save but a disable, and keeps the 24-hex definition id in `.opentide/states/deployment/`. Enable it with `opentide setup platforms --graylog`. See [Platforms](./concepts/platforms.md) ([#970](https://github.com/opentidehq/opentide/pull/970)).
- **`validate` checks Graylog blocks.** It reports every `graylog_*` constraint code of the spec (the query, list fields, the schedule and its Quartz cron, the event limit, the aggregation condition grammar, nesting at most 32 deep, event fields and key, priority, group-by field names), each at the `field_path` the spec fixes, and warns, as `lint` does, on a filter whose window overlaps its interval (`graylog_overlapping_window`), a definition with no stream (`graylog_all_streams`) and two rules with one title (`graylog_title_duplicate`) ([#970](https://github.com/opentidehq/opentide/pull/970)).
- **`validate query --platform graylog --live` and `opentide query --platform graylog`.** The live check asks each tenant's `POST /api/search/validate` with the block's streams and window: `ERROR` explanations fail the rule, warnings carry Graylog's line and column. `opentide query` searches messages read-only with `POST /api/search/messages`; `--index` names Graylog stream aliases. Offline, the block's query and `.lucene` files under `--platform graylog` are checked as Lucene in the engine's Graylog dialect: a leading wildcard (unless every targeted tenant sets `allow_leading_wildcard`), an open range bound and regex syntax Graylog lacks (`(?i)`, `\b`, lookaround, backreferences) are errors, and regex operators (`@` included), quotes in a regex, `\\\\` and wildcards on `message` are warnings. The editor (`opentide lsp start`) and `opentide tui` check Graylog blocks and queries with the same codes, except that they report `graylog_leading_wildcard` whatever the tenants allow ([#970](https://github.com/opentidehq/opentide/pull/970)).
- **Rule pages say where and how a rule deploys.** A Deployment section lists, per platform block, the status, the strategy `deployment.toml` maps it to, the runs that act on it (`PREVIEW`, `RELEASE`), and the tenants those runs reach, by deploy's own rules: a block's `tenants` list, otherwise every tenant that is not `manual`, and only tenants that accept the run. A deployment map draws the rule, its platforms at their status and the tenants each run reaches, and Tenant targeting adds each tenant's remote rule id from `.opentide/states/deployment/` and why a tenant gets no run. Warnings name a platform the workspace does not enable, a status `deployment.toml` does not define, a listed tenant that does not exist, and a platform with no tenant. Credentials are never resolved ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **Rule pages show every platform setting.** Platform configuration documents each value a block holds, by its YAML path (`scheduling.frequency`) with the field's description and model defaults marked, instead of the alert title, entity mappings and query alone. Queries, YARA signatures and investigation guides are fenced in their own language (KQL, SPL, Kibana KQL, EQL, ES|QL, S1QL, CQL, Lucene, YARA); lists of small objects (exclusions, criteria, mappings) are tables. A field or platform added to the rule model is documented with no change to the generator ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **The docs root is a catalogue overview.** `docs/README.md` (`Detection catalogue`) draws the threat landscape, every threat vector by kill-chain phase linked by chaining with uncovered ones dashed, a pie chart of platform blocks by status coloured by strategy, rules per platform and status, and coverage overall and per kill-chain phase. The rules index opens with the platform and status counts; the threat vectors index is grouped by kill-chain phase ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **Kill-chain maps.** A threat page draws the Unified Kill Chain stage by stage with its own phase highlighted and the phases of the threats chained to it named; the docs root draws the same map coloured by how much of each phase detection objectives address. Threat pages name their stage, and the threat vectors index is grouped by stage, then phase ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **ATT&CK coverage.** Technique tables follow the ATT&CK matrix's tactic order, and on threat and objective pages name the rules that detect each technique, a rule on a sub-technique counting for its parent, or flag that none does. The docs root adds coverage per tactic with the techniques no rule detects, and the Actors table lists each ATT&CK group's aliases ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **CVE details: CVSS, EPSS, exploitation and weakness.** With `[cve] retrieve_details`, each CVE shows its CVSS score and version, its EPSS exploitation probability (one more Vulnerability-Lookup call per CVE), whether CISA lists it as known exploited or rates exploitation active, its CWE weaknesses, affected products and CVSS vector. A threat's overview counts its CVEs with the highest score, and a warning names each CVE exploited in the wild ([#984](https://github.com/opentidehq/opentide/pull/984)).

**Changed**

- **The analysis engine is [language-server 0.14.0](https://github.com/opentidehq/language-server/releases/tag/v0.14.0), from crates.io.** It adds the Graylog dialect of Lucene and checks Graylog blocks, so the editor, `opentide tui` and `opentide validate` agree on Graylog rules. Building opentide from source still needs Rust 1.95 or later ([#990](https://github.com/opentidehq/opentide/pull/990)).
- **Object pages have one layout.** Every page opens with a breadcrumb back to the indexes, a subtitle (kind, schema, version, modification date, TLP), a banner for any marking above `TLP:CLEAR`, the description and an overview table (a rule's severity, detection model, techniques and platforms; an objective's priority, threats, signals and rules; a threat's criticality, kill chain, techniques and detection coverage), then a one-line contents (`[[_TOC_]]` on GitLab and Azure DevOps), the sections, and Metadata last. A threat with no detection objective, and a signal no rule implements, are flagged. An objective's signals open with a summary table, and a threat's assessment shows its kill-chain position. Plain-language setting values read as text; identifiers, cron expressions and templates as code. ATT&CK tables show tactics and the first sentence of the description, without citation markers. Folder indexes show a rule's platforms with their status, an objective's signals and threats, and a threat's kill chain ([#984](https://github.com/opentidehq/opentide/pull/984)).
- **Mermaid diagrams are redrawn.** Detection coverage runs left to right from threat vectors to objectives, signals, rules and, on a rule page, the platforms with their status; a rule page no longer draws every sibling rule of its objective. Threat chaining is laned by kill-chain phase in kill-chain order, draws each relation pair one way (`B succeeds A` is `A preceeds B`), and gives sequence, composition and support relations their own line style. Nodes are coloured by kind with the page's object outlined, names keep their punctuation, and a legend names the shapes and lines. Azure DevOps gets the subset its Mermaid renders (`graph`, no lanes or styles) with the kill-chain phase under each threat; GitHub and GitLab add screen-reader titles ([#984](https://github.com/opentidehq/opentide/pull/984)).

**Fixed**

- **`validate` no longer crashes on a legacy external-id key with a text value.** A `rule_id::<tenant>` key whose id is a string (a CrowdStrike, Bitdefender or Graylog id) stopped the run with `invalid literal for int() with base 10: '<tenant>'`; it is `external_id_in_rule`, as a numeric id was ([#970](https://github.com/opentidehq/opentide/pull/970)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0260--2026-11-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.26.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.26.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.25.0 — 11 November 2026

Bitdefender GravityZone support. YARA in HarfangLab and Bitdefender rules is checked before you deploy.

**Install**

```bash
pip install opentide==0.25.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

1. If a HarfangLab block sets both `sigma` and `yara`, split it into two rules, one per kind, then run `opentide validate`.

**Breaking**

- **A HarfangLab block is a Sigma rule or a YARA rule, not both.** Such a block deployed only its `sigma`; `validate` now fails it with `harfanglab_rule_kind`. The decomposed YARA form also fails what libyara refused at deploy: a section header in `strings` or `condition`, an unknown module in `imports`, a rule `name` whose derived YARA name libyara refuses.

**Added**

- **Bitdefender GravityZone rules deploy from opentide.** A `configurations.bitdefender` block is a GravityZone custom detection rule, Basic criteria or a YARA signature. `validate` checks it against GravityZone's criteria catalogue; deploy creates, updates, disables and deletes it. Enable it with `opentide setup platforms --bitdefender`. See [Platforms](concepts/platforms.md).
- **HarfangLab YARA as a whole signature: `yara.signature`.** Write imports and one or more YARA rules; deploy sends the text verbatim.
- **`validate`, `lint`, the editor and `opentide tui` check YARA** as libyara 4.5 compiles it, with a warning where YARA-X differs. `validate query` checks HarfangLab and Bitdefender YARA offline, `.yar` files included.

**Changed**

- **The engine is [language-server 0.13.0](https://github.com/opentidehq/language-server/releases/tag/v0.13.0).** It adds the YARA language and the Bitdefender checks; a large YARA signature no longer slows `validate` down. Building from source needs Rust 1.95 or later.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0250--2026-11-11) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.25.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.25.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.24.1 — 10 November 2026

`pip install opentide` works again: Typer 0.29.0 made opentide crash on start.

**Install**

```bash
pip install opentide==0.24.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **`pip install opentide` no longer installs a Typer that crashes it.** Typer 0.29.0 removed private modules opentide's CLI was built on, so `opentide setup` failed with `No module named 'typer._types'`. opentide requires `typer>=0.27.0,<0.29`. See [Troubleshooting](troubleshooting.md).
- **The diagnostic codes reference publishes on opentide.org again.** The `cql_link_outside_correlate` page named the CQL operator `<=>` in plain text, which stopped the docs and release notes from updating.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0241--2026-11-10) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.24.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.24.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.24.0 — 9 November 2026

Splunk rules with custom alert action settings deploy again. CrowdStrike queries are checked in the editor and `opentide tui`.

**Install**

```bash
pip install opentide==0.24.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **The editor and `opentide tui` check CrowdStrike queries as CQL.** `configurations.crowdstrike.query` and CrowdStrike hunts get the `cql_*` diagnostics, with hover and completion in the editor. `validate`, `lint` and MCP `validate_query` still do not check CrowdStrike queries, so no pipeline fails on them.

**Changed**

- **The engine is [language-server 0.12.1](https://github.com/opentidehq/language-server/releases/tag/v0.12.1).** It adds the CQL language and accepts a Splunk block's `advanced` table; `crowdstrike_unsupported` is no longer reported.

**Fixed**

- **A Splunk block's `advanced` table validates and deploys again.** 0.21.0 refused it as a `splunk::2.x` key, which it never was: it is where a rule sets `savedsearches.conf` keys no other field sets, such as `action.misp_alert_create_event.param.*`. A `null` value is sent empty and a boolean as `1` or `0`. See [Splunk's `advanced` table](./platforms/splunk.md#splunks-advanced-table).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0240--2026-11-09) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.24.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.24.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.23.0 — 6 November 2026

A redesigned `opentide tui`: each object opens as a page with its findings, plus Visibility, Configuration and Chains tabs.

**Install**

```bash
pip install opentide==0.23.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **`opentide tui` shows an object as a page.** The detail pane reads the object by its schema revision: a header with its TLP, a section per block, vocabulary values with their meaning, references by name (`f` follows them), and the optional fields it leaves out. `y` shows the file ([#776](https://github.com/opentidehq/opentide/issues/776)).
- **`opentide tui` shows each finding under its line.** The gutter marks it, its span is underlined, hovering shows the editor's hover, and `n` and `p` move between findings ([language-server#215](https://github.com/opentidehq/language-server/issues/215)).
- **A Visibility tab in `opentide tui`.** Tab `4` lists the log sources `visibility.toml` declares, the rules and objectives that use each, and what needs attention: log sources without columns or unused, and datasets rules read that none declares ([#776](https://github.com/opentidehq/opentide/issues/776)).
- **A Configuration tab in `opentide tui`.** Tab `5` reads each configuration file by section, with effective values, defaults, findings and each platform's tenants. A credential shows as its variable name and whether it is set, never its value ([#776](https://github.com/opentidehq/opentide/issues/776)).
- **A Chains tab in `opentide tui`.** Tab `6` draws `threat.chaining` around the selected threat as attack flow, with the rules under each threat and how many of its techniques they cover ([#776](https://github.com/opentidehq/opentide/issues/776)).
- **`generate explorer --include-visibility` exports visibility for the explorer.** It writes `explorer.visibility.json` with a TLP marking (`--visibility-tlp`, `amber` by default). It is off by default, since it maps what an organisation cannot see, and a run without the flag removes it ([explorer#85](https://github.com/opentidehq/explorer/issues/85)).

**Changed**

- **The engine is [language-server 0.11.0](https://github.com/opentidehq/language-server/releases/tag/v0.11.0).** The editor and `opentide tui` follow the workspace's `lint.toml` for the filename and metadata checks, as `opentide lint` does, and no longer reports a signal's UUID as `invalid_ref`.

**Fixed**

- **Coverage counts the techniques a rule inherits.** `info coverage`, the MCP `coverage` tool and the TUI read only a rule's own `techniques`, so techniques taken from its objective or signals showed as gaps. They report `own` and `inherited` counts ([#775](https://github.com/opentidehq/opentide/issues/775)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0230--2026-11-06) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.23.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.23.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.22.0 — 4 November 2026

The [opentide VS Code extension](https://marketplace.visualstudio.com/items?itemName=opentidehq.opentide) is out. Installs are smaller without pandas and numpy, and Windows on Arm gets a wheel.

**Install**

```bash
pip install opentide==0.22.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide setup vscode --settings --no-generate` to drop the `yaml.schemas` mappings earlier releases wrote.
- Run `opentide generate snippets`, so the snippets complete in the extension's object files.
- Install the recommended [opentide extension](https://marketplace.visualstudio.com/items?itemName=opentidehq.opentide) and reload the window.
- If your code imports pandas or numpy because opentide installed them, add them to your own requirements.
- Re-run `opentide setup ci <provider> --yes`, so the live query job guards the same variable names.
- If a script reads a query finding's `end_column` as a column of `line`, read `end_line` first.

**Breaking**

- **`pip install opentide` no longer installs pandas or numpy.** They were most of the size of every install, and no other dependency pulls them in. Deployed configurations are unchanged ([#747](https://github.com/opentidehq/opentide/issues/747)).

**Added**

- **`opentide --json info catalog` prints the catalogue and its relationships.** It holds every threat, objective and rule with its metadata, platform blocks, deployment state and techniques, the edges between them (`missing: true` when one dangles), the signals and the ATT&CK matrix. A 500-rule workspace answers in about 1.3 s ([#749](https://github.com/opentidehq/opentide/issues/749)).
- **`opentide serve` answers CLI commands from one warm process.** It speaks JSON-RPC on stdio, answering each `run` with the document `opentide --json <argv>` prints. A repeat `validate --file` at 500 rules takes about 0.3 s instead of 1.6 s ([#750](https://github.com/opentidehq/opentide/issues/750)).
- **`setup --plan` lists the files setup would write or remove.** It works on every `setup` subcommand and writes nothing; `setup --yes` with the same flags writes exactly those files ([#751](https://github.com/opentidehq/opentide/issues/751)).
- **`setup` flags answer every question the wizard asks.** `--mcp`, `--skills`, `--plugin`, `--hooks` and `--env` cover the remaining ones, so one command does the whole setup ([#751](https://github.com/opentidehq/opentide/issues/751)).
- **`deploy --uuid` and `--file` select the rules a run reads.** They replace the git-diff default, so `deploy --dry-run --uuid <rule>` plans and renders only that rule. A value that selects no rule fails the run, named in `unmatched` ([#753](https://github.com/opentidehq/opentide/issues/753)).
- **`opentide --json info` lists each platform's tenants.** Each has its `name`, `description`, `strategies`, `manual` and every `$VAR` its setup references, with whether it is set; a value is never printed ([#754](https://github.com/opentidehq/opentide/issues/754)).
- **`OPENTIDE_PROGRESS=json` writes progress events on stderr.** `generate`, `validate`, `validate query`, `deploy --dry-run` and `query` write one ASCII JSON object per line as they go, and stdout still holds one document ([#756](https://github.com/opentidehq/opentide/issues/756)).
- **Every `validate`, `validate query` and `lint` finding carries `end_line`.** SARIF regions carry `endLine` ([#755](https://github.com/opentidehq/opentide/issues/755)).
- **Windows on Arm installs a wheel.** It has the engine compiled in, and replaces a build from the sdist, which needs Rust ([#748](https://github.com/opentidehq/opentide/issues/748)). Use CPython 3.11 or later and `pip install --only-binary cryptography opentide` ([Installation](./installation.md#windows)).

**Changed**

- **The engine is [language-server 0.10.0](https://github.com/opentidehq/language-server/releases/tag/v0.10.0), from crates.io.** The editor no longer reports a placeholder query `opentide new` leaves as a parse error, `opentide/catalog` serves editors the workspace index, and a folder deleted, created or moved under `objects/` is read again.
- **`setup vscode` sets up the opentide VS Code extension.** It recommends `opentidehq.opentide` instead of `redhat.vscode-yaml`, writes no `yaml.schemas` and removes the mappings earlier releases wrote. Snippets are scoped to `yaml,opentide-yaml` ([#752](https://github.com/opentidehq/opentide/issues/752)).
- **A multi-line query finding's `end_column` is on `end_line`.** It is the column after the finding's last character, where it was one past its first character, on its first line. A one-line finding is unchanged ([#755](https://github.com/opentidehq/opentide/issues/755)).

**Fixed**

- **`deploy` and `--changed` no longer fail with `b'HEAD'` before the first commit.** Outside CI, `deploy`, `validate query --changed` and `lint --changed` report, with a warning, that nothing has changed; in CI they still fail, with a readable message ([#769](https://github.com/opentidehq/opentide/pull/769)).
- **`${VAR}` tenant setup values resolve on every platform.** Only Elastic's `api_key` and Sysdig's `api_token` resolved them. A secret that only starts with `$` is used as written, and `doctor` names the variable ([#766](https://github.com/opentidehq/opentide/pull/766), [#768](https://github.com/opentidehq/opentide/pull/768)).
- **`info` counts a duplicate UUID as a load error.** It said `0 load errors` where `validate` reported `duplicate_id`; `info --strict` fails on it ([#766](https://github.com/opentidehq/opentide/pull/766)).
- **Interrupting `opentide generate` no longer leaves an empty schema.** The empty file made every later command fail with `internal` (`JSONDecodeError`); a schema that cannot be parsed is skipped with a warning and rewritten ([#766](https://github.com/opentidehq/opentide/pull/766), [#768](https://github.com/opentidehq/opentide/pull/768)).
- **`setup skills` keeps files you added to a skill's folder.** It no longer deletes the skills when `.claude/skills` links to `.agents/skills` ([#767](https://github.com/opentidehq/opentide/pull/767), [#768](https://github.com/opentidehq/opentide/pull/768)).
- **`setup vscode` keeps your settings' comments and line endings.** It reads files saved with a byte-order mark, which made it fail with `internal`, and leaves a file it cannot edit in place unchanged, with a warning ([#767](https://github.com/opentidehq/opentide/pull/767), [#768](https://github.com/opentidehq/opentide/pull/768)).
- **A `[[modifiers]]` entry with an empty `modifications` table changes nothing.** It failed with `IndexError` ([#747](https://github.com/opentidehq/opentide/issues/747)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0220--2026-11-04) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.22.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.22.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)
- [opentide for VS Code](https://marketplace.visualstudio.com/items?itemName=opentidehq.opentide)

## 0.21.0 — 3 November 2026

Sysdig Secure support, with Falco rules checked offline. CoreTIDE files, keys and commands are retired.

**Install**

```bash
pip install opentide==0.21.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide validate --strict` and fix what it reports: it names each retired file and key, and what replaces it.
- If your code imports `DeployTide`, `TideRepo`, `DetectionSystems` or `TideErrors`, import `EnabledPlatforms`, `GitRepository`, `DetectionPlatforms` or `Errors` instead.
- If a script runs `opentide migrate objects` or `opentide export playbook-map`, remove those calls.
- If a Sentinel block's `alert.techniques` lists an id newer than ATT&CK v18, replace it with the v18 id the `sentinel_attack_technique` message names, or remove it.
- Re-run `opentide setup ci <provider> --yes` to pick up the pipeline fixes.
- If you use GitLab, set the `opentide-production` resource group's process mode to `oldest_first`, so production deploys run in pipeline order.
- If another TOML language server runs in your editor, turn it off for `.opentide/configurations/**`, where opentide checks the files.

**Breaking**

- **`global.toml`, `schema.toml` and `systems/` fail every command.** Under `.opentide/configurations/` they were loaded and ignored. `retired_configuration_file` names what replaces each: `paths.toml` for `global.toml`, `platforms/<platform>.toml` for `systems/`, and nothing for `schema.toml`.
- **A platform file is identified by its file name.** `[platform] identifier`, `subschema` and `flags`, and the `[tide]` table, are unknown keys. So are the tables that configured a platform without tenants: declare `[[tenants]]` with `[tenants.setup]`.
  - Splunk: `[setup]`, `[secrets]`, `[defaults]` and table-form `[modifiers]`
  - Carbon Black: `[setup]`, `[secrets]` and `[validation]`
- **`[debug] proxy_enabled` in `deployment.toml` is an unknown key.** It was kept, and ignored, so a CoreTIDE file would load; `[proxy]` already was one.
- **A Splunk block takes the `platform::splunk::1.0` layout only.** The splunk::2.x keys, such as `search`, `cron_schedule` and `advanced`, are unknown keys; they were rewritten onto the current layout before validation.
- **An objective's root `composition` is an unknown key.** It was accepted and dropped: write it as `objective.composition`. The editor schema also drops a rule's `meta:`, which validation already refused.
- **A platform block's `schema` is `platform::<platform>::1.0` or absent.** It took any string, which nothing read; any other value fails validation (`schema_validation`).
- **`opentide migrate objects` is removed, with the migration guide.** It moved CoreTIDE folders but not their content, which opentide never read. `migrate vocab-scope` and `deploy migrate-state` stay.
- **`opentide export playbook-map` is removed.** It read rule fields `rule::1.0` does not have, so it exported nothing; the `openpyxl` dependency goes with it.
- **`configurations.sentinel.alert.techniques` takes ATT&CK v18 ids only.** That is the version Microsoft Sentinel is aligned to. The field accepted any string; any other value fails validation with `sentinel_attack_technique`, whose message names what to use instead ([#686](https://github.com/opentidehq/opentide/issues/686)).
- **CoreTIDE names leave the Python API.** `EnabledPlatforms` replaces `DeployTide` and its aliases, `GitRepository` replaces `TideRepo`, `DetectionPlatforms` replaces `DetectionSystems`, and `Errors` replaces `TideErrors`.

**Added**

- **Sysdig Secure and Falco are the ninth platform, `sysdig`.** A `configurations.sysdig` block is a Falco rule, or a tuning of an existing one, deployed through the Sysdig Secure runtime API with the block's macros and lists expanded. `opentide setup --sysdig` enables it ([#143](https://github.com/opentidehq/opentide/issues/143)).
- **Falco conditions are checked offline.** `validate`, `lint`, the editor and MCP parse a Sysdig block's `condition`, macros and `output`: a syntax error fails validation (`falco_parse_error`), and an unknown field, macro or list is a warning.
- **`opentide lint --changed` lints only the files a run changed.** `--file` lints the files it names, and `setup ci --lint-changed` gates the generated pipelines on `lint --strict --changed`, so strict lint can gate an inherited catalogue.
- **`[skip deploy]` keeps a catalogue-wide change from deploying.** Generated pipelines leave out the live query checks, the deploys and the share when the commit message or the pull or merge request title says `[skip deploy]`, or, on GitHub and GitLab, a `skip-deploy` label is set; validation and `lint` still run.
- **Generated GitLab write-backs push over SSH, or to any URL.** Set `OPENTIDE_PUSH_URL`, or the File variables `OPENTIDE_PUSH_SSH_KEY` and `OPENTIDE_PUSH_SSH_KNOWN_HOSTS`; without them the jobs push to the job-token URL.
- **`validate query --live --check-timeout` bounds each query check.** `--check-timeout SECONDS`, or `OPENTIDE_QUERY_CHECK_TIMEOUT`, sets how long each check waits, on every platform.
- **The editor checks configuration files.** `opentide lsp start` checks each open TOML file under `.opentide/configurations/` as `opentide validate` does, as you type ([#730](https://github.com/opentidehq/opentide/issues/730)).
- **Carbon Black queries are checked against its field catalog.** `validate` and the editor report `cbc_unknown_field`, a warning, for a near miss of a process search field, and suggest the field (`process_nmae` → `process_name`).

**Changed**

- **The engine is [language-server 0.9.1](https://github.com/opentidehq/language-server/releases/tag/v0.9.1), from crates.io.** Its rebuilt server host answers a keystroke in a 500-object workspace in half the time and no longer crashes after an edit next to `日本` or an emoji; VS Code no longer shows each diagnostic twice.
- **Generated pipelines pin opentide once, in `OPENTIDE_VERSION`.** Every job runs `pip install "opentide==$OPENTIDE_VERSION"`, and on GitLab a project or group CI/CD variable of that name overrides the file's.
- **Generated GitLab deploy jobs record deployments.** `deploy_production` deploys to `production` and `deploy_staging` to `staging/mr-$CI_MERGE_REQUEST_IID`, one environment per merge request, so GitLab keeps a deployment history.
- **`generate templates` writes platform templates into the workspace.** Each is `.opentide/templates/platforms/<platform>.template.yaml`, which `generate snippets` reads; they were written into the installed package, which failed on a read-only install.

**Fixed**

- **Rule pages show each platform block's own status and severity.** Rule pages, the rules index and MCP showed `STAGING` and `Informational` for every rule; they read each block's `status` and `response.alert_severity`.
- **Promotion rewrites only `configurations.<platform>.status`.** It keeps the file's line endings, and refuses an aliased status rather than half-writing a set of files.
- **One slow query no longer marks a tenant unreachable.** In `validate query --live` it ended the run as "Cannot reach the tenant"; it fails only that rule's check, and Splunk's gateway page is reported as a gateway timeout.
- **The deploy loaders refuse every key `validate` refuses.** They had dropped Splunk `scheduling`, Sentinel `grouping`, SentinelOne `condition` and others.
- **Generated GitLab validate jobs work on GitLab Runner 18.9.** The job failed after both gates passed, with `only one file can be sent as raw`; it declares one merged Code Quality report.
- **GitLab pipelines start when a query job has `rules:`.** GitLab refused to create them (`'generate' job needs 'validate_query_sentinel' job`); every need of a job with `rules` is optional.
- **The generated `document` job keeps the pages it renders.** They were lost with the runner; GitLab, GitHub and Azure keep them as the `opentide-docs` artifact.
- **`lint --fix` keeps a file's `.debug` suffix.** It dropped the suffix when renaming a `*.debug.yaml` fixture, which put the fixture in the catalogue and in the next deploy.
- **`setup repo` adds its ignore lines to an existing `.gitignore`.** It skipped the file, leaving the sharing cache and `opentide-reports/` committable.
- **Sentinel deploy sends ATT&CK sub-techniques in `subTechniques`.** Deploy reduced each technique to its parent, so `T1556.009` went out as `T1556` ([#686](https://github.com/opentidehq/opentide/issues/686)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0210--2026-11-03) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.21.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.21.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.20.1 — 3 November 2026

Fixes the `visibility.toml` format from 0.20.0: each log source is one dataset, and can list its columns.

**Install**

```bash
pip install opentide==0.20.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If your `visibility.toml` uses the 0.20.0 lists (`tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views`, `ecs`), rewrite it with one `[[logsources]]` per table, sourcetype or index pattern, named after it ([Upgrading from 0.20.0](./configuration.md#upgrading-from-0200)).
- If your `visibility.toml` declares `indexes`, `macros`, `data_views` or `ecs`, remove them: they cannot be declared.
- If you rewrote `visibility.toml`, update the signals' `data.logsources` references to the log sources' names.

**Breaking**

- **Each `visibility.toml` log source is one dataset.** Its `name` is its KQL table, Splunk sourcetype or Elastic index pattern, and `columns` gives each column's `type` and an optional `description`. The 0.20.0 keys fail validation and say what to do instead; there is no migration command ([#718](https://github.com/opentidehq/opentide/issues/718)).

**Added**

- **`lint.toml` sets the filename convention per object kind.** `[filenames.threats]`, `[filenames.objectives]` and `[filenames.rules]` take `style` and `pattern`; a kind without a table follows `[filenames]` ([#721](https://github.com/opentidehq/opentide/issues/721)).

**Changed**

- **The engine is [language-server 0.7.1](https://github.com/opentidehq/language-server/releases/tag/v0.7.1), from crates.io.** Its query checks know the columns a log source declares:
  - a near miss of a declared column is `kql_unknown_column`
  - an operator the column's type does not support is `kql_type_mismatch`
  - hover and completion show the declared columns
  - a typo in a Defender table name fails `validate` again
  - lower-case table names are checked
  - column patterns in `project-reorder`, `project-away` and `project-keep` parse
- **Generated docs and editor schemas use ATT&CK 20.0 group labels.** `[Enterprise] APT28` replaces `[Mobile] APT28`, and `threat::1.0` accepts the same values.

**Fixed**

- **`lint` checks a file that starts with a byte-order mark.** None of its queries was analysed, so `lint` reported nothing for it while `validate` did ([#719](https://github.com/opentidehq/opentide/issues/719)).
- **MCP `validate_query` reads `visibility.toml`.** It reports what `opentide validate query` reports, reading the file afresh on every call ([#720](https://github.com/opentidehq/opentide/issues/720)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0201--2026-11-03) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.20.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.20.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.20.0 — 2 November 2026

`validate` catches what a deploy would reject: it compiles every rule and checks queries against the documented tables and columns.

**Install**

```bash
pip install opentide==0.20.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide validate --strict` and fix what it reports: a rule the platform compiler cannot build, or a query with a near miss of a documented column, fails it. `--queries warn` reports the queries as warnings while you fix them.
- If a script reads `VALIDATION_ERROR_RAISED` or `VALIDATION_WARNING_RAISED`, read the exit code instead.
- If your code calls `validation_exit_code` or `exit_on_validation_errors`, call `validation_outcome(failed=, warned=)` or `report_outcome(report)` instead.

**Breaking**

- **`validate` fails a rule a platform compiler cannot build.** It compiles each rule a deploy would compile, with the dry run's offline compiler, and reports its code (`compile_missing_field`, ...) at the key at fault, so a rule that validates deploys ([#660](https://github.com/opentidehq/opentide/issues/660)).
- **The `VALIDATION_ERROR_RAISED` and `VALIDATION_WARNING_RAISED` flags are gone.** `validate query --live` no longer sets them: read its exit code, which is unchanged, or `report_outcome(report)` from Python ([#673](https://github.com/opentidehq/opentide/issues/673)).
- **`validation_exit_code` and `exit_on_validation_errors` are removed.** `validation_outcome(failed=, warned=)` and `report_outcome(report)` replace them.

**Added**

- **A `visibility.toml` log source names the datasets it fills.** By its `system` it takes `tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views` or `ecs`, which `validate`, `lint`, `tui` and the language server read. Undeclared-dataset warnings are opt-in ([#695](https://github.com/opentidehq/opentide/issues/695)).
- **`lint.toml` sets the filename convention.** `[filenames]` takes `style` (`slug`, `name` or `none`) and `pattern`, and a stem that misses the pattern is a `filename_pattern` finding ([#699](https://github.com/opentidehq/opentide/issues/699)).
- **`setup skills --plugin` enables the opentidehq/skills Agent Plugin.** It adds the plugin to `.claude/settings.json`, so Claude Code offers the skills and the MCP server to whoever opens the project ([#431](https://github.com/opentidehq/opentide/issues/431)).
- **The MCP server finds the workspace under an Agent Plugin.** Started in a plugin's directory, it served an empty catalogue; it serves the workspace `OPENTIDE_REPO_ROOT` names, the plugin directory when it is a workspace, or else the host's project directory ([#431](https://github.com/opentidehq/opentide/issues/431)).
- **`setup mcp --generic` writes an Agent Plugins 1.0.0 `mcp.json`.** It validates against the Agent Plugins schema, so a plugin can ship it unchanged ([#431](https://github.com/opentidehq/opentide/issues/431)).
- **`opentide lint` reports the engine's ECS findings.** `ecs_unknown_field`, `ecs_type_mismatch` and the undeclared-dataset warnings appear with the other query warnings, where `lint` dropped them.

**Changed**

- **The engine is [language-server 0.7.0](https://github.com/opentidehq/language-server/releases/tag/v0.7.0), from crates.io.** Its query checks know the documented tables and their columns:
  - `kql_unknown_column`, `kql_type_mismatch`, `spl_unknown_datamodel_field` and `ecs_type_mismatch` are errors
  - under the `sentinel` profile an unknown table is a warning
  - the Azure Monitor Logs, Defender XDR and ASIM tables are known
  - more KQL forms that Kusto accepts parse
  - KQL hover shows column descriptions
- **`validate query --live` runs on the `opentide query` runners.** Each query is checked as deploy sends it, so a Sentinel or Defender rule's tenant exclusions are in the checked query ([#673](https://github.com/opentidehq/opentide/issues/673)).

**Fixed**

- **Deploy errors no longer say "MDR".** They name the key at fault: a Splunk rule without its block fails with `The rule has no configurations.splunk block` ([#617](https://github.com/opentidehq/opentide/issues/617)).
- **`doctor` no longer reports fresh templates as stale.** In a workspace that sets `[metadata].required` in `lint.toml`, `templates_fresh` asked you to regenerate templates you had just generated.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0200--2026-11-02) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.20.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.20.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.19.0 — 29 October 2026

Offline query checks: `validate` checks every rule query without a tenant, and `opentide query` runs a query on one.

**Install**

```bash
pip install opentide==0.19.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide validate --strict` and fix what it reports: a rule whose query the platform would reject fails it.
- Run `opentide generate schemas` to write the language server's catalogs.
- If a script relied on `opentide validate query` refusing without `--live` (exit `2`), or on `--platform` being required there, pass `--live`: without it the command checks every query offline.
- If you install opentide where no wheel is built (free-threaded Python, another platform), install a Rust toolchain first: pip builds the sdist.

**Breaking**

- **`validate` checks every rule query.** A query the platform would reject fails `validate` (exit `1`); `--queries warn` reports it as a warning, and `--queries off` skips queries ([#685](https://github.com/opentidehq/opentide/issues/685)).
- **`validate query` without `--live` checks queries offline.** It checks every rule query (exit `1` on an error) instead of refusing with exit `2`, and `--platform` is not required; `--live` is unchanged.
- **MCP `validate_query` without `live` checks offline.** `valid` is `true` or `false` instead of `null`; a SentinelOne query and an empty one are still refused, with `valid: null`.
- **Wheels are built per platform.** Linux, macOS and Windows x64 get a prebuilt wheel; elsewhere, including free-threaded Python, pip builds from the sdist and needs a Rust toolchain.

**Added**

- **The analysis engine ships in every install.** KQL for Sentinel and Defender, SPL, ES|QL, EQL, Kibana KQL, Lucene and Carbon Black's Lucene are checked offline, with no extra and no second package ([#332](https://github.com/opentidehq/opentide/issues/332)).
- **`lint` checks query style.** Its `queries` check reports the engine's warnings and notes, such as slow query shapes (`kql_where_not_first`, `spl_wildcard`) ([#685](https://github.com/opentidehq/opentide/issues/685)).
- **`validate query --file` takes query files.** It checks `.kql`, `.spl`, `.esql`, `.eql`, `.kuery` and `.lucene` files offline; `--strategy` and `--wide` need `--live`.
- **`opentide lsp start` serves editors.** It gives diagnostics, hover, completion and highlighting for Tide objects and their queries, and for `.kql`, `.spl`, `.esql`, `.eql`, `.kuery` and `.lucene` files; `opentide tui` shows what it reports.
- **`opentide query` runs a read-only query on a platform's tenants.** It returns the rows, and MCP `run_query` and `DetectionRule.run_query` do the same ([#665](https://github.com/opentidehq/opentide/issues/665)).
- **`opentide deploy` reports each rule as it is sent.** It prints one line per rule as it finishes, with the platform's own message for a failure, and lists the rules it never reached ([#675](https://github.com/opentidehq/opentide/issues/675)).
- **`opentide explain` and `doctor` cover the engine.** `explain` has a page for every engine code (`kql_unknown_table`, `spl_parse_error`, ...), and `doctor` checks the engine and the language server's catalogs.

**Changed**

- **The engine is [language-server 0.6.0](https://github.com/opentidehq/language-server/releases/tag/v0.6.0), from crates.io.** The sdist builds from published crates.
- **A real deploy prints the plan before it sends anything.** Its outcome line always counts `failed` and `not attempted`.
- **Elastic advisories use the specification's codes.** `lookback_long`, `threshold_lookback`, `risk_band` and the others replace event names such as `elastic_lookback_long_warning`, which `legacy_event` keeps until the release after next ([#637](https://github.com/opentidehq/opentide/issues/637)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0190--2026-10-29) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.19.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.19.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.18.0 — 27 October 2026

Configuration files are validated. New commands for authors and agents: `new`, `doctor`, `explain`, `tui` and `commands`.

**Install**

```bash
pip install opentide==0.18.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide validate --strict` and fix what it reports: a file that loaded under 0.17.2 can fail, and the error names the file and the key.
- If a rule's `severity` is an incident-scale value, replace it with an alert label (`Substantial incident` → `High`).
- If you pin `mcp` 1.x beside opentide, move the pin to `mcp>=2.3,<3`.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so the pipeline keeps the SARIF and Code Quality reports.
- Run `opentide generate` to refresh schemas and templates, and `opentide setup skills` to refresh agent instruction files.
- If a pipeline tests for exit `1` on a usage error, test for non-zero, or read `failure.code` from `--json`.
- If a script matches indented `--json` text (`grep '"ok": true'`), parse it (`jq .ok`) or set `OPENTIDE_JSON_INDENT=2`.
- If a script reads `failure.code` `command_failed` when findings fail a run, read `issues_found`.
- If your code reads a signal's objective from `parent` or `SignalRecord.parent_uuid` and `parent_name`, read `owner`, `owner_uuid` and `owner_name`.

**Breaking**

- **Configuration files are checked when a command reads them.** An unknown key or a wrong type in `.opentide/configurations/` fails the command, naming the file and the key, and `opentide validate` runs the same check ([#374](https://github.com/opentidehq/opentide/issues/374)). For example:
  - a Splunk `schedule_offset = "5"` must be `5`
  - a CoreTIDE `documentation.toml` must drop `skip_vocabularies`, `model_cover_pages` and `[titles]`
  - `sharing.toml`'s `api_key` names an upper-case variable (`${MISP_KEY}`)
- **Usage errors a command detects exit `2`, not `1`.** An unknown `info` section, an invalid `validate --type` and a `setup` prompt with no terminal are among them, as the exit codes page already said.
- **`failure.code` is `issues_found` when findings fail a run.** It was `command_failed`, for `validate`, `lint --strict` and `info --strict`.
- **`--json` prints one compact line unless stdout is a terminal.** A script that parses the document is unaffected; one that matched indented text is not.
- **A signal's objective is `owner`, not `parent`.** `SignalRecord.parent_uuid` and `parent_name` are `owner_uuid` and `owner_name`, and `parent` holds the authored parent signal ([#585](https://github.com/opentidehq/opentide/issues/585)).

**Added**

- **`opentide new` scaffolds a threat, objective or rule.** The file validates at once, and `opentide lint` lists each placeholder until it is replaced.
- **`opentide doctor` checks the installation and the workspace.** It checks the workspace's integrations too, with a fix per check, and exits `1` when a check fails.
- **`validate --fix` applies safe fixes, and `--watch` re-validates on save.** A safe fix replaces a vocabulary value that differs from a valid one only in case, spaces, `-` or `_`, and nothing else; `--fix --dry-run` prints the diff.
- **`opentide explain <code>` explains any diagnostic or failure code.** It is also an MCP tool.
- **`opentide tui` browses the catalogue in a terminal.** It shows each object with its diagnostics and coverage, and runs `validate`, `generate` and `deploy --dry-run` from its command palette.
- **`opentide info vocab` reports a vocabulary's revisions.** It lists the contract revisions and the schema fields pinned to the vocabulary ([#523](https://github.com/opentidehq/opentide/issues/523)).
- **`opentide commands` lists the command tree for agents.** `opentide --json commands` gives the whole tree in one document, with each command's JSON output schema.
- **Findings carry a location and a fix.** Every finding has `path`, `line`, `column`, `help`, `fix` and `explain`, in the CLI, in `--json` and in the MCP tools.
- **Findings become CI annotations, SARIF and Code Quality reports.** In CI, `validate` and `lint` write annotations and a job summary, and `--format sarif|codequality` writes the reports, which regenerated pipelines keep.
- **`lint.toml` sets the metadata keys lint requires.** It also sets each check's severity ([#489](https://github.com/opentidehq/opentide/issues/489)).
- **Elastic tenants declare their stack version.** `[tenants.setup] version` takes `"8.19"`, `"9.5"` or `"serverless"`, as a string, and the language server checks ES|QL against it ([#661](https://github.com/opentidehq/opentide/issues/661)).

**Changed**

- **Rule `severity` uses the alert labels, `Informational` to `Critical`.** They are the labels of `response.alert_severity`; threats keep the incident scale ([opentidehq/specifications#60](https://github.com/opentidehq/specifications/pull/60)).
- **The CLI's output follows one grammar.** Findings print as code frames, and every `--json` run prints one document, usage errors included; a script that matched the human output should read `--json`.
- **The MCP server needs `mcp` 2.x.** `opentide mcp start` runs on `mcp>=2.3,<3`; with `mcp` 1.x installed it exits with the upgrade instruction on stderr instead of a traceback ([#581](https://github.com/opentidehq/opentide/issues/581)).
- **The CLI starts faster.** `opentide --version` answers in about 30 ms, and `--help` and shell completion list the commands without loading the engine.
- **`opentide` depends on Textual, for `opentide tui`.** It loads only when the UI opens, so start-up is unchanged.

**Fixed**

- **Deploy no longer stops on a rule without platform blocks.** It failed every deploy with `'NoneType' object is not iterable`; `opentide new rule` without `--platform` writes that shape.
- **Object files in subfolders are ignored everywhere, as deploy did.** `validate`, `lint`, docs and sharing treated them as objects; each is a `nested_object_file` warning, which fails `validate --strict` ([#584](https://github.com/opentidehq/opentide/issues/584)).
- **A rule the production deploy promotes is shared that run.** It was not shared until it changed again; regenerated pipelines run the share job after the production deploy ([#590](https://github.com/opentidehq/opentide/issues/590)).
- **A signal keeps its authored `parent`.** Its objective overwrote it, and `validate` reports two signals that share a UUID ([#585](https://github.com/opentidehq/opentide/issues/585)).
- **Elastic ES|QL and EQL checks read past comments and strings.** A comment before `FROM` no longer sends the check to the wrong indices ([#616](https://github.com/opentidehq/opentide/issues/616)). Empty durations, non-ASCII digits and malformed `api_key` references are reported ([#589](https://github.com/opentidehq/opentide/issues/589)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0180--2026-10-27) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.18.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.18.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.17.2 — 22 October 2026

`uv` installs get a working boto3 again, and a proxy blocking a Splunk tenant gives a clear error.

**Install**

```bash
pip install opentide==0.17.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If your pipeline replaces opentide's Splunk handler with `verify=not ssl_enabled`, delete that step: with `ssl = false` it turns certificate verification on.
- If you deleted it, list the Splunk host in `NO_PROXY` and `no_proxy`: the patch worked only by skipping the proxy.

**Added**

- **Each Splunk connection logs the route it takes.** `splunk_tenant_route` names the proxy it goes through, or `direct`.

**Fixed**

- **A proxy's page is named, not parsed as Splunk's.** It failed as `xml.etree.ElementTree.ParseError: mismatched tag`, which read as a certificate problem; the error names the Splunk address, the page title, the proxy and `NO_PROXY=<host>` ([Splunk answers with HTML instead of XML behind a proxy](./troubleshooting.md)).
- **`uv` installs resolve a current boto3 again.** python-dateutil 3.0.0 led `uv` to install boto3 `0.0.3`, so the Carbon Black SDK failed to import (`No module named 'six.moves'`). opentide requires `boto3>=1.35`; `pip` was not affected.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0172--2026-10-22) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.17.2/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.17.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.17.1 — 21 October 2026

Splunk works again with self-signed certificates (`ssl = false`), and Splunk rules with a `trigger` block deploy.

**Install**

```bash
pip install opentide==0.17.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If your pipeline patches the installed `opentide/platforms/splunk/client.py` or `deployer.py` with `sed`, delete those steps: after upgrading, their patterns match nothing.

**Fixed**

- **A Splunk tenant with `ssl = false` skips certificate verification.** 0.17.0 verified it anyway, so every `deploy` and `validate query --live` against a self-signed Splunk failed on the TLS handshake. Each tenant keeps its own setting, and `TIDE_SPLUNK_SSL_ENABLED` is no longer used.
- **Defender for Endpoint and Sentinel apply `ssl` to every request.** Their Entra ID token request, and Defender's Graph API fallback, verified certificates whatever `ssl` said.
- **An unset `ssl = "$VAR"` is refused, naming the tenant.** On every platform but Splunk it reached the HTTP client as a CA bundle path, failing with `Could not find a suitable TLS CA certificate bundle`.
- **Splunk rules with a `trigger` block deploy.** `trigger.condition`, `comparator` and `threshold` are sent as `alert_type`, `alert_comparator` and `alert_threshold`; Splunk refused the old names with `Argument "quantity" is not supported by this handler`.
- **A refused Splunk request reports Splunk's reason.** The error read `HTTP 400 Bad Request -- b''`.
- **A tenant's `ssl` must be a boolean.** `ssl = "$SPLUNK_SSL"` read as text, and the text `false` verified too. `true`/`false`, `yes`/`no`, `on`/`off` and `1`/`0` read as booleans on every platform, and any other value fails, naming the tenant ([Configuration → TLS verification](./configuration.md#tls-verification)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0171--2026-10-21) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.17.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.17.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.17.0 — 20 October 2026

Deployment plans are replaced by status strategies: `--plan` becomes `--strategy`. Every old setting fails with a message naming its replacement.

**Install**

```bash
pip install opentide==0.17.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Replace `--plan` with `--strategy`: `--plan STAGING` becomes `--strategy PREVIEW`, `--plan PRODUCTION` becomes `--strategy RELEASE`, and `--plan FULL`, or no plan, becomes `--strategy PREVIEW --strategy RELEASE --all`, with `--keep-deprecated` to also disable or delete the rules that map to `DISABLEMENT` or `DELETION`.
- Unset `DEPLOYMENT_PLAN`.
- Replace each tenant's `deployment` key in `.opentide/configurations/platforms/*.toml`: `"STAGING"` becomes `strategies = ["PREVIEW"]`, `"PRODUCTION"` becomes `strategies = ["RELEASE"]`, `"ALWAYS"` is removed, and `"MANUAL"` becomes `manual = true`.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so deploy jobs pass `--strategy`, the live query check reads only the changed rules, and GitLab merge request pipelines start.
- If your code uses `DeploymentStrategy` or passes `deployment_plan`, pass `strategies` instead.
- Run `opentide generate` to refresh the editor schemas' objective and signal labels.

**Breaking**

- **`--strategy` replaces `--plan`.** A deploy names the status strategy it carries out, `PREVIEW` in the pull or merge request job and `RELEASE` on the default branch, and deploys the changed rules whose status maps to it. `STAGING` and `PRODUCTION` are default status names, not strategies ([Statuses, strategies and tenants](./concepts/statuses-and-strategies.md)).
- **`--plan` and `DEPLOYMENT_PLAN` exit `2`, naming the replacement.** Generated inflight jobs no longer export `DEPLOYMENT_PLAN`.
- **Tenants declare `strategies` and `manual`.** `strategies` takes `PREVIEW`, `RELEASE` or both (the default when omitted), and `manual = true` takes only the rules that name the tenant. The `deployment` key fails to load; the [migration table](./concepts/statuses-and-strategies.md#moving-from-deployment-plans-016-and-earlier) maps each old value.
- **Deploy reads the changed rules, by CI context.** In CI that is the pull or merge request or the push; outside CI it is the last commit, where deploy read every rule file. `--all` reads every rule file and leaves out the rules that map to `DISABLEMENT` or `DELETION`, which `--keep-deprecated` includes.
- **`validate query --live` checks each rule where deploy sends it.** It reached every tenant; `--json` reports `strategies` instead of `plan`.
- **`DeploymentStrategy` is removed from the SDK.** Deployers and validators take `strategies`, and `rule.deploy(..., strategies=None)` deploys by the rule's own status.
- **The `mdr_skipped_for_plan` log event is `rule_skipped_for_strategy`.** It carries the rule's `strategy`, the run's `run_strategies` and `deployed_by`.

**Added**

- **`deploy --dry-run --json` lists the tenants each rule would reach.** Every deploy result names its `strategies`.
- **`validate query --changed`, `--file` and `--uuid` narrow the live check.** `--changed` checks the rules a deploy of the same run reads, and `--file` and `--uuid` the rules you select ([Which rules are checked](../cli/validate-query.md#which-rules-are-checked)).
- **`OPENTIDE_PROXY` sets the global `--proxy`.** Hosts in `NO_PROXY` are reached directly, so one deploy reaches a cloud tenant through the proxy and an internal Splunk without it ([CI/CD → Behind a proxy or a private CA](./workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca)).

**Fixed**

- **Generated pipelines check only the queries a run changed.** They sent the whole catalogue to the tenant on every run, most of an hour for a few hundred Splunk rules; they pass `--changed` and fetch full history.
- **Generated GitLab merge request pipelines start.** Without `workflow:rules` GitLab refused every one, so the staging deploy never ran; a branch without a merge request no longer runs a pipeline.
- **`opentide generate` no longer warns once per objective.** `Vocab identifier not found` and `Vocab parameter not found` are gone: an objective's priority is printed as authored.
- **`--proxy` and `OPENTIDE_PROXY` set the lowercase proxy variables too.** An inherited `http_proxy` used to override them.
- **GitHub pull requests from forks diff from the merge ref.** `deploy` and `validate query --changed` failed with `Could not find git ref origin/<branch>`.
- **GitLab runs with no previous tip diff from HEAD's parent.** A manual run, a schedule or a branch's first push failed with `No Source Commit Found`.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0170--2026-10-20) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.17.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.17.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.16.1 — 20 October 2026

The SDK class is spelled `Opentide`. `OpenTide` still works, with a deprecation warning.

**Install**

```bash
pip install opentide==0.16.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **CLI help, docs, pipelines and MCP spell the project `opentide`.** Generated pipelines say `name: opentide` with `opentidehq` as the GitHub owner, and the MCP server is named `opentide`, not `OpenTide`. The `OPENTIDE_*` environment variables and the Elastic rule tag `OpenTide` are unchanged.

**Deprecated**

- **The SDK's `OpenTide` spelling is deprecated: use `Opentide`.** `Opentide` and `OpentideRegistry` replace `OpenTide` and `OpenTideRegistry`, and these old paths return the same objects with a `DeprecationWarning` until a later release removes them:
  - `from opentide import OpenTide`
  - `opentide.core.OpenTide`
  - `opentide.core.registry.OpenTide` and `OpenTideRegistry`

**Fixed**

- **`setup skills` accepts the catalogue's source in any letter case.** A manifest that spelled itself `OpenTideHQ/skills` no longer logs `Skills manifest source rejected` on every run.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0161--2026-10-20) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.16.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.16.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.16.0 — 19 October 2026

One install for everything: `pip install opentide` includes every platform SDK. Technique pins move to ATT&CK 20.0.

**Install**

```bash
pip install opentide==0.16.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide setup ci <github|gitlab|azure> --yes` for the security fix: live query validation and the staging deploy take tenant configuration from the default branch.
- Run `opentide generate schemas`, so the editor offers the ATT&CK 20.0 techniques.
- Run `opentide validate` to list every broken object: a missing or unknown `metadata.schema` fails validation, and a malformed object file stops `generate`.

**Breaking**

- **`generate` exits `1` when a phase logs an error.** A malformed object file stops the run, where it used to be skipped, and the result names the phase and the object; with `--json`, `generate docs` and `generate exports` print one result document instead of a traceback ([#579](https://github.com/opentidehq/opentide/issues/579)).
- **A missing or unknown `metadata.schema` fails validation.** `validate` reports `schema_missing` or `schema_validation` at `metadata.schema` instead of checking the latest revision, and the SDK's `load_rule_from_dict` and `Opentide.Rules` raise `SchemaMissingError` or `SchemaIdentifierError` instead of defaulting to `rule::1.0` ([#582](https://github.com/opentidehq/opentide/issues/582)).

**Added**

- **`opentide --version` prints the installed version.** `--version` or `-V` prints `opentide <version>` before the workspace is resolved, so a CI job can log which opentide it installed ([#187](https://github.com/opentidehq/opentide/issues/187)).
- **`opentide setup platforms` takes `--elastic`** ([#414](https://github.com/opentidehq/opentide/issues/414)).
- **`opentide lint` findings carry `uuid`, `severity` and `yaml_line`.** The JSON change is additive and `--strict` exit codes are unchanged; the human line reads `[check/severity] path[:line]: message` ([#488](https://github.com/opentidehq/opentide/issues/488)).
- **`validate` flags blocks for platforms the workspace has not enabled.** An imported Splunk block in a Sentinel-only repository, for example, gets one `platform_not_enabled` warning naming the `opentide setup platforms` flag; it does not fail `--strict`, and the block still does not deploy ([#413](https://github.com/opentidehq/opentide/issues/413), [#410](https://github.com/opentidehq/opentide/issues/410)).

**Changed**

- **`pip install opentide` installs every vendor SDK.** The optional extras are gone, and `pip install 'opentide[sentinel]'` still installs, with a warning about the unknown extra. Live Sentinel query validation in generated pipelines no longer fails with `No module named 'azure'` ([#576](https://github.com/opentidehq/opentide/issues/576)).
- **Sentinel deploys through the ARM REST API directly.** Request bodies and the API version are unchanged, and an ARM error fails the rule with `SentinelApiError`, naming the HTTP status, error code and message ([#576](https://github.com/opentidehq/opentide/issues/576)).
- **Technique pins move to `att&ck::1.2`, ATT&CK 20.0.** Elastic and Sentinel tactics follow ATT&CK's split of Defense Evasion into Stealth and Defense Impairment, both of which Sentinel deploys as `DefenseEvasion` ([#568](https://github.com/opentidehq/opentide/issues/568)).
- **Signal `effort` is an integer score from 1 to 10.** It is no longer pinned to the `efforts` vocabulary ([#111](https://github.com/opentidehq/opentide/issues/111)).

**Removed**

- **`deploy --dry-run` no longer falls back to the configuration block.** It always previews the compiled ARM body, which it fell back from when the SDK was missing ([#576](https://github.com/opentidehq/opentide/issues/576)).
- **`opentide.extraction.malapi` is no longer part of the package.** It scraped malapi.io on import and needed an undeclared BeautifulSoup dependency; it lives on as a maintainer script ([#539](https://github.com/opentidehq/opentide/issues/539)).

**Fixed**

- **A vendor SDK that will not import names the fix.** `validate query --live` and `generate extract` report an incomplete install and advise `pip install --force-reinstall opentide`, instead of naming an extra ([#576](https://github.com/opentidehq/opentide/issues/576)).
- **Techniques added since ATT&CK v17 validate again.** ATT&CK 19.2 is restored at `att&ck::1.1`, so T1685–T1690, T1059.013 and the other v18 and v19 techniques pass, and the IDs MITRE has since revoked still validate ([#568](https://github.com/opentidehq/opentide/issues/568)).
- **SDK validation checks a rule against its `metadata.schema` revision.** `Opentide.validate_rule()` and `validate_raw_payload()` no longer fail a valid `rule::1.1` rule with `metadata.reviewed` as `rule::1.0` ([#582](https://github.com/opentidehq/opentide/issues/582)).
- **`share push` selects promoted rules by their platform status.** A sharing block's `rule_statuses` match the status of the rule's enabled platform blocks, which promotion rewrites, not the root `status`, which promotion leaves at `STAGING` ([#583](https://github.com/opentidehq/opentide/issues/583), [#590](https://github.com/opentidehq/opentide/issues/590)).
- **`generate extract sentinel` imports near-real-time rules.** ARM lists them as kind `NRT`, and every one was skipped as an unsupported kind ([#577](https://github.com/opentidehq/opentide/issues/577)).
- **Elastic deploy and `validate query --live` work again.** Both failed with `filter_shape`, `type_block` or `index_list` before reaching Kibana; optional fields set to `null` are treated as absent ([#557](https://github.com/opentidehq/opentide/issues/557), [#561](https://github.com/opentidehq/opentide/pull/561)).
- **Elastic `kill-process` and `suspend-process` actions deploy without a `field`.** They compile to Kibana's default `config`, so such a rule, including one `generate extract elastic` wrote, no longer fails deploy and preview with HTTP 400 ([#558](https://github.com/opentidehq/opentide/issues/558), [#562](https://github.com/opentidehq/opentide/pull/562)).
- **`generate extract elastic` no longer writes `negate: null`.** A `threat_match` mapping entry where Kibana omits `negate` is written without it, and an explicit `false` is kept ([#559](https://github.com/opentidehq/opentide/issues/559), [#563](https://github.com/opentidehq/opentide/pull/563)).
- **Sentinel and Elastic accept compound durations such as `1h10m`.** Units go in `d`, `h`, `m`, `s` order, each at most once and lower case, as in the official Azure-Sentinel rules, and Sentinel shorthand also accepts seconds ([#560](https://github.com/opentidehq/opentide/issues/560), [#564](https://github.com/opentidehq/opentide/pull/564)).
- **Elastic reads every managed rule, not only the first 1,000.** `ElasticClient.find_managed` pages through all of them and raises `requests.HTTPError` when a page fails, instead of returning the rules collected so far ([#566](https://github.com/opentidehq/opentide/issues/566), [#569](https://github.com/opentidehq/opentide/pull/569)).
- **Splunk correlation searches carry the rule's own techniques.** They list its `techniques` with those inherited from its objective, de-duplicated, and compiling a rule outside the catalogue index (SDK, MCP `deploy_rule`) no longer crashes ([#567](https://github.com/opentidehq/opentide/issues/567), [#570](https://github.com/opentidehq/opentide/pull/570)).
- **An unreachable tenant fails the live check instead of crashing.** `validate query --live` and MCP `validate_query` report a refused connection, DNS, TLS, timeout or proxy failure as a failed check with exit `1`, naming the `tenant` and `host`, where five platforms printed a traceback.
- **`validate` reports a `metadata` that is not a mapping.** It is a shape error at `metadata`, where the default `opentide validate` crashed with `AttributeError`.
- **The ATT&CK Navigator layer is written in a fixed order.** Techniques sort by ID and each comment lists threats, then rules, by name, so renaming or moving files no longer reshuffles it; expect a one-time reorder diff the first time you regenerate it ([#521](https://github.com/opentidehq/opentide/issues/521)).
- **`migrate objects` renames `Objects/` to `objects/` on macOS and Windows.** On a case-insensitive filesystem the migrated folders stayed inside `Objects/`, so a Linux checkout found no objects; re-running it repairs such a repository ([#522](https://github.com/opentidehq/opentide/issues/522)).
- **`setup skills` writes `opentide mcp start`, not `opentide-mcp`.** The `AGENTS.md` and `CLAUDE.md` it writes named the command 0.12.0 removed ([#460](https://github.com/opentidehq/opentide/issues/460)).
- **Advice for a disabled platform names a flag that exists.** The advice deploy and a live `validate query` print when they skip a disabled platform names `--defender-for-endpoint`, `--sentinel-one` or `--carbon-black-cloud`, and so does the Defender import advice ([#414](https://github.com/opentidehq/opentide/issues/414)).

**Security**

- **Generated pipelines take tenant configuration from the default branch.** Live query validation and the staging deploy use the default branch's `.opentide/configurations`, so a pull request cannot send platform credentials to a host it chose; a platform with no tenant there yet skips its live query step ([#565](https://github.com/opentidehq/opentide/pull/565)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0160--2026-10-19) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.16.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.16.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.15.0 — 16 October 2026

Elastic Security support. Vendor rule ids move out of rule YAML into committed deployment state.

**Install**

```bash
pip install opentide==0.15.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Replace `.opentide/states/` with `.opentide/states/sharing.jsonl` in `.gitignore`, since `opentide deploy migrate-state` refuses an ignored destination.
- Run `opentide deploy migrate-state` to move vendor rule ids from rule YAML into `.opentide/states/deployment/`.
- Run `opentide validate --strict`, which fails a rule still carrying a vendor id key with `external_id_in_rule`.
- Commit the stripped rules together with `.opentide/states/deployment/` before the next deploy.
- Run `opentide setup ci <provider> --yes`, so generated pipelines retire rules, deploy from the default branch's latest deployment state and persist write-backs.

**Breaking**

- **Vendor rule ids move from rule YAML to deployment state.** `rule_id`, `rule_id_bundle` and `rule_id::<tenant>` leave Defender for Endpoint, SentinelOne, CrowdStrike, HarfangLab and Carbon Black blocks; Defender, SentinelOne and CrowdStrike ids live in `.opentide/states/deployment/<uuid>.json`, one committed shard per rule ([deployment state spec](https://github.com/opentidehq/specifications/blob/main/specs/deployment-state.md), [#396](https://github.com/opentidehq/opentide/issues/396)).
  - `validate` fails a rule that keeps a key: `external_id_in_rule`.
  - `deploy` refuses such a rule on every platform, before any HTTP call.
  - With neither key nor shard, deploy creates a second remote rule.
- **Deploy writes vendor ids to the shard, not the rule.** A create records the id and logs `external_id_recorded`, and is refused with `deployment_state_ignored` while git ignores the shard directory; a `DELETION` or `DISABLEMENT` with no entry warns `external_id_missing` and calls nothing. `opentide.deployment.ExternalIdHelper` is removed ([#396](https://github.com/opentidehq/opentide/issues/396)).
- **Non-production CI deploys refuse to create untracked vendor rules.** In CI, a deploy whose plan is not `PRODUCTION` refuses to create a Defender for Endpoint, SentinelOne or CrowdStrike rule with `deployment_state_unpersisted`, since only the production job commits shards. Updates and deletes of bound rules still run, and local runs may still create. A pipeline that commits `.opentide/states/deployment/` itself passes `opentide deploy --persist-state-externally` ([#554](https://github.com/opentidehq/opentide/issues/554)).
- **A shard not in canonical form refuses its rule.** A file name other than the rule's lowercase uuid, a mismatched `object_uuid` or a second file for the same rule is `deployment_state_uuid_mismatch`, and a tenant key with surrounding spaces is `deployment_state_shape` ([#396](https://github.com/opentidehq/opentide/issues/396)).
- **`deploy --plan PRODUCTION` disables and deletes retired rules.** It includes `DISABLED` and `REMOVED` rules, as [the deployment spec](https://github.com/opentidehq/specifications/blob/main/specs/deployment.md) defines, where the `--keep-deprecated` default dropped them and a retirement never reached the platform; `--drop-deprecated` restores the old behaviour ([#548](https://github.com/opentidehq/opentide/issues/548)).
- **`validate --file` fails when any target matches no object.** It reports `scope_no_match` and names the target in `context.targets`, where a run passed as long as one target matched; a script passing `--file` for a file that may not exist exits `1`.
- **`validate` rejects a quoted or boolean signal `effort`.** Signals take an integer such as `3`, as in the editor schema, which types `effort` as an integer instead of the efforts names that made every authored value invalid ([#552](https://github.com/opentidehq/opentide/issues/552)).

**Added**

- **Elastic Security is a supported platform** ([RFC 0007](https://github.com/opentidehq/specifications/blob/main/rfcs/0007-elastic-security-platform.md), [#386](https://github.com/opentidehq/opentide/issues/386)–[#390](https://github.com/opentidehq/opentide/issues/390)). A rule compiles to a Kibana detection rule whose `rule_id` is its `metadata.uuid`, so Elastic keeps no shard; there is no offline syntax check.
  - Tenants live in `.opentide/configurations/platforms/elastic.toml`, with the API key as an `$ENV` reference.
  - Deploy creates, updates, disables and deletes rules, and never modifies prebuilt ones.
  - `validate query --platform elastic --live` previews each rule through Kibana.
- **`opentide generate extract elastic` imports one Kibana space's rules.** `--space` picks the space, disabled rules import as `DISABLED`, prebuilt rules convert only with `--include-prebuilt`, and a rule that would not load is skipped and reported.
- **`opentide deploy migrate-state` moves vendor ids into shards.** It writes each shard before stripping the YAML, keeps comments and layout, and exits `1` when a rule fails or the destination is ignored; Sentinel, Splunk, HarfangLab and Carbon Black Cloud keys are removed without being stored, reported as `external_id_unused` ([#396](https://github.com/opentidehq/opentide/issues/396)).
- **Full-workspace `validate` checks every deployment state shard.** That includes orphans whose rule was deleted ([#396](https://github.com/opentidehq/opentide/issues/396)).
- **MCP `deployment_status` returns `external_ids` from the shard** ([#396](https://github.com/opentidehq/opentide/issues/396)).
- **`opentide validate --file` is repeatable** ([#548](https://github.com/opentidehq/opentide/issues/548)).
- **`validate query --live` JSON reports `plan`, `queries_validated` and `queries_per_tenant`** ([#547](https://github.com/opentidehq/opentide/issues/547)).

**Changed**

- **Generated production jobs commit promoted statuses and shards back.** On GitHub, GitLab and Azure the job commits promoted rule statuses and `.opentide/states/deployment/` to the default branch with `[skip ci]` ([#548](https://github.com/opentidehq/opentide/issues/548)).
  - Starts from the default branch's latest shards, so a rule is not created twice.
  - Queued on GitLab, and on Azure once an Exclusive lock check is added.
  - Overlapping GitHub runs that create the same rule fail with `deployment_state_conflict`.
  - Writes back whenever the deploy started, even after a failure.
  - Commits rule files only when `opentide validate --strict` passes on them.
  - Pushes a state commit that cannot land to `refs/opentide/deployment-state/<commit>`.
- **`opentide setup repo` ignores only `.opentide/states/sharing.jsonl`.** It no longer ignores the whole `.opentide/states/` directory, where the shards live ([#396](https://github.com/opentidehq/opentide/issues/396)).

**Fixed**

- **Sentinel rules with `alert.dynamic_properties` deploy.** The `sentinel` extra resolved `azure-mgmt-securityinsight` 1.0.0, so every such rule failed with `AttributeError`; it requires 2.0.0b2 or later ([#545](https://github.com/opentidehq/opentide/issues/545)).
- **Sentinel rules accept ISO 8601 durations such as `PT1H`.** Only the `1h` shorthand parsed, though the platform spec documents ISO 8601 ([#545](https://github.com/opentidehq/opentide/issues/545)).
- **A Sentinel rule without `entities` deploys.** It sends no empty `entityMappings`, which ARM rejected with 400 ([#549](https://github.com/opentidehq/opentide/issues/549)).
- **A missing Sentinel `grouping.alert` is reported, not an `AttributeError`.** Deploy and `--dry-run` fail a rule without `grouping` or `grouping.alert` with an error naming the rule and `configurations.sentinel.grouping.alert` ([#549](https://github.com/opentidehq/opentide/issues/549)).
- **`deploy --dry-run` shows Sentinel compile errors.** It shows the ARM request a deploy would send and lists a rule that would fail as `failed` with its `error`, exiting `1`, where it fell back to the configuration block and reported `completed` ([#545](https://github.com/opentidehq/opentide/issues/545)).
- **The `PRODUCTION` plan deploys what a merge commit changed.** On GitHub Actions and Azure Pipelines it diffs against HEAD's first parent, not the merged branch's head, which left those rules undeployed and pull-request jobs on the merge ref `skipped` ([#546](https://github.com/opentidehq/opentide/issues/546)).
- **`validate query --live` checks every reachable tenant by default.** With no `--plan` it checks `STAGING` and `PRODUCTION` tenants alike and `MANUAL` ones only when listed; rules that reach no configured tenant report `skipped` with exit `2` instead of `passed` ([#547](https://github.com/opentidehq/opentide/issues/547)).
- **Editors validate `rule::1.0` and `rule::1.1` side by side.** `setup vscode` maps `objects/**/*.yaml` to `.opentide/schemas/opentide.schema.json`, which applies the one revision schema `metadata.schema` selects instead of failing with "Matches multiple schemas", and removes the per-folder mappings earlier releases wrote ([#550](https://github.com/opentidehq/opentide/issues/550)).
- **The `rule::1.1` editor schema includes `metadata.reviewed`.** It accepts the same date and datetime forms as `opentide validate` ([#551](https://github.com/opentidehq/opentide/issues/551)).
- **CrowdStrike rules deploy with the right status.** Enabled rules deploy as `active` and disabled ones as `inactive`, where the status was inverted, and compiling a CrowdStrike rule no longer raises `AttributeError` ([#553](https://github.com/opentidehq/opentide/issues/553)).
- **A rule refused with `external_id_in_rule` fails every deploy path.** That covers `--platform`, `--skip-unconfigured` and direct deployer calls; MCP `deploy_rule` returns `status: failed` with an `error` for a refused or failed rule instead of a plain `deploy`, and error flags no longer leak between deploys in a long-lived process.
- **Bundled platform templates load with their `[[tenants]]` example uncommented.** The retired `proxy` key is gone, and the HarfangLab `type` and SentinelOne `url` and `account_id` placeholders are valid TOML.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0150--2026-10-16) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.15.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.15.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.14.2 — 14 October 2026

Security fix: `opentide setup skills` installs only from the pinned catalogue. Upgrade promptly if you use it.

**Install**

```bash
pip install opentide==0.14.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Security**

- **`setup skills` cannot be steered off the pinned catalogue.** A manifest `ref`, skill `slug` or tree path containing `..` could install another repository's `SKILL.md` files or write any file, a git hook included. A rejected ref falls back to `main`; a rejected slug or path aborts the install ([#483](https://github.com/opentidehq/opentide/pull/483)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0142--2026-10-14) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.14.2/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.14.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.14.1 — 14 October 2026

Documentation generation is fast again: 1.4 s instead of 722 s on a 265-object corpus.

**Install**

```bash
pip install opentide==0.14.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **Techniques under a nested `tags` mapping are no longer reported.** Techniques, actors and platform configurations are read from the fields their models declare. If pre-0.9 objects carry techniques under `tags:`, catalogue search and `opentide info` skip them until they move to the model's field; validation is unchanged.

**Fixed**

- **`generate docs` and `generate exports` are fast again.** On a 265-object corpus `generate docs` takes 1.44 s instead of 722 s and `generate exports` 0.61 s instead of 152 s, with byte-identical output, so there is nothing to regenerate ([#510](https://github.com/opentidehq/opentide/issues/510)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0141--2026-10-14) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.14.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.14.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.14.0 — 14 October 2026

Signal entities carry their stage, and `opentide migrate vocab-scope` updates them for you. Documentation generation finishes on large catalogues.

**Install**

```bash
pip install opentide==0.14.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide migrate vocab-scope --apply` to add the stage prefix to `objective.signals[].entities` and `threat.surface` values.
- If it exits `2`, set the stage by hand for each value it reports with candidates.
- If your rules name responders, declare those teams in a `[[responders]]` block in `deployment.toml`, so the editor offers them and `validate` rejects any other value.
- If you emptied `response.responders` to pass validation on 0.13.0, put the team back.
- Run `opentide generate schemas templates vocabs snippets`, so the editor offers the scoped values and your teams.

**Breaking**

- **`objective.signals[].entities` values carry their stage: `Host::Hostname`.** Seven keys, such as `Account`, are defined under two stages, so a bare name could not tell a host account from a cloud account. Stage ids are capitalised (`Host`, `Network`, `Cloud`), as in `threat.surface` ([#509](https://github.com/opentidehq/opentide/issues/509), [RFC 0005](https://github.com/opentidehq/specifications/blob/main/rfcs/0005-scoped-signal-entities.md)).
- **`response.responders` is a configuration enum, not a vocabulary.** The shipped vocabulary was empty, so every value failed validation; the `[[responders]]` teams in `deployment.toml` are the allowed values, declaring none leaves the field unconstrained, and `[deployment] default_responders` names the team for a rule without one ([#507](https://github.com/opentidehq/opentide/issues/507)).

**Added**

- **`opentide migrate vocab-scope` adds the stage prefix to scoped values.** It applies only what the vocabulary implies, reports a key defined under several stages with its candidates, exiting `2` while one is left, and keeps comments, quoting and layout.
- **`generate --help` names the four positional phases.** They are `schemas`, `templates`, `vocabs` and `snippets`, the cheap phases that refresh a stale editor schema.
- **`generate` reports what each phase costs.** It names the slowest phase and records timing even when a phase raises, so a job killed at a timeout shows how far it got ([#510](https://github.com/opentidehq/opentide/issues/510)).

**Changed**

- **`pip install opentide` includes the MCP server.** `mcp` is a base dependency, so `opentide mcp` runs on a bare install, and the `[mcp]` extra stays as an empty alias for configurations that name it ([#526](https://github.com/opentidehq/opentide/issues/526)).

**Fixed**

- **Documentation and export generation are 68× faster on 1497 objects.** They rescanned the whole catalogue for every object, so a `generate docs` phase exceeded a one-hour CI job timeout and `generate exports` took 395 s ([#510](https://github.com/opentidehq/opentide/issues/510)).
- **A relation is no longer attributed to the wrong object.** Ids were matched by substring, so `o-1` matched a signal referencing `o-186`; they are compared by equality, and UUID-shaped ids were never affected.
- **`validate` and `generate` resolve a vocabulary value the same way.** A repository green on `validate` could still produce degraded documentation: three `Security::*` surface keys resolved to a different entry and three more missed entirely ([#508](https://github.com/opentidehq/opentide/issues/508)).
- **A renamed deployment status keeps its behaviour.** A status resolves by the strategy it maps to, where resolving by its configured name made a renamed status silently take the wrong branch ([#506](https://github.com/opentidehq/opentide/issues/506)).
- **`mcp start` and `setup mcp` advise an install that helps.** With `mcp` unimportable they advised `pip install 'opentide[mcp]'`, which installs nothing; they name `pip install 'mcp>=1.28.1,<2'` and tell an incomplete environment from an incompatible `mcp` 2.x ([#526](https://github.com/opentidehq/opentide/issues/526)).
- **The documentation names the release it installs.** Four pages named 0.12.1 as the latest release beside their own 0.14.0 install command.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0140--2026-10-14) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.14.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.14.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.13.0 — 12 October 2026

`threat.surface` values carry their stage. Generated CI deploys only for pull requests to the default branch.

**Install**

```bash
pip install opentide==0.13.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide generate schemas templates vocabs snippets`, so the editor offers the stage-scoped `threat.surface` values.
- Prefix each `threat.surface` value with its stage: `Windows::Desktop` becomes `OS::Windows::Desktop`.
- Add `status` to each `configurations.<platform>` block that has none; `validate` reports a missing one as `status: Field required`.
- If a script reads `issues.issues` or `errors` from `opentide --json validate`, read `report.issues` instead.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so generated pipelines deploy and push only for pull requests to the default branch.

**Breaking**

- **`threat.surface` values carry their stage: `OS::Windows::Desktop`.** Five keys, such as `VPN` and `Wireless`, are defined under both `Infrastructure` and `Protocol`, so a bare name was ambiguous and they were unreachable; the enum carries all 900 values. Vocabulary entry keys are unchanged.
- **Platform configuration blocks require `status`.** A rule without `configurations.<platform>.status` passed `validate` and then crashed `deploy`; validation reports `status: Field required` with the field path.
- **`opentide --json validate` emits one document shape.** The report is always at `report`, and `--check <x>` narrows `checks` and adds `check` instead of moving the report to `issues`. The legacy `errors` map is removed: read `report.issues`.
- **A `[vocabulary]` block in `schema.toml` no longer adds entries.** Vocabularies are canonical in [specifications](https://github.com/opentidehq/specifications), where a missing entry is added.

**Fixed**

- **`threat.actors.name` accepts 220 more MISP clusters.** It is pinned to `actors::1.1`, so a correctly authored MISP cluster UUID is no longer reported as an unknown vocabulary value; `actors::1.0` keys are unaffected.
- **`setup skills --install` accepts every bundled authoring skill.** Three of the four, such as `opentide-detection-rule`, were missing from the discovery catalogue and failed as an unknown slug, although the default set installed them.

**Security**

- **Only pull requests to the default branch deploy and push.** A pull request between two feature branches deployed detections to the live staging tenant and committed to the default branch; six generated GitLab, GitHub and Azure jobs check the target branch.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0130--2026-10-12) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.13.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.13.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.12.1 — 9 October 2026

A missing credential is logged once, not once per object.

**Install**

```bash
pip install opentide==0.12.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide setup ci <github|gitlab|azure> --yes`, so the live query job guards only the `$VAR` names in the enabled platform file and exits `2` when one is unset.

**Fixed**

- **Each unset configuration variable is logged once.** It was logged once per object; the live check still ends on the FATAL panel that names those variables.
- **Generated CI checks only the platform file's `$VAR` names.** It treated every `$VAR` in the bundled sample as required; the guard reads the enabled platform file, ignores comments and literal values, and exits `2` on a skip, so exit `0` means the tenant check ran.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0121--2026-10-09) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.12.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.12.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.12.0 — 9 October 2026

The MCP server starts with `opentide mcp start`. The `opentide-mcp` command is removed.

**Install**

```bash
pip install opentide==0.12.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you use the MCP server, run `opentide setup mcp` to regenerate its configuration with `opentide mcp start`.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so a live query job runs only when every required credential variable is set.
- Run `opentide generate` to regenerate schemas without a string vocabulary enum on `threat.chaining`.

**Breaking**

- **`opentide-mcp` is removed: start the server with `opentide mcp start`.** The console script has no alias. `opentide setup mcp` writes `command: opentide` and `args: ["mcp", "start"]`, and `opentide mcp` with no subcommand prints help and exits ([#460](https://github.com/opentidehq/opentide/issues/460)).

**Fixed**

- **Splunk `[[modifiers]]` loads as an array of tables.** A configuration error during engine load is reported as that error, not only as a missing `declare` ([#466](https://github.com/opentidehq/opentide/issues/466)).
- **Generated schemas put no string enum on `threat.chaining`.** Neither its items nor the array node carry one, and `list[str]` vocabulary fields keep `items.enum` ([#468](https://github.com/opentidehq/opentide/issues/468)).
- **Stage-prefix suggestions strip the prefix using the field name.** That holds when the caller passes `surface::1.0`, and MISP actor UUIDs still get no suggestion ([#467](https://github.com/opentidehq/opentide/issues/467)).
- **A retired `[tenants.setup] proxy` key fails the live query check.** Its message names `opentide --proxy`: the retirement covers platform tenant configuration, not only `[cve].proxy` ([#469](https://github.com/opentidehq/opentide/issues/469)).
- **`--live` fails when a credential is still an unsubstituted `$VARIABLE`.** Generated CI runs that job only when every required credential variable is set ([#471](https://github.com/opentidehq/opentide/issues/471)).
- **Vocabulary and cross-object findings record `yaml_line`.** Validate findings point at their line, list indexes such as `actors[0]` included; lint findings are unchanged ([#470](https://github.com/opentidehq/opentide/issues/470)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0120--2026-10-09) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.12.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.12.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.11.0 — 7 October 2026

`validate query --live` checks queries on your tenant. Plain `validate query` no longer scans query text.

**Install**

```bash
pip install opentide==0.11.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide setup ci <github|gitlab|azure> --yes`, so generated pipelines pass `--live` and pin this release.
- Run `opentide generate`, so optional vocabulary lists in generated schemas include `items.enum`.

**Breaking**

- **Bare `opentide validate query` exits `1` and names `--live`.** It does not scan query text: `--live` checks the tenant, a missing SDK or plan fails that check, and CrowdStrike and HarfangLab stay unsupported ([#456](https://github.com/opentidehq/opentide/issues/456)).
- **MCP `validate_query` refuses unless `live` is true.** With `live: true` it checks the catalogue rules for the platform against the tenant ([#456](https://github.com/opentidehq/opentide/issues/456)).

**Added**

- **`opentide generate` runs several named phases in one invocation.** `opentide generate schemas templates vocabs snippets` runs them in that order, and `docs`, `exports`, `extract` and `inflight` stay subcommands ([#455](https://github.com/opentidehq/opentide/issues/455)).

**Changed**

- **Generated pipelines pass `--live` and skip platforms without credentials.** GitHub, GitLab and Azure pipelines skip a platform when every credential variable for it is empty ([#456](https://github.com/opentidehq/opentide/issues/456)).
- **Generated schemas stamp `items.enum` on optional vocabulary lists.** Each branch of a string-or-list union gets it too ([#450](https://github.com/opentidehq/opentide/issues/450)).
- **The bundled actors vocabulary matches the specifications snapshot.** That snapshot is refreshed from the live MISP galaxy ([opentidehq/specifications#34](https://github.com/opentidehq/specifications/issues/34)).

**Fixed**

- **Validation findings print `file:line` when `yaml_line` is set** ([#451](https://github.com/opentidehq/opentide/issues/451)).
- **`validate --check` returns only that check's issues.** Parse findings belong to the schema check ([#452](https://github.com/opentidehq/opentide/issues/452)).
- **Unknown `sharing.toml` keys name `[[misp]]`** ([#453](https://github.com/opentidehq/opentide/issues/453)).
- **Surface suggestions try the exact de-prefixed key first** ([#454](https://github.com/opentidehq/opentide/issues/454)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0110--2026-10-07) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.11.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.11.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.10.0 — 6 October 2026

Signals reference the log sources in `visibility.toml`, technique lists are called `mitre_attack`, and `--proxy` sets an HTTP proxy.

**Install**

```bash
pip install opentide==0.10.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide generate` to regenerate editor schemas and templates.
- Rename threat and objective technique lists to `mitre_attack`.
- Make each signal's `data.logsources` a log source name from `visibility.toml`.
- Set each signal's `severity` to `Informational`, `Low`, `Medium`, `High` or `Critical`.
- If your configuration sets `[proxy]`, `[cve].proxy` or a tenant's `setup.proxy`, replace it with `opentide --proxy http://[user:pass@]host:port`.
- Run `opentide setup ci <github|gitlab|azure> --yes`, so the generated install pin is exact.

**Breaking**

- **Threat and objective technique lists are `mitre_attack`.** They are pinned to `att&ck::1.1`, `att&ck` and `attack` are not accepted, and actor values stay scoped (`att&ck::G0007`).
- **Signal log sources are names from `visibility.toml`.** `signals[].data.logsources` come from the workspace `visibility.toml`, and the `datasources` pin on that field is gone.
- **Signal `severity` uses alert labels.** It takes `Informational` through `Critical` from `alert_severity::1.0`, while threat `severity` keeps the incident vocabulary.
- **Proxy keys in configuration are errors: use `opentide --proxy`.** `opentide --proxy http://[user:pass@]host:port` sets `HTTP_PROXY` and `HTTPS_PROXY` for the run, and a `[proxy]`, `[cve].proxy` or tenant `setup.proxy` key fails with a message naming the flag.

**Added**

- **`python -m opentide` starts the CLI.** `python -m opentide.mcp_server` starts the MCP server.
- **`opentide info` reports object files that failed to load.** It prints how many failed, and `--strict` exits non-zero when any did.

**Changed**

- **`objective.composition` is the required composition block.** A root `composition` block is accepted and ignored, and templates emit the block once, under `objective`.
- **`detection_model` accepts an objective UUID or a signal UUID.**
- **A `visibility.toml` asset's `custom_details` accepts strings, booleans and numbers.**
- **The generated Sentinel schema no longer requires `grouping` or `entities`.**
- **`opentide setup ci` pins the installed version.** Generated pipelines install `opentide==<installed version>`.

**Fixed**

- **A `schema.toml` vocabulary extension applies during validation.** Extensions are looked up by field name.
- **`opentide lint` reports an unreadable file instead of crashing.**
- **`opentide setup vscode` accepts JSONC.** It reads comments and trailing commas, and names the file when the JSON is still invalid.
- **Duplicate YAML keys are rejected with the key and line.**

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#0100--2026-10-06) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.10.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.10.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.9.0 — 5 October 2026

Rule reviews: rules record `metadata.reviewed`, and `opentide rules unreviewed` lists the ones due.

**Install**

```bash
pip install opentide==0.9.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide generate` to regenerate editor schemas and templates, so the editor accepts `metadata.reviewed` on `rule::1.1` and checks techniques against `att&ck::1.1` and logsources against `datasources::1.1`.

**Added**

- **`rule::1.1` records an optional `metadata.reviewed` date.** It takes an ISO 8601 date or datetime, and `rule::1.0`, threats and objectives still reject it. Validate, deploy, share and template generation never write it ([#437](https://github.com/opentidehq/opentide/issues/437), [#438](https://github.com/opentidehq/opentide/pull/438)).
- **`opentide rules unreviewed` lists rules due for review.** With `--older-than 90d` it lists `rule::1.0` as `schema`, a `rule::1.1` with no review as `absent` and a review older than the window as `stale`; it exits `0` when the window parses ([#437](https://github.com/opentidehq/opentide/issues/437)).

**Changed**

- **Techniques validate against `att&ck::1.1`, ATT&CK 19.2.** Objective logsources validate against `datasources::1.1`, and the bundled ATT&CK, groups, datasources and mitigations match upstream 19.2 ([#392](https://github.com/opentidehq/opentide/issues/392), [#445](https://github.com/opentidehq/opentide/pull/445)).

**Fixed**

- **`share push` publishes a retracted object again.** A matching content hash skips the push only when the ledger line is `synced`, and preview no longer reports an update that push then skips ([#385](https://github.com/opentidehq/opentide/pull/385)).
- **Deploy on a deep git history no longer raises `RecursionError`.** A history deeper than the Python recursion limit aborted the diff; commit loading records the immediate parent ([#369](https://github.com/opentidehq/opentide/pull/369)).

**Security**

- **CrowdStrike and Defender authentication no longer log credentials.** CrowdStrike logged the token response and Defender the bearer token or a client-secret prefix, which `--json` and the MCP server send to stderr, where a CI reader could reuse them ([#441](https://github.com/opentidehq/opentide/pull/441)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#090--2026-10-05) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.9.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.9.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.8.2 — 2 October 2026

A faster object index in the SDK, and vocabulary files keep dotted keys quoted.

**Install**

```bash
pip install opentide==0.8.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **`Opentide.Models.FlatIndex` is built once per registry snapshot.** Dropping the registry cache drops it too, so a rebuilt index cannot serve the previous objects ([#436](https://github.com/opentidehq/opentide/pull/436)).
- **Extraction runners accept keyword arguments.** `run_extract` and `run_extract_import` forward them, and the CLI passes none, so an existing `run()` still works; an unexpected keyword raises `TypeError` naming the module ([#436](https://github.com/opentidehq/opentide/pull/436)).

**Fixed**

- **Vocabulary writers quote dotted list keys.** They write `"tide.vocab.stages"` instead of a bare dotted key TOML reads as nested tables, and a file that already nests the stages under `tide.vocab` is still read ([#436](https://github.com/opentidehq/opentide/pull/436)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#082--2026-10-02) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.8.2/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.8.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.8.1 — 1 October 2026

Generated GitLab pipelines wait for query validation before deploying, as GitHub and Azure already did.

**Install**

```bash
pip install opentide==0.8.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you use GitLab, run `opentide setup ci gitlab --yes`, so query validation gates `generate` and deploy.

**Fixed**

- **Generated GitLab pipelines wait for query validation before deploying.** The `generate` job needs `validate` and every `validate_query_*` job, so a failed `opentide validate query` no longer starts deploy ([#429](https://github.com/opentidehq/opentide/issues/429)).
- **The generated GitLab inflight shell quotes `$CI_DEFAULT_BRANCH`.** It exits if `cd` into the worktree fails, and `gitlab-ci-verify` (ShellCheck) and glint accept the file ([#430](https://github.com/opentidehq/opentide/issues/430)).
- **Generated GitLab pipelines omit a document job with no commands.** The job and its `document` stage are left out, instead of an empty `script` GitLab rejects ([#430](https://github.com/opentidehq/opentide/issues/430)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#081--2026-10-01) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.8.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.8.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.8.0 — 30 September 2026

Generated pipelines gate deploys on strict validation and lint. Object files without a `uuid` fail validation.

**Install**

```bash
pip install opentide==0.8.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Run `opentide setup ci <github|gitlab|azure> --yes` to pick up the strict gates and the `--skip-unconfigured` deploy.
- Give every object file a `uuid`: one without fails validation with `missing_uuid`.
- If you use Azure Repos, add a build validation policy on the default branch, so a pull request sets `Build.Reason` to `PullRequest`; the pipeline file cannot create it.

**Breaking**

- **An object file with no `uuid` fails validation.** The schema check reports `missing_uuid`, and an empty catalogue still exits `0` ([#397](https://github.com/opentidehq/opentide/issues/397)).

**Added**

- **`opentide deploy --skip-unconfigured` passes a plan with no tenants.** It exits `0` when no platform in the plan has a `[[tenants]]` block, and a plan mixing configured and unconfigured platforms still fails with `Cannot deploy:` ([#408](https://github.com/opentidehq/opentide/issues/408)).
- **Generated GitHub deploy jobs map platform credentials from `secrets`.** Each credential the bundled platform files name comes from `secrets`, GitLab and Azure read the same names from the project variable store, and there is no `OPENTIDE_SECRETS` variable ([#408](https://github.com/opentidehq/opentide/issues/408)).

**Changed**

- **Generated gates run `opentide validate --strict` and `opentide lint --strict`.** Deploy runs `--dry-run`, then `opentide deploy --plan <PLAN> --skip-unconfigured` ([#409](https://github.com/opentidehq/opentide/issues/409), [#408](https://github.com/opentidehq/opentide/issues/408)).
- **Azure pipelines run on `ubuntu-latest` and trigger on every branch.** A topic-branch push still validates, and the staging deploy stays gated on `Build.Reason` `PullRequest` ([#398](https://github.com/opentidehq/opentide/issues/398)).
- **`lint` prints `ISSUES` when it has findings.** The exit code stays `0` unless `--strict`, and JSON keeps `"ok": true`.
- **MCP `get_chaining` returns threat, objective and rule lineage.** It follows `objective.threats`, `rule.detection_model` and threat-to-threat links into `lineage`, and a non-empty `threat.chaining` map stays in `graph` ([#407](https://github.com/opentidehq/opentide/issues/407)).

**Fixed**

- **`deploy --plan STAGING` works on a detached pull-request checkout.** It fetches `origin` by name instead of dying with `list index out of range` ([#402](https://github.com/opentidehq/opentide/issues/402), [#415](https://github.com/opentidehq/opentide/issues/415)).
- **The inflight prune job creates `.opentide/inflight` before `git add`.** A repository that never committed that directory no longer exits 128 ([#403](https://github.com/opentidehq/opentide/issues/403)).
- **`setup skills` downloads every file under `skills/<slug>/`.** It renders `AGENTS.md` from the package template, and the four authoring skills it installs from the package describe `rule::1.0`, `objective::1.0` and `threat::1.0` ([#399](https://github.com/opentidehq/opentide/issues/399), [#405](https://github.com/opentidehq/opentide/issues/405)).
- **`setup repo` keeps empty directories and names every enabled platform** ([#400](https://github.com/opentidehq/opentide/issues/400), [#404](https://github.com/opentidehq/opentide/issues/404)).
  - Empty scaffold directories get a `.gitkeep`.
  - The README lists one `deploy --platform <name> --dry-run` per enabled platform.
  - `--name`, `--org` or `--description` on an existing `README.md` keeps the file and warns.
- **`generate docs` writes the section indexes for an empty folder.** `rules/README.md`, `objectives/README.md` and `threats/README.md` are written when the folder has no objects ([#401](https://github.com/opentidehq/opentide/issues/401)).
- **The installation pages name 0.8.0 as the latest release** ([#406](https://github.com/opentidehq/opentide/issues/406)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#080--2026-09-30) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.8.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.8.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.7.0 — 29 September 2026

MISP sharing: `opentide share` publishes threats, objectives and rules as MISP events.

**Install**

```bash
pip install opentide==0.7.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you already generated a workflow, run `opentide setup ci <github|gitlab|azure> --yes` again, so a GitHub production job compares `github.ref` to a literal branch ref.
- If that pipeline should run `opentide share push --changed` on the default branch, add `--sharing` to the command.

**Added**

- **`opentide share` publishes Tide objects to MISP.** Each threat, objective or rule is one MISP Event, and the subcommands are `push`, `preview`, `status`, `retract` and `targets`. `preview` and `status` make no request, `preview` needs no API key, and the key is never printed ([#184](https://github.com/opentidehq/opentide/issues/184), [#371](https://github.com/opentidehq/opentide/issues/371), [#372](https://github.com/opentidehq/opentide/issues/372)).
- **`sharing.toml` holds the MISP destinations.** `.opentide/configurations/sharing.toml` merges `[[misp]]` blocks by `name`; `opentide validate --check sharing-config` checks it, and `share push` runs the same check ([#370](https://github.com/opentidehq/opentide/issues/370)).
- **Successful shares are recorded in `.opentide/states/sharing.jsonl`.** A skip or a failure leaves the file unchanged, and setup gitignores `.opentide/states/` ([#373](https://github.com/opentidehq/opentide/issues/373)).
- **`opentide share` exit codes tell failures apart.** Exit `2` means every failure was authentication or connectivity, and exit `3` means the run both succeeded and failed.
- **`--sharing` adds a share job to generated pipelines.** `opentide setup` and `setup ci` take `--sharing` / `--no-sharing`, off by default; the job runs `opentide share push --changed` after generate on a push to the default branch, and deploy does not wait for it ([#375](https://github.com/opentidehq/opentide/issues/375)).

**Changed**

- **Generated GitHub workflows compare `github.ref` to a literal ref.** A regenerated workflow compares it with `'refs/heads/<branch>'`, because `format()` with only the format string is not a valid Actions expression.

**Fixed**

- **`--json` and usage errors no longer print `pymisp loaded properly`.** Importing the CLI no longer imports PyMISP.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#070--2026-09-29) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.7.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.7.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.6.4 — 28 September 2026

GitHub production deploys run again, and re-running setup keeps your edited README, `.gitignore` and platform comments.

**Install**

```bash
pip install opentide==0.6.4
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you generated a workflow with `opentide setup ci`, regenerate it with `opentide setup ci github` (or `gitlab` or `azure`), so production deploy and the checkout depth match this release.

**Fixed**

- **`generate` names a missing detection model.** It exits `1` with a JSON `message` that names the missing `detection_model` UUID, instead of empty stdout and a bare `Exception` ([#352](https://github.com/opentidehq/opentide/issues/352)).
- **MCP `deploy_rule` reports an unknown or tenantless platform.** It returns a structured failure instead of `KeyError` or `TypeError`, and `deployment_status` is `deployed: false` when the config has no `external_id` and no tenants ([#345](https://github.com/opentidehq/opentide/issues/345)).
- **`--json setup` quotes the path it would write.** A target of `.` no longer reads as `..` ([#346](https://github.com/opentidehq/opentide/issues/346)).
- **Explorer pages are offered only for GitHub.** GitLab and Azure write no Explorer job and warn that the pages were not written, instead of skipping them silently ([#347](https://github.com/opentidehq/opentide/issues/347)).
- **GitHub production deploy runs when staging is skipped.** The generated production job needs `generate`, so a push to the default branch deploys. Deploy jobs on GitHub, GitLab and Azure fetch full history, and name a missing parent commit instead of a bare SHA ([#348](https://github.com/opentidehq/opentide/issues/348)).
- **`setup --yes --ci none` writes no pipeline.** It scaffolds the repository, `setup ci none` is rejected, and CI-only flags without `github`, `gitlab` or `azure` are named in warnings ([#349](https://github.com/opentidehq/opentide/issues/349)).
- **Re-running setup keeps your edits.** An edited `README.md`, `.gitignore` and the comments in an existing platform toml survive, and `setup ci` still replaces the workflow ([#350](https://github.com/opentidehq/opentide/issues/350)).
- **`lint --fix` reports metadata on the path it renamed.** A second `--fix` does not rename that file again ([#353](https://github.com/opentidehq/opentide/issues/353)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#064--2026-09-28) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.6.4/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.6.4)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.6.3 — 24 September 2026

CI diff plans say what is wrong instead of crashing.

**Install**

```bash
pip install opentide==0.6.3
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **A missing tip SHA names the variable to set.** A CI diff plan whose `CI_COMMIT_SHA`, `GITHUB_SHA` or `BUILD_SOURCEVERSION` is unset exits `1` and names that variable, instead of `'NoneType' object has no attribute 'encode'` ([#339](https://github.com/opentidehq/opentide/issues/339)).
- **Azure `STAGING` names its missing pull-request variables.** Without `SYSTEM_PULLREQUEST_SOURCEBRANCH` or `SYSTEM_PULLREQUEST_TARGETBRANCHNAME` it exits `1` naming them, before any fetch, instead of `KeyError while compiling the deployment plan` or, with no remote, `No git repository was found at origin` ([#339](https://github.com/opentidehq/opentide/issues/339)).
- **A pull-request ref missing from `origin` is named.** GitHub or Azure `STAGING` exits `1` with `Could not find git ref origin/<name>` instead of `Invalid object name` ([#339](https://github.com/opentidehq/opentide/issues/339)).
- **`DEBUG`, `MANUAL` and `ALWAYS` are refused as CI diff plans.** Under CI they exit `1` with `Deployment plan <NAME> is not a CI diff plan. Use STAGING, PRODUCTION, or FULL.`; `ALWAYS` is no longer an alias of `FULL`, which is unchanged ([#339](https://github.com/opentidehq/opentide/issues/339)).
- **GitLab merged-result commits with one parent no longer fail.** The plan keeps `CI_COMMIT_SHA` as the tip and exits `0` when both SHAs are in the checkout, instead of `list index out of range` ([#339](https://github.com/opentidehq/opentide/issues/339)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#063--2026-09-24) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.6.3/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.6.3)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.6.2 — 24 September 2026

GitLab and GitHub diff plans report a missing commit or variable instead of crashing.

**Install**

```bash
pip install opentide==0.6.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **GitLab diff plans report a missing base commit.** `STAGING` and `PRODUCTION` with an unset or unknown base SHA exit `1` with `No Source Commit Found` instead of `FATAL: 'Repo' object has no attribute 'lookup_ref'`, and still succeed when both SHAs are in the checkout ([#333](https://github.com/opentidehq/opentide/issues/333)).
- **GitHub `STAGING` asks for the GitHub pull-request variables.** Without `GITHUB_HEAD_REF` and `GITHUB_BASE_REF` it exits `1` with a message naming them, instead of Azure variable names and `KeyError while compiling the deployment plan` ([#334](https://github.com/opentidehq/opentide/issues/334)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#062--2026-09-24) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.6.2/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.6.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.6.1 — 23 September 2026

CI deploys pick up changed rule files that sit directly in `objects/rules/`.

**Install**

```bash
pip install opentide==0.6.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **CI plans deploy a changed rule file directly in `objects/rules/`.** `STAGING` and `PRODUCTION` include a changed `objects/rules/*.yaml` (or `.yml`) that 0.6.0 left out of the plan; a file under `objects/rules/<subfolder>/` stays out, and the existing warning names it ([#318](https://github.com/opentidehq/opentide/issues/318)).

**Fixed**

- **A diff plan outside a git checkout points at `--plan FULL`.** `deploy --plan STAGING` or `PRODUCTION` still exits `1`, but names the directory it searched instead of `No git repository was found at None`; `FULL` still needs no checkout ([#310](https://github.com/opentidehq/opentide/issues/310)).
- **`setup --path .` scaffolds the directory you run it in.** From a subdirectory of a git checkout it scaffolds that directory, not the git root, and an explicit `--repo` still replaces `.` ([#324](https://github.com/opentidehq/opentide/issues/324)).
- **`setup --no-promotion` and `--promotion-target` work without `--ci`.** A plain `opentide setup` writes `[promotion]` in `.opentide/configurations/deployment.toml` from them ([#325](https://github.com/opentidehq/opentide/issues/325)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#061--2026-09-23) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.6.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.6.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.6.0 — 23 September 2026

Commands work from any folder in your workspace, and `deploy` handles a workspace with no rules or tenants yet.

**Install**

```bash
pip install opentide==0.6.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you generated CI with `opentide setup ci`, regenerate it with `opentide setup ci <github|gitlab|azure> --yes`, so `--default-branch` matches the branch you deploy from.
- If a script reads `note` from `opentide --json setup mcp --generic`, read `advice` instead.

**Breaking**

- **`setup mcp --generic` reports its instruction as `advice`, not `note`.** Human output prints the copy-the-file instruction too ([#292](https://github.com/opentidehq/opentide/issues/292)).
- **SDK: `ValidationScope.path_basenames` is removed.** A path target matches only the object's own file, through `ValidationScope.matches_file()`, and the registry index has a `file_paths` map from UUID to the file each object was read from ([#297](https://github.com/opentidehq/opentide/issues/297)).

**Changed**

- **`opentide --json validate` names the workspace it read.** The directory is under `workspace`, and a full run that finds no objects still exits `0`, with a message that names that directory ([#294](https://github.com/opentidehq/opentide/issues/294)).

**Fixed**

- **Commands find the workspace from any folder inside it.** The CLI, SDK and MCP server stop at the nearest directory holding `.opentide/` or `objects/`, so a nested workspace is found and `validate --strict` no longer passes having checked nothing ([#294](https://github.com/opentidehq/opentide/issues/294)).
- **`validate --file` with a path checks only that file.** A bare file name still matches in every subfolder; issues name the object's own file, and the SDK's `rule.file` points at it ([#297](https://github.com/opentidehq/opentide/issues/297)).
- **Human output shows what `--json` carries** ([#292](https://github.com/opentidehq/opentide/issues/292)).
  - bracketed text: `[deploy, validate]`, `[error]`, `opentide[sentinel]`
  - each result's `advice` and `detail`
  - `lint` findings, as `[check] path: message`
- **`info` subcommands print the section you ask for.** `info rules`, `info threats`, `info objectives` and `info coverage --technique …` list their objects instead of the plain `info` summary ([#293](https://github.com/opentidehq/opentide/issues/293)).
- **SDK `rule.metadata.schema` returns the schema id.** It returns `"rule::1.0"`, not Pydantic's `BaseModel.schema` method ([#298](https://github.com/opentidehq/opentide/issues/298)).
- **`generate docs` writes an actor's stage as `att&ck`, not `('att&ck',)`** ([#296](https://github.com/opentidehq/opentide/issues/296)).
- **Splunk frequency warnings appear only where they apply.** A repository that does not use Splunk no longer logs them, and an unset `frequency_scheduling` keeps the mode it deployed with before: `current` for a legacy `[setup]` table, `random` for a `[[tenants]]` entry ([#295](https://github.com/opentidehq/opentide/issues/295)).
- **`deploy` without `objects/rules/` reports `skipped`.** It exits `0` and contacts no platform, instead of failing with `Errno 2` ([#300](https://github.com/opentidehq/opentide/issues/300)).
- **`deploy` names the rule files in subfolders it skips.** Files under `objects/rules/<subfolder>/` are still not deployed, and every plan warns once and names them ([#300](https://github.com/opentidehq/opentide/issues/300), [#312](https://github.com/opentidehq/opentide/issues/312)).
- **An enabled platform without tenants names the file to edit.** `deploy` and `validate query --live` exit `1` before any engine loads, instead of a bare `Exception`, and `--dry-run` previews payloads and warns ([#314](https://github.com/opentidehq/opentide/issues/314)).
- **`setup --ci` takes `--default-branch`, as `setup ci` does.** Without the flag, a repository with no `origin/HEAD` gets its checked-out branch, ahead of `init.defaultBranch` and `main`, so a `trunk`-only repository no longer gets a pipeline on `main` ([#288](https://github.com/opentidehq/opentide/issues/288)).
- **`setup` prints the warnings of its steps.** The one-shot `setup --ci <provider>` shows the CI step's `WARNING` lines, and `--json` puts them in the top-level `warnings` too ([#308](https://github.com/opentidehq/opentide/issues/308)).
- **`--no-promotion` and `--promotion-target` take effect.** They write `[promotion]` in `.opentide/configurations/deployment.toml`, so `--promotion-target STAGING` no longer promotes to `PRODUCTION`; a flag that disagrees with an existing table exits `2` ([#307](https://github.com/opentidehq/opentide/issues/307)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#060--2026-09-23) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.6.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.6.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.5.0 — 23 September 2026

Threats written to `threat::1.0` validate: `impact` and `leverage` are lists.

**Install**

```bash
pip install opentide==0.5.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- Rewrite each single-string `impact` or `leverage` (`impact: Data Breach`) as a list with one item per vocabulary name, before you upgrade a pipeline.
- Run `opentide generate`, so threats you create start from the list template.
- If your CI patches the installed `opentide` model to accept lists, drop that step.

**Breaking**

- **`threat.impact` and `threat.leverage` are non-empty lists of vocabulary names.** A single string fails with `must be a YAML list of … vocabulary names`, and so does a value or item that joins several names with `;` ([#189](https://github.com/opentidehq/opentide/issues/189)). Give every name its own item and keep them all ([Troubleshooting](./troubleshooting.md)).
- **SDK: `ThreatBody.impact` and `.leverage` are `list[str]`.** Threat templates, editor schemas (`type: array`, `minItems: 1`) and the explorer bundle carry both fields as lists ([#189](https://github.com/opentidehq/opentide/issues/189)).

**Fixed**

- **Threats written to the `threat::1.0` spec validate.** `impact: [Data Breach, Identity Theft]` no longer fails with `Input should be a valid string`, and `validate` no longer suggests a single name for a `;`-joined value, which would drop the others ([#189](https://github.com/opentidehq/opentide/issues/189)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#050--2026-09-23) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.5.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.5.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.4.0 — 22 September 2026

Fixes for first-run crashes and tracebacks. `validate query` checks syntax offline by default.

**Install**

```bash
pip install opentide==0.4.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you generated CI with `opentide setup ci`, regenerate it with `opentide setup ci <github|gitlab|azure> --yes` to pick up the fixed templates, including the inflight job under **Security**.
- If you installed the pre-commit hook with `opentide setup hooks`, run `opentide setup hooks --yes`, so the hook validates the commit rather than `OPENTIDE_REPO_ROOT`.
- If you deploy to Splunk or Carbon Black, run `opentide validate --strict` and give each rule it reports a non-blank `query`.
- If a pipeline runs `validate query` against a tenant, add `--live` to keep the round-trip.

**Breaking**

- **`validate query` checks syntax offline by default.** It checks KQL, SPL, S1QL and Lucene with no SDK, credentials or network; the tenant round-trip is `validate query --live` ([#239](https://github.com/opentidehq/opentide/issues/239)).
- **Splunk and Carbon Black rules need a non-blank `query`.** A missing or blank `query` fails validation instead of deploying nothing ([#233](https://github.com/opentidehq/opentide/issues/233), [Upgrading to 0.4.0](./concepts/platforms.md)).

**Changed**

- **CrowdStrike and HarfangLab `validate query` returns the normal envelope.** It reports `ok` and `status` with `supported: false`, instead of a bare payload ([#247](https://github.com/opentidehq/opentide/issues/247)).
- **`opentide --json setup` without `--yes` refuses to start the wizard.** It exits non-zero with one JSON error instead ([#255](https://github.com/opentidehq/opentide/issues/255)).
- **MCP `search` always returns a list.** `platform=` matches the configuration key exactly, and `coverage` for a parent technique includes sub-technique rules and reports `matched_techniques` ([#252](https://github.com/opentidehq/opentide/issues/252), [#253](https://github.com/opentidehq/opentide/issues/253)).
- **MCP `opentide://vocabularies` is an index.** It lists `metadata`, `entry_count` and `uri`; entries live at `opentide://vocabularies/{name}` ([#254](https://github.com/opentidehq/opentide/issues/254)).
- **MCP `run_query` is an explicit stub.** It returns `stub: true` and `rows: null` rather than a successful empty result ([#258](https://github.com/opentidehq/opentide/issues/258)).
- **`mcp` is pinned `<2`, and `fastmcp` is not a dependency.** `opentide[sentinel]` declares the Azure packages it imports ([#256](https://github.com/opentidehq/opentide/issues/256)).

**Deprecated**

- **Positional `PATH` on `setup` subcommands is deprecated.** Use `--path` / `-C` instead; giving both is a usage error ([#248](https://github.com/opentidehq/opentide/issues/248)).

**Fixed**

- **`deploy metadata` and `generate inflight prune` skip their parent command.** They no longer run it first: a live deploy, or a second JSON document on stdout ([#243](https://github.com/opentidehq/opentide/issues/243)).
- **`info coverage --technique T1059` parses in either argument order** ([#257](https://github.com/opentidehq/opentide/issues/257)).
- **`generate docs --changed` no longer misses changes or crashes without a commit.** `generate inflight` finds changes the same way ([#241](https://github.com/opentidehq/opentide/issues/241), [#251](https://github.com/opentidehq/opentide/issues/251)):
  - on a trunk other than `main`
  - on a pushed feature branch
  - in untracked rules and non-ASCII file names
  - in a workspace nested inside the checkout
- **`generate extract sentinel|defender` names what is missing.** It reports the missing extra, tenant or key instead of failing at import ([#242](https://github.com/opentidehq/opentide/issues/242)).
- **`opentide generate explorer` is registered.** The GitHub CI template calls it instead of the nonexistent `opentide explorer build` ([#202](https://github.com/opentidehq/opentide/issues/202)).
- **Sentinel-only runs load only the Sentinel engine.** An engine that fails to load is reported instead of ending `deploy` with a traceback ([#246](https://github.com/opentidehq/opentide/issues/246)).
- **`validate --file objects/rules/x.yaml` honours the directory.** A path no longer matches a same-named file elsewhere, in the ID check and the MCP `validation_report` tool too ([#240](https://github.com/opentidehq/opentide/issues/240)).
- **Unparseable object YAML is a `yaml_parse` issue, not a traceback** ([#250](https://github.com/opentidehq/opentide/issues/250)).
- **Generated inflight jobs push on GitLab and Azure.** GitHub and Azure jobs target the repository's default branch instead of `main`, and concurrent inflight jobs retry instead of failing or dropping each other's shards ([#244](https://github.com/opentidehq/opentide/issues/244)).
- **The pre-commit hook validates the commit being made.** It checks that worktree rather than `OPENTIDE_REPO_ROOT`, covers nested and multiple workspaces, fails when its workspace is gone, and is not installed into a user-wide `core.hooksPath` ([#249](https://github.com/opentidehq/opentide/issues/249)).
- **`setup --path DIR --yes <subcommand>` applies both flags.** Every `setup` subcommand takes `--path` / `-C` and `--yes` / `-y`, and other `setup` options there are refused without hiding the subcommand's `--help` ([#248](https://github.com/opentidehq/opentide/issues/248)).
- **`--no-color`, `NO_COLOR`, `FORCE_COLOR=0` and `PY_COLORS=0` strip every ANSI escape.** That covers Typer help and usage errors on CI runners that force colour ([#282](https://github.com/opentidehq/opentide/pull/282)).
- **MCP `coverage` and actor search read `rule.techniques` and `threat.actors`.** UUID searches honour the other filters and ignore case, in `search` and `get_chaining` ([#252](https://github.com/opentidehq/opentide/issues/252)).
- **MCP schemas and templates resolve.** `opentide://schemas/rule` no longer returns `{}`, versioned template IDs resolve, and vocabularies are JSON rather than Pydantic `repr()` strings ([#254](https://github.com/opentidehq/opentide/issues/254)).
- **MCP `validate_query` reports real findings.** It no longer returns `valid: true` for any string ([#245](https://github.com/opentidehq/opentide/issues/245)).
- **`opentide-mcp` without the `mcp` extra prints the install line.** It no longer ends in a traceback, and `opentide setup mcp` warns when the extra is missing ([#256](https://github.com/opentidehq/opentide/issues/256)).
- **`splunk::2.x` rules map the same way in `validate` and `deploy`.** `search` and `cron_schedule` map onto `query` and `scheduling`, and a migrated `cron_schedule` is scheduled ([#233](https://github.com/opentidehq/opentide/issues/233)).
- **Tutorial and CLI reference samples match live output** ([#247](https://github.com/opentidehq/opentide/issues/247)).

**Security**

- **The GitHub inflight job no longer lands pull requests unreviewed.** In 0.3.0 it pushed an up-to-date pull request's head to the default branch; inflight jobs on every CI commit only `.opentide/inflight/` shards, from a worktree of the default branch ([#244](https://github.com/opentidehq/opentide/issues/244)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#040--2026-09-22) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.4.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.4.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.3.0 — 21 September 2026

Dependency update: cryptography 50.x (CVE-2026-69247) and Typer 0.27.

**Install**

```bash
pip install opentide==0.3.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **Runtime floors rise to cryptography 50.x and typer 0.27.** The cryptography upgrade is 50.0.1 (CVE-2026-69247), and typer 0.27 has no `all` extra: rich, shellingham and colorama are its default dependencies ([#235](https://github.com/opentidehq/opentide/pull/235)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#030--2026-09-21) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.3.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.3.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.2.1 — 18 September 2026

CVE checks use CIRCL Vulnerability-Lookup instead of NVD, and look up GHSA and GCVE ids too.

**Install**

```bash
pip install opentide==0.2.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **`validate --check cve` also looks up GHSA and GCVE identifiers.** GNA 0 GCVE ids (`GCVE-0-YEAR-N`) map to the reserved CVE key, and the check stays opt-in, so a default `opentide validate` stays offline ([#109](https://github.com/opentidehq/opentide/issues/109)).
- **Generated threat docs link each CVE to Vulnerability-Lookup.** Links go to `https://vulnerability.circl.lu/vuln/{id}`, and with `[cve].retrieve_details` true the docs add the published date, severity and aliases ([#109](https://github.com/opentidehq/opentide/issues/109)).
- **`threat.cve` is a first-class optional list on the threat body.** Schema validation accepts CVE identifiers there.

**Changed**

- **CVE lookups use CIRCL Vulnerability-Lookup instead of NVD.** CVE validation and generated threat CVE tables no longer scrape NVD through `mitrecve`; the bundled `[cve]` defaults point at [Vulnerability-Lookup](https://vulnerability.circl.lu), and legacy NVD link prefixes are remapped ([#109](https://github.com/opentidehq/opentide/issues/109)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#021--2026-09-18) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.2.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.2.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.2.0 — 18 September 2026

Cleaner generated templates: optional keys are commented in place, and rule `configurations` are platform stubs.

**Install**

```bash
pip install opentide==0.2.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Changed**

- **Template placeholders are typed, with no YAML `null`.** `opentide generate templates` builds them from the models' fields, so nested bodies come from nested models ([#223](https://github.com/opentidehq/opentide/issues/223)).
- **Optional sections are commented with `#` hugging each key.** A nested key reads `  #enabled:`, not `#  enabled:`; nested optionals are not commented again, and spacer lines stay blank ([#223](https://github.com/opentidehq/opentide/issues/223)).
- **Rule `configurations` are commented platform stubs.** A rule template holds `#sentinel:` rather than `{}` ([#223](https://github.com/opentidehq/opentide/issues/223)).
- **VS Code snippets keep `configurations:` as a mapping.** Snippet conversion treats commented nested keys as children, so `configurations:` with only `#sentinel:` stubs is not turned into a tabstop.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#020--2026-09-18) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.2.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.2.0)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.8 — 16 September 2026

First-run `setup` and `generate` write clean templates. VS Code snippets get prefixes, descriptions and tab stops.

**Install**

```bash
pip install opentide==0.1.8
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **VS Code snippets use `tide-*` prefixes.** `tide-threat`, `tide-objective`, `tide-rule` and `tide-<platform>` snippets have `scope: yaml`, descriptions and tabstops ([#194](https://github.com/opentidehq/opentide/issues/194)).
- **`opentide setup vscode --mcp` writes `.vscode/mcp.json`.** The parent `--vscode-setup` does not imply MCP ([#193](https://github.com/opentidehq/opentide/issues/193)).

**Fixed**

- **Missing `objects/*` folders log at debug, not error** ([#212](https://github.com/opentidehq/opentide/issues/212)).
- **Optional `#key:` template blocks comment their nested children.** YAML no longer attaches those children to the previous mapping ([#209](https://github.com/opentidehq/opentide/issues/209)).
- **Generated templates never emit YAML `null`.** Typed placeholders are restored ([#210](https://github.com/opentidehq/opentide/issues/210)).
- **`setup repo --platform` writes the enabled platform TOML.** `generate` then emits configuration stubs for those platforms ([#211](https://github.com/opentidehq/opentide/issues/211)).
- **Objective docs show `priority` as written.** It is not looked up in `criticality::1.0` ([#204](https://github.com/opentidehq/opentide/issues/204)).
- **GitHub docs use lowercase slug paths.** GitHub and generic docs write `docs/{rules,objectives,threats}/<slug>.md` instead of Title-Case UUID paths; UUID permalinks stay GitLab-only ([#203](https://github.com/opentidehq/opentide/issues/203)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#018--2026-09-16) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.8/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.8)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.7 — 16 September 2026

VS Code stops reporting "Matches multiple schemas", and templates show required nested fields.

**Install**

```bash
pip install opentide==0.1.7
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **`invalid_ref` points at the leaf UUID field.** It no longer points at the parent object ([#186](https://github.com/opentidehq/opentide/issues/186)).
- **`opentide --json validate` reports each check's own `status`.** The `uuid`, `metadata`, `schema`, `vocab`, `query` and `references` checks no longer all read as failed ([#186](https://github.com/opentidehq/opentide/issues/186)).
- **Vocabulary names skip YAML list indices** ([#186](https://github.com/opentidehq/opentide/issues/186)).
- **VS Code no longer reports "Matches multiple schemas".** `yaml.schemas` maps each object folder recursively (`objects/threats/**/*.yaml`) instead of the router glob, so nested files keep their schema ([#185](https://github.com/opentidehq/opentide/issues/185)).
- **MCP templates match each host** ([#188](https://github.com/opentidehq/opentide/issues/188)).
  - `servers` for VS Code 1.102+ and Cursor
  - `OPENTIDE_REPO_ROOT` as `${workspaceFolder}` or `${CLAUDE_PROJECT_DIR}`
  - `.vscode/extensions.json` and `AGENTS.md`
- **Generated templates keep required nested fields uncommented.** `$ref` bodies are inlined, and a nested `required` list is no longer inherited from its parent ([#191](https://github.com/opentidehq/opentide/issues/191)).
- **`setup vscode` generates templates and schemas before snippets.** It fails if requested snippets could not be written ([#192](https://github.com/opentidehq/opentide/issues/192)).
- **`setup vscode` creates a missing target directory.** It no longer fails with `FileNotFoundError` ([#200](https://github.com/opentidehq/opentide/pull/200)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#017--2026-09-16) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.7/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.7)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.6 — 15 September 2026

Fixes two crashes: `opentide generate` on unquoted YAML dates, and interactive `setup` after choosing a CI provider.

**Install**

```bash
pip install opentide==0.1.6
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **`opentide generate` accepts unquoted YAML dates.** An unquoted `YYYY-MM-DD` in `metadata.created` or `modified` no longer fails with `TypeError: Object of type date is not JSON serializable` ([#178](https://github.com/opentidehq/opentide/issues/178)).
- **Interactive `opentide setup` gets past the CI features checkbox.** It no longer raises `ValueError: validate must be callable` after you choose a CI provider ([#177](https://github.com/opentidehq/opentide/issues/177)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#016--2026-09-15) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.6/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.6)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.5 — 13 September 2026

ATT&CK and MISP threat-actor vocabularies update weekly.

**Install**

```bash
pip install opentide==0.1.5
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **ATT&CK and MISP threat-actor vocabularies are ingested weekly.** MITRE ATT&CK STIX and MISP threat actors merge with RFC 0003 per-key versions, and the schema pins for techniques, actors and datasources bump with them ([#174](https://github.com/opentidehq/opentide/pull/174)).

**Fixed**

- **ATT&CK groups stay catalogue-only (`att&ck.groups`).** Live objects pin them through `threat.actors.name` → `actors::*`.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#015--2026-09-13) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.5/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.5)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.4 — 13 September 2026

Fixes the `opentide generate` crash on `threat.actors`: actors are objects with a `name`.

**Install**

```bash
pip install opentide==0.1.4
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you wrote `threat.actors` as vocabulary ID strings, rewrite each actor as an object with a `name`, such as `name: att&ck::G0006`.

**Fixed**

- **`threat.actors` is a list of objects.** Each has a scoped actors-vocabulary `name` such as `att&ck::G0006`, and optional `sighting` and `references`; the generated JSON Schema no longer teaches `list[str]` ([#172](https://github.com/opentidehq/opentide/issues/172)).
- **`opentide generate` exports actors without crashing.** It no longer raises `'str' object has no attribute 'get'` on `threat.actors` ([#172](https://github.com/opentidehq/opentide/issues/172)).
- **Nested vocabulary fields are checked against the pinned vocabularies.** Threat leverage and viability, and objective composition, are no longer skipped.
- **The package imports on Python 3.10.**

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#014--2026-09-13) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.4/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.4)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.3 — 11 September 2026

`setup ci` writes pipelines GitHub, GitLab and Azure accept, and `deploy` runs locally.

**Install**

```bash
pip install opentide==0.1.3
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **`opentide setup ci` emits parseable GitHub, GitLab and Azure YAML** ([#163](https://github.com/opentidehq/opentide/issues/163)).
- **`deploy` and `validate query` default `DEPLOYMENT_PLAN` to `FULL`.** With the variable unset or blank they no longer crash locally, and an illegal plan name fails with a clear error ([#164](https://github.com/opentidehq/opentide/issues/164)).
- **The tutorial's objects validate and lint** ([#165](https://github.com/opentidehq/opentide/issues/165)).
- **Generated templates include `YYYY-MM-DD` dates** ([#165](https://github.com/opentidehq/opentide/issues/165)).
- **`generate docs` writes under the detection repository** ([#165](https://github.com/opentidehq/opentide/issues/165)).
- **`opentide info` reports `can_deploy: true` after a base `pip install`.** A dry run and platform loading no longer need the Azure or pandas extras ([#166](https://github.com/opentidehq/opentide/issues/166)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#013--2026-09-11) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.3/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.3)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.2 — 11 September 2026

`opentide lint` checks filenames and metadata, and `setup hooks` validates on every commit.

**Install**

```bash
pip install opentide==0.1.2
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Added**

- **Generated pipelines set `OPENTIDE_REPO_ROOT`.** `opentide setup ci` sets it for every GitHub, GitLab and Azure job, to `github.workspace`, `$CI_PROJECT_DIR` or `$(Build.SourcesDirectory)` ([#51](https://github.com/opentidehq/opentide/issues/51)).
- **`opentide setup env` writes `.env.example`.** It holds `OPENTIDE_REPO_ROOT`, and `.env` is added to `.gitignore` ([#48](https://github.com/opentidehq/opentide/issues/48)).
- **`opentide setup hooks` installs a validate-on-commit hook.** The pre-commit hook runs `opentide validate --strict`, and is installed into `.git/hooks` when the path is a Git repository ([#49](https://github.com/opentidehq/opentide/issues/49)).
- **`opentide lint` checks filename slugs and recommended metadata.** `--fix` renames mismatched files, and `--strict` is the CI gate ([#108](https://github.com/opentidehq/opentide/issues/108)).
- **`opentide migrate objects` moves a CoreTide layout.** It dry-runs by default, and with `--apply` moves CoreTide `Configurations/` and `Objects/` into `.opentide/configurations/` and `objects/` ([#100](https://github.com/opentidehq/opentide/issues/100)).

**Changed**

- **`opentide setup skills` installs from the live opentidehq/skills catalogue.** The wheel no longer ships a snapshot, so discover, show and install fail with an actionable error when GitHub is unreachable ([#152](https://github.com/opentidehq/opentide/issues/152)).

**Fixed**

- **`opentide generate` completes on a freshly scaffolded repository.** It no longer fails with `AttributeError: SimpleNamespace has no attribute 'subschemas'`, and an empty catalogue is a valid export ([#153](https://github.com/opentidehq/opentide/issues/153)).

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#012--2026-09-11) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.2/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.2)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.1 — 11 September 2026

Fixes the `UnicodeDecodeError` crash in `validate` and `generate` after a pip install.

**Install**

```bash
pip install opentide==0.1.1
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Fixed**

- **`opentide validate` and `generate` no longer crash with `UnicodeDecodeError`.** Nested configuration directories load `*.toml` only, so the `__pycache__` pip compiles beside the bundled TOMLs is skipped.
- **`opentide setup skills discover` and `show` run as subcommands.** A positional PATH on the skills group no longer swallows those names and starts an interactive install.
- **Starter skills install when GitHub is unreachable.** `opentide-detection-rule` and `detection-engineering` install from the packaged skill trees.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#011--2026-09-11) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.1/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.1)
- [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md)

## 0.1.0 — 9 September 2026

First public beta: the CLI, MCP server, SDK and seven platforms in one PyPI package.

**Install**

```bash
pip install opentide==0.1.0
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide validate --strict
```

**Upgrade**

- If you run CoreTide, drop its submodule, depend on this package, replace the `Orchestration/` scripts with the CLI, set `OPENTIDE_REPO_ROOT` and run `opentide validate --strict` ([Migration](https://opentide.org/docs/usage/migration/)).
- Pass `--platform` where CoreTide scripts passed `--system`.

**Added**

- **One wheel for Python 3.10–3.14.** `pip install opentide` installs the CLI (`opentide`), the MCP server (`opentide-mcp`), the SDK (`from opentide import Opentide`) and seven platform adapters; enable platforms with `opentide setup platforms`, not pip extras.
- **`opentide setup` scaffolds a detection repository.** It also sets up CI (GitHub, GitLab, Azure DevOps), the MCP client configuration and agent skills.
- **`validate`, `generate`, `deploy` and `document` are the operator commands.** `--strict` is the CI gate.
- **Seven platforms deploy, and five validate query syntax.** Sentinel, Defender for Endpoint, Splunk, SentinelOne and Carbon Black Cloud validate syntax; CrowdStrike and HarfangLab deploy only, and the CLI and MCP report `supported: false` for their query checks.
- **The object model is threat → objective → rule.** JSON Schema is generated from the models, and vocabularies are versioned TOML.

See the [CHANGELOG](https://github.com/opentidehq/opentide/blob/development/CHANGELOG.md#010--2026-09-09) for every change.

**Links**

- [PyPI](https://pypi.org/project/opentide/0.1.0/)
- [GitHub Release](https://github.com/opentidehq/opentide/releases/tag/v0.1.0)
- [Announcement](https://opentide.org/blog/the-engine-is-opentide/)
- [Installation](./installation.md)
