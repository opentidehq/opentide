---
title: Platforms
description: Fourteen deployment platforms, ten query validators on a tenant and fourteen offline, twelve query runners, and where each platform block schema is specified.
moved:
  crowdstrike-the-offline-cql-checks: /docs/usage/platforms/crowdstrike/#crowdstrike-the-offline-cql-checks
  datadog-cloud-siem: /docs/usage/platforms/datadog/#datadog-cloud-siem
  graylog: /docs/usage/platforms/graylog/#graylog
  splunks-advanced-table: /docs/usage/platforms/splunk/#splunks-advanced-table
  splunks-saved-search: /docs/usage/platforms/splunk/#splunks-saved-search
  splunks-search-macros: /docs/usage/platforms/splunk/#splunks-search-macros
---

# Platforms

opentide integrates with **fourteen detection platforms** through connectors built into its Rust core. All ship in the base PyPI package; a Python package can add another as a [platform plugin](../../sdk/platforms.md#platform-plugins).

## Capability matrix

| Platform | CLI `--platform` | Deploy | Query validate (live) | Offline query check | [Query](../../cli/query.md) | Query language | [Backtest](../../cli/backtest.md) | [Exclusions](exclusions.md) |
|----------|------------------|:------:|:--------------:|:------------:|:-----:|----------------|:--------:|------------|
| Microsoft Sentinel | `sentinel` | yes | yes | yes | yes | KQL | available (replayed) | available (inline) |
| Microsoft Defender | `microsoft_defender` | yes | yes | yes | yes | KQL | available (replayed) | available (inline) |
| Elastic Security | `elastic` | yes | yes | yes | yes | Kuery / Lucene / EQL / ES\|QL | available (native) | available (inline) |
| Splunk Enterprise Security | `splunk` | yes | yes | yes | yes | SPL | available (replayed) | available (inline) |
| SentinelOne | `sentinel_one` | yes | yes | yes (S1QL) | yes | PowerQuery | available (estimated) | available (inline) |
| Carbon Black Cloud | `carbon_black_cloud` | yes | yes | yes | yes | Lucene | available (estimated) | available (inline) |
| CrowdStrike Falcon | `crowdstrike` | yes | no | yes | yes | correlation rule (CQL) | available (replayed) | available (inline) |
| HarfangLab | `harfanglab` | yes | yes (Sigma rules) | YARA, Sigma | telemetry filters | Sigma or YARA | no | available (inline) |
| Sysdig Secure (Falco) | `sysdig` | yes | no | yes | no | Falco condition | no | available (native) |
| Bitdefender GravityZone | `bitdefender` | yes | no | YARA | no | Basic criteria or YARA | no | no |
| Graylog | `graylog` | yes | yes | yes | yes | Lucene (Graylog dialect) | available (replayed) | available (inline) |
| Exabeam New-Scale SIEM | `exabeam` | yes | yes (the filter) | yes | yes | Exabeam Query Language | available (replayed) | available (inline) |
| Google Security Operations | `google_secops` | yes | yes (`verifyRuleText`) | yes (YARA-L) | yes (`udmSearch`) | YARA-L 2.0 | available (native) | available (inline) |
| Datadog Cloud SIEM | `datadog` | yes | yes (`rules/validation`) | yes | yes (Logs Search) | Datadog search syntax | available (estimated) | available (inline) |

The offline check is the analysis engine that ships with `pip install opentide` (`opentide validate`, `opentide validate query`, `opentide lint`, [`opentide lsp`](../../cli/lsp.md)): it parses each query in its language, with the platform's tables or dialect, and needs no tenant.

Every platform must deploy to a staging tenant from a pull or merge request (create, update, disable and delete) the same as the production job does after merge ([CI/CD](../workflows/ci-cd.md)): give each platform a tenant accepting `PREVIEW`, and a new rule is previewed there before it reaches production. A platform that keeps vendor ids does so by adopting by marker: deploy writes the rule's opentide marker into what it sends, and a staging run looks the rule up on the tenant by that marker, so it updates the rule an earlier run created instead of creating a second one, and [`opentide deploy retire-staging`](../../cli/deploy-cleanup.md#deploy-retire-staging) deletes the staging copy once the change closes without merging, where the platform's connector can check the copy is opentide's ([Creates outside the production job](deployment-state.md#creates-outside-the-production-job)). A [platform plugin](../../sdk/platforms.md#platform-plugins) does not adopt: in CI, only the production job creates its rules.

CLI `--platform` uses **registry keys** (`microsoft_defender`, `carbon_black_cloud`, `sentinel_one`). These are runtime identifiers; every platform ships with `pip install opentide`.

A Sentinel deploy reads each analytics rule before it writes it, so a rule the workspace already holds reads `unchanged` and is not written; see [`opentide deploy`](../../cli/deploy-results.md#unchanged-rules).

`opentide validate` checks a scheduled Sentinel rule's `scheduling.frequency` and `scheduling.lookback` against the bounds Sentinel enforces at deploy: each from 5 minutes to 14 days, the lookback at least the frequency (`sentinel_frequency`, `sentinel_lookback`). A near-real-time rule (`nrt: true`) is not checked: deploy sends neither.

It also checks the limits Microsoft documents for one rule: at most 10 entity mappings of at most 3 identifiers each (`sentinel_entity_mapping_limit`), and at most 20 custom details (`sentinel_custom_details_limit`).

A `sentinel` block's query is checked as an analytics rule: `search *` and `union *`, wherever they are in it, and a query over 10,000 characters are errors (`kql_rule_search_star`, `kql_rule_union_star`, `kql_rule_too_long`), as Microsoft does not allow them in a scheduled rule. A Sentinel hunt's search may use them, and keeps the performance warnings `kql_unscoped_search` and `kql_unscoped_union`.

CrowdStrike stores a Next-Gen SIEM correlation rule, whose `query` is CrowdStrike Query Language (CQL, Falcon LogScale's language). The analysis engine checks it offline; opentide calls no CrowdStrike query check, so `validate query --platform crowdstrike --live` reports `supported: false`. HarfangLab stores a Sigma rule or a YARA rule. Its YARA is checked offline, as YARA-X 1.x compiles it (the HarfangLab profile also refuses syntax only YARA-X has), and so is its Sigma, under the Sigma engine's `harfanglab` dialect. `--live` checks a Sigma rule on the tenant with a [dry run](../platforms/harfanglab.md#harfanglab-live-validation), and never sends a YARA rule.

A HarfangLab block is one kind: `sigma` or `yara`, never both (`harfanglab_rule_kind`). A tenant takes both kinds: each rule goes to the endpoint of its own block's kind (`SigmaRule` or `YaraFile`), for a create, an update and a delete. A tenant has no `type` (removed in platform-harfanglab 1.6): `opentide validate` refuses a leftover one at its key, and `deploy`, `query` and the SDKs fail the tenant for it; delete it. One tenant per HarfangLab manager: two tenants on one manager (one per kind, as before 1.6) would each deploy every rule, posting each YARA file twice. Each kind has its own source on the tenant: `sigma_source_id` takes the Sigma rules and `yara_source_id` the YARA files, and HarfangLab answers 404 for a source of the other kind. `opentide validate` fails a tenant that has no source for a kind a rule of the workspace deploys (`missing_field` at the key to set), so a pull request's checks catch what the deploy would. The old `source_id` is deprecated (`opentide validate` warns with `harfanglab_source_id_deprecated`): while set, it is sent for both kinds in place of a kind's own key, so it works for one kind only. A Sigma rule is known on the tenant by the rule's `metadata.uuid`: deploy puts it at `SigmaRule/<uuid>/`, creates it with `POST` when the tenant answers 404, and deletes it at the same address. A YARA file has an id HarfangLab chooses: deploy creates it with `POST`, records that id in [deployment state](deployment-state.md) and addresses `YaraFile/<id>/` from then on. A YARA rule with no recorded id is looked up first by the meta `id = "<uuid>"` in the files' `content`, among those of the tenant's YARA source ([rules found by their marker](../../cli/deploy-cleanup.md#rules-found-by-their-marker)); the decomposed form writes that meta, and a `signature` must carry it itself. A rule whose block changes from `sigma` to `yara` leaves its Sigma rule on the tenant: delete it there. A `yara` block is either `signature`, a whole YARA text deploy sends verbatim, or the decomposed `meta`, `strings`, `condition` and `imports` deploy assembles into one rule, never both (`harfanglab_yara_form`):

```yaml
configurations:
  harfanglab:
    schema: platform::harfanglab::1.0
    status: STAGING
    yara:
      signature: |
        import "pe"

        rule Loader_Stage1 {
          meta:
            context = "file,memory"
          strings:
            $cfg = { 43 46 47 21 [4-16] 00 01 }
          condition:
            pe.number_of_sections > 3 and $cfg
        }
```

In the decomposed form, `meta.os` is `Windows`, `MacOS` or `Linux`, or a list of them, each once (`os: [Windows, Linux]`); a value may also join several with commas and no blanks (`os: 'Windows,Linux'`), as HarfangLab reads it and as its stock rules write it, and deploys as the list does (platform-harfanglab 1.33, [#4600](https://github.com/opentidehq/opentide/issues/4600)). It is written as the meta `os` joined with commas (`os = "Windows,Linux"`); a `meta.context` value `file` is written as each system's file context in that order (`file.pe,file.elf`). `meta.score` is a severity word (`Critical` is 90) or a number from 0 to 100 written as it is; without one, the score is `response.alert_severity`'s, then 50. `strings` is optional: without it the rule has no `strings:` section. An empty `os` list or one that names a system twice fails the `schema` check (`harfanglab_yara_os`), and so does a score outside 0 to 100 (`harfanglab_yara_score`) (platform-harfanglab 1.14, [#4222](https://github.com/opentidehq/opentide/issues/4222)). So does any other system, alone, in a list or joined with commas: the three systems are spelled as above, case and all (`windows`, `Plan9` and `'Windows,Plan9'` fail), and a blank beside a comma fails with a message that says to drop it (`'Windows, Linux'`) (platform-harfanglab 1.21, [#4372](https://github.com/opentidehq/opentide/issues/4372)).

`opentide validate` checks `signature`, and the rule the decomposed form assembles, against the YARA language (its `queries` check, the `yara_*` codes): a YARA error fails the rule. Its `schema` check fails an `include` (`yara_include`), a signature with no rule that is neither private nor global (`yara_empty_signature`), a rule name used twice (`yara_duplicate_rule`), a signature written as a YAML alias (`yara_signature_alias`), and, in the decomposed form, a section or rule header in `strings` or `condition`, an unknown module in `imports`, and a rule `name` that derives a YARA keyword, a non-ASCII rule name or one over 128 characters. `opentide lint` reports YARA warnings, and warns when a rule in a signature has no meta `context` (`yara_meta_missing`), or when a rule's `context`, written in a signature or deployed by the decomposed form, is not a comma-joined list of `file`, `memory`, `file.pe`, `file.elf`, `file.macho`, `file.pdf`, `process` and `thread` (`harfanglab_yara_context`). An empty `meta.context: []` in the decomposed form deploys the rule with no `context` and is `yara_meta_missing`. HarfangLab's agents run YARA 4.5 (agent 3.7 or later), 4.3 or 4.2, so `opentide lint` warns on what YARA added after 4.2 (`yara_engine_version`): the not operator `~` in a hex string, a set of strings `at` an offset, a `for … in` loop over text strings, the `string` module, `math.to_string`, `elf.telfhash`, `elf.import_md5`, `dotnet.classes`, `pe.delayed_import_details`, the PE import and export RVAs, and a `$_` string the condition does not use; an agent on YARA 4.2 does not load such a rule. A condition may use `filepath`, the string HarfangLab's agents set to the scanned file's path; a rule cannot be named `filepath`. HarfangLab's `pe` module has no `pe.is_signed` and none of the members YARA 4.3 added to `pe.signatures[i]` (`verified`, `digest_alg`, `digest`, `file_digest`, `number_of_certificates`, `certificates`, `signer_info`, `number_of_countersignatures`, `countersignatures`): using one fails the rule (`yara_unknown_module_member`). A `.yar` or `.yara` file is checked with `opentide validate query --file`.

Two rules whose HarfangLab blocks are of one kind, both `sigma` or both `yara`, with the same `name` are the warning [`harfanglab_rule_name_duplicate`](../../cli/diagnostics.md#harfanglab_rule_name_duplicate) on the later rule, which names the earlier one's file: HarfangLab stores both and nothing tells them apart. Names are compared as written, without trimming or case folding; a Sigma rule and a YARA file of one name do not count. It is computed over the whole workspace, so `opentide validate --file` reports a rule whose namesake is outside the run ([harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#advisories) 1.20).

A `sigma` block is Sigma, checked by the Sigma engine under its `harfanglab` dialect ([harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#sigma-language-and-dialect)): `opentide validate` (its `queries` check), `opentide lint` and the language server assemble the block into the Sigma document deploy sends and report each finding on the block's own field. A `condition` that names a selection the block does not define, or a `1 of` or `all of` pattern that matches none, is `sigma_unknown_identifier` or `sigma_pattern_matches_none`, an error at `condition`: HarfangLab refuses such a rule at deploy. A modifier the Sigma specification does not have is `sigma_unknown_modifier`, an error at the entry's `modifiers[j]`; one the specification has and HarfangLab's tenant refuses (`neq`, the regular expression flags `i`, `m` and `s`, the time modifiers, and `exists`, `cased`, `windash`, `wide`, `utf16` and `expand`, which HarfangLab's documentation lists but a 6.3.25 tenant refuses) is `sigma_modifier_unsupported`, an error: the tenant refuses the rule. A Sigma 1 `| count()` after the condition is `sigma_aggregation`, an error for the same reason; another aggregation is a warning. HarfangLab's own `version` modifier (`AgentVersion|gte|version`) is accepted with `lt`, `lte`, `gt` or `gte`; `version` alone is `sigma_modifier_combination`, an error the tenant refuses too. A field outside the (`product`, `category`) pair's fields is `sigma_unknown_field`, and a pair HarfangLab's catalogue lacks is `sigma_unknown_logsource`: errors where a 6.3.25 tenant is known to refuse the name (a field of another category, or a category the product does not have), and warnings where nobody is known to have tried it ([harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#unknown-log-sources-and-fields) 1.40, [#4196](https://github.com/opentidehq/opentide/issues/4196)). The same field with the same modifiers twice in one selection is `sigma_duplicate_key`, an error: the assembled selection would hold the key once and lose a test. A warning never fails a rule without `--strict`.

A `sigma` block's `logsource` sets `product` and a `category`, a `service`, or both ([harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md) 1.14). `service` names a Windows event log channel of `product: windows`: `application`, `security`, `system`, `powershell`, `powershell-classic`, `defender`, `terminalservices-remoteconnectionmanager` or `terminalservices-localsessionmanager`, the eight a HarfangLab 6.3.25 tenant accepts (harfanglab-1.0 1.32, [#4205](https://github.com/opentidehq/opentide/issues/4205)). Another service is the error `sigma_unknown_logsource`, since the tenant refuses it (`windefend` included: write `defender`), except `auditd` and `sysmon`, which HarfangLab's API lists and its documentation does not (a warning). A service with no `category` has the `eventlog` field family: the 86 fields a HarfangLab 6.3.25 tenant accepts for a Windows event log record and `EventID`, without the seven it refuses on `eventlog` (`Computer`, `Keywords`, `Level`, `Message`, `Opcode`, `Provider`, `Task`), and the shared families; a field outside them is the error `sigma_unknown_field`. A field that starts with `event_data.` or `user_data.` is a field of a Windows service or of `eventlog`, and the error `sigma_unknown_field` anywhere else (on `linux`, or on `process_creation`). A block with neither is a schema error, and an empty `service` is `harfanglab_sigma_empty`: it names no event log. A key left empty or set to `null` is unset, as one left out is. Deploy writes `category`, `product`, then `service`, each only when it is set, and the language server assembles the same document.

A rule whose block changes kind keeps its uuid, and HarfangLab keeps the old rule beside the new one. After writing a YARA file, `opentide deploy` reads the Sigma rule of the same uuid once: one in the tenant's Sigma source is the warning [`harfanglab_rule_leftover`](../../cli/diagnostics.md#harfanglab_rule_leftover), which `opentide drift` also notes on the rule's finding. deploy never deletes it: remove it in the console if the YARA file replaces it. After writing a Sigma rule, it looks for a YARA file that carries the rule's marker in the YARA listing the run already made for its YARA rules: one in the tenant's YARA source is the same warning, naming the file. It looks only when the run's YARA rules made a complete listing: a run that deploys no YARA rule, whose listing did not complete, or whose YARA rules are all already bound (written by `PUT` at their recorded ids, with no lookup) does not look.

### Two tenants of one backend

With one SIEM, you can give it two tenants: one accepting `PREVIEW` for pull requests and one accepting `RELEASE` for production. Both reach the same rules, so a pull request run through the `PREVIEW` tenant can update production's rule, which is how a rule is tuned against production's logs. What it never does is delete or replace production's rule, or stop tracking it. A pull request run, and `opentide deploy retire-staging`, treat the `PREVIEW` tenant as production's too: the row is `skipped` with [`deployment_state_shard_kept`](../../cli/deploy.md), or the staging copy is left, and the reason names the production tenant when the default branch deploys the rule there. (A staging copy with another id than the one the state holds for production is not production's rule, and is deleted when its pull request closes.) The production run deletes the rule after merge.

A Sysdig tuning, a Falco definition and a Splunk macro carry no marker, so the files of one tenant say what the other holds. Through the `PREVIEW` tenant, a pull request updates the one that production's state file (or, for a tuning, the rule's shard) names, instead of failing with `sysdig_falco_name_taken`, `sysdig_rule_name_taken` or `splunk_macro_name_taken`. After merge, production takes the one the pull request created from the `PREVIEW` tenant's inflight record. Both need values that show one backend. In particular, give two tenants of one Sysdig organization the same `api_token`: with two tokens, each still fails on the other's definitions and tunings. Deploy to one of the two tenants per run (`--strategy PREVIEW` in a pull request, `--strategy RELEASE` after merge): a run that opens both creates a new definition through each.

opentide tells two backends apart by these `setup` values:

| Platform | Compared |
|---|---|
| Microsoft Sentinel | `azure_subscription_id`, `resource_group`, `workspace_name` |
| Microsoft Defender | `tenant_id` |
| Splunk | `url` (its host), `port`, `app` (not for search macros) |
| SentinelOne | `url`, `account_id`, `site_id` |
| CrowdStrike | `customer_id` |
| HarfangLab, Graylog | `url` |
| Carbon Black Cloud | `url`, `org_key` |
| Elastic | `url`, `space` |
| Sysdig | `url`, `api_token` |
| Bitdefender | `url`, `api_key` |
| Exabeam | `region` or `api_url`, `client_id` |
| Google SecOps | `instance` |
| Datadog | `site` or `api_url`, `api_key` |

When the values cannot tell, opentide assumes one backend. That happens when a value names a variable the job does not set, as a production secret often is in a staging job, or when only a credential (`api_token`, `api_key`, `client_id`) differs, since one organization can issue several. The reason then says the tenants *may reach* the same backend. If yours are separate, give the staging job the production tenant's address values (not its secrets), or delete the copy it leaves by hand. The values are those of the job that runs. If two separate backends name the same variable, such as `$SYSDIG_SECURE_API_TOKEN` with a value per CI environment, they look like one: give each tenant its own variable. An address is compared as written: one console under an IP address and under a host name counts as two. Each tenant of a [platform plugin](../../sdk/platforms.md#platform-plugins) is a backend of its own.

## Exclusions

A rule block's `exclusions`, and the entries of `exclusions.toml` that target it, leave expected matches out of the deployed rule, for a stated reason, until a date. The matrix above says which platforms compile them. [Exclusions](exclusions.md) is the guide, with [which rules take one](exclusions.md#which-rules-take-an-exclusion) and [what each platform compiles](exclusions.md#what-each-platform-compiles).

## Platform block schemas

Every key on `configurations.<platform>`, required and optional, is specified under [Platforms](/docs/specifications/specs/platforms/). That directory is the contract. This page does not restate the fields. A block that passes `opentide validate` can still fail at deploy; each spec's Deploy section is that list.

<Cards>
  <Card title="Platforms" href="/docs/specifications/specs/platforms/" description="Shared fields, external rule ids, and the three checks: validate, load, deploy." />
  <Card title="Sentinel" href="/docs/specifications/specs/platforms/sentinel-1.0/" description="KQL analytics rule. Grouping is optional at validate and required at deploy." />
  <Card title="Microsoft Defender" href="/docs/specifications/specs/platforms/microsoft-defender-1.0/" description="KQL custom detection on the Graph beta API: schedule, alert, entities, automated actions, device-group scope." />
  <Card title="Splunk" href="/docs/specifications/specs/platforms/splunk-1.0/" description="SPL saved search." />
  <Card title="SentinelOne" href="/docs/specifications/specs/platforms/sentinel-one-1.0/" description="STAR rule: one S1QL query or a correlation of sub-queries." />
  <Card title="Carbon Black Cloud" href="/docs/specifications/specs/platforms/carbon-black-cloud-1.0/" description="Each rule is its own report on an existing watchlist, holding its Lucene IOC." />
  <Card title="CrowdStrike" href="/docs/specifications/specs/platforms/crowdstrike-1.0/" description="Next-Gen SIEM correlation rule in CQL. Checked offline; no tenant query check." />
  <Card title="HarfangLab" href="/docs/specifications/specs/platforms/harfanglab-1.0/" description="Sigma or YARA, one per block. Both checked offline; Sigma on the tenant too." />
  <Card title="Sysdig Secure" href="/docs/specifications/specs/platforms/sysdig-1.1/" description="Custom Falco rule through the Sysdig Secure API. Block macros and lists are expanded at deploy." />
  <Card title="Exabeam New-Scale SIEM" href="/docs/specifications/specs/platforms/exabeam-1.0/" description="Correlation rule: sequences of Exabeam Query Language filters, through the Correlation Rules API." />
  <Card title="Google Security Operations" href="/docs/specifications/specs/platforms/google-secops-1.0/" description="YARA-L 2.0 rule written as sections, assembled with derived meta, through the Chronicle API v1." />
</Cards>

## Inspecting capabilities at runtime

```bash
opentide info
opentide --json info --platform sentinel
```

MCP resource: `opentide://platforms`

```python
from opentide import Workspace
ws = Workspace.open(".")
for platform in ws.info()["platforms"]:
    print(platform["name"], platform["enabled"], platform["can_deploy"], platform["can_validate"])
```

## ATT&CK techniques

On every platform whose block holds a technique list, the block's list wins; otherwise the rule's objective supplies the techniques. Sentinel (`alert.techniques`, `alert.tactics`) and Microsoft Defender (`alert.techniques`, sent as a tactics tree) have such lists: when the block sets one (an empty list counts as unset), deploy sends it, and only when it does not are the techniques resolved from the rule's `detection_model` sent. The two lists are never merged. Sentinel holds what it sends to ATT&CK v18 and warns about each id it changes. CrowdStrike is the exception: its `details.tactic` and `details.technique` hold one value each, so they are sent only when set and never inherited. The platforms with no block field send the rule's own `techniques` with the objective's (Carbon Black the objective's only; SentinelOne and HarfangLab none). See [ATT&CK techniques](../../cli/deploy-results.md#attck-techniques) for each platform.

## Query validation policy

Only platforms with `can_validate=True` check queries on the tenant. CrowdStrike, Sysdig and Bitdefender have no tenant check: CLI and MCP return `supported: false` for them with `--live` (`live: true`) — **never fake validation**. CrowdStrike's CQL, Sysdig's Falco conditions, and HarfangLab's and Bitdefender's YARA are checked offline only. HarfangLab's Sigma rules are checked both ways. SentinelOne's rule bodies are S1QL 2.0 and its hunts PowerQuery, and both are checked offline too; `--live` runs a rule's query on the tenant as PowerQuery. Graylog and Exabeam are checked both ways: offline by default, on the tenant with `--live`.

```bash
opentide validate query --platform crowdstrike          # the offline CQL check
opentide validate query --platform crowdstrike --live   # reports unsupported
opentide validate query --platform harfanglab           # the offline YARA and Sigma check
opentide validate query --platform harfanglab --live    # Sigma rules on the tenant; YARA rules are left out
```

For the six that can, `opentide validate query` checks each query offline with
the analysis engine (every platform), and `--live` submits the catalogue queries to the tenants, which
requires credentials; every vendor SDK ships with `pip install opentide`. A
missing plan fails that check. Only the requested platform's engine is
imported, so a Sentinel run never loads the CrowdStrike or HarfangLab modules.
See [`validate`](../../cli/validate-query.md#query-validation).

## The `query` field

Where a platform spec marks `query` required, the value is a non-blank string. A Splunk block takes the [splunk-1.0](/docs/specifications/specs/platforms/splunk-1.0/) layout only: the `splunk::2.x` keys (`search`, `cron_schedule`, flat `throttling`, `notable`, `scheduling.frequency`, ...) are unknown keys, as every other unknown key is.

`opentide validate` checks a Splunk rule's `scheduling.schedule.frequency`: more than 60 minutes, 24 hours or 30 days is an error, because Splunk refuses the schedule (`splunk_frequency`), and a frequency that does not divide its hour or day, such as `45m` or `5h`, is a warning, because its runs are not that far apart (`splunk_frequency_uneven`). Write any other schedule as `cron`. With a `cron_schedule` in the block's `advanced` table, which is deployed instead, only a frequency that is not a whole number of `m`, `h` or `d` is an error.

A Splunk rule with `scheduling.type: Real Time` is a search that keeps running, and each matching event raises an alert. It holds one search slot for as long as it is enabled. `timerange.lookback` is the window it watches, and `schedule` only says when Splunk starts it (every minute without one). Leave `earliest` and `latest` out: with a time that is not a real-time one (`rt`, `rt-5m`), the rule never runs, and `opentide validate` warns (`splunk_real_time_bounds`).

### Upgrading to 0.4.0

This is a **breaking change** for objects that previously passed validation:

| Object | Before 0.4.0 | From 0.4.0 |
|--------|--------------|------------|
| Splunk or Carbon Black rule with no `query` (and, for Splunk, no `search`) | Validated; the deployer skipped it silently | `opentide validate` reports `query: missing required field` |
| Any platform with `query: ""` or whitespace only | Validated; the deployer skipped it silently | `opentide validate` reports `query must not be empty` |
| Splunk schedule with no `scheduling.type` | Saved with `cron_schedule` but never scheduled | Scheduled |

Every row that now fails was already a rule that never reached the platform. Run `opentide validate` after upgrading to find them.

## Platform configuration

Per-platform settings live under `.opentide/configurations/platforms/`. Enable platforms with `opentide setup platforms` or the parent `opentide setup --platform` flags; only enabled platforms are deployed to and validated.

A tenant may also carry a `[tenants.backtest]` table: a separate, read-only credential that a backtest signs in with in place of the tenant's `setup` credential, and, on Datadog, the opt-in `native_jobs`. It takes the platform's own credential keys, each a `$NAME` placeholder, on every platform. See [A read-only credential for backtests](../configuration.md#a-read-only-credential-for-backtests).

## Live deploy dependencies

Validate, generate, dry-run deploy and live deploy all work with `pip install opentide` alone: no vendor SDK is needed.

## SDK access

Deploy and validate programmatically with [`opentide.Workspace`](../../sdk/workspace.md) and its tenant operations — see [SDK platforms](../../sdk/platforms.md).
