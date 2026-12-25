---
title: Platforms
description: Fourteen deployment platforms, ten query validators on a tenant and fourteen offline, twelve query runners, and where each platform block schema is specified.
---

# Platforms

opentide integrates with **fourteen detection platforms** through connectors built into its Rust core. All ship in the base PyPI package; a Python package can add another as a [platform plugin](../../sdk/platforms.md#platform-plugins).

## Capability matrix

| Platform | CLI `--platform` | Deploy | Query validate (live) | Offline query check | [Query](../../cli/query.md) | Query language | [Backtest](../../cli/backtest.md) |
|----------|------------------|:------:|:--------------:|:------------:|:-----:|----------------|:--------:|
| Microsoft Sentinel | `sentinel` | yes | yes | yes | yes | KQL | available (replayed) |
| Microsoft Defender | `microsoft_defender` | yes | yes | yes | yes | KQL | available (replayed) |
| Elastic Security | `elastic` | yes | yes | yes | yes | Kuery / Lucene / EQL / ES\|QL | available (native) |
| Splunk Enterprise Security | `splunk` | yes | yes | yes | yes | SPL | available (replayed) |
| SentinelOne | `sentinel_one` | yes | yes | yes (S1QL) | yes | PowerQuery | available (estimated) |
| Carbon Black Cloud | `carbon_black_cloud` | yes | yes | yes | yes | Lucene | available (estimated) |
| CrowdStrike Falcon | `crowdstrike` | yes | no | yes | yes | correlation rule (CQL) | available (replayed) |
| HarfangLab | `harfanglab` | yes | yes (Sigma rules) | YARA, Sigma | telemetry filters | Sigma or YARA | no |
| Sysdig Secure (Falco) | `sysdig` | yes | no | yes | no | Falco condition | no |
| Bitdefender GravityZone | `bitdefender` | yes | no | YARA | no | Basic criteria or YARA | no |
| Graylog | `graylog` | yes | yes | yes | yes | Lucene (Graylog dialect) | available (replayed) |
| Exabeam New-Scale SIEM | `exabeam` | yes | yes (the filter) | yes | yes | Exabeam Query Language | available (replayed) |
| Google Security Operations | `google_secops` | yes | yes (`verifyRuleText`) | yes (YARA-L) | yes (`udmSearch`) | YARA-L 2.0 | available (native) |
| Datadog Cloud SIEM | `datadog` | yes | yes (`rules/validation`) | yes | yes (Logs Search) | Datadog search syntax | available (estimated) |

The offline check is the analysis engine that ships with `pip install opentide` (`opentide validate`, `opentide validate query`, `opentide lint`, [`opentide lsp`](../../cli/lsp.md)): it parses each query in its language, with the platform's tables or dialect, and needs no tenant.

Every platform must deploy to a staging tenant from a pull or merge request (create, update, disable and delete) the same as the production job does after merge ([CI/CD](../workflows/ci-cd.md)): give each platform a tenant accepting `PREVIEW`, and a new rule is previewed there before it reaches production. A platform that keeps vendor ids does so by adopting by marker: deploy writes the rule's opentide marker into what it sends, and a staging run looks the rule up on the tenant by that marker, so it updates the rule an earlier run created instead of creating a second one, and [`opentide deploy retire-staging`](../../cli/deploy.md#deploy-retire-staging) deletes the staging copy once the change closes without merging, where the platform's connector can check the copy is opentide's ([Creates outside the production job](deployment-state.md#creates-outside-the-production-job)). A [platform plugin](../../sdk/platforms.md#platform-plugins) does not adopt: in CI, only the production job creates its rules.

CLI `--platform` uses **registry keys** (`microsoft_defender`, `carbon_black_cloud`, `sentinel_one`). These are runtime identifiers; every platform ships with `pip install opentide`.

A Sentinel deploy reads each analytics rule before it writes it, so a rule the workspace already holds reads `unchanged` and is not written; see [`opentide deploy`](../../cli/deploy.md#unchanged-rules).

`opentide validate` checks a scheduled Sentinel rule's `scheduling.frequency` and `scheduling.lookback` against the bounds Sentinel enforces at deploy: each from 5 minutes to 14 days, the lookback at least the frequency (`sentinel_frequency`, `sentinel_lookback`). A near-real-time rule (`nrt: true`) is not checked: deploy sends neither.

It also checks the limits Microsoft documents for one rule: at most 10 entity mappings of at most 3 identifiers each (`sentinel_entity_mapping_limit`), and at most 20 custom details (`sentinel_custom_details_limit`).

A `sentinel` block's query is checked as an analytics rule: `search *` and `union *`, wherever they are in it, and a query over 10,000 characters are errors (`kql_rule_search_star`, `kql_rule_union_star`, `kql_rule_too_long`), as Microsoft does not allow them in a scheduled rule. A Sentinel hunt's search may use them, and keeps the performance warnings `kql_unscoped_search` and `kql_unscoped_union`.

CrowdStrike stores a Next-Gen SIEM correlation rule, whose `query` is CrowdStrike Query Language (CQL, Falcon LogScale's language). The analysis engine checks it offline; opentide calls no CrowdStrike query check, so `validate query --platform crowdstrike --live` reports `supported: false`. HarfangLab stores a Sigma rule or a YARA rule. Its YARA is checked offline, as YARA-X 1.x compiles it (the HarfangLab profile also refuses syntax only YARA-X has), and so is its Sigma, under the Sigma engine's `harfanglab` dialect. `--live` checks a Sigma rule on the tenant with a [dry run](../../cli/validate.md#harfanglab-live-validation), and never sends a YARA rule.

A HarfangLab block is one kind: `sigma` or `yara`, never both (`harfanglab_rule_kind`). A tenant takes both kinds: each rule goes to the endpoint of its own block's kind (`SigmaRule` or `YaraFile`), for a create, an update and a delete. A tenant has no `type` (removed in platform-harfanglab 1.6): `opentide validate` refuses a leftover one at its key, and `deploy`, `query` and the SDKs fail the tenant for it; delete it. One tenant per HarfangLab manager: two tenants on one manager (one per kind, as before 1.6) would each deploy every rule, posting each YARA file twice. Each kind has its own source on the tenant: `sigma_source_id` takes the Sigma rules and `yara_source_id` the YARA files, and HarfangLab answers 404 for a source of the other kind. `opentide validate` fails a tenant that has no source for a kind a rule of the workspace deploys (`missing_field` at the key to set), so a pull request's checks catch what the deploy would. The old `source_id` is deprecated (`opentide validate` warns with `harfanglab_source_id_deprecated`): while set, it is sent for both kinds in place of a kind's own key, so it works for one kind only. A Sigma rule is known on the tenant by the rule's `metadata.uuid`: deploy puts it at `SigmaRule/<uuid>/`, creates it with `POST` when the tenant answers 404, and deletes it at the same address. A YARA file has an id HarfangLab chooses: deploy creates it with `POST`, records that id in [deployment state](deployment-state.md) and addresses `YaraFile/<id>/` from then on. A YARA rule with no recorded id is looked up first by the meta `id = "<uuid>"` in the files' `content`, among those of the tenant's YARA source ([rules found by their marker](../../cli/deploy.md#rules-found-by-their-marker)); the decomposed form writes that meta, and a `signature` must carry it itself. A rule whose block changes from `sigma` to `yara` leaves its Sigma rule on the tenant: delete it there. A `yara` block is either `signature`, a whole YARA text deploy sends verbatim, or the decomposed `meta`, `strings`, `condition` and `imports` deploy assembles into one rule, never both (`harfanglab_yara_form`):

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

### CrowdStrike: the offline CQL checks

`opentide validate`, `validate query --platform crowdstrike`, `lint`, [`opentide lsp`](../../cli/lsp.md) and MCP `validate_query` parse `configurations.crowdstrike.query`, a hunt's query with `system: crowdstrike`, and a `.cql` file, following CrowdStrike's published grammar and function reference:

- A query that does not parse is a `cql_parse_error`.
- A function call is checked against the function reference: an unknown (`cql_unknown_function`, with the nearest name) or removed function, an unknown, repeated or missing parameter, a second unnamed argument, and a literal outside a parameter's allowed values are errors; a deprecated function is a warning.
- A correlation rule may not combine `correlate()` with another aggregate function (`cql_correlate_aggregate`), and `<=>` links fields only inside `correlate()`.
- A `#event_simpleName` no Falcon sensor event has is a warning, with the nearest event name.

Fields, saved searches (`$falcon/...()`), lookup files and repositories live in the tenant, so none is ever reported unknown, and the check cannot tell whether Next-Gen SIEM allows a function in a correlation rule. [Diagnostic codes](../../cli/diagnostics.md) lists every `cql_` code; each finding links [CrowdStrike's CQL reference](https://library.humio.com/crowdstrike-query-language/).

Every platform but Sysdig answers [`opentide query`](../../cli/query.md), which runs a read-only query on its tenants and returns the rows. CrowdStrike queries run on Next-Gen SIEM. HarfangLab has no query language for telemetry: a query names a telemetry source and field filters, and a HarfangLab rule has no query to run.

`validate query --platform elastic --live` previews the compiled rule in Kibana and runs the Elasticsearch pre-flight (ES|QL `LIMIT 0`, then `_field_caps` on aggregation fields). The same pre-flight runs before every Elastic deploy. Offline, the engine parses Kuery, Lucene, EQL and ES|QL, ES|QL against the stack versions of the block's tenants. See [Validate](../../cli/validate.md#elastic-live-validation-and-deploy).

Sysdig Secure runs Falco. A `sysdig` block is a Falco rule (a condition, its exceptions, and the macros and lists only that rule uses), which deploy creates through the Sysdig Secure runtime API and adds to the runtime policies the block or the tenant names, keeping Sysdig's rule id in [deployment state](deployment-state.md). A block declares `schema: platform::sysdig::1.1` (sysdig-1.1); one that still declares `platform::sysdig::1.0` is read under 1.1's rules. A block's `policies` are Sysdig policy ids (`policies: [101]  # opentide runtime detections`), which replace the tenant's for that rule: a name, a quoted number, or anything else that is no integer of at least 1, or an id twice, is refused with `sysdig_policy_id`, and an empty list with `sysdig_policy_required`. A tenant lists the policies a custom rule may join in `[[tenants.setup.policies]]`, one table each with the policy's `id` (an integer of at least 1, distinct within the tenant) and, as labels for readers only, an optional `name` and `description`:

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
description = "Custom syscall detections"

[[tenants.setup.policies]]
id = 102
name = "opentide cloudtrail"
```

(`policies = [{ id = 101, name = "opentide runtime detections" }, { id = 102 }]` under `[tenants.setup]` reads the same.) A rule whose block names no `policies` joins the tenant's listed policies whose type is the one its source joins (`syscall` joins `falco`, any other source its own name), the type being the tenant's own, not the file's: deploy reads it from the run's one policy listing, and offline (`deploy --dry-run`, `validate`, the editor) from the tenant's snapshot (`opentide sync sysdig`, `.opentide/catalogs/sysdig/<tenant>/`). A listed policy of another type is simply not joined by that rule, which is no error. A rule that would join none is refused before any write with `sysdig_policy_required`, by `deploy` and `deploy --dry-run` and by `doctor --live`; `validate`'s compile check reports it without a snapshot only in the certain case, a tenant that lists no policy at all, and otherwise only where a snapshot gives the types (the editor, with a snapshot only). Anything but a list of such tables is refused with `sysdig_tenant_policies`, the table keyed by policy type of earlier releases (`falco = [{ id = 101 }]`) included, and a `name` the tenant names otherwise is the deploy warning `sysdig_policy_renamed` (`description` is never compared). Deploy expands the block's own macros and lists into the condition and derives the Falco `desc`, `priority`, MITRE tags and a default `output` from the rule. The analysis engine checks the Falco condition offline; Sysdig has no rule preview, so `validate query --platform sysdig --live` reports `supported: false`. `deploy --dry-run` shows the API body. Deploy lists the tenant's runtime policies once per run and reads each policy by id after that. Sysdig applies a policy update that names an old version, so each policy is read just before it is written and read back after; a join or leave that did not hold is tried once more, then fails with `sysdig_policy_write_conflict`. Sysdig answers `200` to a rule update that names an old version and drops it, so a rule update must come back with a higher version and the body sent, or the rule fails with `sysdig_rule_write_dropped`. The rule is compared as sysdig-1.1 normalises it (text with trailing white space ignored, tags as a set, a missing `source` as `syscall`, priority without case, exceptions with Falco's defaults); a rule the tenant already holds as compiled is sent no update, and only its policies are reconciled. Sysdig keeps a rule's name on update, so a renamed rule is replaced, and so is a block that becomes a tuning or stops being one: deploy checks that no other rule has the new name (`sysdig_rule_name_taken`), creates the rule under it and adds it to its policies, and only then takes the old rule out of every policy that holds it and deletes it; a policy that held the old rule by hand is named with `sysdig_policy_unrecorded` and does not get the new one. A replacement that stops after its create is `sysdig_deploy_partial`, the old rule still running, and the next deploy finishes it. A run that cannot persist state, on a tenant that accepts `RELEASE`, creates no rule for a renamed rule under `DISABLEMENT`: unless a rule of the new name already carries its marker, it keeps the recorded rule as it is, warns `deployment_state_shard_kept`, and the production run retires it ([Deploy](../../cli/deploy.md#output)). A dry run shows such a rule as `replace (rename)` (`replace (becomes a tuning)` or `replace (no longer a tuning)` under the same name), and `--json`'s row, dry or not, with `replaces` and `replaces_name` ([Output](../../cli/deploy.md#output)). Deployment state records, beside the rule's id, the policies deploy put it in ([Sysdig bindings](deployment-state.md#the-shard)), and every deploy reconciles against them: the rule joins each policy the block or the tenant wants and leaves each recorded one no longer wanted, so a block whose `policies` move from one policy to another leaves the first; a policy that holds the rule and is in neither list was joined by hand and is left alone (`sysdig_policy_unrecorded`, a warning). A disabled rule leaves every recorded and wanted policy, since Sysdig has no disabled flag and runs a rule only through a policy. A deleted rule (`DELETION`, or `--prune` of a rule whose file is gone) first leaves every policy whose rule names hold it, recorded or not, because Sysdig refuses to delete a rule a policy holds; a policy that joined it after the run listed the policies makes the delete fail with `sysdig_rule_in_use`, and the next deploy finishes it. Since a policy holds rules by name, a delete, like a replacement's retire of the old rule, first asks Sysdig for the rules of that name: another rule that is not a tuning, Sysdig's own included, fails it with `sysdig_rule_name_taken`, and the rule is not taken out of its policies or deleted; a replacement's old rule the answer no longer lists is already gone, and counts as retired with nothing written, while a rule its read found that the answer does not list fails with `sysdig_rule_lookup_failed`. The name and whether the rule is a tuning come from its binding, so a delete or a prune reads no rule. A tuning joins and leaves no policy: the policies that hold its name hold the tuned rule. A `429` is sent again whatever the method, after `Retry-After`, else `X-RateLimit-Reset`, else 5 seconds, three times at most (`sysdig_rate_limited`); a read or a delete a gateway answered (`502`, `503`, `504`) is sent again too, and a create or an update never is. Sysdig has no dry run, so before the first write for a rule deploy checks, from that one listing, that each policy the rule joins exists (`sysdig_policy_missing`), has the type the rule's `source` joins (`sysdig_policy_type_mismatch`), and is not Sysdig-managed (`sysdig_policy_managed`), and warns of one that is disabled (`sysdig_policy_disabled`: the rule deploys but raises no event there); before a create it asks Sysdig whether another rule, Sysdig's own included, already has the name (`sysdig_rule_name_taken`). A failed check writes nothing. `opentide doctor --live` makes the same policy checks of the tenant setup (its `tenant_setup` check), and asks the tenant for a policy of the type each of the workspace's Sysdig rules that name no `policies` joins (`sysdig_policy_required`). A rule with no id in deployment state is found on the tenant before it is created, in every run, a pull request's staging run included: deploy writes the tag `opentide_uuid:<uuid>` last among the rule's tags (also when the block sets `tags`; a tuning has none), looks the rule up with the same `GET /api/secure/rules/groups?name=<name>` the name check sends, and adopts the one custom rule of that name that holds the tag as a whole tag in exact case, is no tuning and no other rule's, recording its id and name as a create's and handling it as a bound rule (`sysdig_rule_adopted`, logged without raising the exit code). Several such rules fail the rule with `sysdig_rule_duplicated`, a lookup that fails with `sysdig_rule_lookup_failed` (nothing is created then), and a disable or delete that finds none is `external_id_missing`. A rule whose recorded id the tenant lost is looked up the same way before it is created again. A tuning is never adopted: it is created unless a custom tuning of its name exists that no deployment state binds (`sysdig_rule_name_taken`, naming them). A rule deployed before this tag existed has none until its next update: with a recorded id it is updated and gains it; without one it reads as taken by name. A create that got no answer, lost its connection once sent, or got a `5xx` is never sent again (`sysdig_create_unconfirmed`); a `400` from Sysdig's server-side validation is `sysdig_rule_invalid`, with Sysdig's message; a refused token or an unreachable tenant stops the tenant (`sysdig_tenant_unauthorized`, `sysdig_tenant_unreachable`). A rule whose writes partly landed (created, but not joined to its policies) fails with `sysdig_deploy_partial`, which lists what was applied and what was not; the next deploy finishes it. An organisation's own Falco macros and lists, and its appends to Sysdig's `user_known_*` and `user_expected_*` hooks, are the top-level `[[macros]]` and `[[lists]]` of `.opentide/configurations/platforms/sysdig.toml`, beside its `[[tenants]]`, each naming the Sysdig tenants it is defined on (a `platforms/sysdig-falco.toml`, where opentide 1.3.0 kept them, is refused with `sysdig_falco_file_moved` and never read): deploy creates and updates them before the rules that name them and deletes an append that left the file after them, keeping each entry's Sysdig id in the tenant's [state file](deployment-state.md#sysdig-falco-definitions-state). It never writes an entry Sysdig manages, never adopts one by itself, never sends a create twice, and never deletes a base as a side effect: `opentide deploy --retire-definitions` deletes one after the checks of [Falco macros and lists](../../cli/deploy.md#falco-macros-and-lists). `opentide validate` checks the entries (`sysdig_falco_config`, `sysdig_falco_tenant`, `sysdig_falco_duplicate`, `falco_definition_name`, `falco_append_condition`, `falco_definition_cycle`), and the analysis resolves a rule's bare macro and list names for each tenant the rule deploys to against the block, then that tenant's entries, then its snapshot, or the Falco defaults for a tenant without one (sysdig-1.1 1.13).

The block's `source` is the event source as Sysdig names it: `syscall` (the default), `awscloudtrail`, `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`, `guardduty` or `windows`. Each joins the runtime policy type of its name, but `syscall`, which joins `falco` policies. Any other name is an error (`sysdig_source_unknown`): the upstream cloudtrail plugin's `aws_cloudtrail` in particular, which Sysdig stores but never validates nor runs, and which `validate --fix` rewrites to `awscloudtrail` (it applies a suggestion that differs only in case or separators; a near miss, or one with a digit such as `K8s-Audit`, is offered for review). `observation` is refused too (`sysdig_source_managed_only`): only Sysdig's own policies hold those rules. The engine checks the fields of every source a custom rule may name, against the fields Sysdig's field reference serves for it (`data/catalogs/sysdig/fields.toml`): a field of another source, or a typo, is `falco_unknown_field`. `syscall` is libsinsp's fields plus the agent's own; `windows` reads libsinsp's process, file and user fields and names its events' arguments itself (`evt.arg[filename]`); `azure_platformlogs` and `gcp_auditlog` add the fields of Sysdig's reference pages for them; `k8s_audit`, `okta` and `github` are exactly what Sysdig serves, which can be fewer than the upstream plugins have (a `.falco` file keeps the plugins' fields). Sysdig runs no field validator for `azure_platformlogs`, so an unknown field there is a warning, not an error; it validates `awscloudtrail`'s conditions but not its outputs, so an unknown output field there is a warning too. A cloud source's field that takes an argument in Sysdig's rules (`entra.targetResourceOfType.userPrincipalName[User]`) takes one here. A Sysdig block's `syscall` condition is checked as a Sysdig agent runs it: libsinsp's fields plus the agent's own (`proc.hash.sha256`, `dns.*`, `fim.*`, ...), an unknown event type (`evt.type = dns`) as a warning, and a bare name in a value list as a tenant list rather than a value. A raw `.falco` file is plain Falco.

[`opentide sync sysdig`](../../cli/sync.md) reads each Sysdig tenant's runtime policies, macros, lists and rule names, read-only, into a sorted snapshot under `.opentide/catalogs/sysdig/<tenant>/`, so that a sync after the tenant changed shows the change as a git diff, and `--check` fails CI when the snapshot is out of date.

Exabeam New-Scale SIEM takes correlation rules. An `exabeam` block is one rule: one or more `sequences`, each a filter in the Exabeam Query Language (profile `rule`) that triggers on any matching event or on a `threshold` (`count`, `unique_count`, `value`, `max`, `min`, `sum` or `average` with `more_than`, `less_than`, `in` or `not_in`, within a window). Two or more sequences correlate within `correlation.within`, optionally on common fields, in the order they are written. `outcome` is `alert` (the default), `case` or `none`, with an optional `email`, `suppression`, `delay` (7 to 180 minutes) and `schedule`. Durations are a whole number and one unit (`30m`, `4h`, `1d`, and `2w` for `suppression.for`).

```yaml
configurations:
  exabeam:
    schema: platform::exabeam::1.0
    status: STAGING
    outcome: case
    sequences:
      - name: Failed logins from outside
        query: |
          activity_type:"app-login" AND outcome:"fail"
          AND NOT src_ip:[10.0.0.0/8]
        group_by: [src_ip]
        threshold:
          function: unique_count
          field: user
          operator: more_than
          value: 3
          within: 30m
    suppression:
      for: 1h
      group_by: [src_ip]
```

Deploy derives the Exabeam rule name (the block's `name`, else the rule's), the description (whitespace collapsed, then an `ATT&CK:` line and an `opentide: <uuid>` line) and the severity (`none` to `critical`, from `response.alert_severity` unless the block sets it). It creates, updates and deletes through the Correlation Rules API, always sending the whole rule; `DISABLEMENT` is the same `PUT` with `enabled: false`. The rule UUID is kept in [deployment state](deployment-state.md). A rule with no id recorded for the tenant is first looked up by its marker, the last non-empty line of the rule's `description` (`opentide: <uuid>`, in exact case), in the tenant's unfiltered rule list (`GET /correlation-rules/v2/rules`, matched client side, one listing a tenant a run), in every run, local, production or a pull request's staging run: none, it is created; one, that rule is adopted, updated, disabled or deleted as a recorded rule is (by its id, with no name check), and its id recorded (`exabeam_rule_adopted`); several, the rule fails naming them and nothing is written (`exabeam_rule_duplicated`); a list that fails, that carries a paging member or a `total` or `count` that is not the number of rules it lists, or that holds rules and no `description` creates nothing (`exabeam_rule_lookup_failed`). A recorded rule whose `PUT` answers `404` is looked up the same way before it is created again. Before a create, deploy checks that no Exabeam rule has the name, case-insensitively, and fails with `exabeam_name_conflict` rather than adopt a rule that holds the name but not the marker; a create with no answer, or a server error, is never sent again (`exabeam_create_unconfirmed`). Requests are paced to 100 a minute across every Exabeam tenant of a run, and a `429` is waited out. A tenant names its API `region` (`us-west`, `us-east`, `ca`, `eu`, `sa`, `sg`, `ch`, `jp`, `au` or `uk`; calls go to `https://api.<region>.exabeam.cloud`), or an `api_url`, and its `client_id` and `client_secret` as `$VAR`s; `test_mode = true` deploys every block that does not set `test_mode` in test mode.

`opentide validate` checks the block (the `exabeam_*` codes) and two enabled blocks sharing a name (`exabeam_name_duplicate`). It warns, as `opentide lint` does, on `outcome: none` without an `email` (`exabeam_outcome_silent`: nobody is told when the rule triggers) and on a `correlation.within` that is not more than the ordered sequences need, their windows plus a minute between sequences (`exabeam_correlation_window`). `validate query --platform exabeam --live` sends each sequence filter to Exabeam Search over the last 15 minutes: Exabeam has no rule preview, so the condition, windows and grouping are not checked on the tenant. [`opentide query --platform exabeam`](../../cli/query.md) runs a `system: exabeam` hunt through Search, at most 3,000 rows. `deploy --dry-run` shows the create request.

Google Security Operations (Google SecOps, formerly Chronicle) takes YARA-L 2.0 custom rules. A `google_secops` block carries the rule's sections as keys: `events`, `outcome` and `condition` (and `setup`, `export`) as YARA-L text, written as block scalars, and `match` and `options` as YAML objects. Deploy assembles the rule from them: `rule <name> {`, a `meta` section it derives from the rule (author, description, severity, priority, the ATT&CK `technique` list Google's coverage matrix reads, `opentide_uuid` and `opentide_version`, then the block's own `meta`), then each section under its label. The rule name is the block's `name`, else the rule's title in `snake_case`.

```yaml
configurations:
  google_secops:
    schema: platform::google_secops::1.0
    status: PRODUCTION
    run_frequency: LIVE_CUSTOMIZABLE
    events: |
      $fail.metadata.event_type = "USER_LOGIN"
      $fail.security_result.action = "BLOCK"
      $fail.target.user.userid = $user
      $success.metadata.event_type = "USER_LOGIN"
      $success.security_result.action = "ALLOW"
      $success.target.user.userid = $user
    match:
      group_by: [$user]
      window: 30m
    outcome: |
      $risk_score = max(80)
    condition: |
      #fail >= 10 and $success
    options:
      suppression_window: 1h
```

`condition` is a block scalar on purpose: `condition: #fail >= 10 and $success` as a plain scalar is a YAML comment, loads as null, and fails with `yaral_section_empty`. `opentide validate` checks the block's constraints (`google_secops_rule_name`, `google_secops_severity`, `google_secops_run_frequency`, `google_secops_schedule`, `google_secops_meta_key`) and the sections' structure (`yaral_section_missing`, `yaral_section_empty`, `yaral_section_header`, `yaral_match_shape`, `yaral_match_window`, `yaral_option`), each at its field path, and that no two enabled blocks share a rule name, ignoring case (`google_secops_name_duplicate`). It warns, as `opentide lint` does, when `outcome` assigns no `$risk_score` (Google then gives every detection the instance's default score, 40 for an alert and 15 otherwise unless the instance's settings change them), when a rule matches a producer by a literal `ru_…` id, and on `run_frequency: LIVE` for a rule with two or more event variables, which deploy refuses because Google allows `LIVE` for single-event rules only (write `LIVE_CUSTOMIZABLE`).

Deploy goes through the Chronicle API v1 and keeps Google's rule id (`ru_<uuid>`) in [deployment state](deployment-state.md); it never lists rules. Every create and every changed text is compiled by `verifyRuleText` first, and an unchanged text is not sent again, so the rule keeps its revision (a new revision is re-initialised for about an hour). A bound rule is read with its deployment, unarchived first when archived, then its text, its `scope` and its run state are each updated only where they differ. A `PREVIEW` rule runs without alerting, `RELEASE` and `UNIVERSAL` alert, `DISABLEMENT` disables, even when the rule's new text fails `verifyRuleText` or its update (the failure is still reported, and an archived rule is left archived), and `DELETION` archives the rule, or deletes it without `force` when the tenant's `deletion = "delete"`, archiving it instead when Google refuses (any 4xx but 401, 403, 404 and 429): deploy never deletes a rule's detections. `runFrequency` is sent only when the block names `run_frequency`: otherwise Google keeps the rule's frequency, or gives a new rule its default, and never moves a rule off a legacy schedule, which it cannot undo. A block `schedule` is compared as Google stores it, and removed from the rule when removed from the block. `data_access_scope` is a data access scope id or its full resource name; a changed or removed one reaches every rule. Credentials are a service-account key, or Application Default Credentials (a service-account key, a gcloud user login or the metadata server), applied with their quota project; a token that cannot be obtained stops the tenant before any request (`google_secops_tenant_unauthorized`). A 429, or a 503 on any call but a create, is waited out (`Retry-After`, else Google's `RetryInfo`, else 5, 15 and 60 seconds, three resends at most); a create is never resent after a 5xx or no answer (`google_secops_create_unconfirmed`). Deploy warns when Google reports a bound rule's execution as limited or paused (`google_secops_rule_execution_limited`) or its compilation as failed (`google_secops_rule_compilation_failed`). It manages custom rules and their deployment only: curated rules, rule exclusions, reference lists, data tables, retrohunts and rule tests stay in the console. `validate query --platform google_secops --live` sends each rule to `verifyRuleText`, which compiles it with the instance's reference lists and data tables and creates nothing, and places each diagnostic on its section key and line. [`opentide query`](../../cli/query.md) runs a YARA-L search through `udmSearch`; `--rule` is not supported. The analysis engine checks the sections offline as the one rule deploy assembles (the `yaral_*` codes: UDM fields and enum values, functions, scope across sections, windows, outcomes, condition shape), in `opentide validate`, in `validate query --platform google_secops` without `--live`, and in editors; a `.yaral` or `.yl2` file is checked with `opentide validate query --file`. Hunts with `system: google_secops` are checked as YARA-L searches. `deploy --dry-run` shows the assembled rule.

### Datadog Cloud SIEM

Datadog Cloud SIEM takes real-time detection rules (`log_detection`) through the v2 Security Monitoring API. A `datadog` block groups the rule by meaning rather than by the API's layout: `queries` (what to look at), `detection` (how the queries become a match), `cases` (when a match becomes a signal) and `signal` (what happens to the signal). The block covers the `threshold`, `new_value`, `anomaly`, `impossible_travel`, `third_party` and `sequence` methods, scheduled rules (`schedule`, with `calculated_fields`), and queries `from: signals` that count the signals of other rules (`rules`). `hardcoded`, the method of Datadog's built-in rules, cannot be created (`datadog_method_unsupported`), and Datadog no longer accepts new `signal_correlation` rules: a query `from: signals` with `rules` does that work.

```yaml
configurations:
  datadog:
    schema: platform::datadog::1.0
    status: PRODUCTION
    queries:
      - name: failed
        query: source:okta @evt.name:user.session.start @evt.outcome:FAILURE
        group_by: ["@usr.email"]
      - name: success
        query: source:okta @evt.name:user.session.start @evt.outcome:SUCCESS
        group_by: ["@usr.email"]
    detection:
      method: threshold
      window: 5m
    cases:
      - name: brute force then success
        condition: failed > 10 && success > 0
        severity: high
        notify: [soc]
    signal:
      group_by: ["@usr.email"]
      keep_alive: 1h
      max_duration: 1d
    tags: ["team:identity"]
```

Each query is the Datadog search syntax, checked offline under the `rule` profile. A query is named `a`, `b`, … by its position unless it sets `name` (a `new_value` query is sent unnamed unless it sets one), and measures events unless it sets one of `count_distinct`, `sum`, `max` or (with `method: new_value`) `new_value`; an `impossible_travel` query compares the geolocation of its `location` field, `@network.client.geoip` unless it names another (`@network.client.ip`). A case's `condition` compares query names with whole numbers or with other queries (`exits > enters`), joined by `&&` or `||` and grouped by parentheses, and one upper-case `THEN` orders two conditions (`failed > 4 THEN success > 0`, not with `window: 0`); every query is used by some case's condition. Under `anomaly` the number is a percentile, `0.95`, `0.99`, `0.995` or `0.999` (`denied > 0.995`), and a case may have no condition; `new_value` cases have none. A case's `severity` defaults to `response.alert_severity`, and its `notify` entries are tenant aliases (`[tenants.setup.notifications]`) or raw `@handles`. Left out, the method is `threshold`, the window `5m`, `keep_alive` `1h` and `max_duration` `1d`. An `anomaly` rule's window is `30m`, the value Datadog stores on every anomaly rule whatever is sent, so no other is accepted. A `new_value` rule has no window (it is sent as `evaluationWindow: 0`, as on Datadog's own rules), its `keep_alive` and `max_duration` may be `0`, its `forget_after` is at least its `learning`, and it learns for a duration (`learning`) or until a value has been seen `learning_threshold` times (`0` or `1`). An `impossible_travel` rule learns each user's locations first when `learning` sets the baseline's duration, or with `baseline_user_locations: true` for Datadog's own duration. The block's `message` defaults to Goal, Strategy and Triage and response sections derived from the rule, with any `{{` in its text escaped. Tags keep their case, as Datadog keeps them on the rule (signals show them in lower case); a tag Datadog refuses (a space, a trailing `:`, a character other than ASCII letters, digits and `_-:./`, over 200 characters) is `datadog_tag`. Deploy adds lower-case tags: `source:` for each source the queries name, `tactic:` and `technique:` from the rule's ATT&CK techniques (a sub-technique as its parent), `security:attack`, `opentide_uuid:<uuid>` and the tenant's `tags`. A `third_party` rule turns logs another product already judged into signals: its queries are root queries (`query` and `group_by` only), each case matches them with a `query` of its own and sets the signal's `severity`, and the logs no case matches raise a signal of `detection.default_severity` (required); `detection.signal_title` and `detection.default_notify` are optional. Its cases are sent as `thirdPartyCases`, with no `queries` or `cases`: Datadog derives those and refuses an update that sends them, so a redeploy does not compare them. A `sequence` rule raises a signal when its `detection.steps` happen in order: each step has a `name`, a `condition` over the queries and a `window`, every step after the first a `within` (the time it may follow the one before), two to ten steps, each window and `within` under a day; the cases' conditions name steps (`failures > 0 && success > 0`). A block with `schedule` (`rrule`, an RFC 5545 recurrence such as `FREQ=HOURLY`; `timezone`, an IANA name; `start`, optional, `YYYY-MM-DDThh:mm:ss`) runs on that schedule over its window rather than in real time, and may define `calculated_fields` (`name`, `expression`), which its queries read as `#name`. A query `from: signals` may list in `rules` the UUIDs of other rules of the workspace with a `datadog` block: deploy sends those rules first and filters the query on the ids Datadog gave them (`@workflow.rule.id`), read from deployment state, so a rule named but not deployed to the tenant is refused before any request (`datadog_rule_reference`); a dry run with no tenant shows each id as `<rule:UUID>`. `opentide validate` checks the block's constraints (`datadog_method_unsupported`, `datadog_duration`, `datadog_window_order`, `datadog_query_name`, `datadog_measure`, `datadog_detection_option`, `datadog_signal_group_by`, `datadog_condition`, `datadog_severity`, `datadog_tag`, `datadog_third_party`, `datadog_sequence`, `datadog_schedule`, `datadog_calculated_field`, `datadog_rule_reference`), each at its field path, and warns when a condition mixes `&&` and `||` without parentheses, whose precedence in a condition Datadog does not document (`datadog_condition_mixed`). The anomaly defaults (`bucket`, `learning`, `tolerance`) and `detect_ip_transitions` are sent only as the block writes them.

Deploy keeps Datadog's rule id in [deployment state](deployment-state.md). A rule with no id recorded for the tenant is first looked up by its `opentide_uuid:<uuid>` tag in the org's custom rules (one listing a tenant a run, pages of 100 until the rules read reach the total Datadog's answer counts, matched client side on the whole tag, trimmed, in exact case), in every run, local, production or a pull request's staging run: none, it is created; one, that rule is adopted, updated, disabled or deleted as a recorded rule is, and its id recorded (`datadog_rule_adopted`); several, the rule fails naming them and nothing is written (`datadog_rule_duplicated`); a listing that fails, or reads fewer rules than its answer counts, creates nothing (`datadog_rule_lookup_failed`). The org's rules are also listed to find a create Datadog did not confirm, and to confirm a rule to disable or delete gone (below). A tenant's rules are deployed four at a time: up to four rules' requests are on the wire together, and each rule's row is printed, and its id recorded, in plan order. A rule whose `from: signals` query names a rule of the same four waits for the next four, so the id it reads is recorded first. Every create and update is first sent to `POST /security_monitoring/rules/validation`, so an invalid rule is reported before anything changes (`datadog_rule_invalid`, with Datadog's `errors[]`). A recorded rule is read first (`GET`): it is updated only when a property opentide writes differs from the compiled body (tags compared as a set, defaults Datadog adds ignored), with the `version` the read returned, so an unchanged rule is sent nothing; Datadog's `409` to a stale version is `datadog_concurrent_modification`; a property Datadog fills with its own default (an anomaly or new value rule's options), and an anomaly rule's `evaluationWindow`, which Datadog stores as 1800, are not differences. A default rule (`isDefault: true`) is never changed or deleted (`datadog_rule_default`). A rule gone (`404`, or `isDeleted`) is looked up by its tag and adopted when another rule holds it, else created again (`datadog_rule_recreated`), or forgotten under a DISABLEMENT or a DELETION (`datadog_rule_missing`); Datadog's `404` body does not name the rule, so before a rule is forgotten a `404` is confirmed against the org's custom rules, listed after it (every page): a listing that still holds the id, or that fails, fails the rule and keeps its id. `PREVIEW` deploys the rule enabled with no notifications on its cases and the tag `opentide_strategy:preview`; Datadog has no mode that runs a rule without signals, and its notification rules route signals whatever a rule's own notifications say, so exclude `opentide_strategy:preview` from them. A pull or merge request's staging run creates new rules too: the tag finds them again on its next run, so it never makes a second copy. Datadog's docs say a modified rule's learning restarts at day 0, so promoting a `new_value` or `impossible_travel` rule from `PREVIEW` may restart its learning (whether a change of notifications and tags alone does is not documented). `RELEASE` and `UNIVERSAL` deploy the rule enabled with its notifications, `DISABLEMENT` sends `isEnabled: false` alone (with the `version`), neither compared nor validated, and `DELETION` deletes the rule. A 429 is waited out for the seconds `X-RateLimit-Reset` gives, three resends at most, and never for more than 120 seconds (`datadog_rate_limited`); a create that gets a 5xx or no answer is looked for among the org's custom rules by its `opentide_uuid:<uuid>` tag: none, it is sent once more; one, its id is recorded (`datadog_create_confirmed`); more, the rule fails naming them (`datadog_rule_duplicated`); a listing that fails leaves it `datadog_create_unconfirmed`. A rule managed by Terraform as well is changed back and forth on every run: remove it from Terraform's state before opentide takes it over. To adopt a rule made in Datadog, write its block and record its id in the rule's shard before the first deploy, or add the tag `opentide_uuid:<uuid>` to it in Datadog.

The tenant names its `site` (`datadoghq.com`, `us3.datadoghq.com`, `us5.datadoghq.com`, `datadoghq.eu`, `ap1.datadoghq.com`, `ap2.datadoghq.com`, `uk1.datadoghq.com`, `ddog-gov.com`, `us2.ddog-gov.com`), or an `api_url`; another site is `datadog_site`. `api_key` and `app_key` are `$NAME` placeholders, sent as `DD-API-KEY` and `DD-APPLICATION-KEY`; use a service account's application key scoped to `security_monitoring_rules_read` and `security_monitoring_rules_write` (validation needs write), and `logs_read_data` for searches. `validate query --platform datadog --live` validates each rule whole through `rules/validation`, then its `system: datadog` hunts on Logs Search; with `--file`, `.datadog` files are checked on Logs Search. [`opentide query`](../../cli/query.md) runs a search through Logs Search, paged by its cursor; `--rule` runs each of a block's queries. `deploy --dry-run` shows the body, an alias as `<tenant:notifications.ALIAS>` when no tenant is reached. The specification is `specs/platforms/datadog-1.0.md` in opentidehq/specifications (version 1.2, RFC 0031), with the search syntax in `specs/languages/datadog-1.0.md` (RFC 0022).

Normative capability flags and the shared block: [Platforms spec](/docs/specifications/specs/platforms/).

### Graylog

Deploy keeps Graylog's event definition id in [deployment state](deployment-state.md). A rule with no id recorded for the tenant is first looked up by its opentide marker in the tenant's definitions, in every run, local, production or a pull request's staging run. The marker is the tag `opentide.<uuid>`, which deploy sends first in `tags` on Graylog 7.2 and later, and on every version the last line of the description, `opentide: <uuid>`, which deploy appends as a last paragraph on Graylog 6.3, 7.0 and 7.1 (they keep no tags) and, on 7.2 and later, still reads from a definition written before an upgrade. The listing is `GET /api/events/definitions/paginated`, unfiltered, 100 a page from page 1, until the definitions read reach the answer's `pagination.total`; it is made once a tenant a run, when the first rule needs it. Graylog leaves the definitions the token's user may not read out of the listing and its total without saying so, so deploy first checks that the user holds `eventdefinitions:read` on every definition (one more `GET`; `opentide doctor --live` makes the same check), and creates nothing when it does not (`graylog_rule_lookup_failed`). A marker matches only exactly (the lowercase uuid, a whole tag or the whole last line): none found, the definition is created; one, it is adopted, its scope read, updated, disabled or deleted as a recorded one is, and its id recorded (`graylog_rule_adopted`, logged, not a warning); several, the rule fails and nothing is written (`graylog_rule_duplicated`; a tag on one definition and the line on another are two); a listing that fails, comes back short of its total or needs more than 50 pages creates nothing (`graylog_rule_lookup_failed`). A recorded definition Graylog no longer holds is looked up the same way before it is created again (`graylog_definition_recreated`). A pull or merge request's staging run therefore creates rules too, and finds them again on its next run. A definition written before this behaviour on Graylog 6.3 to 7.1 has no marker line and is found only by its recorded id; its next update adds the line to its description.

## Exclusions

A Microsoft Sentinel, Defender, Splunk, CrowdStrike, Graylog, Carbon Black Cloud, Elastic, Google SecOps, Exabeam, Datadog or Sysdig block takes `exclusions`: matches the rule leaves out, for a stated reason, on some tenants or all, until a date.

```yaml
configurations:
  sentinel:
    query: |
      SigninLogs
      | where ResultType != 0
    exclusions:
      - name: vulnerability-scanner
        reason: The scanner signs in with a stale password on purpose.
        owner: soc-platform
        ticket: SEC-1234
        expires: 2027-03-31
        tenants: [prod]
        match:
          - field: IPAddress
            cidr: 10.20.0.0/24
          - field: UserPrincipalName
            starts_with: svc-scan
      - name: break-glass
        reason: Break-glass accounts are watched by another rule.
        owner: soc-platform
        raw: "| where UserPrincipalName !in (breakGlass)"
        let:
          breakGlass: bg-admin@example.com
```

| Key | Meaning |
|-----|---------|
| `name` | Required, unique in the block: `^[a-z0-9][a-z0-9-]{0,62}$` |
| `reason`, `owner` | Required. Why the matches are expected, and who answers for it. Never sent to the platform |
| `expires` | The last day it applies (`YYYY-MM-DD`, UTC). Required with `tenants`, and at most a year ahead |
| `ticket` | A reference to the decision |
| `enabled` | `false` keeps the entry without applying it |
| `tenants` | The tenants it applies to; every tenant when left out |
| `match` | Conditions that must all hold: a `field` of the platform's language and one of `is` (a value or a list), `contains`, `starts_with`, `ends_with`, `cidr` (networks, one or a list) |
| `raw` | Instead of `match`: a filter in the platform's language ([per platform](#what-each-platform-compiles)) |
| `let` | KQL only, with `raw`: the names its filter binds |

Deploy, the dry run and `opentide query --rule` compile the entries that apply to each tenant on the day of the run: in name order. Text compares without case, and a row that lacks a field is never excluded by a condition on it. What a platform cannot compile exactly is refused (`exclusion_operator_unsupported`), never compiled into a narrower or wider filter. An entry stops applying the day after `expires`; the next deploy of the rule sends the query without it. See [`validate`'s exclusion codes](../../cli/validate.md#exclusions).

### Which rules take an exclusion

An exclusion only removes events or rows. On a rule that alerts because something is missing, too few or never seen before, that can raise an alert, so an entry is taken only where the form of the rule shows that it cannot. Everything else, a form opentide cannot read included, is [`exclusion_adds_alerts`](../../cli/diagnostics.md#exclusion_adds_alerts): `validate` and the editor report it on the entry, and a deploy fails the rule on that tenant before it sends anything.

| Platform | Takes an entry |
|----------|----------------|
| `microsoft_defender`, `crowdstrike`, `carbon_black_cloud`, `sysdig` | every rule |
| `sentinel` | no `trigger`, an NRT rule, or `trigger.operator: GreaterThan` |
| `splunk` | a trigger on every result, or on a number that is `greater than`; no custom condition |
| `elastic` | `query`, `threshold`, `threat_match` and `esql`; `eql` with no missing event, no `until` and no pipe. A `new_terms` rule, and an `eql` sequence with a missing event or `until`, take an entry only on their keys |
| `google_secops` | a `condition` that does not negate the entry's event variable or a group, bounds counts only from below, and compares only a `count`, `count_distinct` or `max` outcome so |
| `exabeam` | every threshold is a `count`, `unique_count` or `max` that is `more_than`, or a `value` |
| `datadog` | `threshold`, `sequence` and `third_party`, every condition `>` or `>=` a number, and no `sum` |
| `graylog` | no `aggregation`, or a condition of `count`, `card` and `max` by `>` or `>=` |

The message names the entry and the rule, quotes what in the rule makes it unsafe, says what would go wrong, and what to do instead. [`opentide explain exclusion_adds_alerts`](../../cli/explain.md) shows each refused form with a rule before and after. A modifier that changes a rule's form on a tenant is checked for that tenant.

### What each platform compiles

| Platform | Compiled filter | `raw` | Refused |
|----------|-----------------|-------|---------|
| `sentinel`, `microsoft_defender` | The `let` statements, the query, `\| where not((E1) or (E2))`, then each `raw` text. Number, boolean and `cidr` comparisons are wrapped in `coalesce(..., false)` | KQL stages: `where`, `filter`, `search`, `join kind=leftanti` | nothing |
| `splunk` | The query, `\| search NOT ((E1) OR (E2))`, then each `raw` text, in the saved search's `search`. No other setting changes | SPL stages: `search`, `where`, `regex` | IPv6 `cidr`; a value with `*` or a backtick, which `search` cannot escape |
| `graylog` | `(<query>) AND NOT ((E1) OR (E2))`, a `raw` expression one more bracketed term. A string is a regular expression with both cases of each letter | a Lucene expression | `cidr`; `message` and `full_message`; a value whose expression is longer than 1,000 characters |
| `crowdstrike` | `\| !((E1) or (E2))` after the query, then one `\| !cidr(field, subnet=[…])` for each network. A string is a case-insensitive regular expression (`field=/^v$/i`) | stages of filters and filter functions (`\| !in(field="ComputerName", values=["scan-*"])`), which keep the events that match | `cidr` beside another condition: CQL joins no function to a filter |
| `carbon_black_cloud` | `(<query>) AND NOT ((E1) OR (E2))` in the report's query | a Lucene expression, which is how a string is excluded | every string comparison; `cidr` on a field that is no netconn address field, or of the other IP version. Numbers and booleans compile, and `cidr` on `netconn_ipv4`, `netconn_local_ipv4`, `netconn_remote_ipv4`, `netconn_proxy_ipv4` and the four `_ipv6` fields (`netconn_ipv4:10.20.0.0/24`, `netconn_ipv6:"2001:db8::/127"`) |
| `elastic` | On an `esql` rule, the query, then `\| WHERE NOT COALESCE((E1) OR (E2), false)`. On every other rule, one negated filter after the block's `filters`, named `opentide exclusions`, a `bool` with one clause per entry; strings are `term` or `wildcard` with `case_insensitive`. No exception item is written | on `esql` rules, `\| WHERE` stages; on the others, none | on the others, a field ECS types as `text` or `match_only_text`. A `machine_learning` rule takes no exclusion |
| `google_secops` | One line `not (E1)` per entry after the last line of `events`; strings compare without case (`nocase`, `strings.to_lower`), `cidr` is `net.ip_in_range_cidr` | a boolean expression | `is: 0` and `is: false`, which a missing field equals. A `field` starts with an event variable of `events` (`$e.principal.hostname`), `any` before a repeated one, and one entry reads one variable (`exclusion_field`). An enum field takes no string (`exclusion_query`) |
| `exabeam` | `(<query>) AND NOT ((E1) OR (E2))` in every sequence of the rule. A string is a case-insensitive regular expression (`RGXi`), `cidr` is `field:[10.20.0.0/24]` | a filter expression (`src_ip IN "Scanners"`). One that reads a context table is a negated group of its own, and counts toward Exabeam's two for a query | IPv6 `cidr`, and `cidr` on a field that holds no address; a number or a boolean without quotes on a text field, which Exabeam matches as one word of the value (write `is: "4625"`); a string on a number, boolean or time field. A field Exabeam's Common Information Model does not list is compared as you write it |
| `datadog` | `(<query>) -((E1) OR (E2))` in every query of the rule | a search expression, with the case you write | a string that has a letter; `cidr` on a tag (it needs an `@` attribute) |
| `sysdig` | One Falco exception per entry after the block's `exceptions`, named `opentide_<name>`. Text is a `glob` with both cases of each letter (`[nN][cC]`); numbers, booleans, IP addresses and networks compare with `=` | none | `cidr` on a field that is no network field (write `fd.snet`, not `fd.sip`); a number the field cannot hold; an unquoted `1.10` on a text; a letter such as `é`; a comparison on a list; on `evt.type`, all but `is` with the name of an event. On a `windows` rule, and on a tuning of a rule that is no Falco default rule, text takes only `contains` |

After `stats` or `table` (on CrowdStrike, `groupBy()` or `table()`), only the columns the search returns can be excluded on.

An exclusion that is not one rule's goes in [`exclusions.toml`](../configuration.md#exclusions), which targets rules by uuid or flag.

Each platform has one mode, which [`opentide info --json`](../../cli/info.md) prints as `platforms[].exclusions`:

| Platform | Mode | Compiled by this opentide |
|----------|------|---------------------------|
| `sentinel`, `microsoft_defender`, `splunk`, `crowdstrike`, `graylog`, `carbon_black_cloud`, `elastic`, `google_secops`, `exabeam`, `datadog` | `inline` | yes (`state: available`); Elastic's `machine_learning` rules take none |
| `sentinel_one` | `inline` | not yet (`pending`) |
| `harfanglab` | `inline` for Sigma rules; YARA rules take none | not yet (`pending`) |
| `sysdig` | `native` (Falco `exceptions`) | yes (`state: available`) |
| `bitdefender` | `unsupported` | never |

An entry that applies where nothing compiles it is `exclusion_unsupported`: `validate` fails it and that tenant's deploy fails before any request. The message says whether the platform, or the kind of rule, cannot take exclusions, or this opentide does not compile them yet.

An entry written with `query` or `tenant`, the earlier form, is not read: `validate` fails it (`exclusion_invalid`) and it does not deploy. [`opentide migrate`](../../cli/migrate.md#old-sentinel-and-defender-exclusions) rewrites it, or by hand: write `query` as `raw` and `tenant: a` as `tenants: [a]`, and add `name`, `owner` and, with `tenants`, `expires`.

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

On every platform whose block holds a technique list, the block's list wins; otherwise the rule's objective supplies the techniques. Sentinel (`alert.techniques`, `alert.tactics`) and Microsoft Defender (`alert.techniques`, sent as a tactics tree) have such lists: when the block sets one (an empty list counts as unset), deploy sends it, and only when it does not are the techniques resolved from the rule's `detection_model` sent. The two lists are never merged. Sentinel holds what it sends to ATT&CK v18 and warns about each id it changes. CrowdStrike is the exception: its `details.tactic` and `details.technique` hold one value each, so they are sent only when set and never inherited. The platforms with no block field send the rule's own `techniques` with the objective's (Carbon Black the objective's only; SentinelOne and HarfangLab none). See [ATT&CK techniques](../../cli/deploy.md#attck-techniques) for each platform.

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
See [`validate`](../../cli/validate.md#query-validation).

## The `query` field

Where a platform spec marks `query` required, the value is a non-blank string. A Splunk block takes the [splunk-1.0](/docs/specifications/specs/platforms/splunk-1.0/) layout only: the `splunk::2.x` keys (`search`, `cron_schedule`, flat `throttling`, `notable`, `scheduling.frequency`, ...) are unknown keys, as every other unknown key is.

`opentide validate` checks a Splunk rule's `scheduling.schedule.frequency`: more than 60 minutes, 24 hours or 30 days is an error, because Splunk refuses the schedule (`splunk_frequency`), and a frequency that does not divide its hour or day, such as `45m` or `5h`, is a warning, because its runs are not that far apart (`splunk_frequency_uneven`). Write any other schedule as `cron`. With a `cron_schedule` in the block's `advanced` table, which is deployed instead, only a frequency that is not a whole number of `m`, `h` or `d` is an error.

A Splunk rule with `scheduling.type: Real Time` is a search that keeps running, and each matching event raises an alert. It holds one search slot for as long as it is enabled. `timerange.lookback` is the window it watches, and `schedule` only says when Splunk starts it (every minute without one). Leave `earliest` and `latest` out: with a time that is not a real-time one (`rt`, `rt-5m`), the rule never runs, and `opentide validate` warns (`splunk_real_time_bounds`).

### Splunk's `advanced` table

A Splunk block's `advanced` table sets `savedsearches.conf` keys that no other field of the block sets, such as the parameters of a custom alert action:

```yaml
configurations:
  splunk:
    query: index=main sourcetype=canarytokens
    advanced:
      action.misp_alert_create_event.param.title: "Canary token triggered"
      action.misp_alert_create_event.param.distribution: 0
      action.misp_alert_create_event.param.tags:
```

`opentide deploy` sends each key as written: a `null` value as the empty value, a boolean as `1` or `0`, any other value as text. A list or table is refused, as `savedsearches.conf` cannot hold one, and so is a blank key. A key the block also sets (`alert_threshold`, `cron_schedule`) takes the `advanced` value. A modifier in `platforms/splunk.toml` edits the table as `advanced."<key>"` before the rule compiles ([Modifiers](../configuration.md#splunks-modifiers)). An action whose parameters are set here is triggered when it is in the tenant's `[tenants.setup] actions_enabled`. The table is left out of the generated templates and of editor completion.

### Splunk's saved search

The saved search's `search` is the block's `query` as you wrote it, trimmed, with nothing appended: `opentide query --rule` and `validate query --live` send the same text. Its `description` is the rule's, followed by a last line, `opentide rule <uuid>`, that names the rule, so a deploy can find and delete the saved search an earlier name of the rule left ([Splunk's renamed rules](../../cli/deploy.md#splunks-renamed-rules)). opentide writes `alert.managedBy` empty, Splunk's default; set it, or any other `savedsearches.conf` key, in the `advanced` table.

Through 0.28.1 every search ended with `| eval MDR_UUID="<uuid>", MDR_status="<status>"` and a call to the `soc_macro_auto_mdr_mapping(MDR_UUID)` macro, and `alert.managedBy` held the rule's `response.responders` (else `[deployment] default_responders`). Such a saved search has no `opentide rule` line, so [add it](../../cli/deploy.md#splunks-renamed-rules) before you deploy the rule again. Deployed again, it loses all three: its `search` is replaced and its `alert.managedBy` emptied. A dashboard, lookup or alert that reads `MDR_UUID` or `MDR_status` from its results needs another source, such as an `eval` in the rule's own `query`.

### Splunk's search macros

An organisation's Splunk search macros are the top-level `[[macros]]` of `.opentide/configurations/platforms/splunk.toml`, beside its `[[tenants]]` ([splunk-macros-1.0](/docs/specifications/specs/platforms/splunk-macros-1.0/)). Each entry is one `macros.conf` stanza: `name` (without an argument count: the stanza `corp_hosts(1)` comes from `args`), `args` (the argument names, in order), `definition`, and optionally `iseval`, `validation`, `errormsg`, `description`, `app` (the tenant's `app` when left out), `sharing` (`app`, the default, or `global`; `private` is refused), the `tenants` it is defined on, and `enabled` (default `true`):

```toml
# .opentide/configurations/platforms/splunk.toml
[[macros]]
name = "corp_hosts"
args = ["site"]
definition = "host=$site$-*"
description = "The hosts of a site"
sharing = "global"
tenants = ["prod"]
```

A macro is its name, its argument count and its app: `corp_hosts` and `corp_hosts(1)` are different macros. `opentide validate` checks the entries (its `configuration` check: [`splunk_macro_config`](../../cli/diagnostics.md#splunk_macro_config), `splunk_macro_tenant`, `splunk_macro_name`, `splunk_macro_args`, `splunk_macro_duplicate`, `splunk_macro_cycle`) and parses each definition and `validation` on its own (its `queries` check: `splunk_macro_definition`).

A backtick call in a Splunk rule's `query` resolves, for each tenant the rule deploys to (its `tenants`, else every Splunk tenant), in the tenant's `app`: against the file's enabled entries (the app's own, then a global one), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`, when one is committed), then, only without a snapshot, the bundled catalogue of the macros Splunk's apps ship. A call that resolves nowhere is `splunk_macro_unknown` (an error with a snapshot, a warning without), one with another argument count `splunk_macro_arity`, one the file defines for other tenants only `splunk_macro_not_deployed`, one shared only in another app `splunk_macro_not_visible`, and a malformed call `splunk_macro_call`. The resolved calls are then expanded, recursively, with each `$arg$` replaced by the call's argument (an `iseval` macro becomes a placeholder string), and the SPL engine checks the expanded search: an error inside an expansion is `splunk_macro_expansion` at the call, naming the macro; a cycle is `splunk_macro_cycle`, more than 16 nested expansions, or an expansion past the search's budget (10000 expanded calls or 1 MiB added, which a macro calling another many times reaches quickly), `splunk_macro_depth`. These checks run only when the workspace defines a macro or holds a Splunk snapshot; otherwise a call is left as written. The editor reports the same and adds completion, hover and go to definition ([Splunk search macros](../../cli/lsp.md#splunk-search-macros)).

`opentide deploy` writes the macros to each tenant they are defined on, before the saved searches that call them and a macro after the macros it calls, and keeps them in `.opentide/states/splunk-macros/<tenant>.json`: a full `RELEASE` run reconciles every macro of the file, a narrowed run writes only the macros its rules call, and a macro that left the file is reported `splunk_macro_retirable` until `deploy --retire-definitions` deletes it ([Splunk search macros](../../cli/deploy.md#splunk-search-macros)). `opentide sync splunk` reads each tenant's app and global macros into the snapshot `.opentide/catalogs/splunk/<tenant>/` ([sync splunk](../../cli/sync.md#sync-splunk)), which the checks above resolve against and which a retire needs.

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
