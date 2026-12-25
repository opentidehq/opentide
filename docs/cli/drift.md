---
title: opentide drift
description: Read each deployed rule back from its tenant, compare it with what the repository would deploy, and report the drift as JSON or Markdown.
---

# opentide drift

Compare the rules on each tenant with the repository, and report every difference. `opentide drift` never writes to a tenant; [`opentide drift fix`](#opentide-drift-fix) resolves what it reports.

```bash
opentide drift
opentide drift --platform sentinel --tenant prod
opentide drift --kind rule
opentide drift --format markdown --output opentide-reports/drift.md
opentide --json drift --format markdown --output opentide-reports/drift.md > opentide-reports/drift.json
```

A rule is **in sync** exactly when the next `opentide deploy` would send it nothing. Drift builds the request a `RELEASE` and `PREVIEW` deploy would send, as [`deploy --dry-run`](./deploy.md) does, and reads the rule back from the tenant.

**The verdict is the platform's unchanged check.** Each platform has a pure check of whether the tenant already holds what its deploy would send, and where the deploy reads a rule first it calls that same function to skip the write. Drift calls that function for its verdict: a rule the deploy would skip is `in_sync`, and one it would write is `drifted`. It never keeps a second copy of the check, so a change to a deploy cannot make drift's verdict wrong. The platform's profile only **explains** a rule the deploy would write, by listing the fields that differ. A field the platform writes itself (ids, timestamps, versions), a default the platform fills in, a duration written another way (`PT1H` and `01H00M00S`) or a list the platform sorts is not listed. When the deploy would write a rule and no field is identified, the state is still `drifted`, with no differences and the note `no_field_identified`, and the Markdown report says so.

A value a dry run cannot know without a tenant (`<send-time:…>`, `<tenant-read:…>`, `<tenant:…>`) is not compared: before the check, the tenant's own value stands in for it, or the path is removed when the tenant holds none, so a placeholder never makes the check reject. The rules a Datadog query names in `rules` are compared: drift reads their ids from deployment state, as the deploy does. A named rule with no recorded id is a difference on that query.

## Exclusions

The expected body holds the [exclusions](../usage/concepts/exclusions.md) that apply on the day of the run (UTC, read once at its start). An exclusion that ended since the last deploy is therefore still on the tenant and missing from the expectation: the rule is `drifted`, with the note `exclusion_expired` when the [record of applied exclusions](./exclusions.md) says the tenant was sent an entry that no longer applies (expired, or since removed, disabled or out of the tenant's reach). The nightly [`opentide exclusions hygiene`](./exclusions.md) deploys it again; so does a [`drift fix`](#opentide-drift-fix) toward the tenant.

Where the tenant's query may hold a compiled exclusion (the rule's block or an `exclusions.toml` entry targeting it has one, or the record lists one for the tenant), the query is not `expressible`: writing it back would put the exclusion into the rule, so `drift fix --to repository` reports it `not_expressible`.

| Option | Purpose |
|--------|---------|
| `--platform` | Only this platform. Repeatable: several platforms are compared together, and one given twice counts once. Omitted: every enabled platform |
| `--tenant` | Only this tenant. Repeatable. A name no platform in scope configures is a usage error (`usage_invalid_value`, exit `2`) that names the configured tenants and the closest one, not a run that compares nothing |
| `--strategy` | Only the tenants that accept this strategy, `PREVIEW` or `RELEASE`, as `deploy` filters them (`all` is both). Repeatable. Omitted: both. The nightly job passes `RELEASE` unless `setup ci --drift-strategy` says otherwise, so a staging tenant holding a pull request's preview is not read as drift by default |
| `--kind` | Only this object kind. Repeatable. `rule`, Sysdig's `sysdig_falco_definition`, `sysdig_policy_membership` and `sysdig_policy_name`, and Splunk's `splunk_search_macro`, are registered (`macro` is not: it would read as Sysdig's Falco macro); any other value is a usage error (exit `2`) that lists the registered ones |
| `--format` | `text` (the default), `markdown` or `json`. `markdown` and `json` print the report as the whole of stdout, or write it to `--output` |
| `--output` | Write the `markdown` or `json` report to this file; stdout keeps the command's own result |
| `--allow-drift` | Report drift but exit `0`, when every object was compared. A run that could not read an object still exits `1` with `drift_incomplete`, drift or not |

The [global options](./global-options.md) apply: `--repo` picks the workspace, `--proxy` the proxy the reads go through.

## States

Each rule on each tenant it deploys to gets one state.

| State | Meaning | Drift |
|-------|---------|:-----:|
| `in_sync` | The tenant holds what the next deploy would send | |
| `inflight` | On a tenant that accepts only `PREVIEW`, the rule matches an open pull request's version (its [inflight shard](#inflight-shards)) and not the committed one: not drift | |
| `drifted` | The rule is on the tenant but a field differs: an edit in the console, a rule enabled or disabled by hand, a deploy that failed part way | ✅ |
| `missing` | The repository deploys the rule but the tenant does not hold it: deleted in the console | ✅ |
| `lingering` | The rule's status asks for it to be deleted (`REMOVED`), but the tenant still holds it | ✅ |
| `not_deployed` | The deployment state records no id for the rule on this tenant, on a platform whose ids the tenant assigns: it never deployed, or its state was lost | ✅ |
| `unreadable` | The tenant answered, but refused this read or sent something drift could not read | |
| `not_reached` | The tenant could not be read: a credential unset, a network failure, no answer in time, refused credentials, a route (a space) that does not exist, or a stop. The rule and the rest of the tenant are `not_reached` and no further request is made to it | |
| `unsupported` | The platform has no read-back yet. Never reported as in sync | |

A drifted rule lists each field that differs: its path (keys joined by `.`, an index as `[n]`; a key holding `.`, `[`, `]`, `*` or `\` is written with each such character preceded by `\`, so a path reads back as exactly one sequence of keys and indexes), `changed`, `missing` (the repository sends it, the tenant lacks it) or `added` (the tenant holds a field the repository does not send, for platforms whose deploy replaces the whole rule), and both values.

**What a report prints.** Reports become issues, which everyone who can read the repository can read.

- A field the platform's profile marks secret is never printed: a difference there says only that the value changed (`<redacted>`). That covers an Elastic rule's `actions[].params` and `response_actions[].params`, a Datadog rule's `message`, which carries notification handles, and every Splunk `action.*` setting (an address, a webhook URL, a token).
- Every printed value, and every path, goes through opentide's identifier masker, with the resolved values of the tenant's identifier settings (a subscription, a resource group, a workspace, a site, a space, an address, a key) as the identifiers, so an ARM id never prints its subscription. A tag, or the `$NAME` of a variable, is not an identifier.
- Values are cut at 240 characters.
- A `reason` is never the vendor's response text or a request's URL. It is the error's class and the HTTP status, with a fixed message: `credentials refused (HTTP 403)`, `refused (HTTP 400)`, `tenant unavailable (HTTP 503)`, `credentials not set`.

## Platforms

| Platform | Read-back | The deploy's check drift calls |
|----------|-----------|--------------------------------|
| `sentinel` | ✅ The analytics rule's ARM resource | `holds`: a `PUT` replaces the rule, so every member held must be one ARM writes itself, empty, or a default. A `404` is `missing` only when ARM's error `code` is `ResourceNotFound` (or `NotFound`) and its `message` names the rule's id; any other `404` (a missing workspace, resource group or subscription, a body that is not an ARM error) is the route's, `not_reached` for the rest of the tenant. A rule expected disabled that the tenant does not hold is `missing`: Sentinel's disable is a `PUT`, which creates it. The compared fixtures are synthetic, not recorded tenant answers |
| `elastic` | ✅ `GET /api/detection_engine/rules?rule_id=` | `unchanged`: `holds` of the rule a replace would write, with the fields a replace keeps from the tenant (`actions`, `exceptions_list`) copied in |
| `datadog` | ✅ `GET /api/v2/security_monitoring/rules/{id}` | `unchanged_check`: only the fields opentide owns; a rule whose status is `DISABLED` compares `isEnabled` alone; an anomaly rule's `evaluationWindow` and a third-party rule's `queries` and `cases` are Datadog's. Datadog's `404` body does not name the rule, so a `404` alone proves nothing: the org's custom rules are listed (`GET /api/v2/security_monitoring/rules`, every page, once per tenant per run) and the rule is `missing` only when that complete list lacks its id. A list that holds the id, or that fails on any page, leaves the `404` the route's, `not_reached` for the rest of the tenant. A rule expected disabled that is gone (absent from the list, or `isDeleted: true`) is `in_sync`, since Datadog's disable creates nothing for it. The compared fixtures are synthetic, not recorded tenant answers |
| `microsoft_defender` | ✅ Graph beta `GET /security/rules/detectionRules/opentide-<uuid>`, the read a deploy makes before it writes | `changes`: every member the body sends holds its value (a duration by its seconds: `P1D` is `PT24H`) and every other member held is empty or one Graph writes itself. A held `status: autoDisabled` is a difference at `status`, unless the rule is expected disabled. A `404` that names the rule is `missing`; a disabled rule the tenant does not hold is `in_sync`, since a disable creates nothing. Any other `404` (the route), and a `401` or `403`, are `not_reached` for the rest of the tenant. The alert's tactics are compared as a set, in the check and in the listed differences |
| `crowdstrike` | ✅ `GET /correlation-rules/entities/rules/v1?ids=`, not yet qualified | `unchanged`: the rule an update would send (`tactic` and `technique` as `""` when the block sets none), with the members Falcon writes itself ignored and every other member the tenant holds a difference. The rule is the item whose `id` or `rule_id` is the recorded id: CrowdStrike's `id` is the version's, which an update changes. A rule the answer omits (with no error, or only errors of code `404`, as CrowdStrike reads a deleted rule) is `missing`, or `in_sync` when expected disabled, since a disable creates nothing. A removed `end` the tenant still holds (`stop_on`) is `drifted` until the next deploy deletes the rule and creates it again, the only way to clear it; a removed `start` is not drift, because CrowdStrike requires a `start_on` and the compiler sends none for a block with no `start`, so the one the tenant holds satisfies "no start bound" ([#3580](https://github.com/opentidehq/opentide/issues/3580)) |
| `sentinel_one` | ✅ `GET /web/api/v2.1/cloud-detection/rules?ids=`, not yet qualified | `unchanged`: the `{data, filter}` body a deploy sends against the rule the list answers for the id (read as text, never a float): every member the deploy writes must match and every other member the tenant holds, except those SentinelOne writes itself, is a difference; the rule's scope must be the one the filter names, or a narrower scope's parents. A rule the list omits is `missing`, or `in_sync` when expected disabled, since a disable creates nothing. A cool-off held as `coolOffSetting` (the singular, which SentinelOne's API does not name; [#3599](https://github.com/opentidehq/opentide/issues/3599)) is `drifted` |
| `bitdefender` | ✅ `getCustomRulesList` with `type: 1` (without it the list is the exclusions), paged, scanned for the id deployment state records; one listing per tenant per run, not one per rule; not yet qualified | `unchanged`: the `updateCustomRule` a deploy would send, whole: a sent member must be held as sent, and a `description`, `tags`, `targets` or `settings` member the block no longer sets must be empty on the tenant, because an update keeps what it is not sent; `enableAutomaticActions`, which GravityZone writes itself, is ignored. A rule absent from a complete listing is `missing`, except when expected disabled: GravityZone's disable creates nothing for a rule it does not find, so held disabled or absent is `in_sync`. A listing that fails on any page reads `unreadable` (or `not_reached` for a refused key), never `missing` |
| `harfanglab` | ✅ not yet qualified: `GET` of `SigmaRule/{uuid}/` for a Sigma rule; for a YARA file, `YaraFile/{id}/` at the id deployment state records, or with none, or with a recorded id answered `404` that the tenant's full list holds in no source, at the one file whose `content` carries the meta `id = "<uuid>"` in the tenant's YARA source (the list is read once per tenant per run). No file found is `missing`, or `in_sync` for a rule expected disabled or deleted; several are `unreadable` (`harfanglab_rule_duplicated`), and so are a list that is not complete, a tenant with no YARA source and a recorded id answered `404` that the list still holds (`harfanglab_rule_lookup_failed`). A file found by its marker is reported by the id the tenant gave it (`remote_id`); a YARA rule with no recorded id that no file was found for has a `null` `remote_id`. A YARA rule to delete with no recorded id on a tenant with no YARA source is skipped, as deploy sends it nothing. Drift records no id | `unchanged`, per kind: each member the kind's profile names (`name`, `content`, `source_id`, `global_state`, `hl_status`, `block_on_agent`, `quarantine_on_agent`, the two overrides, and `enabled` for a Sigma rule only) agrees, a `content` compared without its final newlines, a Sigma rule sent `hl_status: testing` and held `stable` in sync (HarfangLab promotes a testing rule by itself; `stable` sent and `testing` held is drift), and a member the body leaves out held missing or `null`, except an override the rule does not set, which is the tenant's. A YARA file's `enabled` is the tenant's and never compared |
| `splunk` | ✅ `GET saved/searches/<name>`, the read a deploy makes before it writes; a saved search of that name whose description doesn't end with the rule's `opentide rule <uuid>` line is not the rule's, so the rule reads `missing`; a rule that should be gone is read as the saved searches that carry its UUID | `SavedSearch::unchanged`: only the settings the deploy sends are compared (the rest of the saved search is the tenant's, an `advanced` key the block no longer sets included), a boolean is `1` or `0` however it is written (and a text setting such as a description or a title sent as `t`, `true` or `yes` is held as `1`, `f`, `false` or `no` as `0`, any case, because Splunk stores those words so; `y`, `on` and the rest stay as sent), a search disabled by hand is a difference at `disabled`, and in `current` scheduling the minute (and hour) the send writes into `cron_schedule` matches any value while the rest of the schedule is compared. A setting the block stops setting that the compile can emit (`alert.expires`, `alert.suppress*`, `alert.digest_mode`, `alert.severity`, `alert_condition`, `dispatch.*_time`, the schedule `cron_schedule` and `is_scheduled`, the trigger condition `alert_type`, `alert_comparator` and `alert_threshold`, `actions`, each action's `action.<name>` switch and `action.correlationsearch.enabled`) must hold what Splunk holds when nothing sets it (empty, off, or `always`), and the next deploy writes it back. An action's parameters (`action.<name>.param.*`, `action.email.*`, the correlation search's label and annotations) are inherited from the tenant's `alert_actions.conf`, which an organisation customises, so an omitted one is the tenant's while the deploy leaves the action off. When the deploy turns the action on (`notable`, `risk`, `email`) and the block omits a parameter, drift reads the tenant's own default once per run (`GET alerts/alert_actions/<name>`) and the saved search must hold it; where the tenant does not answer, or for a recipient (`action.email.to`, which Splunk refuses to clear) and the correlation search's settings, it stays the tenant's. The other settings of the saved search, an `advanced` key the block no longer sets included, stay the tenant's. `actions` is compared as a set, as Splunk answers it sorted. The defaults were read from Splunk Enterprise 10.6.1.1 |
| `carbon_black_cloud` | ✅ The rule's watchlist report: `GET .../watchlists`, the watchlist's `report_ids`, then `GET .../reports/<id>`, each read once for the run. The watchlist and report the rule goes to come from the rule compiled for its tenant, not from the dry run's two writes, which name neither. **Not yet qualified**: its parity fixtures are synthetic, not recorded from a tenant | `unchanged`: the report a deploy would `PUT` back, compared with its timestamp, empty members and the order of IOCs and tags aside. A report of the rule's title without the rule's IOC is not the rule's: the rule is `missing`. The report holds the rule's IOC alone: another IOC in it is `drifted` (`added` at `iocs_v2.<id>`). A rule whose status is `DISABLED` or `REMOVED` is gone when its report is deleted, so it is in sync only when absent and `lingering` while held. A rule that compiles to no report, or whose watchlist names a variable, is `unreadable` |
| `exabeam` | `GET /correlation-rules/v2/rules/{id}` by the id deployment state keeps, paced to 100 requests a minute with every other Exabeam request. **Not yet qualified:** the platform spec does not state the read-back yet, so its `drift` capability stays `no`. | `unchanged`: a `PUT` replaces the rule, so every member held must be one the body sends, empty or `false`, or one Exabeam writes itself (`id`, `type`, `author`, `lastModifier`, `createdAt`, `updatedAt`, `lastTriggeredAt`, `timesTriggered`, `timesSuppressed`); a rule Exabeam stopped (`autoDisabled: true`) is `drifted` at `autoDisabled` unless it is expected disabled; a rule expected disabled is in sync held disabled or absent. A `404` whose error body names the rule's id is `missing`; any other `404` (one that names nothing included), a `401` or a `403` is `not_reached` |
| `sysdig` | ✅ `GET /api/secure/rules/{id}` by the id deployment state records, not yet qualified; a rule to disable also reads the tenant's one `GET /api/v2/policies` listing | `unchanged`: the check the deploy skips an unchanged `PUT` by (name, description, tags as a set, `details.*` as sysdig-1.1 normalises them, exceptions and the engine version always compared), with the members Sysdig writes itself ignored. A rule to disable must also be held by none of the policies deployment state records for it, since a disable leaves them all; a rule it no longer finds is in sync, and a tuning, whose disable deletes it, is expected absent. A `404` is `missing` only when its answer names the rule id |
| `graylog` | ✅ `GET /api/events/definitions/{id}` (not yet qualified: no recorded tenant answer backs it) | `unchanged`: every member sent equals the held one, and every other member held is Graylog's own (`id`, `state`, `storage`, `scheduler`, `updated_at`, `matched_at`, `_entity_source`) or empty; tags, ATT&CK ids, `config.streams` and `config.stream_categories` are sets (Graylog answers them sorted); the defaults Graylog writes on a series a deploy leaves out are not differences (`whole_number: false` on `avg`, `strategy: COUNT` on `percentage`); `state` must be `ENABLED`, or `DISABLED` for a DISABLEMENT. The rule is expected as `opentide deploy` compiles it for the version the tenant reports (`GET /api/`, read once per tenant per run): on Graylog 6.3 that is no `tags`, `tactics_techniques` or `event_summary_template`, Informational sent as Low, and the ATT&CK ids in the description and the `attack_techniques` event field; a tenant that does not answer its version is `not_reached`. A rule that should be disabled is in sync when it is absent, since Graylog's disable creates nothing |
| `google_secops` | ⚠️ not yet qualified: `GET rules/{id}` and `GET rules/{id}/deployment`, the latest revision only (never `revisionId`) | `holds`: `unchanged` (the rule's `text`, its scope by id, `enabled`, `alerting`, and `runFrequency` with its schedule only when the block names one), and an archived rule a `DISABLEMENT` leaves as it is. A rule expected disabled is in sync held disabled or absent; a `DELETION` is in sync archived, or absent when the tenant's `deletion` is `delete`. A `404` naming the rule is `missing`; any other `404`, a `401` and a `403` are `not_reached` for the rest of the tenant. The compared fixtures are synthetic, not recorded tenant answers |
CrowdStrike, SentinelOne, Bitdefender and Sysdig are not yet qualified: the platform's `drift` capability in the specifications is still `no`, the read-back has parity fixtures but no recorded tenant answer, and a member name or answer form is unverified. Bitdefender's unverified forms (the list's `pagesCount`, `targets` read as `companies`, the order of `tags`, the names inside `automaticActions` settings) read `drifted` or `unreadable`, never `in_sync`.

### Splunk search macros

Splunk registers a second kind, `splunk_search_macro`: the search macros of the `[[macros]]` of `platforms/splunk.toml` ([Splunk search macros](../usage/platforms/splunk.md#splunk-search-macros)). Its key is `{app, name, arity}` on a tenant, as the tenant's macros state file (`.opentide/states/splunk-macros/<tenant>.json`) keys it, and only the macros that state file records are read: a macro the tenant holds that opentide never deployed (an app's own, a person's) is never compared or fixed, and an entry of the file that the state does not record is `not_deployed`.

| Part | What drift does |
|------|-----------------|
| Expected | What the file's enabled entry for that tenant would send: `args`, `definition`, `iseval`, `validation`, `errormsg`, `description` and `sharing`, in the app the deploy writes to (the entry's `app`, else the tenant's) |
| Read | `GET servicesNS/nobody/<app>/configs/conf-macros/<stanza>`, the stanza `name` or `name(<arity>)`, once per macro. A `404` that names the stanza, or an entry of another app, is `missing`; any other `404` is the route's, `not_reached` for the rest of the tenant |
| In sync | The deploy's own unchanged check, so a macro drift reads as in sync is one the next deploy skips. A stanza disabled by hand is a difference at `disabled`, a sharing changed to `user` one at `sharing`, a stanza handed to another owner one at `owner` |
| Not drift | A recorded macro with no enabled entry left in the file is retirable, not drift: it is `in_sync` with the note `splunk_macro_retirable`, and only `opentide deploy --retire-definitions` deletes it |
| Not planned | A file the deploy's plan refuses (an entry that breaks a constraint, or a definition that does not parse) leaves every tenant in scope one `unreadable` finding of the kind, and a state file that cannot be read or breaks its contract (`deployment_state_shape`) its own tenant one; the `reason` names the code. Nothing is read for them, and the run exits `1` with `drift_incomplete`, never `skipped`. Sysdig's `sysdig_falco_definition` does the same for `sysdig.toml` and `.opentide/states/sysdig-falco/` |

An entry that names several tenants has one finding per tenant. The compared fixtures are synthetic, not recorded tenant answers.

## The drift policy

`.opentide/configurations/drift.toml` sets, per object kind, platform, tenant or field, the direction in which a finding is to be resolved (`tenant`, `repository` or `report`), and after how many days an inflight shard is stale (`inflight_max_age`, default 14; see [Inflight shards](#inflight-shards)). The file is read on every run, layered like every configuration file. `opentide drift` reports no fix, but each difference carries the `direction` the policy gives it (`null` for `report`, and without a file), and [`opentide drift fix`](#opentide-drift-fix) resolves each finding by it. A policy with any fault (a file that cannot be read, TOML that does not parse, an unknown key or platform, a bad value, two rules that overlap) stops the run before a tenant is read, with `drift_policy_invalid` and exit `2`, naming the file, line and column. Its keys, how the most specific rule wins and what an overlap is are in [Configuration](../usage/configuration.md#the-drift-policy).

## Inflight shards

The staging job deploys each pull request with `--strategy PREVIEW`, and [`generate inflight`](./generate.md) then commits that pull request's objects to `.opentide/inflight/`. A tenant that accepts **only** `PREVIEW` therefore holds the last pull request's version of a rule, which is not the committed object and is not drift. For a rule with a shard, drift compiles the rule twice (from the committed object, and from the shard's object laid over it by the same overlay rule `generate inflight` uses: a higher `metadata.version`, or an equal one in a wrapped shard) and reads the tenant against both. A body *matches* an expectation when the platform's unchanged check accepts it.

| The tenant holds | State | Notes |
|------------------|-------|-------|
| The committed version (whether or not it is also the shard's) | `in_sync` | |
| Only the shard's version | `inflight` | `differences` are against the committed object; `inflight` names the shard's `number`, `url` and `written_at` |
| Neither | `drifted` | `differences` are against the committed object; `inflight` names the shard's pull request and holds the shard's own `differences`, so an edit made on top of a preview is visible |

- A rule that exists only in a shard (a new rule of an open pull request) is expected on those tenants, and is `inflight` when held. When it is not held, it is no finding.
- A tenant that accepts `RELEASE`, or both strategies, takes no shard, and neither does a rule whose status maps to `UNIVERSAL`: the pull request's version found there is `drifted`.
- A shard whose `written_at` is more than `inflight_max_age` days old (14 unless set) is stale: it is not applied, the rule is compared with the committed object alone, and the finding carries the note `stale_inflight`, as a rule that is in sync does. A pull request that closed without merging leaves such a shard until `opentide generate inflight prune` removes it. A `written_at` that does not read counts as stale.
- On a tenant that accepts only `PREVIEW`, the [inflight id record](./deploy-state.md#pull-request-runs-the-inflight-id-record) is that tenant's state too: a rule is read under the record's id where the shard binds none there (or where the record replaces the shard's binding), and its finding's `remote_id` is that id. A record that does not read leaves the rule `unreadable` on those tenants, its `reason` the state's message and code; nothing is read for it there. A tenant that accepts `RELEASE` reads the shard alone.
- Drift only reads shards: it never writes or removes one.
- On such a tenant, drift also reads the name-keyed inflight records (`.opentide/inflight/sysdig-falco/<tenant>.json`, `.opentide/inflight/splunk-macros/<tenant>.json`) after the state file, as a pull-request run does: an entry only the record binds is compared by the record's id or identity, not `not_deployed`; a finding of such an entry that is not in sync carries `inflight_record_staged`. A tenant that accepts `RELEASE` reads its state file alone.
- The platform's read-back runs again for the shard's expectation, only for a rule the committed expectation rejects.

## Exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Every compared object is in sync or `inflight` |
| `0` | `skipped` | | Nothing could be compared: every expectation is `unsupported` |
| `1` | `issues` | `drift_found` | At least one object drifted, is missing, lingers or was not deployed. `--allow-drift` makes it exit `0` with `status: issues` (and `failure` `null`, as for every exit `0`), when every object was compared |
| `1` | `failed` | `drift_incomplete` | No drift, but some objects could not be read, or a rule did not compile for its platform. With `--allow-drift`, also when drift was found: a run that could not read a tenant is never a pass |
| `2` | `failed` | `usage_*` | A usage error, such as `--format html`, `--kind macro` or `--tenant` naming no configured tenant |
| `2` | `failed` | `drift_policy_invalid` | `.opentide/configurations/drift.toml` does not read, or two of its rules overlap |
| `2` | `failed` | the cause's own code | A run that kept the comparison from running or its report from being written: the configuration does not load, the plan fails for a reason other than a rule that does not compile (a rule file that does not read, a rule refused for `external_id_in_rule`, a usage error), a rule that does not compile where no finding can report it (its platform has no tenant, or `--tenant` or `--kind` leaves it out), `output_not_written` |

A rule that does not compile for its platform does not stop the run ([#4223](https://github.com/opentidehq/opentide/issues/4223)): before anything is read, every rule and tenant the run selects is either compared or reported, never both and never neither. The rule is `unreadable` on each of its tenants, its `reason` `rule not compiled (<code>)` with the compiler's code (`opentide validate` says more); nothing is read for it, every other rule is compared, and the run exits `1` with `drift_incomplete`, never `passed`. The compiler's message, with the rule's file, is a warning. A rule that does not compile where no finding can report it (its platform has no tenant, or `--tenant` or `--kind` leaves it out) still stops the run, exit `2`; and a rule that does not compile leaves the inflight shards of the other rules applicable.

Without `--allow-drift`, `drift_found` takes precedence over `drift_incomplete`. Exit `1` always means a finished comparison, with its report. Anything else that is not drift exits `2`, so a pipeline can tell a drifted tenant from a broken run. A `skipped` run compared nothing, so a pipeline never reads it as "in sync".

## JSON

`data.summary` counts the objects (`objects`) and each state (`inflight` counts the rules held as an open pull request's version); `data.platforms` lists each platform, whether it has a read-back, the `kinds` compared and the tenants read; `data.findings` holds every object that is not in sync, each with its `kind` (`rule`). `reason` is `null` except for `unreadable` and `not_reached`. Each finding also carries `inflight` (`null`, or the shard's `number`, `url` and `written_at`; see [Inflight shards](#inflight-shards)) and `notes`, the codes that qualify it (`no_field_identified`, `stale_inflight`, [`exclusion_expired`](#exclusions), and on a HarfangLab YARA rule `harfanglab_rule_leftover`: a Sigma rule of its uuid in the tenant's Sigma source, which a change of kind left live, read with one more `GET` of `SigmaRule/{uuid}/`; the note never changes the rule's state). Each difference carries `direction` and `expressible`: `direction` is what the [drift policy](#the-drift-policy) gives it (`tenant`, `repository`, or `null` for `report` and when there is no policy), and `expressible` says whether the field has a reverse mapping toward the repository for the object's kind and platform, so that `drift fix --to repository` can write it back (`false` for a rule's enabled state, a field the platform compiles from parts, or one with no 1:1 mapping). It judges the field, not the value: a field that maps can still be refused for what the tenant holds in it, which `drift fix` reports as `not_expressible`. This finding is illustrative, not captured output: a real run needs a live tenant.

```json illustrative
{
  "kind": "rule",
  "platform": "datadog",
  "tenant": "eu",
  "uuid": "00000000-0000-4000-8051-000000000002",
  "name": "Datadog disabled on one tenant",
  "status": "DISABLED",
  "expect": "disabled",
  "remote_id": "abc-123-eu",
  "state": "drifted",
  "differences": [
    { "path": "isEnabled", "kind": "changed", "expected": false, "observed": true,
      "direction": null, "expressible": false }
  ],
  "reason": null
}
```

## Markdown

The Markdown report starts with the line `<!-- opentide-drift -->`, so a job can find the issue it opened before. A title says how many objects are out of step; a table counts each state per tenant; each state then lists its objects, each with its kind and a table of the fields that differ (a path is printed in a code span, its backticks safe, since a tenant chooses its keys). An object the deploy would rewrite with no differing field identified says so. It ends by saying that nothing was written to any tenant.

## opentide drift fix

Run the comparison above, then resolve each finding in a direction. Without `--yes` it is a dry run: it prints, per finding, the direction and the action it would take, and writes nothing, to a tenant or to the repository.

```bash
opentide drift fix --to tenant --platform sysdig          # the plan; nothing is written
opentide drift fix --to tenant --platform sysdig --yes
opentide --json drift fix --to tenant --only tenant --format markdown --output opentide-reports/drift.md
```

`drift fix` is a subcommand of its own, not a flag of `drift`, so `opentide drift` holds no writer. It takes the comparison's options (`--platform`, `--tenant`, `--strategy` and `--kind`, each repeatable, and `--format`, `--output`) after `fix`; the same option given to `opentide drift` before `fix`, and `--allow-drift`, which is `drift`'s alone, are usage errors, never dropped. And:

| Option | Purpose |
|--------|---------|
| `--to` | `tenant`, `repository` or `report`: the direction of every finding of the run, whatever the drift policy says. `report` lists the findings and fixes none |
| `--only` | `tenant` or `repository`: resolve only the findings whose direction is that one. The others are listed with `result: excluded`, which does not make the run `drift_unresolved`. With `--to report` it is a usage error: nothing is fixed, so there is no direction to keep |
| `--delete` | Allow the deletions the repository did not ask for: removing a block toward the repository |
| `--yes` | Write. Without it the run is a dry run |

### Directions

| Direction | The truth | Resolution |
|-----------|-----------|------------|
| `tenant` | the repository | A deploy narrowed to the drifted objects realigns the tenant |
| `repository` | the tenant | The workspace is edited to hold what the tenant holds |

A finding's direction is `--to` when given, else the drift policy (`.opentide/configurations/drift.toml`), else none. A finding with no direction is only listed, so without `--to` and without a policy `drift fix` changes nothing and exits `1` with `drift_unresolved`. A finding whose differences resolve to both directions is a `conflict`: nothing is fixed for it, because a run never writes one object both to the tenant and to the repository. A direction a kind does not support (`tenant` for `sysdig_policy_name`, whose name opentide never changes on a tenant) leaves its findings unresolved.

### Toward the repository

A fix toward the repository edits the workspace so that the next deploy would send what the tenant holds. Only fields with a reverse mapping are written: a rule's query or condition and severity (into the platform block of the rule, or the rule's shared field where the platform compiles from it; an Elastic rule's `risk_score` too, into the block's `risk`), a Sysdig Falco macro's condition or list's items (into the entry of `platforms/sysdig.toml` for the tenant), a membership's policy ids (into the block's `policies`), a policy's name (its `name` label), a HarfangLab rule's `action` (from `global_state`, with the agent flags that follow it, never a flag alone and never `disabled`), `maturity` (`hl_status`), `confidence` (`rule_confidence_override`) and severity (`rule_level_override`, into `response.alert_severity`), never a setting the rule's `content` also carries (a Sigma rule's maturity and severity, a decomposed YARA rule's confidence and severity), and a Splunk search macro's `definition`, `args` (a TOML array), `iseval` (a boolean), `validation`, `errormsg`, `description` and `sharing` when it is `app` or `global` (into its entry of `platforms/splunk.toml`, which must name only that tenant; a key the entry leaves out is added; when another configuration layer, a parent instance's `splunk.toml`, sets the `[[macros]]` that apply, nothing is written: `layered_entry`). A macro's `disabled` is `follows_enabled` (the entry's `enabled` says whether opentide deploys it), its owner `not_managed`, and a `user` sharing `outside_schema`. An Elastic rule's severity and risk score are separate fields when its block sets `risk`: the severity goes to the block's `severity` (its `default` when that is a table) or to `response.alert_severity`, and the score to `risk` (or `risk.score`); a held `low` is written as `Low`, which compiles back to it. When the block sets no `risk`, Kibana's score is derived from the alert level, so a changed severity is written only when the tenant's score is the one the level derives (`Informational` 1, `Low` 21, `Medium` 47, `High` 73, `Critical` 99), and one write reproduces both; any other pair, or a score changed alone, is `derived_field`, since write-back never adds a `risk` key. Comments, key order, quoting, indentation and a block scalar's header (`|`, `|-`, `|+`, `>`) are kept (a block scalar whose text is unchanged apart from its trailing line breaks is not touched, and a changed one keeps its indicator where the text still reads back exactly), and a rule file's `metadata.modified` becomes the day of the fix and `metadata.version` rises by one step.

The whole write-back is planned once, applied to a copy of the workspace, and `opentide validate` must pass on it: if it does not, nothing is written, and the run exits `1` with `drift_fix_invalid` and names the findings that broke it: each fix it would have written is `not_attempted` with `write_back_invalid` (a partly expressible finding too, whose `reason` still names its refused fields and whose `files` list what would have been written), the blamed findings' `reason` carries the diagnostics' codes, and no deploy of the run starts. A value the repository cannot hold is `not_expressible` and never written; its `reason_code` says why (`compiled_from_parts`, `derived_field`, `shared_block`, `version_dependent`, `enabled_state`, ...) and its `reason` names every refused field, except that a field at a path that holds a secret is counted, not named. A finding with some fields written and some refused is `not_expressible` too, and lists in `files` what it writes. Findings that write one field with different values are all `not_expressible` with `two_findings_one_field` (`shared_block` when they are different tenants' values of one block), whatever their order, and none writes that field. `--delete` removes the block of a `missing` rule only when deployment state records that opentide deployed it.

The write-back is applied first. When it is not applied (the gate refused it, or a write failed), no deploy of the run starts: each fix toward a tenant is `not_attempted` with a `reason_code` (`write_back_invalid`, `write_back_failed`). A deploy also does not start while it would send an object besides its own that the run does not settle (a Falco entry the deploy's own plan sends with a Sysdig rule, or a search macro it sends with a Splunk rule): that object must be in sync, in flight, deployed by this run, or written back whole. Otherwise the fix is `not_attempted` with `definition_unresolved` (the object is excluded, has no direction, conflicts, is not expressible or is only reported) or `not_compared` (`--kind` left its kind out, or it could not be read), and the tenant keeps what it holds. This applies under `--only tenant` too, and a dry run marks the same fixes.

### Toward the tenant

A fix toward the tenant is [`opentide deploy`](./deploy.md), narrowed to exactly the drifted objects of one tenant, with the strategies of the run: rules by their uuid, Falco definitions by their key on the tenant (`kind`, `name`, `append`), Splunk search macros by theirs (`app`, `name`, `arity`), and a Sysdig rule's memberships by the rule's uuid on that tenant. It is the only way `drift fix` writes to a tenant, so everything a deploy applies applies: preflight, the write check, `max_changed_rules`, the strategies, the order of definitions around rules, the persistence of deployment state, and the refusal to create in a run that cannot keep its id. A fix cannot do what a deploy of the same objects would refuse, and it never promotes a status. One deploy runs per tenant; after one fails, the tenants not yet reached are left as they were (`failed`, `not attempted after a failure`).

| State | Toward the tenant |
|-------|-------------------|
| `drifted` | The narrowed deploy writes the object (`action: deploy`) |
| `missing` | The deploy creates it, under the rules of any create |
| `lingering` | A rule: the deploy deletes it as its status asks, with no flag (`action: delete`). A Falco definition: reported, because a narrowed deploy never deletes a definition. Only a full run does, which `drift fix` names (`opentide deploy --strategy RELEASE`) and does not start |
| `not_deployed` | Reported: the cause may be lost deployment state, and a create would leave a second copy on the tenant |

A Falco definition or Splunk search macro on a `PREVIEW`-only tenant that only the tenant's inflight record binds (a pull request staged it; the finding carries the info code `inflight_record_staged`) is reported toward the tenant, whatever its state (`reason_code` `held_by_inflight_record`): the narrowed deploy reads the state file alone and would create a second copy. The pull request's staging run fixes it.

A state that is only reported has `result: reported` and makes the run `drift_unresolved`. An object that was not compared (`unreadable`, `not_reached`, `unsupported`) is neither compared nor fixed and has no entry in `fixes`.

### Exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Every finding was resolved, or nothing drifted. With `--to report`: every finding is listed and none is fixed |
| `0` | `planned` | | A dry run in which every finding has a planned action: the plan is printed, nothing is written |
| `0` | `skipped` | | The comparison compared nothing |
| `1` | `issues` | `drift_unresolved` | Some findings had no direction, conflicted, held a value the repository cannot express, are in a state 1.0 only reports, or had a deploy that did not start (`not_attempted`). Everything else was resolved or planned |
| `1` | `failed` | `drift_fix_failed` | A deploy or a write-back failed. What landed is reported, and the rest is left as it was |
| `1` | `failed` | `drift_fix_invalid` | The write-back would fail `opentide validate`. Nothing was written to the workspace, and no deploy started |
| `1` | `failed` | `drift_incomplete` | Some objects could not be read, so they were neither compared nor fixed. `--to report` never passes such a run |
| `2` | `failed` | `usage_*`, `drift_policy_invalid` | A usage error, or a policy that does not read |
| `2` | `failed` | the cause's own code | The comparison could not run, or the report could not be written |

When more than one applies, the first of `drift_fix_failed`, `drift_fix_invalid`, `drift_incomplete`, `drift_unresolved` wins.

### Reason codes

`reason_code` is one of these, for a fix that is `not_expressible`, `reported`, `failed` or `not_attempted`:

| Code | Meaning |
|------|---------|
| `bad_date` | the date the plan was given does not read |
| `bad_key` | the finding's key is not the form its kind has |
| `baseline_failed` | the rule does not compile for the tenant as it stands, so the edit cannot be compared with it |
| `compiled_from_parts` | the platform compiles the field from parts of the block, or assembles it, so it is not a 1:1 field |
| `config_unreadable` | the platform's configuration, or a modifier of it, cannot be read or applied |
| `two_findings_one_field` | findings write one field with different values, so none of them is written |
| `definition_key_unknown` | a Falco definition's or a Splunk search macro's key was not understood, so it cannot be deployed |
| `definition_unresolved` | the deploy would send an object that this run does not resolve (excluded, no direction, conflict, not expressible, reported, or not written) |
| `delete_not_given` | removing an object's block from the repository needs `--delete` |
| `deploy_failed` | the deploy refused or failed to send the object |
| `deploy_sent_nothing` | the deploy sent nothing for the object |
| `derived_field` | writing the field also changes another compiled field the tenant is not reported to differ in; or an Elastic block with no `risk` whose tenant holds a severity and risk score that no alert level derives together, or a score alone |
| `duplicate_entry` | the entry is in the file more than once |
| `edit_failed` | the file cannot be edited in place (an anchor, a mixed line ending, a text it cannot hold) |
| `enabled_state` | whether a rule is enabled follows its status, which choosing is a person's decision |
| `field_unset` | neither the block nor a shared field sets it, and an unset key is not added |
| `follows_enabled` | a Splunk search macro disabled on the tenant: the entry's `enabled` says whether opentide deploys it, which is a person's decision |
| `forward_normalises` | the forward mapping would not send the text as held, so it would not compile back to it |
| `full_run_needed` | a lingering Falco definition is deleted only by a full run, which `drift fix` does not start |
| `held_by_inflight_record` | a Falco definition or Splunk search macro only the tenant's inflight record binds: the pull request's staging run fixes it |
| `label_unset` | the policy's table has no `name` label, and an unset key is not added |
| `layered_entry` | a configuration layer replaces the file's entries, so editing the file would not change what applies |
| `lingering` | the object lingers: keeping it means choosing a status, a person's decision |
| `membership_by_type` | the policy was chosen by type: the block sets no `policies` |
| `missing` | the object is absent on the tenant and removing its block needs `--delete` |
| `no_block` | the rule has no block for the platform |
| `no_change` | the repository already holds the value |
| `no_entry` | the file has no such entry |
| `no_field_identified` | the comparison found no field that differs |
| `no_file` | the file the object lives in is not there |
| `no_object` | the repository has no such object |
| `no_policy` | the tenant has no such policy table |
| `no_reverse_mapping` | no 1:1 mapping writes this field back to the repository |
| `no_tenant` | the tenant is not configured |
| `interrupted` | the run was interrupted before this deploy started |
| `not_compared` | the deploy would send an object that was not compared: `--kind` left its kind out, or it could not be read |
| `not_deployed` | never deployed: a create would leave a second copy |
| `not_held` | the tenant holds no value at the path |
| `not_managed` | opentide does not manage the field: a Splunk search macro's owner |
| `not_own_entry` | the held entry belongs to another rule |
| `not_recorded` | deployment state does not record the object, so it is not proved to be opentide's |
| `outside_schema` | the held value is outside what the block's schema takes |
| `platform_disabled` | the platform disabled the rule itself, which must not become `enabled: false` |
| `policy_required` | writing the membership would empty the block's policies |
| `round_trip` | compiling the written text does not give what the tenant holds |
| `shared_block` | the block or its level is read by other tenants or rules, which would change too |
| `shared_entry` | the entry names several tenants and is not split |
| `shared_field` | the platform compiles the field from a rule-level field that other blocks read too |
| `status_is_a_decision` | keeping a lingering object means choosing a status, which is a person's decision |
| `stopped_after_failure` | an earlier tenant's deploy failed, so this one was not attempted |
| `unplanned` | no step of the plan took the finding up |
| `unsettled` | an edit it needed was dropped with another finding's |
| `version_dependent` | the held value's meaning depends on the server version, which the read-back does not carry |
| `workspace_changed` | a file changed between the plan and the write, so nothing was written |
| `write_back_failed` | the write-back failed to land, so no deploy of the run started |
| `write_back_invalid` | the write-back would fail `opentide validate`, so nothing was written and no deploy of the run started |
| `write_failed` | a file could not be written (what was written before it was put back) |
| `write_refused` | the write-back was refused before anything was written |

### JSON

The `--json` document holds the comparison's `summary`, `platforms` and `findings` (each difference's `direction` is the direction that would apply under the run's `--to`, `null` when none does), and `fixes`, one entry per finding a fix resolves. This entry is illustrative, not captured output: a real run needs a live tenant.

```json illustrative
{
  "kind": "rule",
  "uuid": "00000000-0000-4000-8051-000000000002",
  "platform": "datadog",
  "tenant": "eu",
  "state": "drifted",
  "direction": "tenant",
  "action": "deploy",
  "result": "applied",
  "deploy": [
    { "platform": "datadog", "tenant": "eu", "id": "00000000-0000-4000-8051-000000000002",
      "status": "deployed", "action": "disable" }
  ]
}
```

| Field | Meaning |
|-------|---------|
| `kind`, `uuid` or `key`, `platform`, `tenant`, `state` | The finding's own. A rule carries its `uuid`; another kind its `key` |
| `direction` | `tenant`, `repository` or `null` |
| `action` | `deploy`, `delete`, `write_back` or `report` |
| `result` | `planned`, `applied`, `failed`, `not_expressible`, `no_direction`, `conflict`, `reported`, `not_attempted` or `excluded`. `no_direction`, `conflict`, `not_expressible`, `reported` and `not_attempted` make the run `drift_unresolved`, except under `--to report` |
| `deploy` | For a tenant fix: the deploy's own result rows for the objects it sent |
| `files` | For a write-back: the files it changed (in a dry run, would change) and the paths in each |
| `reason_code` | For `not_expressible`, `reported`, `failed` and `not_attempted`: a stable `snake_case` identifier of why, which consumers group on. When several fields of one finding are refused, the code of the first in the order of its `differences`. Otherwise absent |
| `reason` | Beside `reason_code`: a sentence for a person, never the vendor's response text, a request's URL or a path or value the profile marks as a secret. Otherwise absent |

The Markdown report adds a table of the fixes, and ends by saying whether anything was written to a tenant.

## In CI

[`opentide setup ci --drift`](./setup.md) adds a nightly run that keeps one issue open while a tenant is out of step: see [Nightly drift](../usage/workflows/ci-cd-nightly.md#nightly-drift). The issue step runs only for exit `1` with the report written, and closes the issue only on status `passed`.
