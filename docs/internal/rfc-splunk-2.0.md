---
title: "RFC: Splunk 2.0, the saved search as Splunk shows it"
description: "Draft of opentidehq/specifications RFC 0030: a second Splunk block revision, platform::splunk::2.0, where every field sets one saved-search setting as written, actions come from a catalog a workspace can extend, Enterprise Security is a validation switch, and checks catch what Splunk accepts silently. Researched on live Splunk 9.4.18 and 10.6.2.5."
---

> The RFC lives in opentidehq/specifications as `rfcs/0030-splunk-2.0-saved-searches.md`, merged
> as a draft. This copy is kept beside the research scripts it cites;
> `splunk-2.0/specifications-rfc-0030.patch` is the commit that added it. Where the two differ,
> the specifications copy wins.

# RFC 0030: Splunk 2.0, the saved search as Splunk shows it

- **RFC:** 0030
- **Title:** Splunk 2.0: the saved search as Splunk shows it, with no hidden rewriting
- **Author:** opentide maintainers
- **Status:** draft
- **Created:** 2026-12-09
- **Type:** platform
- **Issue:** [#151](https://github.com/opentidehq/specifications/issues/151)
- **Related:** [RFC 0026](https://github.com/opentidehq/specifications/blob/main/rfcs/0026-typed-tenant-modifiers.md) (typed tenant modifiers: the `unset`, `set` and `fill` this RFC's per-tenant differences use, and `splunk-1.0.md` 1.1), [RFC 0010](https://github.com/opentidehq/specifications/blob/main/rfcs/0010-deployment-external-ids.md) (deployment identity), [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md) (drift: 2.0 makes Splunk's read-back exact), [RFC 0007](https://github.com/opentidehq/specifications/blob/main/rfcs/0007-elastic-security-platform.md) and [RFC 0017](https://github.com/opentidehq/specifications/blob/main/rfcs/0017-graylog-platform.md) (the live-verified platform RFC pattern this follows)
- **Implementation:** research and the reference mapping on opentidehq/opentide branch `claude/compassionate-goldberg-7k09ev` (`scripts/splunk_lab/`, `docs/internal/splunk-2.0/`); no engine change yet

This RFC is a **draft**. It changes no spec, fixture or schema. On acceptance, the specs it names in [Affected specs](#1-affected-specs) land with their fixtures, request goldens, `SPECS.md` and `CHANGELOG.md`. `platform::splunk::1.0` is unchanged and stays fully supported until it is formally deprecated ([Upgrade](#17-upgrade)).

## Summary

Add a second revision of the Splunk block, `platform::splunk::2.0`, beside `platform::splunk::1.0`. The platform identifier stays `splunk` (display name **Splunk**). Deploy still writes one saved search per rule through the management API (`/servicesNS/nobody/<app>/saved/searches`), and the saved search's name stays Splunk's key for it. opentide finds its own saved searches by the rule's UUID, stored in an alert-action parameter Splunk keeps on every saved search, `action.opentide.param.rule_id` (V15 to V17), instead of 1.0's line in the description.

What changes is the contract between the block and the saved search:

- **What you see is what you get.** Every field of a 2.0 block sets exactly one saved-search setting, or one alert-action parameter, and the value Splunk stores is the value written. Deploy computes nothing from the tenant, the clock or other rule fields. A field left out is Splunk's own default, and deploy writes that default, so a field removed from a rule is reset on the tenant instead of left behind.
- **The block reads like Splunk Web.** Its sections follow the alert dialog (schedule, trigger, throttle, actions) and the field names are Splunk Web's labels. Anything else in `savedsearches.conf` goes under `advanced`, Splunk Web's own name for the raw editor.
- **Actions are a catalog.** Splunk's built-in alert actions and Enterprise Security's (`notable`, `risk`) are codified with their parameters. A workspace declares any other action, such as a Splunkbase add-on's or its own, in `splunk.toml` under `[actions.<name>]`, and the block's schema gains that action's keys. `opentide` can import the declarations from a live tenant.
- **Enterprise Security is a tenant switch for validation.** `enterprise_security = true` allows the ES actions and the `enterprise_security` section, and turns on the ES checks. It no longer changes what deploy writes.
- **Checks catch what Splunk accepts silently.** Splunk stores an unknown action or a misspelled parameter without an error, verified live. 2.0 validates both, plus a set of lint advisories (coverage gaps, all-time searches, schedule hotspots, throttle fields the search never outputs).

The change is **additive**: a block without `schema`, or with `platform::splunk::1.0`, is read and deployed exactly as today.

## Motivation

### The 1.0 block deploys something other than what it says

Today's block reads like a saved search, but deploy rewrites it per tenant. The spec's own 1.0 fixture (`fixtures/platforms/splunk.yaml`: `frequency: 1h`, `lookback: 2h`, severity `High`) deploys, in one dry run of the opentide 1.2.0 test corpus, as two different saved searches:

| Setting | Written in the rule | Sent to tenant `es` | Sent to tenant `core` | Why |
|---|---|---|---|---|
| name | `Splunk platform block` | `Splunk platform block - Rule` | `Splunk platform block` | ` - Rule` is appended when the tenant has Enterprise Security |
| `dispatch.earliest_time` | `lookback: 2h` | `-134m@m` | `-120m@m` | the tenant's `allow_skew = "10%"` stretches it, `schedule_offset = 2` adds two minutes |
| `cron_schedule` | `frequency: 1h` | the deploy's own minute | `45 */1 * * *` | `frequency_scheduling = "current"` takes the clock's minute at send time; `random` hashes the rule's UUID |
| `alert.severity` | `response.alert_severity: High` | `5` | `5` | a mapping table; Splunk Web shows `5` as **Critical** |
| `action.correlationsearch.*` | nothing | enabled, labelled | nothing | `correlation_search` unset follows `enterprise_security` |
| `actions` | `notable` block | `notable` | nothing | the tenant's `actions_enabled` and `default_actions` filter and fill |
| `alert.managedBy` | `response.responders` | `""` | `""` | always cleared, against the spec |

None of this is visible in the rule. Reviewers approve YAML that is not what lands; a detection engineer who opens the saved search in Splunk Web cannot map it back; an agent writing a rule cannot predict its deployment. The behaviour also lives in three places that must agree: the compiler, the connector (which re-derives the ` - Rule` name), and the tenant configuration.

### The 1.0 implementation and its spec disagree

The implementation diverged from `specs/platforms/splunk-1.0.md` in eleven places, two of which `splunk-1.0.md` 1.1 has since corrected ([Appendix A](#appendix-a-splunk-10-spec-and-code-divergences)), among them `correlation_search` defaulting to `enterprise_security` rather than to the tenant's `correlation_searches` (a key that is now read nowhere), `response.responders` never reaching `alert.managedBy`, and the legacy `splunk::2.x` keys the spec says MUST be accepted being refused. A design whose behaviour is spread over tenant knobs drifts from its spec this way; 2.0 removes the knobs.

### Actions cannot be extended

1.0 knows three actions (`notable`, `risk`, `email`). Splunk has twelve built in on 10.6 and an open-ended set from Splunkbase and in-house apps. The only way to set another action today is `advanced."action.<name>.param.<p>"`, unchecked, and an action must also be listed in the tenant's `actions_enabled` before deploy turns it on. Splunk itself never warns about a misspelled action or parameter (V4, V5), so a typo deploys an alert that does nothing.

### Naming and identity choices

- `platform::splunk::2.0` follows the versioning spec: a breaking change to a block is a new major revision. Note the hazard: the 1.0 spec calls its own legacy flat layout `splunk::2.0` (no `platform::` prefix). Only the full identifier `platform::splunk::2.0` selects this revision; the bare legacy strings keep meaning 1.0 wherever they are honoured ([Decisions on review](#decisions-on-review), 1).
- Splunk keys a saved search by its name, so renaming a rule in Splunk is a new saved search. 1.0 finds its own by a line `opentide rule <uuid>` appended to the description, which pollutes a field people read. 2.0 stores the UUID in a setting of its own, `action.opentide.param.rule_id`, which Splunk keeps, never shows, and can search across apps (V15 to V17); no state shard is added ([Deploy lifecycle](#12-deploy-lifecycle)).

## Research

### Sources

| Label | Source | Date |
|---|---|---|
| `[live-10.6]` | Splunk Enterprise **10.6.2.5** (build b07ce3b48d58), trial licence, Linux tarball from download.splunk.com | 2026-12-09 |
| `[live-9.4]` | Splunk Enterprise **9.4.18**, Docker image `splunk/splunk:9.4` | 2026-12-09 |
| `[spec]` | `etc/system/README/savedsearches.conf.spec` (1286 lines) and `alert_actions.conf.spec` (688 lines) shipped with 10.6.2.5, and each bundled app's `README/alert_actions.conf.spec` | 2026-12-09 |
| `[ui]` | Splunk Web 10.6.2.5, `share/splunk/search_mrsparkle/exposed/build/pages/enterprise/search.js`: the alert dialog's `transposeToSavedsearch` (UI fields to settings) and its severity and comparator lists | 2026-12-09 |
| `[contentctl]` | Splunk's own content tool, `splunk/contentctl` `main`: `contentctl/output/templates/savedsearches_detections.j2` (the keys Splunk writes for ES detections) and `contentctl/objects/constants.py` (how ES's editor names the searches it saves) | 2026-12-09 |
| `[es-docs]` | Splunk Enterprise Security documentation, help.splunk.com: *Upgrade correlation searches* (ES 7.3); *Create finding-based detections* (8.4); *Use detections to search for threats*, *Create event-based detections*, *Guidelines to create a custom finding-based detection*, *Use detection versioning*, *Add annotations to detections* (8.5); *Investigate findings using drill-down searches* (8.6) | 2026-12-10 |
| `[ansible-es]` | `ansible-collections/splunk.es` `main`, `plugins/action/splunk_adaptive_response_notable_events.py` and `splunk_correlation_searches.py`: how a third party writes each notable parameter and correlation-search key. Not Splunk's code: used only where Splunk's own sources are silent, and marked | 2026-12-10 |
| `[opentide]` | opentide 1.2.0 (`crates/opentide-compile/src/splunk.rs`, `crates/opentide-connectors/src/splunk.rs`) and its dry run | 2026-12-09 |

Enterprise Security is a licensed premium app and could not be installed. Its two actions were stood in for by an app declaring `[notable]` and `[risk]` the way ES declares them (`is_custom = 1`, `param.*`), so the requests could be stored and read back; what ES itself does with each parameter is from `[contentctl]` and is marked as unverified where it matters.

### Transport and authentication

| Item | Value |
|---|---|
| Endpoint | `https://<url>:<port>/servicesNS/nobody/<app>/saved/searches` (port `8089` by default) |
| Authentication | `Authorization: Splunk <token>` (a Splunk authentication token); unchanged from 1.0 |
| Least privilege | a role with `edit_search_schedule_priority` and `edit_search_schedule_window` (to set `priority` and `window`), write on the app, and `schedule_search`; ES content additionally needs ES's `edit_correlationsearches` |
| Body | `application/x-www-form-urlencoded`; the REST names `is_scheduled`, `alert_type`, `alert_comparator`, `alert_threshold` (the conf names `enableSched`, `counttype`, `relation`, `quantity` are refused: V7) |
| Errors | HTTP 400 with `messages[].text`, one message, for every server-side check below; 404 for an unknown saved search |
| Rate limits | none documented for the management port |

### Verified on Splunk 9.4.18 and 10.6.2.5

Every row was run on both versions with the same result unless the row says otherwise.

| # | Finding | Consequence for 2.0 |
|---|---|---|
| V1 | One `POST` with `name`, `search` and every setting, `alert.suppress`, `is_scheduled` and `actions` included, creates the complete alert. One `POST` to the entity with the same body updates it. | The 1.0 split into three writes (create, settings, then "second stage" settings) is not needed. |
| V2 | An update keeps every setting it does not send. | Deploy must send the whole state it owns, or a removed field stays live. |
| V3 | `""` is not a reset: `alert.expires`, `schedule_window`, `schedule_priority` and `alert.suppress.period` refuse it with 400; `alert.severity` and `alert.digest_mode` store a literal empty string. | A reset sends Splunk's real default. |
| V4 | `actions = nosuchaction` is accepted with 201. 10.6 stores nothing; 9.4 stores `action.nosuchaction = 1`. Neither warns. | `splunk_action_unknown` is an opentide error. |
| V5 | `action.nosuchaction.param.x` and `action.soar_ticket.param.bogus` (a real action, a wrong parameter) are stored as written. | `splunk_action_param_unknown` is an opentide error. |
| V6 | `actions` is authoritative: listing an action sets `action.<name> = 1`; leaving it out turns it off (10.6 stores `action.<name> = 0`, 9.4 removes the key); `action.email = 1` sent alone is ignored on both. | 2.0 sends `actions` only, never `action.<name>`. |
| V7 | Any key outside the handler is refused: `foo.bar`, `alert.whatever`, and the conf spellings `counttype`, `enableSched`. Keys under `action.` are never refused. | `advanced` keys are checked against the catalog of settings; `action.` keys are refused there and belong to `actions`. |
| V8 | Server-side checks, each a 400: `alert.severity` outside 1 to 6; `alert_comparator` and `alert_type` outside their lists; a cron that is not five fields (`0 0 * * * *`, `every hour`); an unparsable `dispatch.earliest_time` (`-5x`); `schedule_window` not `auto` or 0 to 44640; `schedule_priority` not `default`, `higher`, `highest`; `alert.expires` and `alert.suppress.period` not `<integer>[smhd]`; `alert.suppress = 1` without a period; `alert_threshold` not a number; `actions` including `email` without `action.email.to`. | Each is checked offline first ([Validation](#8-validation)), so CI fails before a deploy does. |
| V9 | `GET saved/searches/_new` returns every default (434 keys); the 24 settings 2.0 owns have the same defaults on both versions. | The defaults are codified ([Block fields](#5-block-fields)); `doctor --live` compares them with the tenant's. |
| V10 | `GET alerts/alert_actions/<name>` returns an action's `label`, `is_custom` and every `param.*` with its default, for built-in, bundled-app and third-party actions alike (an app installed for the test, `soar_ticket`, was listed after a restart). | Action declarations can be imported from a tenant. |
| V11 | Splunk Web writes, for "Real-time" alerts, `dispatch.earliest_time = rt-<n><unit>`, `dispatch.latest_time = rt-0<unit>` and `cron_schedule = * * * * *`; "Trigger: Once" is `alert.digest_mode = 1`; "Throttle" is `alert.suppress = 1` with a period; "Add to Triggered Alerts" is `alert.track = 1` with a severity. | 2.0's sections are those switches. |
| V12 | Splunk Web labels `alert.severity` 1 Info, 2 Low, 3 Medium, 4 High, 5 Critical; `savedsearches.conf.spec` says 1 debug, 2 info, 3 warn, 4 error, 5 severe, 6 fatal. | 2.0 takes Splunk Web's names. 1.0's mapping (Informational 2 to Critical 6) shows one level higher in Splunk Web. |
| V13 | The two complete requests of this RFC ([Request](#10-request)) were created, updated with the same body, stripped of every optional field, disabled and deleted; after each step every setting read back through REST equals the one sent: 0 mismatches on both versions. | The mapping is exact. |
| V14 | Splunk's own `allow_skew` setting moves a scheduled search's start time at random within the given share of its period. 1.0's tenant `allow_skew` is unrelated: it stretches the lookback. | 2.0 exposes Splunk's setting as `schedule.skew`; 1.0's tenant key is not read for 2.0 blocks. |
| V15 | `action.opentide.param.rule_id = <uuid>` is stored on a saved search although no action `opentide` exists and `actions` does not list it; so is `action.correlationsearch.metadata` as JSON. Both survive an update that does not send them and an `actions` cycle (email on, then every action off). | The rule's UUID has a home that is not the description and that nothing in Splunk Web shows or runs. |
| V16 | `GET /servicesNS/-/-/saved/searches?count=0&search=action.opentide.param.rule_id%3D<uuid>` returns exactly the saved searches carrying that UUID, in every app. | Deploy finds a rule's saved search by UUID in one call, whatever its name or app. |
| V17 | REST has no rename: `name` sent to an existing saved search creates a second one with only the settings sent, and leaves the first, its search and its UUID unchanged. Sending the key empty clears it: 10.6 stores `""`, 9.4 removes the key. | A rename is create the new name, then delete the old one found by UUID ([Deploy lifecycle](#12-deploy-lifecycle)). |

How to reproduce: [Appendix B](#appendix-b-reproducing-the-research).

### Enterprise Security naming, from the sources

ES could not be installed ([Sources](#sources)), so these rows come from Splunk's documentation and Splunk's own content tool, not from a live run.

| # | Finding | Source | Consequence for 2.0 |
|---|---|---|---|
| E1 | ES identifies a correlation search by `action.correlationsearch.enabled = 1` (since ES 4.6.0), not by its name; `action.correlationsearch.label` is the name ES shows. | `[es-docs]` 7.3 | The `enterprise_security` section, not the name, makes a correlation search. |
| E2 | ES documents that it supports only detections whose name ends with `- Rule`; a detection's name is at most 83 characters, and 99 with its prefix and suffix. | `[es-docs]` 8.4 | A block with `enterprise_security` deploys as `<name> - Rule`, in at most 99 characters. |
| E3 | When ES's editor saves or clones a correlation search it names the stanza `<Security domain> - <name> - Rule`, and ES cannot edit a search whose stanza is longer than 99 characters; a cloned ESCU search becomes `Endpoint - ESCU - <name> - Rule - Rule`. | `[contentctl]` `constants.py` | The suffix is ES's convention, not the author's choice: 2.0 appends it, as ES's own editor does, so nobody types it. |
| E4 | Splunk's own content (ESCU) names stanzas `<app label> - <name> - Rule` and sets the label to the same string. | `[contentctl]` | Two forms are in use; both end in ` - Rule`. 2.0 appends the suffix and no prefix: a domain or app prefix is part of `name` when wanted. |
| E5 | Splunk without ES stores a saved search under any name (every live run of this RFC). | `[live-10.6]`, `[live-9.4]` | The suffix is ES's alone: a block without `enterprise_security` deploys its `name` unchanged. |
| E6 | ES 8 has two kinds of detection: "event-based detections evaluate raw events to generate findings or intermediate findings"; "finding-based detections review findings to create finding groups", reading the risk and notable indexes. Every finding-based detection starts from a base search over `datamodel=Risk.All_Risk`. | `[es-docs]` 8.5 | `enterprise_security.type`: `event` or `finding`. A `finding` block's query is checked for that base search. |
| E7 | Splunk's content writes `action.correlationsearch.detection_type = ebd` on every detection; no Splunk source shows the value for a finding-based one. Finding-based detections are edited with the same fields as the `notable` action (finding group message, description, severity, owner, status, drill-downs). | `[contentctl]`, `[es-docs]` 8.5 | `event` writes `ebd`. `finding` writes `fbd`, the one value of this RFC no source confirms ([Unresolved questions](#unresolved-questions), 1). |
| E8 | ES 8.4 and later version detections by `action.correlationsearch.metadata.detection_id` and add any missing metadata keys themselves; Splunk's content writes `detection_id` (the content's UUID), `detection_version`, `deprecated` and `publish_time`. | `[es-docs]` 8.5, `[contentctl]` | 2.0 writes `detection_id` (the rule's UUID) and `detection_version`: ES versions the rule under the same id opentide finds it by. |
| E9 | The notable's structured parameters: `drilldown_searches` is a JSON list of `{name, search, earliest_offset, latest_offset}` from ES 8.3 (before, four fields `drilldown_name`, `_search`, `_earliest_offset`, `_latest_offset`); `investigation_profiles` is `{"profile://<name>": {}}`; `next_steps` is `{"version": 1, "data": "<text with [[action\|name]]>"}`; `extract_artifacts` is `{"asset": [...], "identity": [...]}`; `default_status` is a code, 0 unassigned to 5 closed. | `[es-docs]` 8.6, `[contentctl]`; the last four `[ansible-es]` | Each is a typed YAML value in the block, written as Splunk's JSON or code by deploy ([Enterprise Security](#7-enterprise-security)). |
| E10 | `action.risk.param._risk` is a JSON list of risk objects `{risk_object_field, risk_object_type, risk_score}` (types `system`, `user`, `other`; score 1 to 100) and threat objects `{threat_object_field, threat_object_type}` (26 types, from `certificate_common_name` to `url`). | `[contentctl]` `rba.py`, ESCU | `_risk` is a typed list, its types checked. |

1.0 appends ` - Rule` when the **tenant** has ES, so one rule deploys under two names. 2.0 appends it when the **block** has an `enterprise_security` section: one name on every tenant the block reaches (the section is refused on a tenant without ES), decided by the file alone and shown by the dry run. What ES does with a correlation search named without the suffix is not confirmed, and no longer matters to 2.0 ([Decisions on review](#decisions-on-review), 8).

### What the sources leave open

- The `detection_type` value of a finding-based detection, and whether finding groups come from the `notable` action ([Unresolved questions](#unresolved-questions), 1).
- `action.notable.param._entities`, which ES 8.1 added and Splunk's content writes only as a placeholder (2).
- The settings behind ES 8's scheduling fields "Index time" and "Max append time" (3).

## Detailed design

### 1. Affected specs

| Path | Change |
|---|---|
| `specs/platforms/splunk-2.0.md` | **New**, `status: normative`, `schema_id: platform::splunk::2.0` |
| `specs/platforms/splunk-1.0.md` | Errata only, behaviour unchanged: the spec is corrected to what opentide does for the nine divergences 1.1 left ([Appendix A](#appendix-a-splunk-10-spec-and-code-divergences)); a History row |
| `specs/platforms/index.md` | The `splunk` row names both revisions and which one a block without `schema` uses (1.0) |
| `specs/configuration.md` | `splunk.toml`: the `[actions.<name>]` tables, `[[tenants]].setup.version`, and which setup keys each revision reads |
| `specs/validation.md` | The `splunk_*` codes of [Validation](#8-validation) |
| `specs/versioning.md` | A platform family may have two live revisions; a block's `schema` selects one; the absent `schema` rule |
| `schemas/` | `platform-splunk-2.0.schema.json` |
| `fixtures/platforms/` | `splunk-2.0-complete.yaml`, `splunk-2.0-minimal.yaml`, invalid fixtures, and `splunk-2.0/` request goldens ([Fixtures](#15-fixtures)) |
| `vocabularies/` | None |
| `SPECS.md`, `CHANGELOG.md` | One row each |

### 2. The contract

A 2.0 block follows five rules. The spec states them as MUST requirements; every later section is an application of them.

1. **One field, one setting.** Each field maps to exactly one `savedsearches.conf` setting or one alert-action parameter ([Request](#10-request) has the table). Two fields never write one setting, and `advanced` may not repeat a setting a field owns.
2. **Values as written.** A value is sent as the text Splunk stores: strings as written, booleans `1`/`0`, lists joined with commas, JSON parameters as compact JSON. No unit conversion, no offset, no rounding, no case change.
3. **Absent is Splunk's default, and is written.** Deploy sends every setting the block owns. One the block leaves out is sent at Splunk's default (V2, V3, V9).
4. **Nothing from outside the block.** No tenant setting, clock, random draw or other rule field changes a value. The exceptions are fixed and listed in [Derived fields](#9-derived-fields): the saved-search name and description when the block leaves them empty, the ` - Rule` suffix of a block with `enterprise_security`, the identity key (and, with `enterprise_security`, ES's detection metadata), and `disabled` from the status strategy.
5. **Per-tenant differences are modifiers.** `[[modifiers]]` remain the only way one rule deploys differently on two tenants; they edit block fields before compile, and the dry run shows the result per tenant.

### 3. Complete block

Every key the spec defines, shared keys included. The fixture holds the whole rule; the block is shown from `configurations:`, and the rule's `name`, `description`, `metadata.uuid` (`00000000-0000-4000-8003-000000000026`) and `status` are the ones the request below reads. `soar_ticket` is an action the workspace declares in `splunk.toml` ([Tenant setup](#11-tenant-setup)); `notable` and `risk` need a tenant with `enterprise_security = true`.

```yaml
configurations:
  splunk:
    schema: platform::splunk::2.0          # required for 2.0: a block without `schema` is 1.0
    enabled: true
    status: PRODUCTION                     # PRODUCTION's strategy is RELEASE: deployed enabled (disabled = 0)
    flags: [credential-access]
    tenants: [soc-es]
    contributors: [detection-team]
    name: "Endpoint - LSASS Memory Read"   # saved-search name, else the rule name; " - Rule" appended (enterprise_security)
    description: |                         # `description`; empty = the rule description
      LSASS memory read by a process that is not a known security tool.
    query: |                               # `search`, sent as written (trimmed)
      | tstats summariesonly=true count min(_time) as firstTime max(_time) as lastTime
          from datamodel=Endpoint.Processes
          where Processes.process_name!="MsMpEng.exe"
          by Processes.dest Processes.user Processes.process_name
      | rename Processes.* as *
    run_as: owner                          # dispatchAs: owner | user
    schedule:                              # Alert type: Scheduled (is_scheduled = 1)
      cron: "17 * * * *"                   # cron_schedule, five fields
      earliest: -65m@m                     # dispatch.earliest_time
      latest: -5m@m                        # dispatch.latest_time
      window: auto                         # schedule_window: auto | 0..44640 (minutes)
      priority: higher                     # schedule_priority: default | higher | highest
      skew: 0                              # allow_skew (Splunk's own setting): 0 | <n>% | <n><unit>
      continuous: false                    # realtime_schedule = 1 (skip missed runs); true writes 0 (catch up)
    trigger:
      when: number of events               # alert_type: always | number of events | number of hosts | number of sources | custom
      comparator: greater than             # alert_comparator: greater than | less than | equal to | not equal to | drops by | rises by
      threshold: 0                         # alert_threshold
      mode: each_result                    # alert.digest_mode: once (1) | each_result (0)
      throttle:                            # present: alert.suppress = 1
        period: 1h                         # alert.suppress.period
        fields: [dest, user]               # alert.suppress.fields, comma-joined
        group_name: lsass                  # alert.suppress.group_name
    actions:                               # `actions` = the keys below, in order
      triggered_alerts:                    # alert.track = 1 ("Add to Triggered Alerts")
        severity: high                     # alert.severity: info 1 | low 2 | medium 3 | high 4 | critical 5
        expires: 24h                       # alert.expires: how long it stays listed
      notable:                             # ES: action.notable.param.*
        rule_title: "LSASS read on $dest$ by $process_name$"
        rule_description: "$process_name$ read LSASS memory on $dest$ as $user$."
        security_domain: endpoint
        severity: high
        default_owner: soc-tier1
        default_status: new                # unassigned | new | in progress | pending | resolved | closed (0 to 5)
        nes_fields: [dest, user]
        drilldown_searches:                # ES 8.3+; a list, written as Splunk's JSON
          - name: "Process activity on $dest$"
            search: '| from datamodel:Endpoint.Processes | search dest="$dest$"'
            earliest_offset: $info_min_time$
            latest_offset: $info_max_time$
        investigation_profiles: [lateral_movement]   # ES: Investigation type; {"profile://lateral_movement":{}}
        extract_artifacts:                 # asset | identity | file | url: field lists
          asset: [dest]
          identity: [user]
        next_steps: "Isolate $dest$ if the process is not approved. [[action|risk]]"
        recommended_actions: [risk]
      risk:                                # ES: action.risk.param.*
        _risk_message: "$process_name$ read LSASS memory on $dest$"
        _risk:
          - risk_object_field: dest
            risk_object_type: system
            risk_score: 60
          - risk_object_field: user
            risk_object_type: user
            risk_score: 40
          - threat_object_field: process_name
            threat_object_type: process
        _risk_score: 0
        verbose: false
      email:                               # action.email.* (a core action: no `param.`)
        to: soc@example.com
        cc: ir@example.com
        bcc: audit@example.com
        priority: 2
        subject:
          alert: "Splunk alert: $name$"
        message:
          alert: "The alert $name$ fired $job.resultCount$ times."
        content_type: html
        include:
          results_link: true
          search: false
          trigger: true
          trigger_time: true
          view_link: false
        inline: true
        sendcsv: false
        sendpdf: false
      webhook:                             # action.webhook.param.*
        url: https://soar.example.com/hooks/splunk
      soar_ticket:                         # declared in splunk.toml [[actions]]: action.soar_ticket.param.*
        queue: tier2
        priority: high
    enterprise_security:                   # present: action.correlationsearch.enabled = 1 (ES only)
      label: "LSASS Memory Read"           # action.correlationsearch.label, the name ES lists; else name
      type: event                          # event | finding: action.correlationsearch.detection_type ebd | fbd (ES 8)
      annotations:                         # action.correlationsearch.annotations, JSON
        mitre_attack: [T1003.001]
        kill_chain_phases: [Exploitation]
        cis20: [CIS 10]
        nist: [DE.CM]
    advanced:                              # any other savedsearches.conf key, as written
      request.ui_dispatch_app: SplunkEnterpriseSecuritySuite
      request.ui_dispatch_view: search
      dispatch.ttl: 2p
```

### 4. Minimal block

The smallest valid block: an unscheduled saved search (a report), in a rule named `Splunk 2.0 minimal block` (uuid `00000000-0000-4000-8003-000000000027`). `schema` is required for 2.0, since a block without it is 1.0.

```yaml
configurations:
  splunk:
    schema: platform::splunk::2.0
    enabled: true
    status: STAGING
    query: index=main sourcetype=WinEventLog EventCode=4688
```

It sends the search, the description as written, the identity key, `disabled = 0`, and every owned setting at its default ([Request](#10-request)).

### 5. Block fields

Splunk setting names are the REST names deploy sends; the conf name follows where it differs.

| Key | Type | Required | Default | Allowed values | Splunk setting | Notes |
|---|---|---|---|---|---|---|
| `schema` | string | yes | none | `platform::splunk::2.0` | none | absent means 1.0 |
| `enabled`, `status`, `flags`, `tenants`, `contributors` | shared | no | shared | shared | none | [shared block](https://github.com/opentidehq/specifications/blob/main/specs/platforms/index.md#shared-platform-block) |
| `name` | string | no | the rule `name` | not blank once trimmed | the saved-search name | sent as written: no suffix |
| `description` | string | no | the rule `description` | any | `description` | sent as written: nothing is added |
| `query` | string | yes | none | SPL, not blank | `search` | trimmed, otherwise as written |
| `run_as` | string | no | `owner` | `owner`, `user` | `dispatchAs` | Splunk Web: Run as |
| `schedule` | object | no | absent: not scheduled | | `is_scheduled` | present: `1`; excludes `realtime` |
| `schedule.cron` | string | yes, in `schedule` | none | five cron fields | `cron_schedule` | |
| `schedule.earliest` | string | no | `""` (all time) | a Splunk time modifier | `dispatch.earliest_time` | `splunk_all_time` when empty |
| `schedule.latest` | string | no | `""` (now) | a Splunk time modifier | `dispatch.latest_time` | |
| `schedule.window` | string or int | no | `0` | `auto`, 0 to 44640 (minutes) | `schedule_window` | |
| `schedule.priority` | string | no | `default` | `default`, `higher`, `highest` | `schedule_priority` | |
| `schedule.skew` | string | no | `0` | `0`, `<n>%`, `<n><s,m,h,d>` | `allow_skew` | Splunk's own skew (V14) |
| `schedule.continuous` | boolean | no | `false` | | `realtime_schedule` | `true` writes `0` (catch up missed runs), `false` writes `1`; ES labels these Continuous and Real-time |
| `realtime` | object | no | absent | | `is_scheduled`, `cron_schedule`, `dispatch.*` | Splunk Web's "Real-time" (V11); excludes `schedule` |
| `realtime.window` | string | no | absent: per result | `<n><s,m,h,d>` | `dispatch.earliest_time` `rt-<window>`, `dispatch.latest_time` `rt-0<unit>` | absent: `rt` and `rt` |
| `trigger.when` | string | no | `always` | `always`, `number of events`, `number of hosts`, `number of sources`, `custom` | `alert_type` (`counttype`) | Splunk Web: Trigger alert when |
| `trigger.comparator` | string | with a `number of` value | `""` | `greater than`, `less than`, `equal to`, `not equal to`, `drops by`, `rises by` | `alert_comparator` (`relation`) | |
| `trigger.threshold` | int | with a `number of` value | `""` | integer | `alert_threshold` (`quantity`) | |
| `trigger.condition` | string | with `custom` | `""` | an SPL search | `alert_condition` | |
| `trigger.mode` | string | no | `once` | `once`, `each_result` | `alert.digest_mode` | `once` writes `1` |
| `trigger.throttle` | object | no | absent | | `alert.suppress` | present: `1` |
| `trigger.throttle.period` | string | yes, in `throttle` | none | `<integer>[smhd]` | `alert.suppress.period` | |
| `trigger.throttle.fields` | list of strings | no | `[]` | field names | `alert.suppress.fields` | comma-joined |
| `trigger.throttle.group_name` | string | no | `""` | | `alert.suppress.group_name` | |
| `actions` | map | no | `{}` | catalog action names ([Action catalog](#6-action-catalog-and-extensions)) | `actions` | the keys, in order, minus `triggered_alerts` |
| `actions.triggered_alerts` | object | no | absent | | `alert.track` | present: `1` |
| `actions.triggered_alerts.severity` | string | no | `medium` | `info`, `low`, `medium`, `high`, `critical` | `alert.severity` | 1 to 5 (V12) |
| `actions.triggered_alerts.expires` | string | no | `24h` | `<integer>[smhd]` | `alert.expires` | how long the alert stays listed; Splunk reads it only with `alert.track = 1` |
| `actions.<action>.<param>` | per catalog | per catalog | the catalog default | per catalog | `action.<action>.<param>`, or `action.<action>.param.<param>` for a custom action | nested maps join with `.`: `include: {search: true}` is `include.search` |
| `enterprise_security` | object | no | absent | | `action.correlationsearch.enabled` | present: `1`; ES tenants only |
| `enterprise_security.label` | string | no | `name` as written, without the suffix | not blank | `action.correlationsearch.label` | the name ES lists |
| `enterprise_security.type` | string | no | `event` | `event`, `finding` | `action.correlationsearch.detection_type` | `event` writes `ebd`, `finding` `fbd` (E6, E7); ES 8's event-based and finding-based detections |
| `enterprise_security.annotations` | map of lists | no | `""` | frameworks: `mitre_attack`, `kill_chain_phases`, `cis20`, `nist`, `analytic_story`, any other key | `action.correlationsearch.annotations` | compact JSON |
| `advanced` | map | no | `{}` | `savedsearches.conf` settings no field owns, not under `action.` | the key itself | scalar values; booleans `1`/`0`; Splunk Web: Advanced edit |

The owned settings and the default deploy writes for each, from `GET saved/searches/_new` on both versions (V9): `is_scheduled 0`, `cron_schedule ""`, `dispatch.earliest_time ""`, `dispatch.latest_time ""`, `schedule_window 0`, `schedule_priority default`, `allow_skew 0`, `realtime_schedule 1`, `dispatchAs owner`, `alert_type always`, `alert_comparator ""`, `alert_threshold ""`, `alert_condition ""`, `alert.digest_mode 1`, `alert.expires 24h`, `alert.suppress 0`, `alert.suppress.period ""`, `alert.suppress.fields ""`, `alert.suppress.group_name ""`, `alert.track 0`, `alert.severity 3`, `actions ""`; on an ES tenant also `action.correlationsearch.enabled 0`, `.label ""`, `.detection_type ""`, `.metadata ""`, `.annotations ""`.

**Section names.** Each section is named after the part of Splunk Web that sets it, so a reader of either finds the other:

| Section | Splunk Web | Why this name |
|---|---|---|
| `schedule`, `realtime` | Alert type: Scheduled, Real-time | the two values of the switch |
| `trigger` | Trigger Conditions: Trigger alert when, Trigger, Throttle | `alert.*` would be wrong twice: Splunk's `alert.` prefix also covers `alert.track`, `alert.severity` and `alert.expires`, which Splunk Web shows under the Triggered Alerts action, and its trigger settings are `alert_type`, `alert_comparator`, `alert_threshold`, `alert_condition`, not `alert.*`. A section named `alert` would mirror neither the screen nor the keys. |
| `actions` | Trigger Actions | one key per action, in the order Splunk Web lists them; `triggered_alerts` is Splunk Web's "Add to Triggered Alerts", with its severity and expiry |
| `enterprise_security` | ES Content Management | present only for a correlation search |
| `advanced` | Advanced edit (the saved search's raw settings) | Splunk Web's own name for the same thing. `conf` was set aside because the conf spellings are refused (V7) and these are REST names; `settings` clashes with Splunk Web's Settings menu; `raw` and `extra` suggest the values go unchecked, and they are checked against the setting catalog. |

### 6. Action catalog and extensions

An action is usable in a block when the catalog knows it. The catalog has three layers, read in this order; a later layer may add parameters to an earlier action but not change one.

| Layer | Where | Content |
|---|---|---|
| Core | compiled into opentide, generated from `alert_actions.conf.spec` and `GET alerts/alert_actions` of 10.6.2.5 and 9.4.18 | every action Splunk Enterprise ships: `email`, `webhook`, `logevent`, `lookup`, `summary_index`, `summary_metric_index`, `populate_lookup`, `rss`, `outputtelemetry`, `ssg_mobile_alert`, `studio_snapshot`, `script` (deprecated by Splunk), and the pseudo-action `triggered_alerts` |
| Enterprise Security | compiled in; usable only on ES tenants | `notable`, `risk` ([Enterprise Security](#7-enterprise-security)) |
| Workspace | `splunk.toml`, `[actions.<name>]` | anything else: a Splunkbase add-on's action, an in-house action, a parameter a newer Splunk added to a core action |

Every built-in action, with each parameter, its default and the first version that has it, is in [Appendix C](#appendix-c-built-in-action-catalog); the editor's completion and hover show the same rows.

Each catalog entry has a name, a `label`, `custom` (whether its parameters live under `param.`), and its parameters, each with a `type` (`string`, `int`, `bool`, `list`, or a typed structure), a `default`, optional `allowed` values, `required`, `since` (the first Splunk version that has it) and a `scope`: `search` parameters belong in a block and are reset to their default when left out; `tenant` parameters (such as `email.mailserver`, and every action's `maxresults`, `maxtime`, `ttl`, `track_alert`) may be set in a block but are never written when absent, so the tenant's own `alert_actions.conf` keeps them.

**Versions.** A parameter newer than the tenant's Splunk (its `since` above the version `server/info` reports, or the tenant's `setup.version` offline) is not sent: deploy skips it and warns `splunk_param_unavailable`, naming the rule, the parameter and both versions, so a feature that did not land is visible in the run. An action newer than the tenant is the error `splunk_action_unavailable`.

A workspace declares an action as a table keyed by the action's name; the block's `actions.soar_ticket` then takes exactly `queue`, `priority` and `assignee`, typed, with `priority` required:

```toml
[actions.soar_ticket]
label = "Open SOAR ticket"
custom = true                              # parameters under action.soar_ticket.param.*
tenants = ["soc-es"]                       # optional: where it is installed; absent means every tenant

[actions.soar_ticket.params]
queue    = { type = "string", default = "tier1" }
priority = { type = "string", allowed = ["low", "medium", "high"], required = true }
assignee = { type = "string" }
```

Adding a parameter to a core action uses the core name, with only the new parameter (`[actions.email.params]`, one line); redefining a parameter the catalog already has is `splunk_action_redefined`.

**Where an action is installed.** `tenants` on the declaration lists the tenants that have the action; absent, every tenant has it. A rule routed to a tenant outside the list fails with `splunk_action_unavailable`. The core actions are on every tenant, the ES actions on every tenant with `enterprise_security = true`. This replaces a per-tenant list of actions: an installation is a fact about the action, stated once beside its parameters.

**Per-tenant parameter values** are not part of a declaration. A rule that needs `queue = "tier1"` on one tenant and `"tier2"` on another uses a modifier, as for any other field, and the dry run shows both. A declaration's `default` is the value deploy writes when a block leaves the parameter out, on every tenant.

**Ways to write a declaration**, compared on the three things that grow (actions, parameters, tenants):

| Form | Example | Reads | Scales | Verdict |
|---|---|---|---|---|
| Array of tables | `[[actions]]` with `name = "soar_ticket"`, then `[actions.params.queue]` | the name is a field, so two tables can declare the same action and only a check notices; every parameter is a three-line table | 4 lines per parameter; a file of 20 actions is hard to scan | rejected (this RFC's first draft) |
| **Keyed table, inline parameters** | `[actions.soar_ticket]`, `[actions.soar_ticket.params]` with one line per parameter | the key is the name, as in the block (`actions.soar_ticket`); a duplicate is a TOML parse error | 1 line per parameter; one table per action whatever the tenants | **chosen** |
| One file per action | `splunk/actions/soar_ticket.toml` | each action reviewable alone | many small files; a new loading rule for the workspace | not needed: `splunk.toml` stays one file, and a keyed table can still move to its own file later if workspaces grow |
| Per tenant | `[[tenants]].setup.actions = [...]` and parameters per tenant | the tenant file says what it has | every tenant repeats the core list; a parameter default per tenant is a value the rule does not show | rejected: it brings back tenant-side values (rule 4) |

The workspace grows by one table per non-built-in action and one line per parameter, independent of the number of tenants: twelve tenants sharing a SOAR add-on add one `tenants` entry each, nothing else.

**Import.** `opentide setup splunk --import-actions --tenant <name>` reads `GET alerts/alert_actions` (V10) and writes an `[actions.<name>]` table for every action the catalog does not have, with its label, `custom`, `tenants = ["<name>"]`, and each `param.*` as a `string` parameter with the tenant's default; run against a second tenant, it adds that tenant to the `tenants` of actions already declared. The author then tightens types and `allowed` values. The command writes the workspace file and never a tenant.

**Schema.** The generated workspace schema (`opentide generate schemas`) adds each declared action under `configurations.splunk.actions` as a closed object of its parameters, so the editor completes and checks them; the committed editor schemas carry the core and ES actions. The language server reads `[actions.<name>]` the way it already reads Graylog and Elastic tenants.

### 7. Enterprise Security

`[[tenants]].setup.enterprise_security` keeps its name and meaning ("this tenant runs ES"), and changes role for 2.0 blocks: it decides what **validates**, never what **deploys**.

| A 2.0 block routed to a tenant | `enterprise_security = true` | `false` or unset |
|---|---|---|
| `actions.notable`, `actions.risk` | allowed | `splunk_enterprise_security_required` (error): Splunk would store the action and nothing would run it (V4) |
| `enterprise_security:` section | allowed | `splunk_enterprise_security_required` (error) |
| `name`, for a block with `enterprise_security` | deployed as `<name> - Rule`, at most 99 characters (`splunk_es_name_too_long`, error) | not checked: the section is already refused |
| ES lint advisories (`splunk_es_no_output`, `splunk_annotations_differ`, `splunk_fbd_base_search`, `splunk_fbd_risk`) | run | do not run |
| saved-search name, `action.correlationsearch.*` when the block has no section | not added | not added |

**Detection types (ES 8).** `enterprise_security.type` is ES 8's choice between an event-based detection (`event`, the default: raw events to findings or intermediate findings) and a finding-based one (`finding`: findings to finding groups) (E6). Both deploy through the same request and the same fields; what differs is checked:

| | `type: event` | `type: finding` |
|---|---|---|
| `action.correlationsearch.detection_type` | `ebd` | `fbd` (unconfirmed, E7) |
| query | any SPL | must start from the base search over `datamodel=Risk.All_Risk` (`splunk_fbd_base_search`, warning) |
| `actions.notable` | the finding (ES 8's Finding name, description, severity, owner, status, drill-downs) | the finding group, with the same parameters: ES's Finding group message is `rule_title` |
| `actions.risk` | intermediate findings | `splunk_fbd_risk` (warning): a finding-based detection reads intermediate findings, and writing them back feeds it its own output |

**What ES 8's editor shows, and where it is in the block.** Every field of ES 8's detection editor sets a setting the block already has; nothing in ES needs a field of its own beyond `enterprise_security`:

| ES 8 editor | Block field | Setting |
|---|---|---|
| Name | `name` (` - Rule` appended), `enterprise_security.label` | the saved-search name, `action.correlationsearch.label` |
| App | the tenant's `app` | the REST path |
| UI dispatch context | `advanced."request.ui_dispatch_app"` | `request.ui_dispatch_app` |
| Description, Search | `description`, `query` | `description`, `search` |
| Detection type | `enterprise_security.type` | `action.correlationsearch.detection_type` |
| Annotations | `enterprise_security.annotations` | `action.correlationsearch.annotations` |
| Security domain, Severity, Finding name or Finding group message, Finding description, Default owner, Default status, Investigation type, Next steps, Recommended actions, Drill-down searches | `actions.notable.security_domain`, `.severity`, `.rule_title`, `.rule_description`, `.default_owner`, `.default_status`, `.investigation_profiles`, `.next_steps`, `.recommended_actions`, `.drilldown_searches` | `action.notable.param.*` |
| Risk message; entities and threat objects | `actions.risk._risk_message`, `actions.risk._risk` | `action.risk.param.*` |
| Cron schedule, Time range, Schedule window, Schedule priority, Scheduling | `schedule.cron`, `.earliest`/`.latest`, `.window`, `.priority`, `.continuous` | as [Block fields](#5-block-fields) |
| Create when, Window duration, Fields to group by | `trigger.when`/`.comparator`/`.threshold`, `trigger.throttle.period`, `.fields` | as [Block fields](#5-block-fields) |

Editor-to-setting pairs are from `[es-docs]` 8.5 and `[ansible-es]`; they are part of what the live ES check confirms ([Test plan](#test-plan), 4).

**Metadata.** A block with `enterprise_security` also sends `action.correlationsearch.metadata` = `{"detection_id": "<rule uuid>", "detection_version": "<rule metadata.version>"}` (E8). ES 8.4 and later version the detection under that id, so ES's history and opentide's identity are the same UUID. ES adds its own metadata keys (`publish_time`, `version_hash`, …); the unchanged check compares the two keys sent, not the whole JSON.

**Typed notable and risk values.** The parameters Splunk stores as JSON or codes are written in the block as YAML with a closed shape, and deploy writes Splunk's form (E9, E10). Nobody writes JSON inside a string:

| Parameter | In the block | Sent |
|---|---|---|
| `notable.default_status` | `unassigned`, `new`, `in progress`, `pending`, `resolved`, `closed` | `0` to `5` |
| `notable.drilldown_searches` | a list of `{name, search, earliest_offset, latest_offset}`; the offsets may be omitted | the JSON list (ES 8.3 and later; before 8.3 the four `drilldown_*` fields, one drill-down) |
| `notable.investigation_profiles` | a list of profile names: `[lateral_movement]` | `{"profile://lateral_movement":{}}` |
| `notable.extract_artifacts` | a map of `asset`, `identity`, `file`, `url` to field lists | the JSON map |
| `notable.next_steps` | text, with `[[action\|<name>]]` links to response actions | `{"version":1,"data":"<text>"}` |
| `notable.nes_fields`, `notable.recommended_actions` | lists | comma-joined |
| `risk._risk` | a list; each item a risk object (`risk_object_field`, `risk_object_type`: `system`, `user`, `other` or a custom type, `risk_score` 1 to 100) or a threat object (`threat_object_field`, `threat_object_type`: one of E10's 26 or a custom type) | the JSON list |

A shape error is `splunk_action_param_invalid` with the path (`_risk[1].risk_score must be 1 to 100`).

A rule routed to both kinds of tenant uses a modifier to drop its ES parts on the plain one (`unset` of `actions.notable` and `enterprise_security`, conditioned on the tenant), which the dry run shows.

**Names.** Enterprise Security has a naming rule of its own (E2, E3): it supports only correlation searches named `... - Rule`, and its editor appends the suffix itself. 2.0 does the same, from the block alone: a block with an `enterprise_security` section deploys as `<name> - Rule`, and a name that already ends in ` - Rule` is not doubled. A block without the section deploys `name` unchanged. The result must fit ES's 99 characters (`splunk_es_name_too_long`). `enterprise_security.label`, the name ES lists, defaults to `name` as written, without the suffix. The deployed name is in the dry run and in the language server's hover on `name`. Changing `name`, or adding or removing the section, renames the saved search ([Deploy lifecycle](#12-deploy-lifecycle)).

Why append, when 2.0 otherwise sends values as written: the suffix carries no choice. Every ES correlation search has it, the author would type the same eleven characters on every rule, and leaving them out has no valid meaning. What made 1.0's suffix a problem was its source, the tenant, which gave one rule two names; here the source is the block's own section, so the name is the same everywhere and predictable from the file. Nothing else is appended: a domain or app prefix, as ES's editor and ESCU write (E3, E4), stays part of `name` when wanted.

### 8. Validation

`validate` errors fail the rule (the platform would refuse it, or would accept it and do nothing). Lint advisories are a new `opentide lint` check, `[splunk]` in `lint.toml`, each code's severity settable under `[splunk.codes]` or `"off"`, like `[queries.codes]` today.

| Code | Source | Trigger | Message gist | Failing example | Invalid fixture |
|---|---|---|---|---|---|
| `schema_validation` | opentide | a field's type, an enum value, a missing required field | generic | `trigger.mode: twice` | `splunk-2.0-bad-enum.yaml` |
| `unknown_key` | opentide | a key the model does not define | generic | `trigger.severity: 3` | `splunk-2.0-unknown-key.yaml` |
| `splunk_action_unknown` | V4 | an `actions` key no catalog layer defines | `soar_tiket` is not a Splunk action this workspace knows; declare it under `[actions.soar_tiket]` | `actions: {soar_tiket: {}}` | `splunk-2.0-action-unknown.yaml` |
| `splunk_action_param_unknown` | V5 | a parameter the action does not define | `email` has no parameter `subjet` | `email: {to: a@b.c, subjet: x}` | `splunk-2.0-param-unknown.yaml` |
| `splunk_action_param_missing` | V8, catalog | a `required` parameter absent | `email` needs `to` | `email: {}` | `splunk-2.0-param-missing.yaml` |
| `splunk_action_param_invalid` | catalog | wrong type, or outside `allowed` | `soar_ticket.priority` must be low, medium or high | `priority: urgent` | `splunk-2.0-param-invalid.yaml` |
| `splunk_action_unavailable` | opentide | a routed tenant outside the action's `tenants`, or a Splunk older than the action's `since` | tenant `core` does not have `soar_ticket` | | `splunk-2.0-action-unavailable/` |
| `splunk_action_redefined` | opentide | `[actions.<name>]` redefines a catalog parameter | configuration error | | `splunk-2.0-redefined.toml` |
| `splunk_enterprise_security_required` | V4 | `notable`, `risk` or `enterprise_security` on a tenant without ES | tenant `core` does not run Enterprise Security | | `splunk-2.0-es-required/` |
| `splunk_es_name_too_long` | E2, E3 | `enterprise_security` present and the deployed name, suffix included, over 99 characters | ES cannot edit a correlation search with a longer name | | `splunk-2.0-es-name-long.yaml` |
| `splunk_cron_invalid` | V8 | `schedule.cron` not five valid fields | Splunk refuses `0 0 * * * *` | `cron: "0 0 * * * *"` | `splunk-2.0-cron.yaml` |
| `splunk_time_invalid` | V8 | `earliest`, `latest`, `expires`, `throttle.period`, `realtime.window` not parsable | Splunk refuses `-5x` | `earliest: -5x` | `splunk-2.0-time.yaml` |
| `splunk_schedule_conflict` | opentide | `schedule` and `realtime` both present | a search is scheduled or real-time | | `splunk-2.0-schedule-conflict.yaml` |
| `splunk_trigger_incomplete` | V8 | a `number of` trigger without `comparator` and `threshold`; `custom` without `condition` | | `when: number of events` alone | `splunk-2.0-trigger.yaml` |
| `splunk_trigger_unused` | opentide | `comparator`, `threshold` or `condition` that `when` never reads | `condition` is only read when `when` is `custom` | | `splunk-2.0-trigger-unused.yaml` |
| `splunk_advanced_key_unknown` | V7 | an `advanced` key outside the setting catalog | Splunk refuses `alert.whatever` | | `splunk-2.0-advanced-unknown.yaml` |
| `splunk_advanced_key_owned` | contract | an `advanced` key a field owns, or under `action.` | `cron_schedule` is `schedule.cron` | `advanced: {cron_schedule: ...}` | `splunk-2.0-advanced-owned.yaml` |
| `splunk_name_collision` | opentide | two rules routed to one tenant and app with the same saved-search name | the second would overwrite the first | | `splunk-2.0-collision/` |
| `splunk_identity_conflict` | deploy | the tenant holds two saved searches with the rule's UUID, or the name is taken by a saved search with another UUID | `Endpoint - LSASS Memory Read - Rule` belongs to rule `…0031`; rename one | | none (live) |

Lint advisories:

| Code | Default | Trigger |
|---|---|---|
| `splunk_all_time` | warning | `schedule` without `earliest`: every run searches all time |
| `splunk_coverage_gap` | warning | the window `latest - earliest` is shorter than the cron period (both read when the cron is `*/n`, `m * * * *`, `m h * * *` and the times are relative): events between runs are never searched |
| `splunk_coverage_overlap` | info | the window is more than twice the period without `throttle`: one event can alert on several runs |
| `splunk_latest_now` | info | `latest` empty or `now`: late-arriving events in the last minutes are missed; suggests `-5m@m` |
| `splunk_window_unsnapped` | info | a relative time without `@`: windows drift by seconds between runs |
| `splunk_schedule_hotspot` | warning | more than `[splunk].hotspot` rules (default 10) routed to one tenant run in the same minute |
| `splunk_throttle_field_not_output` | warning | a `throttle.fields` entry the query's final command never outputs (when the SPL analysis can tell) |
| `splunk_token_field_not_output` | warning | a `$result.<field>$` token in an action parameter, a field the query never outputs |
| `splunk_realtime` | info | `realtime` present: real-time searches hold a search slot each |
| `splunk_action_deprecated` | warning | `script` |
| `splunk_es_no_output` | warning | an ES tenant, `enterprise_security` present, neither `notable` nor `risk`: the correlation search produces nothing in ES |
| `splunk_annotations_differ` | info | `annotations.mitre_attack` differs from the rule's resolved techniques; the quick fix writes them |
| `splunk_fbd_base_search` | warning | `type: finding` and a query that does not read `datamodel=Risk.All_Risk` (E6) |
| `splunk_fbd_risk` | warning | `type: finding` with `actions.risk`: the detection would write the intermediate findings it reads |
| `splunk_tenant_setting_ignored` | warning | a 2.0 rule routed to a tenant whose setup sets a 1.0-only key ([Tenant setup](#11-tenant-setup)) |
| `splunk_tenant_default_differs` | warning (`doctor --live`) | the tenant's `_new` defaults differ from the codified ones for an owned setting (a site `[default]` stanza): deploy still writes the codified value |
| `splunk_action_not_installed` | warning (`validate --live`) | an action the block uses is absent from the tenant's `alerts/alert_actions` |
| `splunk_param_unavailable` | warning (deploy, dry run) | a parameter newer than the tenant's Splunk was skipped ([Action catalog](#6-action-catalog-and-extensions)) |

### 9. Derived fields

The complete list of values deploy computes:

| Value | Derived from | Rule |
|---|---|---|
| Saved-search name | `name`, else the rule `name` | trimmed; with `enterprise_security`, ` - Rule` appended unless already there (E2, E3) |
| `description` | `description`, else the rule `description` | as written |
| `action.opentide.param.rule_id` | the rule's `metadata.uuid` | how deploy finds the saved search ([Deploy lifecycle](#12-deploy-lifecycle)); stored, never run (V15) |
| `action.correlationsearch.metadata` | the rule's `metadata.uuid` and `metadata.version`, with `enterprise_security` | `{"detection_id", "detection_version"}` (E8) |
| `action.correlationsearch.detection_type` | `enterprise_security.type` | `event` `ebd`, `finding` `fbd` |
| `disabled` | the block status's strategy | `1` for `DISABLEMENT`, else `0` |
| `is_scheduled`, `alert.suppress`, `alert.track`, `action.correlationsearch.enabled` | presence of `schedule` or `realtime`, `throttle`, `triggered_alerts`, `enterprise_security` | Splunk Web's switches (V11) |
| `realtime` settings | `realtime.window` | as Splunk Web writes them (V11) |
| `actions` | the keys of `actions` | in order, minus `triggered_alerts` |

Not derived any more, each a 1.0 behaviour: the ` - Rule` suffix from the tenant (2.0 takes it from the block's section, above), `alert.severity` from `response.alert_severity`, the notable's title, description and severity from the rule, `_risk_score = 0`, ATT&CK annotations from the rule's techniques, the cron's minute from the clock or a hash, the lookback's skew and offset, actions from `default_actions`, and `alert.managedBy`. Each has an explicit field, and an authoring aid writes it ([Scheduling and authoring aids](#14-scheduling-and-authoring-aids)).

### 10. Request

The mapping, field by field, is the [Block fields](#5-block-fields) table. Deploy sends `name` only on create; the update is the same body without it. The complete block's create request on an ES tenant, equal to `fixtures/platforms/splunk-2.0/rule-splunk-2.0-complete.create.api.json`:

```json
{
  "method": "POST",
  "url": "https://<tenant:url>:<tenant:port>/servicesNS/nobody/<tenant:app>/saved/searches",
  "body": {
    "name": "Endpoint - LSASS Memory Read - Rule",
    "search": "| tstats summariesonly=true count min(_time) as firstTime max(_time) as lastTime\n    from datamodel=Endpoint.Processes\n    where Processes.process_name!=\"MsMpEng.exe\"\n    by Processes.dest Processes.user Processes.process_name\n| rename Processes.* as *",
    "description": "LSASS memory read by a process that is not a known security tool.",
    "action.opentide.param.rule_id": "00000000-0000-4000-8003-000000000026",
    "disabled": "0",
    "is_scheduled": "1",
    "cron_schedule": "17 * * * *",
    "dispatch.earliest_time": "-65m@m",
    "dispatch.latest_time": "-5m@m",
    "schedule_window": "auto",
    "schedule_priority": "higher",
    "allow_skew": "0",
    "realtime_schedule": "1",
    "dispatchAs": "owner",
    "alert_type": "number of events",
    "alert_comparator": "greater than",
    "alert_threshold": "0",
    "alert_condition": "",
    "alert.digest_mode": "0",
    "alert.expires": "24h",
    "alert.suppress": "1",
    "alert.suppress.period": "1h",
    "alert.suppress.fields": "dest,user",
    "alert.suppress.group_name": "lsass",
    "alert.track": "1",
    "alert.severity": "4",
    "actions": "notable,risk,email,webhook,soar_ticket",
    "action.correlationsearch.enabled": "1",
    "action.correlationsearch.label": "LSASS Memory Read",
    "action.correlationsearch.detection_type": "ebd",
    "action.correlationsearch.metadata": "{\"detection_id\":\"00000000-0000-4000-8003-000000000026\",\"detection_version\":\"1\"}",
    "action.correlationsearch.annotations": "{\"mitre_attack\":[\"T1003.001\"],\"kill_chain_phases\":[\"Exploitation\"],\"cis20\":[\"CIS 10\"],\"nist\":[\"DE.CM\"]}",
    "action.notable.param.rule_title": "LSASS read on $dest$ by $process_name$",
    "action.notable.param.rule_description": "$process_name$ read LSASS memory on $dest$ as $user$.",
    "action.notable.param.security_domain": "endpoint",
    "action.notable.param.severity": "high",
    "action.notable.param.default_owner": "soc-tier1",
    "action.notable.param.default_status": "1",
    "action.notable.param.nes_fields": "dest,user",
    "action.notable.param.drilldown_searches": "[{\"name\":\"Process activity on $dest$\",\"search\":\"| from datamodel:Endpoint.Processes | search dest=\\\"$dest$\\\"\",\"earliest_offset\":\"$info_min_time$\",\"latest_offset\":\"$info_max_time$\"}]",
    "action.notable.param.drilldown_name": "",
    "action.notable.param.drilldown_search": "",
    "action.notable.param.drilldown_earliest_offset": "",
    "action.notable.param.drilldown_latest_offset": "",
    "action.notable.param.investigation_profiles": "{\"profile://lateral_movement\":{}}",
    "action.notable.param.extract_artifacts": "{\"asset\":[\"dest\"],\"identity\":[\"user\"]}",
    "action.notable.param.next_steps": "{\"version\":1,\"data\":\"Isolate $dest$ if the process is not approved. [[action|risk]]\"}",
    "action.notable.param.recommended_actions": "risk",
    "action.risk.param._risk_message": "$process_name$ read LSASS memory on $dest$",
    "action.risk.param._risk": "[{\"risk_object_field\":\"dest\",\"risk_object_type\":\"system\",\"risk_score\":60},{\"risk_object_field\":\"user\",\"risk_object_type\":\"user\",\"risk_score\":40},{\"threat_object_field\":\"process_name\",\"threat_object_type\":\"process\"}]",
    "action.risk.param._risk_score": "0",
    "action.risk.param.verbose": "0",
    "action.email.to": "soc@example.com",
    "action.email.cc": "ir@example.com",
    "action.email.bcc": "audit@example.com",
    "action.email.priority": "2",
    "action.email.subject.alert": "Splunk alert: $name$",
    "action.email.message.alert": "The alert $name$ fired $job.resultCount$ times.",
    "action.email.content_type": "html",
    "action.email.include.results_link": "1",
    "action.email.include.search": "0",
    "action.email.include.trigger": "1",
    "action.email.include.trigger_time": "1",
    "action.email.include.view_link": "0",
    "action.email.inline": "1",
    "action.email.sendcsv": "0",
    "action.email.sendpdf": "0",
    "action.email.sendpng": "0",
    "action.email.sendresults": "0",
    "action.email.allow_empty_attachment": "1",
    "action.email.format": "table",
    "action.webhook.param.url": "https://soar.example.com/hooks/splunk",
    "action.soar_ticket.param.queue": "tier2",
    "action.soar_ticket.param.priority": "high",
    "action.soar_ticket.param.assignee": "",
    "request.ui_dispatch_app": "SplunkEnterpriseSecuritySuite",
    "request.ui_dispatch_view": "search",
    "dispatch.ttl": "2p"
  },
  "headers": {
    "Authorization": "Splunk <tenant:token>",
    "Content-Type": "application/x-www-form-urlencoded"
  }
}
```

The minimal block's create request, equal to `rule-splunk-2.0-minimal.create.api.json`:

```json
{
  "method": "POST",
  "url": "https://<tenant:url>:<tenant:port>/servicesNS/nobody/<tenant:app>/saved/searches",
  "body": {
    "name": "Splunk 2.0 minimal block",
    "search": "index=main sourcetype=WinEventLog EventCode=4688",
    "description": "Smallest Splunk 2.0 block: an unscheduled saved search.",
    "action.opentide.param.rule_id": "00000000-0000-4000-8003-000000000027",
    "disabled": "0",
    "is_scheduled": "0",
    "cron_schedule": "",
    "dispatch.earliest_time": "",
    "dispatch.latest_time": "",
    "schedule_window": "0",
    "schedule_priority": "default",
    "allow_skew": "0",
    "realtime_schedule": "1",
    "dispatchAs": "owner",
    "alert_type": "always",
    "alert_comparator": "",
    "alert_threshold": "",
    "alert_condition": "",
    "alert.digest_mode": "1",
    "alert.expires": "24h",
    "alert.suppress": "0",
    "alert.suppress.period": "",
    "alert.suppress.fields": "",
    "alert.suppress.group_name": "",
    "alert.track": "0",
    "alert.severity": "3",
    "actions": ""
  },
  "headers": {
    "Authorization": "Splunk <tenant:token>",
    "Content-Type": "application/x-www-form-urlencoded"
  }
}
```

| Call | Method and path | Body |
|---|---|---|
| create | `POST /servicesNS/nobody/<app>/saved/searches` | `name` and every setting |
| update | `POST /servicesNS/nobody/<app>/saved/searches/<name>` | every setting |
| disable | the update, with `disabled = 1` | every setting |
| delete | `DELETE /servicesNS/nobody/<app>/saved/searches/<name>` | none |

### 11. Tenant setup

```toml
[platform]
enabled = true

[[tenants]]
name = "soc-es"
description = "Production search head with Enterprise Security"
strategies = ["RELEASE"]
[tenants.setup]
ssl = true
url = "$SPLUNK_URL"
port = 8089
app = "SplunkEnterpriseSecuritySuite"
token = "$SPLUNK_TOKEN"
enterprise_security = true
version = "10.6"                     # optional: the Splunk version, for offline checks and the dry run

[actions.soar_ticket]
label = "Open SOAR ticket"
custom = true
tenants = ["soc-es"]

[actions.soar_ticket.params]
queue    = { type = "string", default = "tier1" }
priority = { type = "string", allowed = ["low", "medium", "high"], required = true }
assignee = { type = "string" }
```

| Setup key | 1.0 | 2.0 | Notes |
|---|---|---|---|
| `ssl`, `url`, `port`, `app`, `token` | read | read | unchanged |
| `enterprise_security` | changes deploy | changes validation only | [Enterprise Security](#7-enterprise-security) |
| `version` | none | read | new, optional: the tenant's Splunk version (`9.4`, `10.6`). Deploy reads it from `server/info` and prefers that; offline it decides `splunk_param_unavailable` and `splunk_action_unavailable` |
| `correlation_searches` | modelled, read nowhere | not read | already dead in 1.2.0 |
| `allow_skew`, `schedule_offset`, `frequency_scheduling` | change deploy | not read | `splunk_tenant_setting_ignored` |
| `actions_enabled`, `default_actions` | change deploy | not read | `splunk_tenant_setting_ignored` |

The tenant check is unchanged (`opentide doctor --live`: `server/info` with the token); it adds `splunk_tenant_default_differs` and lists the tenant's actions the catalog lacks.

### 12. Deploy lifecycle

A 2.0 rule is deployed with one call per tenant, in the same order and with the same retries as 1.0 (the connector's standard retry policy on 429, 5xx and transport errors).

| Status strategy | No saved search has the UUID | One has it, under the block's name | One has it, under another name (renamed rule) |
|---|---|---|---|
| `PREVIEW` | create | update, unless the tenant already holds every value (`unchanged`) | create or update the new name, then delete the old one |
| `RELEASE` | create | update, or `unchanged` | as `PREVIEW` |
| `UNIVERSAL` | create | update, or `unchanged` | as `PREVIEW` |
| `DISABLEMENT` | create disabled | update with `disabled = 1` | as `PREVIEW`, disabled |
| `DELETION` | nothing | delete | delete both |
| `INERT` | nothing | nothing | nothing |

```mermaid
sequenceDiagram
  participant D as opentide deploy
  participant S as Splunk management port
  D->>S: GET /servicesNS/-/-/saved/searches?search=action.opentide.param.rule_id={uuid}
  alt none
    D->>S: POST saved/searches (name + every setting)
  else found under the block's name, every sent value already held
    D-->>D: unchanged, nothing sent
  else found under the block's name
    D->>S: POST saved/searches/{name} (every setting)
  else found under another name
    D->>S: POST saved/searches (new name + every setting)
    D->>S: DELETE saved/searches/{old name}
  end
```

- **Identity.** One search by UUID (V16) answers every question deploy has: absent, present, renamed, or moved to another app. The name is still checked: if it is taken by a saved search without the UUID, or with another one, deploy stops with `splunk_identity_conflict` instead of overwriting it. Two saved searches with the same UUID (a copy made outside opentide that kept the key) are the same error, naming both.
- **Upgrade from 1.0.** The first 2.0 deploy of a rule also looks for 1.0's description line (`opentide rule <uuid>`) when the UUID search finds nothing, and adopts that saved search: the update writes the key and the description without the line. After that the line is never read.
- **Unchanged.** Because 2.0 sends the whole owned state, comparing it with the read-back (`SavedSearch::holds`, as today) is exact: a saved search reported unchanged is the block. This is also what drift ([RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)) reads.
- **Parameters of a removed action** stay stored, inert, since `actions` no longer lists the action (V6); there is no REST call to delete one key.
- **Failure.** A 400 fails that rule on that tenant with Splunk's message; the run goes on.
- **Plan and dry run.** The plan rows are unchanged. The dry run's `payloads` show, per tenant, the one request each rule sends, after modifiers, with every owned setting: what the reviewer reads is what Splunk stores.
- **`--json`.** `payloads.splunk[].api_request` holds that one request (1.0 shows three); `bodies` per tenant as today.
- **`--prune`.** A deleted rule's saved search is found by its UUID and deleted on a `RELEASE` run; any saved search carrying `action.opentide.param.rule_id` whose UUID no rule has is a prune candidate.

### 13. Query validation

Unchanged from 1.0: offline, the SPL engine checks `query` (and, new, `trigger.condition` and each `drilldown_searches[].search`); `validate query --live` sends it to `search/parser`; `opentide query` runs SPL. The SPL analysis also feeds `splunk_throttle_field_not_output` and `splunk_token_field_not_output` when the query's output fields are known (a final `table`, `stats ... by`, `tstats ... by` or `fields`).

### 14. Scheduling and authoring aids

1.0 made scheduling easy by computing it at deploy. 2.0 keeps the help and moves it to the moment of writing, where its result is visible and reviewed:

- **Schedule presets.** The language server's completions for `schedule` insert a whole, literal schedule: "every hour" inserts `cron: "<m> * * * *"`, `earliest: -65m@m`, `latest: -5m@m`; also every 5, 10, 15 and 30 minutes, every 4 hours and daily. `<m>` is the rule's own minute: the FNV-1a hash of its UUID that 1.0's `random` mode uses (`rule_minute_and_hour`, proved in Verus), so a fleet still spreads over the hour.
- **`opentide splunk schedule spread [--tenant <name>] [--write]`** rewrites the cron minute of rules that share a hot minute, moving the fewest rules, and prints the diff; `--write` edits the files.
- **Quick fixes** for `splunk_all_time`, `splunk_coverage_gap`, `splunk_latest_now` and `splunk_annotations_differ` write the suggested values.
- **Modifiers** remain for per-tenant differences, with their result in the dry run.

### 15. Fixtures

| Fixture | Proves |
|---|---|
| `fixtures/platforms/splunk-2.0-complete.yaml` | every key; equals [Complete block](#3-complete-block) |
| `fixtures/platforms/splunk-2.0-minimal.yaml` | the smallest valid block |
| `fixtures/platforms/splunk-2.0/tenant.toml` | the tenant and `[actions.soar_ticket]` of [Tenant setup](#11-tenant-setup) |
| `fixtures/platforms/splunk-2.0/rule-splunk-2.0-complete.{create,update,disable,delete}.api.json` | the four calls for the complete block; `create` equals [Request](#10-request) |
| `fixtures/platforms/splunk-2.0/rule-splunk-2.0-minimal.{create,update}.api.json` | every default written |
| `fixtures/invalid/splunk-2.0-*.yaml` | one per error code of [Validation](#8-validation), the code on the first line |

Tests: `scripts/test_platform_splunk.py` (new) checks that the RFC's blocks equal the fixtures, that each golden equals the reference mapping of its fixture, and that each invalid fixture fails with its code; opentide's `payload_corpus` and CLI snapshots compare its compiler with the goldens.

### 16. Engineering plan

| Work package | Repository | Content |
|---|---|---|
| WP1 Two live revisions | opentide | `REVISIONS` and `PLATFORM_CONFIG_MODELS` keyed by `(platform, revision)`; `RuleConfigurations.splunk` becomes a union chosen by `schema`; templates, editor schemas, `fields.json` and Python models per revision (`SplunkConfigV2_0`); modifiers checked against the block's revision |
| WP2 Model and checks | opentide | `SplunkConfigV2_0`; the catalog (generated from the reference versions' spec files by `cargo xtask codegen`, with `since` per parameter); `[actions.<name>]` and `setup.version` in `SplunkConfiguration`; the `splunk_*` validate codes and explain pages |
| WP3 Compiler and connector | opentide | `compile_v2` beside today's; one request per deploy; lookup by UUID, renames and `splunk_identity_conflict`; version-gated parameters; the connector stops re-deriving the name; drift read-back |
| WP4 Lint and editor | opentide | the `[splunk]` lint check; completions, hovers (each field's Splunk setting), presets and quick fixes |
| WP5 Migration | opentide | `opentide migrate splunk-2.0` ([Upgrade](#17-upgrade)) |
| WP6 Spec | specifications | the files of [Affected specs](#1-affected-specs), fixtures, goldens and the test |
| WP7 Skills | opentidehq/skills | the Splunk platform skill and `coverage.json` |

### 17. Upgrade

**Additive: nothing to do.** 1.0 blocks deploy exactly as today, through the same compiler, and new rules may use either revision. Templates (`opentide new`) generate 2.0 once it ships.

To move a rule, `opentide migrate splunk-2.0 [--tenant <name>] [--write]` rewrites its block with the values 1.0 would send to that tenant, so nothing on the tenant changes:

1. It compiles the 1.0 block for the tenant with today's compiler (skew, offset, `random` minute, default actions, severity mapping, ` - Rule`, ATT&CK annotations, notable title) and maps each sent setting back to its 2.0 field. The mapping is one to one, so this is exact. A `current` schedule has no fixed minute; the tenant's live saved search supplies it (`--live`), or the rule's `random` minute is written and reported.
2. Where two routed tenants would receive different values (one has `allow_skew`, the other not), it writes the values of `--tenant` and prints the `[[modifiers]]` that reproduce the others, or refuses without `--tenant`.
3. It proves the result: the 2.0 dry run must send, for every routed tenant, every setting the 1.0 dry run sent, with the same value. A rule that fails is left on 1.0 and reported.

The same mapping read the other way imports any existing saved search into a 2.0 block (`opentide splunk import --tenant <name> --search <name>`), a by-product of rule 1 of [The contract](#2-the-contract).

**Deprecation of 1.0** is a separate decision, not taken here: when made, `specs/platforms/splunk-1.0.md` becomes `status: deprecated`, validate warns `schema_deprecated` on 1.0 blocks for at least one minor release, and 1.0 is removed only in a major release.

## Drawbacks

- **Two live revisions** of one platform is new for opentide: about fifteen places assume one model per platform (WP1). The work is a one-off and is what every later platform revision needs.
- **Longer requests and dry runs.** The minimal block sends 26 settings, most at their default. That is the price of rule 3; the dry run can fold settings at their default behind a count.
- **Authors write more.** A 1.0 rule got a schedule, a notable title and ATT&CK annotations for free; a 2.0 rule states them, helped by presets and quick fixes.
- **The catalog follows Splunk.** New parameters in a Splunk release are unknown until opentide regenerates the catalog; `[actions.<name>]` covers the gap meanwhile. ES's parameters are unverified until tested on an ES tenant.
- **Stale action parameters** stay stored (inert) after an action is removed, since REST cannot delete a key; a tenant-scope parameter removed from a block also stays, since deploy does not know the tenant's default.

## Alternatives

| Alternative | Why not |
|---|---|
| Fix 1.0 in place (remove the knobs) | Breaks every 1.0 rule's deployment silently: the same YAML would deploy differently. The user requirement is no break before a formal deprecation. |
| A flat block of raw `savedsearches.conf` keys | Truly what you see, but not what Splunk Web shows and not readable: 400 keys, REST and conf spellings differ (V7), and nothing to validate against. `advanced` keeps this as the escape hatch. |
| Keep tenant-side scheduling helpers as opt-in tenant settings | Same YAML, different saved searches per tenant, invisible in review: the problem this RFC solves. Help at writing time gives the same result, visibly. |
| Infer actions from the tenant at deploy | Deploy would depend on tenant state, and validation could not run offline. Import into `[actions.<name>]` once gives the same knowledge, versioned. |
| Keep 1.0's description line for identity | Puts opentide text in a field people and ES read; a person editing the description in Splunk Web breaks the link. |
| Deployment state for identity (a state shard mapping UUID to name) | Needs state that can drift from the tenant, and does not survive a saved search moved or edited outside opentide. The key on the saved search is the state, kept by Splunk (V15). |
| The UUID in the saved-search name | Splunk's key would be stable, but the name is what ES and Splunk Web list, and ES requires `... - Rule` (E2). |
| Another existing setting for the UUID (`request.ui_context`, `displayview`, `alert.managedBy`) | Each has a meaning Splunk reads; `alert.managedBy` is SOAR's. An undeclared action parameter is the one place Splunk stores and never acts on (V15). |
| Send `""` to reset a setting | Splunk refuses or mis-stores it (V3). |

## Decisions on review

The questions the first draft left open, as the review settled them:

| # | Question | Decision |
|---|---|---|
| 1 | The identifier, beside 1.0's legacy flat `splunk::2.0` | `platform::splunk::2.0`. Only the full form selects 2.0. |
| 2 | Identity: description line or deployment state | Neither: `action.opentide.param.rule_id`, a setting on the saved search, found by one query (V15 to V17); ES blocks also send `metadata.detection_id` (E8). [Deploy lifecycle](#12-deploy-lifecycle). |
| 3 | ES 8 finding-based detections | Supported as a first-class type, `enterprise_security.type: finding`, with its own checks ([Enterprise Security](#7-enterprise-security)). Its `detection_type` value is the open point below. |
| 4 | JSON shapes of the notable's structured parameters | Typed YAML in the block, Splunk's JSON on the wire (E9, E10). |
| 5 | `alert.severity = 6` | Not offered. The names and values are Splunk Web's: `info` 1 to `critical` 5 (V12). |
| 6 | Permissions (`.../acl`) | Out of scope: the saved search keeps the app's sharing, as in 1.0. |
| 7 | Catalog version against older tenants | Each parameter records `since`; deploy skips one newer than the tenant and warns `splunk_param_unavailable` ([Action catalog](#6-action-catalog-and-extensions)). |
| 8 | ` - Rule` and prefixes in ES names | Deploy appends ` - Rule` to a block with `enterprise_security`; a prefix is part of `name` when wanted ([Enterprise Security](#7-enterprise-security)). |

Also from review: `trigger` keeps its name, `expires` moves under `actions.triggered_alerts`, and `advanced` keeps Splunk Web's name ([Block fields](#5-block-fields)); custom actions are keyed tables with a `tenants` list ([Action catalog](#6-action-catalog-and-extensions)).

## Unresolved questions

Each needs a Splunk with ES 8 ([Test plan](#test-plan), 4); until then the position holds and the RFC says where it is unverified.

1. **The finding-based `detection_type` value**, and whether ES makes finding groups from the `notable` action. Position: `fbd`, by symmetry with `ebd`; finding groups from `notable`, whose parameters match ES's finding-based editor (E7). The spec is not normative for `type: finding` until a live ES confirms both.
2. **`action.notable.param._entities`** (ES 8.1). Position: not in the catalog; `advanced` cannot set it (an `action.` key), so it waits for its shape.
3. **"Index time" and "Max append time"**, two scheduling fields of ES 8's editor. Position: their settings are found on a live ES and mapped then.

## Test plan

The research ran on a laptop-sized container and is reproducible end to end ([Appendix B](#appendix-b-reproducing-the-research)):

1. Start Splunk 10.6.2.5 (tarball, `splunk start --accept-license`) and 9.4.18 (`docker run splunk/splunk:9.4`, port 8089 mapped elsewhere).
2. Install the two lab apps: `opentide_lab_actions` (a custom action `soar_ticket` with three parameters) and `es_stub` (`notable` and `risk` declared as ES declares them). Restart.
3. Run `scripts/splunk_lab/experiments.py` (V1 to V10) and `verify.py` (V13) against each instance; every check must print `ok` and every step `mismatches=[]`.
4. For the unresolved questions, and to verify the ES rows (E1 to E10): on a Splunk with ES 8, deploy the complete block, open it in ES Content Management, and confirm that every field shows where expected; then trigger it and confirm a finding with the drilldown, risk objects and annotations. Confirm that Content Management lists it by its label and can edit it.
5. After implementation: CLI snapshots of `deploy --dry-run --json` for both fixtures, `payload_corpus` against the goldens, and the nightly `live` job against a Splunk container.

## References

- Splunk Enterprise 10.6.2.5 and 9.4.18: `savedsearches.conf.spec`, `alert_actions.conf.spec`, the REST endpoints `saved/searches`, `saved/searches/_new`, `alerts/alert_actions` (tested live)
- [splunk/contentctl](https://github.com/splunk/contentctl), `contentctl/output/templates/savedsearches_detections.j2`, `contentctl/objects/constants.py`
- Splunk Enterprise Security: [Upgrade correlation searches](https://help.splunk.com/en/splunk-enterprise-security-7/administer/7.3/correlation-searches/upgrade-correlation-searches-in-splunk-enterprise-security) (7.3), [Create finding-based detections](https://help.splunk.com/en/splunk-enterprise-security-8/administer/8.4/detections/create-finding-based-detections-in-splunk-enterprise-security) (8.4)
- [specs/platforms/splunk-1.0.md](https://github.com/opentidehq/specifications/blob/main/specs/platforms/splunk-1.0.md), [specs/versioning.md](https://github.com/opentidehq/specifications/blob/main/specs/versioning.md), [specs/deployment.md](https://github.com/opentidehq/specifications/blob/main/specs/deployment.md)
- opentide 1.2.0: `crates/opentide-compile/src/splunk.rs`, `crates/opentide-connectors/src/splunk.rs`, `crates/opentide-schema/src/objects/platform/splunk.rs`
- [RFC 0010](https://github.com/opentidehq/specifications/blob/main/rfcs/0010-deployment-external-ids.md), [RFC 0017](https://github.com/opentidehq/specifications/blob/main/rfcs/0017-graylog-platform.md), [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)

## Appendix A: Splunk 1.0 spec and code divergences

The errata to `splunk-1.0.md` correct the spec to opentide 1.2.0's behaviour; no 1.0 behaviour changes. Rows 8 and 9 were corrected by `splunk-1.0.md` 1.1 ([RFC 0026](https://github.com/opentidehq/specifications/blob/main/rfcs/0026-typed-tenant-modifiers.md)) after this research; they stay for the record.

| # | Spec says | opentide 1.2.0 does |
|---|---|---|
| 1 | `response.responders` is sent as `alert.managedBy` | always sends `alert.managedBy` empty (deliberate) |
| 2 | `correlation_search` unset follows the tenant's `correlation_searches`, else true | follows `enterprise_security`; `correlation_searches` is read nowhere |
| 3 | legacy `splunk::2.x` keys (`search`, `cron_schedule`, flat `throttling`, `notable`, ...) MUST be accepted | refuses them as unknown keys (documented as intended) |
| 4 | unknown keys inside `scheduling` are dropped | refuses them |
| 5 | (index) legacy identifiers `splunk::2.0`, `splunk::3.0` MUST be accepted | refuses any `schema` other than `platform::splunk::1.0` |
| 6 | `advanced` is marked deprecated in the schema | hidden from templates only |
| 7 | a `frequency` outside its expected range converts with a warning | converts silently |
| 8 | modifiers overlay `savedsearches.conf` keys after compile | modifiers edit block fields before compile (corrected in 1.1) |
| 9 | (absent) | `actions.allowed` exists (corrected in 1.1) |
| 10 | (absent) | an action is "triggered" when any key *contains* `action.<name>`, so `risk_custom` would trigger `risk` |
| 11 | `alert.severity` Informational 2 to Critical 6 | as the spec; Splunk Web shows each one level higher (V12) |

## Appendix B: reproducing the research

On opentidehq/opentide, branch `claude/compassionate-goldberg-7k09ev`:

- `scripts/splunk_lab/experiments.py <base-url> [--container <name>]`: V1 to V10 as checks, each printing `ok` or `DIFFERS` against this RFC
- `scripts/splunk_lab/mapping.py`: the reference mapping of this RFC (block to request) and its action catalog
- `scripts/splunk_lab/verify.py <base-url> [--container <name>]`: V13, the create, update, strip, disable and delete round trip, diffing every sent setting with the read-back after each step
- `scripts/splunk_lab/identity.py <base-url> [--container <name>]`: V15 to V17, the rule's UUID as a saved-search setting: stored, kept, found, and how a rename behaves
- `scripts/splunk_lab/goldens.py [--check]`: writes (or checks) the request goldens from the fixtures with the reference mapping
- `scripts/splunk_lab/catalog_doc.py [--json]`: prints [Appendix C](#appendix-c-built-in-action-catalog) from the reference mapping's catalog
- `scripts/splunk_lab/splunk_rest.py`: the lab client (TLS verification off: lab only)
- `docs/internal/splunk-2.0/apps/`: the two lab apps, `opentide_lab_actions` and `es_stub`
- `docs/internal/splunk-2.0/fixtures/` and `goldens/`: the fixtures and request goldens of [Fixtures](#15-fixtures)
- `docs/internal/splunk-2.0/v1-dry-run.json`: the 1.0 dry run of [Motivation](#the-10-block-deploys-something-other-than-what-it-says)

V11 and V12 are read from Splunk Web's bundle (`search.js`: `transposeToSavedsearch`, and the `alert.severity` list), V14 from `savedsearches.conf.spec`.

## Appendix C: built-in action catalog

Generated from the reference mapping (`scripts/splunk_lab/catalog_doc.py`), which holds the live `alerts/alert_actions` of 10.6.2.5 and 9.4.18 and the ES parameters of [Enterprise Security](#7-enterprise-security). A version after a default is the first one that has the parameter; without one, both versions have it. Tenant-scope parameters are written only when a block sets them.

| Action | Splunk Web label | Settings | Parameters (`*` required, default in parentheses) | Tenant-scope parameters |
|---|---|---|---|---|
| `triggered_alerts` | Add to Triggered Alerts | `alert.track = 1` | `severity` (medium), `expires` (24h) | none |
| `email` | Send email | `action.email.*` | `to`* (""), `cc` (""), `bcc` (""), `priority` (3), `subject.alert` (Splunk Alert: $name$), `message.alert` (The alert condition for '$name$' was triggered.), `content_type` (html), `include.results_link` (true), `include.search` (false), `include.trigger` (false), `include.trigger_time` (false), `include.view_link` (true), `inline` (false), `sendcsv` (false), `sendpdf` (false), `sendpng` (false), `sendresults` (false), `allow_empty_attachment` (true), `format` (table) | `from` (splunk), `mailserver` (localhost), `use_ssl` (false), `use_tls` (false), `auth_username` (""), `oauth_client_id` ("", 10.6+), `oauth_scope` ("", 10.6+), `oauth_url` ("", 10.6+) |
| `webhook` | Webhook | `action.webhook.param.*` | `url`* ("") | `user_agent` (Splunk/$server.guid$) |
| `logevent` | Log Event | `action.logevent.param.*` | `event`* (""), `host` (""), `source` (alert:$name$), `sourcetype` (generic_single_line), `index` (main) | none |
| `lookup` | Output results to lookup | `action.lookup.*` | `filename`* (""), `append` (false) | none |
| `summary_index` | Log to summary index | `action.summary_index.*` | `_name` (summary), `_type` (event), `inline` (true), `_metric_dims` (""), `force_realtime_schedule` (false) | none |
| `summary_metric_index` | Log to metrics index | `action.summary_metric_index.*` | `_name` (summary), `inline` (true) | none |
| `populate_lookup` | Populate a lookup table | `action.populate_lookup.*` | `dest`* ("") | none |
| `rss` | Add to RSS | `action.rss.*` | none | none |
| `outputtelemetry` | Output results to telemetry endpoint | `action.outputtelemetry.param.*` | `input`* (""), `component`* (""), `type` (event), `anonymous` (true), `license` (false), `support` (true), `optinrequired` (1) | none |
| `ssg_mobile_alert` | Send to Splunk Mobile | `action.ssg_mobile_alert.param.*` | `alert_description` ($description$), `alert_severity` (0), `recipient_users` (""), `notification_type` (""), `alert_id` ($id$), `alert_time` ($trigger_time$), `app_name` ($app$), `owner` ($owner$), `results_link` ($results_link$), `previous_subscribers` ("") | none |
| `studio_snapshot`, 10.6+ | Dashboard Studio Snapshot | `action.studio_snapshot.param.*` | none | none |
| `script` | Run a script (deprecated) | `action.script.*` | `filename`* ("") | none |
| `notable` (ES) | Notable / finding | `action.notable.param.*` | `rule_title` (""), `rule_description` (""), `security_domain` (threat), `severity` (high), `default_owner` (""), `default_status` (""), `nes_fields` (""), `drilldown_searches` ("", ES 8.3+), `drilldown_name` (""), `drilldown_search` (""), `drilldown_earliest_offset` (""), `drilldown_latest_offset` (""), `investigation_profiles` (""), `extract_artifacts` (""), `next_steps` (""), `recommended_actions` ("") | none |
| `risk` (ES) | Risk analysis | `action.risk.param.*` | `_risk_message` (""), `_risk` (""), `_risk_score` (0), `verbose` (false) | none |

Every action except `triggered_alerts` also takes `maxresults`, `maxtime`, `ttl`, `track_alert` at `action.<name>.<key>`; they are tenant-scope.
