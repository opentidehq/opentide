---
title: "RFC: Splunk 2.0, the saved search as Splunk shows it"
description: "Draft of opentidehq/specifications RFC 0026: a second Splunk block revision, platform::splunk::2.0, where every field sets one saved-search setting as written, actions come from a catalog a workspace can extend, Enterprise Security is a validation switch, and checks catch what Splunk accepts silently. Researched on live Splunk 9.4.18 and 10.6.2.5."
---

> RFCs normally live in opentidehq/specifications `rfcs/`. This draft was written there as
> `rfcs/0026-splunk-2.0-saved-searches.md` and is kept here, beside the research scripts it
> cites, until that branch is pushed: `splunk-2.0/specifications-rfc-0026.patch` applies it
> (`git am`). Where the two differ, the specifications copy wins.

# RFC 0026: Splunk 2.0, the saved search as Splunk shows it

- **RFC:** 0026
- **Title:** Splunk 2.0: the saved search as Splunk shows it, with no hidden rewriting
- **Author:** opentide maintainers
- **Status:** draft
- **Created:** 2026-12-09
- **Type:** platform
- **Issue:** to be opened in opentidehq/specifications (spec-change)
- **Related:** [RFC 0010](https://github.com/opentidehq/specifications/blob/main/rfcs/0010-deployment-external-ids.md) (deployment identity), [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md) (drift: 2.0 makes Splunk's read-back exact), [RFC 0007](https://github.com/opentidehq/specifications/blob/main/rfcs/0007-elastic-security-platform.md) and [RFC 0017](https://github.com/opentidehq/specifications/blob/main/rfcs/0017-graylog-platform.md) (the live-verified platform RFC pattern this follows)
- **Implementation:** research and the reference mapping on opentidehq/opentide branch `claude/compassionate-goldberg-7k09ev` (`scripts/splunk_lab/`, `docs/internal/splunk-2.0/`); no engine change yet

This RFC is a **draft**. It changes no spec, fixture or schema. On acceptance, the specs it names in [Affected specs](#1-affected-specs) land with their fixtures, request goldens, `SPECS.md` and `CHANGELOG.md`. `platform::splunk::1.0` is unchanged and stays fully supported until it is formally deprecated ([Upgrade](#17-upgrade)).

## Summary

Add a second revision of the Splunk block, `platform::splunk::2.0`, beside `platform::splunk::1.0`. The platform identifier stays `splunk` (display name **Splunk**). Deploy still writes one saved search per rule through the management API (`/servicesNS/nobody/<app>/saved/searches`), and the identity model is unchanged: the saved search's name, with the rule's UUID on the last line of its description.

What changes is the contract between the block and the saved search:

- **What you see is what you get.** Every field of a 2.0 block sets exactly one saved-search setting, or one alert-action parameter, and the value Splunk stores is the value written. Deploy computes nothing from the tenant, the clock or other rule fields. A field left out is Splunk's own default, and deploy writes that default, so a field removed from a rule is reset on the tenant instead of left behind.
- **The block reads like Splunk Web.** Its sections follow the alert dialog (schedule, trigger, throttle, actions) and the field names are Splunk Web's labels. Anything else in `savedsearches.conf` goes under `advanced`, Splunk Web's own name for the raw editor.
- **Actions are a catalog.** Splunk's built-in alert actions and Enterprise Security's (`notable`, `risk`) are codified with their parameters. A workspace declares any other action, such as a Splunkbase add-on's or its own, in `splunk.toml` under `[[actions]]`, and the block's schema gains that action's keys. `opentide` can import the declarations from a live tenant.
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

The implementation diverges from `specs/platforms/splunk-1.0.md` in eleven places ([Appendix A](#appendix-a-splunk-10-spec-and-code-divergences)), among them `correlation_search` defaulting to `enterprise_security` rather than to the tenant's `correlation_searches` (a key that is now read nowhere), `response.responders` never reaching `alert.managedBy`, and the legacy `splunk::2.x` keys the spec says MUST be accepted being refused. A design whose behaviour is spread over tenant knobs drifts from its spec this way; 2.0 removes the knobs.

### Actions cannot be extended

1.0 knows three actions (`notable`, `risk`, `email`). Splunk has twelve built in on 10.6 and an open-ended set from Splunkbase and in-house apps. The only way to set another action today is `advanced."action.<name>.param.<p>"`, unchecked, and an action must also be listed in the tenant's `actions_enabled` before deploy turns it on. Splunk itself never warns about a misspelled action or parameter (V4, V5), so a typo deploys an alert that does nothing.

### Naming and identity choices

- `platform::splunk::2.0` follows the versioning spec: a breaking change to a block is a new major revision. Note the hazard: the 1.0 spec calls its own legacy flat layout `splunk::2.0` (no `platform::` prefix). Only the full identifier `platform::splunk::2.0` selects this revision; the bare legacy strings keep meaning 1.0 wherever they are honoured ([Unresolved questions](#unresolved-questions), 1).
- The saved search's name stays its identity; no state shard is added. The description's last line `opentide rule <uuid>` stays, because it is what lets deploy find and delete the saved search a renamed rule left, without state. It is the one value deploy adds, and the dry run shows it.

## Research

### Sources

| Label | Source | Date |
|---|---|---|
| `[live-10.6]` | Splunk Enterprise **10.6.2.5** (build b07ce3b48d58), trial licence, Linux tarball from download.splunk.com | 2026-12-09 |
| `[live-9.4]` | Splunk Enterprise **9.4.18**, Docker image `splunk/splunk:9.4` | 2026-12-09 |
| `[spec]` | `etc/system/README/savedsearches.conf.spec` (1286 lines) and `alert_actions.conf.spec` (688 lines) shipped with 10.6.2.5, and each bundled app's `README/alert_actions.conf.spec` | 2026-12-09 |
| `[ui]` | Splunk Web 10.6.2.5, `share/splunk/search_mrsparkle/exposed/build/pages/enterprise/search.js`: the alert dialog's `transposeToSavedsearch` (UI fields to settings) and its severity and comparator lists | 2026-12-09 |
| `[contentctl]` | Splunk's own content tool, `splunk/contentctl` `main`: `contentctl/output/templates/savedsearches_detections.j2` (the keys Splunk writes for ES detections) and `contentctl/objects/constants.py` (how ES's editor names the searches it saves) | 2026-12-09 |
| `[es-docs]` | Splunk Enterprise Security documentation: *Upgrade correlation searches in Splunk Enterprise Security* (ES 7.3) and *Create finding-based detections in Splunk Enterprise Security* (ES 8.4), help.splunk.com | 2026-12-09 |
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

How to reproduce: [Appendix B](#appendix-b-reproducing-the-research).

### Enterprise Security naming, from the sources

ES could not be installed ([Sources](#sources)), so these rows come from Splunk's documentation and Splunk's own content tool, not from a live run.

| # | Finding | Source | Consequence for 2.0 |
|---|---|---|---|
| E1 | ES identifies a correlation search by `action.correlationsearch.enabled = 1` (since ES 4.6.0), not by its name; `action.correlationsearch.label` is the name ES shows. | `[es-docs]` 7.3 | The `enterprise_security` section, not the name, makes a correlation search. |
| E2 | ES documents that it supports only detections whose name ends with `- Rule`; a detection's name is at most 83 characters, and 99 with its prefix and suffix. | `[es-docs]` 8.4 | On an ES tenant, a block with `enterprise_security` is named `... - Rule`, in at most 99 characters. |
| E3 | When ES's editor saves or clones a correlation search it names the stanza `<Security domain> - <name> - Rule`, and ES cannot edit a search whose stanza is longer than 99 characters; a cloned ESCU search becomes `Endpoint - ESCU - <name> - Rule - Rule`. | `[contentctl]` `constants.py` | The suffix is ES's editor's convention, applied when a person saves in ES. 2.0 writes the whole name literally, so ES shows what the file says. |
| E4 | Splunk's own content (ESCU) names stanzas `<app label> - <name> - Rule` and sets the label to the same string. | `[contentctl]` | Two forms are in use; 2.0 requires the suffix and the length, and advises the domain form. |
| E5 | Splunk without ES stores a saved search under any name (every live run of this RFC). | `[live-10.6]`, `[live-9.4]` | The naming rule applies only where ES runs: it follows the tenant's `enterprise_security`, like the ES actions. |

1.0 imitates half of E3: it appends ` - Rule` when the tenant has ES, without the domain and whatever the rule says, so the name in the file is never the name in Splunk. What ES does with a correlation search named without the suffix (hide it, refuse to edit it, or run it regardless) is not confirmed ([Unresolved questions](#unresolved-questions), 8).

### What the sources leave open

- ES 8's finding-based detections: `[contentctl]` writes `action.correlationsearch.detection_type = ebd` for event-based ones and does not show the finding-based value ([Unresolved questions](#unresolved-questions), 3).
- The ES notable parameters `investigation_profiles`, `extract_artifacts` and `next_steps` take JSON whose shape `[contentctl]` does not show (4).
- `alert.severity = 6` exists in the conf spec and has no label in Splunk Web (5).

## Detailed design

### 1. Affected specs

| Path | Change |
|---|---|
| `specs/platforms/splunk-2.0.md` | **New**, `status: normative`, `schema_id: platform::splunk::2.0` |
| `specs/platforms/splunk-1.0.md` | Errata only, behaviour unchanged: the spec is corrected to what opentide 1.2.0 does ([Appendix A](#appendix-a-splunk-10-spec-and-code-divergences)); a History row |
| `specs/platforms/index.md` | The `splunk` row names both revisions and which one a block without `schema` uses (1.0) |
| `specs/configuration.md` | `splunk.toml`: the `[[actions]]` table, `[[tenants]].setup.actions`, and which setup keys each revision reads |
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
4. **Nothing from outside the block.** No tenant setting, clock, random draw or other rule field changes a value. The exceptions are fixed and listed in [Derived fields](#9-derived-fields): the saved-search name and description when the block leaves them empty, the identity line, and `disabled` from the status strategy.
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
    name: "Endpoint - LSASS Memory Read - Rule"   # saved-search name; empty = the rule name, as written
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
      expires: 24h                         # alert.expires
      throttle:                            # present: alert.suppress = 1
        period: 1h                         # alert.suppress.period
        fields: [dest, user]               # alert.suppress.fields, comma-joined
        group_name: lsass                  # alert.suppress.group_name
    actions:                               # `actions` = the keys below, in order
      triggered_alerts:                    # alert.track = 1 ("Add to Triggered Alerts")
        severity: high                     # alert.severity: info 1 | low 2 | medium 3 | high 4 | critical 5
      notable:                             # ES: action.notable.param.*
        rule_title: "LSASS read on $dest$ by $process_name$"
        rule_description: "$process_name$ read LSASS memory on $dest$ as $user$."
        security_domain: endpoint
        severity: high
        default_owner: soc-tier1
        default_status: "1"
        nes_fields: [dest, user]
        drilldown_name: "Process activity on $dest$"
        drilldown_search: '| from datamodel:Endpoint.Processes | search dest="$dest$"'
        drilldown_earliest_offset: $info_min_time$
        drilldown_latest_offset: $info_max_time$
        drilldown_searches:
          - name: "Process activity on $dest$"
            search: '| from datamodel:Endpoint.Processes | search dest="$dest$"'
            earliest_offset: $info_min_time$
            latest_offset: $info_max_time$
        investigation_profiles:
          profile://lateral_movement: {}
        extract_artifacts:
          asset: [dest]
          identity: [user]
        next_steps:
          version: 1
          data: "Isolate $dest$ if the process is not approved."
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
      label: "LSASS Memory Read"                     # action.correlationsearch.label, the name ES lists
      detection_type: ebd                  # action.correlationsearch.detection_type (ES 8)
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

It sends the search, the description with its identity line, `disabled = 0`, and every owned setting at its default ([Request](#10-request)).

### 5. Block fields

Splunk setting names are the REST names deploy sends; the conf name follows where it differs.

| Key | Type | Required | Default | Allowed values | Splunk setting | Notes |
|---|---|---|---|---|---|---|
| `schema` | string | yes | none | `platform::splunk::2.0` | none | absent means 1.0 |
| `enabled`, `status`, `flags`, `tenants`, `contributors` | shared | no | shared | shared | none | [shared block](https://github.com/opentidehq/specifications/blob/main/specs/platforms/index.md#shared-platform-block) |
| `name` | string | no | the rule `name` | not blank once trimmed | the saved-search name | sent as written: no suffix |
| `description` | string | no | the rule `description` | any | `description` | the identity line is added ([Derived fields](#9-derived-fields)) |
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
| `trigger.expires` | string | no | `24h` | `<integer>[smhd]` | `alert.expires` | |
| `trigger.throttle` | object | no | absent | | `alert.suppress` | present: `1` |
| `trigger.throttle.period` | string | yes, in `throttle` | none | `<integer>[smhd]` | `alert.suppress.period` | |
| `trigger.throttle.fields` | list of strings | no | `[]` | field names | `alert.suppress.fields` | comma-joined |
| `trigger.throttle.group_name` | string | no | `""` | | `alert.suppress.group_name` | |
| `actions` | map | no | `{}` | catalog action names ([Action catalog](#6-action-catalog-and-extensions)) | `actions` | the keys, in order, minus `triggered_alerts` |
| `actions.triggered_alerts` | object | no | absent | | `alert.track` | present: `1` |
| `actions.triggered_alerts.severity` | string | no | `medium` | `info`, `low`, `medium`, `high`, `critical` | `alert.severity` | 1 to 5 (V12) |
| `actions.<action>.<param>` | per catalog | per catalog | the catalog default | per catalog | `action.<action>.<param>`, or `action.<action>.param.<param>` for a custom action | nested maps join with `.`: `include: {search: true}` is `include.search` |
| `enterprise_security` | object | no | absent | | `action.correlationsearch.enabled` | present: `1`; ES tenants only |
| `enterprise_security.label` | string | yes, in the section | none | not blank | `action.correlationsearch.label` | |
| `enterprise_security.detection_type` | string | no | `""` | `ebd` (event-based); see unresolved 3 | `action.correlationsearch.detection_type` | ES 8 |
| `enterprise_security.annotations` | map of lists | no | `""` | frameworks: `mitre_attack`, `kill_chain_phases`, `cis20`, `nist`, `analytic_story`, any other key | `action.correlationsearch.annotations` | compact JSON |
| `advanced` | map | no | `{}` | `savedsearches.conf` settings no field owns, not under `action.` | the key itself | scalar values; booleans `1`/`0` |

The owned settings and the default deploy writes for each, from `GET saved/searches/_new` on both versions (V9): `is_scheduled 0`, `cron_schedule ""`, `dispatch.earliest_time ""`, `dispatch.latest_time ""`, `schedule_window 0`, `schedule_priority default`, `allow_skew 0`, `realtime_schedule 1`, `dispatchAs owner`, `alert_type always`, `alert_comparator ""`, `alert_threshold ""`, `alert_condition ""`, `alert.digest_mode 1`, `alert.expires 24h`, `alert.suppress 0`, `alert.suppress.period ""`, `alert.suppress.fields ""`, `alert.suppress.group_name ""`, `alert.track 0`, `alert.severity 3`, `actions ""`; on an ES tenant also `action.correlationsearch.enabled 0`, `.label ""`, `.detection_type ""`, `.annotations ""`.

### 6. Action catalog and extensions

An action is usable in a block when the catalog knows it. The catalog has three layers, read in this order; a later layer may add parameters to an earlier action but not change one.

| Layer | Where | Content |
|---|---|---|
| Core | compiled into opentide, generated from `alert_actions.conf.spec` and `GET alerts/alert_actions` of the reference version (10.6.2.5) | `email`, `webhook`, `logevent`, `lookup`, `summary_index`, `summary_metric_index`, `populate_lookup`, `rss`, `script` (deprecated by Splunk), `outputtelemetry`, `ssg_mobile_alert`, `studio_snapshot`, and the pseudo-action `triggered_alerts` |
| Enterprise Security | compiled in; usable only on ES tenants | `notable`, `risk` |
| Workspace | `splunk.toml`, `[[actions]]` | anything else: a Splunkbase add-on's action, an in-house action, a parameter a newer Splunk added to a core action |

Each catalog entry has a `name`, a `label`, `custom` (whether its parameters live under `param.`), and its parameters, each with a `type` (`string`, `int`, `bool`, `list`, `json`), a `default`, optional `allowed` values, `required`, and a `scope`: `search` parameters belong in a block and are reset to their default when left out; `server` parameters (such as `email.mailserver`) may be set in a block but are never written when absent, so the tenant's own `alert_actions.conf` keeps them.

The core and ES parameters:

| Action | Parameters (`*` required) | Source |
|---|---|---|
| `email` | `to`*, `cc`, `bcc`, `priority` (1 to 5, default 3), `subject.alert`, `message.alert`, `content_type` (`html`, `plain`), `include.results_link`, `include.search`, `include.trigger`, `include.trigger_time`, `include.view_link`, `inline`, `sendcsv`, `sendpdf`, `sendpng`; server scope: `from`, `mailserver` | `[live]` |
| `webhook` | `url`*; server scope: `user_agent` | `[live]` |
| `logevent` | `event`*, `host`, `source`, `sourcetype`, `index` | `[live]` |
| `lookup` | `filename`*, `append` | `[live]` |
| `summary_index` | `_name`, `_type`, `inline` | `[live]` |
| `script` | `filename`* | `[live]`, deprecated |
| `notable` | `rule_title`, `rule_description`, `security_domain` (`access`, `endpoint`, `network`, `threat`, `identity`, `audit`), `severity` (`informational`, `low`, `medium`, `high`, `critical`, `unknown`), `default_owner`, `default_status`, `nes_fields` (list), `drilldown_name`, `drilldown_search`, `drilldown_earliest_offset`, `drilldown_latest_offset`, `drilldown_searches` (json), `investigation_profiles` (json), `extract_artifacts` (json), `next_steps` (json), `recommended_actions` (list) | `[contentctl]`, ES docs; unverified on ES |
| `risk` | `_risk` (json: risk and threat objects), `_risk_message`, `_risk_score` (int), `verbose` (bool) | `[contentctl]`; unverified on ES |

A workspace declares an action this way; the block's `actions.soar_ticket` then takes exactly `queue`, `priority` and `assignee`, typed, with `priority` required:

```toml
[[actions]]
name = "soar_ticket"
label = "Open SOAR ticket"
custom = true                      # parameters under action.soar_ticket.param.*

[actions.params.queue]
type = "string"
default = "tier1"

[actions.params.priority]
type = "string"
allowed = ["low", "medium", "high"]
required = true

[actions.params.assignee]
type = "string"
```

Adding a parameter to a core action uses the same table with the core name (`name = "email"`, one `[actions.params.<p>]`); redefining a parameter the catalog already has is `splunk_action_redefined`.

**Import.** `opentide setup splunk --import-actions --tenant <name>` reads `GET alerts/alert_actions` (V10) and writes an `[[actions]]` table for every action the catalog does not have, with its label, `custom`, and each `param.*` as a `string` parameter with the tenant's default. The author then tightens types and `allowed` values. The command writes the workspace file and never a tenant.

**Schema.** The generated workspace schema (`opentide generate schemas`) adds each declared action under `configurations.splunk.actions` as a closed object of its parameters, so the editor completes and checks them; the committed editor schemas carry the core and ES actions. The language server reads `[[actions]]` the way it already reads Graylog and Elastic tenants.

### 7. Enterprise Security

`[[tenants]].setup.enterprise_security` keeps its name and meaning ("this tenant runs ES"), and changes role for 2.0 blocks: it decides what **validates**, never what **deploys**.

| A 2.0 block routed to a tenant | `enterprise_security = true` | `false` or unset |
|---|---|---|
| `actions.notable`, `actions.risk` | allowed | `splunk_enterprise_security_required` (error): Splunk would store the action and nothing would run it (V4) |
| `enterprise_security:` section | allowed | `splunk_enterprise_security_required` (error) |
| `name`, for a block with `enterprise_security` | must end in ` - Rule`, at most 99 characters (`splunk_es_name_invalid`, error) | not checked: the section is already refused |
| ES lint advisories (`splunk_es_no_output`, `splunk_es_name_convention`, `splunk_annotations_differ`) | run | do not run |
| saved-search name, `action.correlationsearch.*` when the block has no section | not added | not added |

A rule routed to both kinds of tenant uses a modifier to drop its ES parts on the plain one (`unset` of `actions.notable` and `enterprise_security`, conditioned on the tenant), which the dry run shows.

**Names.** 2.0 adds nothing to a name: `name` is the saved-search name, written as given, on every tenant. Enterprise Security has a naming rule of its own (E2, E3), so on an ES tenant a block with an `enterprise_security` section must carry a `name` that ends in ` - Rule` and is at most 99 characters long (`splunk_es_name_invalid`). The default for `name`, the rule's name, has no suffix, so an ES block states its name; nothing appends one. The advisory `splunk_es_name_convention` (info) suggests the form ES's editor writes, `<Security domain> - <label> - Rule`, with the domain from `actions.notable.security_domain` capitalized (`Access`, `Endpoint`, `Network`, `Threat`, `Identity`, `Audit`); its quick fix, and the completion for `enterprise_security`, write that name into the file. `enterprise_security.label`, the name ES lists, stays required. Changing `name` renames the saved search ([Deploy lifecycle](#12-deploy-lifecycle)).

An error rather than a derived suffix: deriving the name from the section's presence, or from the tenant, would again make the deployed name differ from the file. The error is fixed once, in the file, and the name stays literal.

### 8. Validation

`validate` errors fail the rule (the platform would refuse it, or would accept it and do nothing). Lint advisories are a new `opentide lint` check, `[splunk]` in `lint.toml`, each code's severity settable under `[splunk.codes]` or `"off"`, like `[queries.codes]` today.

| Code | Source | Trigger | Message gist | Failing example | Invalid fixture |
|---|---|---|---|---|---|
| `schema_validation` | opentide | a field's type, an enum value, a missing required field | generic | `trigger.mode: twice` | `splunk-2.0-bad-enum.yaml` |
| `unknown_key` | opentide | a key the model does not define | generic | `trigger.severity: 3` | `splunk-2.0-unknown-key.yaml` |
| `splunk_action_unknown` | V4 | an `actions` key no catalog layer defines | `soar_tiket` is not a Splunk action this workspace knows; declare it under `[[actions]]` | `actions: {soar_tiket: {}}` | `splunk-2.0-action-unknown.yaml` |
| `splunk_action_param_unknown` | V5 | a parameter the action does not define | `email` has no parameter `subjet` | `email: {to: a@b.c, subjet: x}` | `splunk-2.0-param-unknown.yaml` |
| `splunk_action_param_missing` | V8, catalog | a `required` parameter absent | `email` needs `to` | `email: {}` | `splunk-2.0-param-missing.yaml` |
| `splunk_action_param_invalid` | catalog | wrong type, or outside `allowed` | `soar_ticket.priority` must be low, medium or high | `priority: urgent` | `splunk-2.0-param-invalid.yaml` |
| `splunk_action_unavailable` | opentide | a routed tenant's `setup.actions` does not list the action | tenant `core` does not have `soar_ticket` | | `splunk-2.0-action-unavailable/` |
| `splunk_action_redefined` | opentide | `[[actions]]` redefines a catalog parameter | configuration error | | `splunk-2.0-redefined.toml` |
| `splunk_enterprise_security_required` | V4 | `notable`, `risk` or `enterprise_security` on a tenant without ES | tenant `core` does not run Enterprise Security | | `splunk-2.0-es-required/` |
| `splunk_es_name_invalid` | E2, E3 | an ES tenant, `enterprise_security` present, a `name` not ending in ` - Rule` or longer than 99 characters | ES supports only correlation searches named `... - Rule`, and cannot edit one over 99 characters | `name: LSASS Memory Read` | `splunk-2.0-es-name/` |
| `splunk_cron_invalid` | V8 | `schedule.cron` not five valid fields | Splunk refuses `0 0 * * * *` | `cron: "0 0 * * * *"` | `splunk-2.0-cron.yaml` |
| `splunk_time_invalid` | V8 | `earliest`, `latest`, `expires`, `throttle.period`, `realtime.window` not parsable | Splunk refuses `-5x` | `earliest: -5x` | `splunk-2.0-time.yaml` |
| `splunk_schedule_conflict` | opentide | `schedule` and `realtime` both present | a search is scheduled or real-time | | `splunk-2.0-schedule-conflict.yaml` |
| `splunk_trigger_incomplete` | V8 | a `number of` trigger without `comparator` and `threshold`; `custom` without `condition` | | `when: number of events` alone | `splunk-2.0-trigger.yaml` |
| `splunk_trigger_unused` | opentide | `comparator`, `threshold` or `condition` that `when` never reads | `condition` is only read when `when` is `custom` | | `splunk-2.0-trigger-unused.yaml` |
| `splunk_advanced_key_unknown` | V7 | an `advanced` key outside the setting catalog | Splunk refuses `alert.whatever` | | `splunk-2.0-advanced-unknown.yaml` |
| `splunk_advanced_key_owned` | contract | an `advanced` key a field owns, or under `action.` | `cron_schedule` is `schedule.cron` | `advanced: {cron_schedule: ...}` | `splunk-2.0-advanced-owned.yaml` |
| `splunk_name_collision` | opentide | two rules routed to one tenant and app with the same saved-search name | the second would overwrite the first | | `splunk-2.0-collision/` |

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
| `splunk_es_name_convention` | info | an ES tenant, `enterprise_security` present, a `name` not of the form `<Security domain> - <label> - Rule` that ES's editor writes (E3); the quick fix writes it |
| `splunk_annotations_differ` | info | `annotations.mitre_attack` differs from the rule's resolved techniques; the quick fix writes them |
| `splunk_tenant_setting_ignored` | warning | a 2.0 rule routed to a tenant whose setup sets a 1.0-only key ([Tenant setup](#11-tenant-setup)) |
| `splunk_tenant_default_differs` | warning (`doctor --live`) | the tenant's `_new` defaults differ from the codified ones for an owned setting (a site `[default]` stanza): deploy still writes the codified value |
| `splunk_action_not_installed` | warning (`validate --live`) | an action the block uses is absent from the tenant's `alerts/alert_actions` |

### 9. Derived fields

The complete list of values deploy computes:

| Value | Derived from | Rule |
|---|---|---|
| Saved-search name | `name`, else the rule `name` | trimmed; nothing appended |
| `description` | `description`, else the rule `description` | then a blank line and `opentide rule <uuid>`; the identity used for renames and retirement, as in 1.0 |
| `disabled` | the block status's strategy | `1` for `DISABLEMENT`, else `0` |
| `is_scheduled`, `alert.suppress`, `alert.track`, `action.correlationsearch.enabled` | presence of `schedule` or `realtime`, `throttle`, `triggered_alerts`, `enterprise_security` | Splunk Web's switches (V11) |
| `realtime` settings | `realtime.window` | as Splunk Web writes them (V11) |
| `actions` | the keys of `actions` | in order, minus `triggered_alerts` |

Not derived any more, each a 1.0 behaviour: the ` - Rule` suffix (an ES block writes its whole name, [Enterprise Security](#7-enterprise-security)), `alert.severity` from `response.alert_severity`, the notable's title, description and severity from the rule, `_risk_score = 0`, ATT&CK annotations from the rule's techniques, the cron's minute from the clock or a hash, the lookback's skew and offset, actions from `default_actions`, and `alert.managedBy`. Each has an explicit field, and an authoring aid writes it ([Scheduling and authoring aids](#14-scheduling-and-authoring-aids)).

### 10. Request

The mapping, field by field, is the [Block fields](#5-block-fields) table. Deploy sends `name` only on create; the update is the same body without it. The complete block's create request on an ES tenant, equal to `fixtures/platforms/splunk-2.0/rule-splunk-2.0-complete.create.api.json`:

```json
{
  "method": "POST",
  "url": "https://<tenant:url>:<tenant:port>/servicesNS/nobody/<tenant:app>/saved/searches",
  "body": {
    "name": "Endpoint - LSASS Memory Read - Rule",
    "search": "| tstats summariesonly=true count min(_time) as firstTime max(_time) as lastTime\n    from datamodel=Endpoint.Processes\n    where Processes.process_name!=\"MsMpEng.exe\"\n    by Processes.dest Processes.user Processes.process_name\n| rename Processes.* as *",
    "description": "LSASS memory read by a process that is not a known security tool.\n\nopentide rule 00000000-0000-4000-8003-000000000026",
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
    "action.correlationsearch.annotations": "{\"mitre_attack\":[\"T1003.001\"],\"kill_chain_phases\":[\"Exploitation\"],\"cis20\":[\"CIS 10\"],\"nist\":[\"DE.CM\"]}",
    "action.notable.param.rule_title": "LSASS read on $dest$ by $process_name$",
    "action.notable.param.rule_description": "$process_name$ read LSASS memory on $dest$ as $user$.",
    "action.notable.param.security_domain": "endpoint",
    "action.notable.param.severity": "high",
    "action.notable.param.default_owner": "soc-tier1",
    "action.notable.param.default_status": "1",
    "action.notable.param.nes_fields": "dest,user",
    "action.notable.param.drilldown_name": "Process activity on $dest$",
    "action.notable.param.drilldown_search": "| from datamodel:Endpoint.Processes | search dest=\"$dest$\"",
    "action.notable.param.drilldown_earliest_offset": "$info_min_time$",
    "action.notable.param.drilldown_latest_offset": "$info_max_time$",
    "action.notable.param.drilldown_searches": "[{\"name\":\"Process activity on $dest$\",\"search\":\"| from datamodel:Endpoint.Processes | search dest=\\\"$dest$\\\"\",\"earliest_offset\":\"$info_min_time$\",\"latest_offset\":\"$info_max_time$\"}]",
    "action.notable.param.investigation_profiles": "{\"profile://lateral_movement\":{}}",
    "action.notable.param.extract_artifacts": "{\"asset\":[\"dest\"],\"identity\":[\"user\"]}",
    "action.notable.param.next_steps": "{\"version\":1,\"data\":\"Isolate $dest$ if the process is not approved.\"}",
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
    "description": "Smallest Splunk 2.0 block: an unscheduled saved search.\n\nopentide rule 00000000-0000-4000-8003-000000000027",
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
actions = ["email", "webhook", "notable", "risk", "soar_ticket"]   # optional; see the table below

[[actions]]
name = "soar_ticket"
label = "Open SOAR ticket"
custom = true
[actions.params.queue]
type = "string"
default = "tier1"
[actions.params.priority]
type = "string"
allowed = ["low", "medium", "high"]
required = true
[actions.params.assignee]
type = "string"
```

| Setup key | 1.0 | 2.0 | Notes |
|---|---|---|---|
| `ssl`, `url`, `port`, `app`, `token` | read | read | unchanged |
| `enterprise_security` | changes deploy | changes validation only | [Enterprise Security](#7-enterprise-security) |
| `actions` | none | read | new, optional, validation only: the actions installed on the tenant. Unset: every core action, the ES actions when `enterprise_security` is true, and every `[[actions]]` entry |
| `correlation_searches` | modelled, read nowhere | not read | already dead in 1.2.0 |
| `allow_skew`, `schedule_offset`, `frequency_scheduling` | change deploy | not read | `splunk_tenant_setting_ignored` |
| `actions_enabled`, `default_actions` | change deploy | not read | `splunk_tenant_setting_ignored` |

The tenant check is unchanged (`opentide doctor --live`: `server/info` with the token); it adds `splunk_tenant_default_differs` and lists the tenant's actions the catalog lacks.

### 12. Deploy lifecycle

A 2.0 rule is deployed with one call per tenant, in the same order and with the same retries as 1.0 (the connector's standard retry policy on 429, 5xx and transport errors).

| Status strategy | Saved search absent | Saved search present (found by name) | Renamed rule (marker on another saved search) |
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
  D->>S: GET saved/searches/{name}
  alt 404
    D->>S: POST saved/searches (name + every setting)
  else every sent value already held
    D-->>D: unchanged, nothing sent
  else
    D->>S: POST saved/searches/{name} (every setting)
  end
  D->>S: GET saved/searches?search=description="*opentide rule {uuid}*"
  D->>S: DELETE each other saved search marked with the rule
```

- **Unchanged.** Because 2.0 sends the whole owned state, comparing it with the read-back (`SavedSearch::holds`, as today) is exact: a saved search reported unchanged is the block. This is also what drift ([RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)) reads.
- **Parameters of a removed action** stay stored, inert, since `actions` no longer lists the action (V6); there is no REST call to delete one key.
- **Failure.** A 400 fails that rule on that tenant with Splunk's message; the run goes on.
- **Plan and dry run.** The plan rows are unchanged. The dry run's `payloads` show, per tenant, the one request each rule sends, after modifiers, with every owned setting: what the reviewer reads is what Splunk stores.
- **`--json`.** `payloads.splunk[].api_request` holds that one request (1.0 shows three); `bodies` per tenant as today.
- **`--prune`.** Unchanged: a deleted rule's saved search is found by its identity line and deleted on a `RELEASE` run.

### 13. Query validation

Unchanged from 1.0: offline, the SPL engine checks `query` (and, new, `trigger.condition` and `drilldown_search`); `validate query --live` sends it to `search/parser`; `opentide query` runs SPL. The SPL analysis also feeds `splunk_throttle_field_not_output` and `splunk_token_field_not_output` when the query's output fields are known (a final `table`, `stats ... by`, `tstats ... by` or `fields`).

### 14. Scheduling and authoring aids

1.0 made scheduling easy by computing it at deploy. 2.0 keeps the help and moves it to the moment of writing, where its result is visible and reviewed:

- **Schedule presets.** The language server's completions for `schedule` insert a whole, literal schedule: "every hour" inserts `cron: "<m> * * * *"`, `earliest: -65m@m`, `latest: -5m@m`; also every 5, 10, 15 and 30 minutes, every 4 hours and daily. `<m>` is the rule's own minute: the FNV-1a hash of its UUID that 1.0's `random` mode uses (`rule_minute_and_hour`, proved in Verus), so a fleet still spreads over the hour.
- **`opentide splunk schedule spread [--tenant <name>] [--write]`** rewrites the cron minute of rules that share a hot minute, moving the fewest rules, and prints the diff; `--write` edits the files.
- **ES name.** Completing `enterprise_security` inserts `label` and a literal `name: "<Domain> - <label> - Rule"`, the form ES's editor writes (E3).
- **Quick fixes** for `splunk_es_name_convention`, `splunk_all_time`, `splunk_coverage_gap`, `splunk_latest_now` and `splunk_annotations_differ` write the suggested values.
- **Modifiers** remain for per-tenant differences, with their result in the dry run.

### 15. Fixtures

| Fixture | Proves |
|---|---|
| `fixtures/platforms/splunk-2.0-complete.yaml` | every key; equals [Complete block](#3-complete-block) |
| `fixtures/platforms/splunk-2.0-minimal.yaml` | the smallest valid block |
| `fixtures/platforms/splunk-2.0/tenant.toml` | the tenant and `[[actions]]` of [Tenant setup](#11-tenant-setup) |
| `fixtures/platforms/splunk-2.0/rule-splunk-2.0-complete.{create,update,disable,delete}.api.json` | the four calls for the complete block; `create` equals [Request](#10-request) |
| `fixtures/platforms/splunk-2.0/rule-splunk-2.0-minimal.{create,update}.api.json` | every default written |
| `fixtures/invalid/splunk-2.0-*.yaml` | one per error code of [Validation](#8-validation), the code on the first line |

Tests: `scripts/test_platform_splunk.py` (new) checks that the RFC's blocks equal the fixtures, that each golden equals the reference mapping of its fixture, and that each invalid fixture fails with its code; opentide's `payload_corpus` and CLI snapshots compare its compiler with the goldens.

### 16. Engineering plan

| Work package | Repository | Content |
|---|---|---|
| WP1 Two live revisions | opentide | `REVISIONS` and `PLATFORM_CONFIG_MODELS` keyed by `(platform, revision)`; `RuleConfigurations.splunk` becomes a union chosen by `schema`; templates, editor schemas, `fields.json` and Python models per revision (`SplunkConfigV2_0`); modifiers checked against the block's revision |
| WP2 Model and checks | opentide | `SplunkConfigV2_0`; the catalog (generated from the reference version's spec files by `cargo xtask codegen`); `[[actions]]` and `setup.actions` in `SplunkConfiguration`; the `splunk_*` validate codes and explain pages |
| WP3 Compiler and connector | opentide | `compile_v2` beside today's; one request per deploy; the connector stops re-deriving the name; drift read-back |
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
- **The catalog follows Splunk.** New parameters in a Splunk release are unknown until opentide regenerates the catalog; `[[actions]]` covers the gap meanwhile. ES's parameters are unverified until tested on an ES tenant.
- **Stale action parameters** stay stored (inert) after an action is removed, since REST cannot delete a key.

## Alternatives

| Alternative | Why not |
|---|---|
| Fix 1.0 in place (remove the knobs) | Breaks every 1.0 rule's deployment silently: the same YAML would deploy differently. The user requirement is no break before a formal deprecation. |
| A flat block of raw `savedsearches.conf` keys | Truly what you see, but not what Splunk Web shows and not readable: 400 keys, REST and conf spellings differ (V7), and nothing to validate against. `advanced` keeps this as the escape hatch. |
| Keep tenant-side scheduling helpers as opt-in tenant settings | Same YAML, different saved searches per tenant, invisible in review: the problem this RFC solves. Help at writing time gives the same result, visibly. |
| Infer actions from the tenant at deploy | Deploy would depend on tenant state, and validation could not run offline. Import into `[[actions]]` once gives the same knowledge, versioned. |
| Use deployment state for identity instead of the description line | Splunk names are already unique per app; the identity line works without state and is what 1.0 deploys rely on. Revisit with [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md) (unresolved 2). |
| Send `""` to reset a setting | Splunk refuses or mis-stores it (V3). |

## Unresolved questions

1. **The identifier.** `platform::splunk::2.0` against the legacy flat `splunk::2.0` of the 1.0 spec. Position: keep `platform::splunk::2.0`; the spec says only the full form selects 2.0, and the errata to 1.0 retire the legacy names, which 1.2.0 already refuses.
2. **Identity line or state.** Position: keep the description line, which needs no state shard; reconsider when drift ([RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)) lands.
3. **ES 8 finding-based detections.** The `detection_type` value and any other keys a finding-based detection needs. Position: `ebd` only; `fbd` content uses `advanced` until confirmed on ES 8.
4. **JSON shapes** of `investigation_profiles`, `extract_artifacts` and `next_steps`. Position: typed `json`, any shape, until confirmed.
5. **`alert.severity = 6`**, valid for Splunk and unnamed in Splunk Web. Position: not offered; add `fatal` if someone needs it.
6. **ACLs.** Splunk Web's Permissions (sharing, read and write roles) are a separate endpoint (`.../acl`). Position: out of this RFC; the saved search keeps the app's sharing, as in 1.0.
7. **Catalog version.** Generated from 10.6.2.5; a 9.x tenant has fewer email parameters (no `oauth_*`). Position: the catalog marks each parameter's minimum version, and `doctor --live` reports the tenant's version.
8. **ES and a name without ` - Rule`.** ES documents that it supports only suffixed names (E2); whether it then hides such a correlation search from Content Management, refuses to edit it, or still runs its notable and risk actions is not confirmed. Position: `splunk_es_name_invalid` stays an error until an ES 8 run shows a softer outcome.

## Test plan

The research ran on a laptop-sized container and is reproducible end to end ([Appendix B](#appendix-b-reproducing-the-research)):

1. Start Splunk 10.6.2.5 (tarball, `splunk start --accept-license`) and 9.4.18 (`docker run splunk/splunk:9.4`, port 8089 mapped elsewhere).
2. Install the two lab apps: `opentide_lab_actions` (a custom action `soar_ticket` with three parameters) and `es_stub` (`notable` and `risk` declared as ES declares them). Restart.
3. Run `scripts/splunk_lab/experiments.py` (V1 to V10) and `verify.py` (V13) against each instance; every check must print `ok` and every step `mismatches=[]`.
4. For unresolved 3 and 4, and to verify the ES rows: on a Splunk with ES 8, deploy the complete block, open it in ES Content Management, and confirm that every field shows where expected; then trigger it and confirm a finding with the drilldown, risk objects and annotations. Deploy it again renamed without ` - Rule`, and record what Content Management and Incident Review show (unresolved 8).
5. After implementation: CLI snapshots of `deploy --dry-run --json` for both fixtures, `payload_corpus` against the goldens, and the nightly `live` job against a Splunk container.

## References

- Splunk Enterprise 10.6.2.5 and 9.4.18: `savedsearches.conf.spec`, `alert_actions.conf.spec`, the REST endpoints `saved/searches`, `saved/searches/_new`, `alerts/alert_actions` (tested live)
- [splunk/contentctl](https://github.com/splunk/contentctl), `contentctl/output/templates/savedsearches_detections.j2`, `contentctl/objects/constants.py`
- Splunk Enterprise Security: [Upgrade correlation searches](https://help.splunk.com/en/splunk-enterprise-security-7/administer/7.3/correlation-searches/upgrade-correlation-searches-in-splunk-enterprise-security) (7.3), [Create finding-based detections](https://help.splunk.com/en/splunk-enterprise-security-8/administer/8.4/detections/create-finding-based-detections-in-splunk-enterprise-security) (8.4)
- [specs/platforms/splunk-1.0.md](https://github.com/opentidehq/specifications/blob/main/specs/platforms/splunk-1.0.md), [specs/versioning.md](https://github.com/opentidehq/specifications/blob/main/specs/versioning.md), [specs/deployment.md](https://github.com/opentidehq/specifications/blob/main/specs/deployment.md)
- opentide 1.2.0: `crates/opentide-compile/src/splunk.rs`, `crates/opentide-connectors/src/splunk.rs`, `crates/opentide-schema/src/objects/platform/splunk.rs`
- [RFC 0010](https://github.com/opentidehq/specifications/blob/main/rfcs/0010-deployment-external-ids.md), [RFC 0017](https://github.com/opentidehq/specifications/blob/main/rfcs/0017-graylog-platform.md), [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)

## Appendix A: Splunk 1.0 spec and code divergences

The errata to `splunk-1.0.md` correct the spec to opentide 1.2.0's behaviour; no 1.0 behaviour changes.

| # | Spec says | opentide 1.2.0 does |
|---|---|---|
| 1 | `response.responders` is sent as `alert.managedBy` | always sends `alert.managedBy` empty (deliberate) |
| 2 | `correlation_search` unset follows the tenant's `correlation_searches`, else true | follows `enterprise_security`; `correlation_searches` is read nowhere |
| 3 | legacy `splunk::2.x` keys (`search`, `cron_schedule`, flat `throttling`, `notable`, ...) MUST be accepted | refuses them as unknown keys (documented as intended) |
| 4 | unknown keys inside `scheduling` are dropped | refuses them |
| 5 | (index) legacy identifiers `splunk::2.0`, `splunk::3.0` MUST be accepted | refuses any `schema` other than `platform::splunk::1.0` |
| 6 | `advanced` is marked deprecated in the schema | hidden from templates only |
| 7 | a `frequency` outside its expected range converts with a warning | converts silently |
| 8 | modifiers overlay `savedsearches.conf` keys after compile | modifiers edit block fields before compile |
| 9 | (absent) | `actions.allowed` exists |
| 10 | (absent) | an action is "triggered" when any key *contains* `action.<name>`, so `risk_custom` would trigger `risk` |
| 11 | `alert.severity` Informational 2 to Critical 6 | as the spec; Splunk Web shows each one level higher (V12) |

## Appendix B: reproducing the research

On opentidehq/opentide, branch `claude/compassionate-goldberg-7k09ev`:

- `scripts/splunk_lab/experiments.py <base-url> [--container <name>]`: V1 to V10 as checks, each printing `ok` or `DIFFERS` against this RFC
- `scripts/splunk_lab/mapping.py`: the reference mapping of this RFC (block to request) and its action catalog
- `scripts/splunk_lab/verify.py <base-url> [--container <name>]`: V13, the create, update, strip, disable and delete round trip, diffing every sent setting with the read-back after each step
- `scripts/splunk_lab/splunk_rest.py`: the lab client (TLS verification off: lab only)
- `docs/internal/splunk-2.0/apps/`: the two lab apps, `opentide_lab_actions` and `es_stub`
- `docs/internal/splunk-2.0/fixtures/` and `goldens/`: the fixtures and request goldens of [Fixtures](#15-fixtures)
- `docs/internal/splunk-2.0/v1-dry-run.json`: the 1.0 dry run of [Motivation](#the-10-block-deploys-something-other-than-what-it-says)

V11 and V12 are read from Splunk Web's bundle (`search.js`: `transposeToSavedsearch`, and the `alert.severity` list), V14 from `savedsearches.conf.spec`.
