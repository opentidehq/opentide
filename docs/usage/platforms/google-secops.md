---
title: Google Security Operations
description: Connect a Google SecOps instance, write a YARA-L rule and see what opentide checks and deploys.
---

# Google Security Operations

A `google_secops` block becomes a custom detection rule on your Google SecOps instance. You write the YARA-L 2.0 sections, and opentide assembles them into one rule with its `meta` section filled in.

| At a glance | Google SecOps |
|-------------|---------------|
| `--platform` id | `google_secops` |
| Query language | YARA-L 2.0 |
| Offline check | yes (YARA-L) |
| Live check (`--live`) | yes (`verifyRuleText`) |
| `opentide query` | yes (`udmSearch`); `--rule` is not supported |
| Backtest | available (native) |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --google-secops --yes
```

This writes `.opentide/configurations/platforms/google_secops.toml` with a commented example. A tenant is one SecOps instance; fill in yours:

```toml title=".opentide/configurations/platforms/google_secops.toml"
[platform]
enabled = true

[[tenants]]
name = "secops-eu"
strategies = ["PREVIEW", "RELEASE"]

[tenants.setup]
project = "acme-secops"
location = "eu"
instance = "3f0ac524-5ae1-4bfd-b86d-53afc953e7e6"
credentials = "$GOOGLE_SECOPS_CREDENTIALS"
```

| Key | What to set |
|-----|-------------|
| `project` | The Google Cloud project bound to the instance, id or number |
| `location` | The instance's region: `us`, `eu`, `europe`, or a Google Cloud region such as `europe-west2` |
| `instance` | The SecOps customer id, a UUID |
| `credentials` | A `$NAME` variable holding a service-account key (JSON) or the path to one |
| `endpoint` | Optional. Default: `https://<location>-chronicle.googleapis.com` |
| `data_access_scope` | Optional. A Data RBAC scope, by id or full resource name. Without it, rules are global. A change applies to every rule |
| `deletion` | Optional. `archive` (default) or `delete` |

Without `credentials`, opentide uses Application Default Credentials: workload identity, or `gcloud auth application-default login`. A literal `credentials` value, an unknown key or another `deletion` value makes the configuration fail to load.

The account needs these permissions on the instance:

- `chronicle.rules.verifyRuleText`, `create`, `get`, `list`, `update` and `delete`
- `chronicle.ruleDeployments.get` and `update`
- `chronicle.events.udmSearch`, for `opentide query`

## Write a rule

```yaml title="objects/rules/office-encoded-powershell.yaml"
configurations:
  google_secops:
    schema: platform::google_secops::1.0
    status: STAGING
    events: |
      $e.metadata.event_type = "PROCESS_LAUNCH"
      $e.principal.process.file.full_path = /\\(winword|excel|powerpnt)\.exe$/ nocase
      $e.target.process.file.full_path = /\\powershell\.exe$/ nocase
      $e.target.process.command_line = /\s-e(nc|ncodedcommand)?\s/ nocase
    outcome: |
      $risk_score = 70
      $host = $e.principal.hostname
    condition: |
      $e
```

Write `condition` as a block (`condition: |`). On one line, YAML reads a condition such as `#fail >= 10` as a comment, and the rule fails with `yaral_section_empty`.

There is no `query` key: the rule is written section by section.

| Key | What it sets |
|-----|--------------|
| `events`, `condition` | Required. The sections of the same name |
| `match` | Required with two or more event variables: `group_by`, `window` and `type` |
| `outcome` | Set `$risk_score` here. Without it, Google gives every detection its default score |
| `options` | `allow_zero_values`, `suppression_window` |
| `severity`, `priority` | `Info` to `Critical`. Default severity comes from `response.alert_severity`, else `Medium` |
| `alerting` | Whether detections raise alerts. Default: `false` for `PREVIEW`, `true` for `RELEASE` and `UNIVERSAL` |
| `run_frequency` | `LIVE`, `LIVE_CUSTOMIZABLE`, `HOURLY_CUSTOMIZABLE` or `DAILY`. Left out, a rule keeps its frequency; a new one gets Google's default |
| `meta` | Extra `meta` entries |

The [Google SecOps specification](/docs/specifications/specs/platforms/google-secops-1.0/) lists every key, including `setup`, `export` and `schedule`.

<details>
<summary>How the rule name and the meta section are built</summary>

The rule name is the block's `name`. Without one, it is the opentide rule name in lower case, with other characters replaced by `_`. A name that starts with a digit or is a YARA-L keyword gets the prefix `r_`.

The `meta` section holds `author`, `description`, `severity`, `priority`, `technique`, `opentide_uuid` and `opentide_version`, then your `meta` entries. Yours cannot reuse those keys.

In a composite rule, match another rule by `detection.detection.rule_name`. Its `ru_…` id differs on each tenant.

</details>

## What opentide checks

### Offline

`opentide validate` checks the sections together, as the one rule deploy sends. A YARA-L finding (`yaral_*`) points at the section and line. `opentide validate query --file` also checks a `.yaral` or `.yl2` file.

| Code | What is wrong |
|------|---------------|
| `google_secops_rule_name` | `name` is not an identifier, or is a keyword |
| `google_secops_name_duplicate` | Two enabled blocks resolve to one rule name, ignoring case |
| `google_secops_severity` | `severity` or `priority` is not one of the five levels |
| `google_secops_run_frequency` | Unknown value. The old `HOURLY` is refused |
| `google_secops_schedule` | `schedule` without a `*_CUSTOMIZABLE` frequency, or a bad duration |
| `google_secops_meta_key` | A `meta` key is reserved or not an identifier |

These are warnings:

- `google_secops_risk_score_missing`: `outcome` sets no `$risk_score`.
- `google_secops_rule_id_literal`: the rule compares a rule id with a literal `ru_…` value.
- `google_secops_live_frequency_unavailable`: `run_frequency: LIVE` with two or more event variables. Use `LIVE_CUSTOMIZABLE`.

### On your tenant

```bash
opentide validate query --platform google_secops --live
```

Google compiles each rule with `verifyRuleText` and creates nothing. Unlike the offline check, it resolves your reference lists and data tables.

An error is `google_secops_compile_error` and a warning `google_secops_compile_warning`. A `run_frequency` Google does not allow for this rule is `google_secops_run_frequency_not_allowed`.

## Deploy

| Status strategy | On the tenant |
|-----------------|---------------|
| `PREVIEW` | Enabled, not alerting: it records detections and raises no alert |
| `RELEASE`, `UNIVERSAL` | Enabled and alerting |
| `DISABLEMENT` | Disabled |
| `DELETION` | Archived, or deleted (see below) |

- **Verified first.** A rule that does not compile is not created or updated (`google_secops_verify_failed`). Under `DISABLEMENT` it is still disabled.
- **Unchanged text stays.** Each text change is a new rule revision. Google re-initialises it for about an hour and counts its detections afresh.
- **Deletion.** `archive` disables and archives the rule; deploying it again unarchives it. `delete` removes it, or archives it with `google_secops_delete_refused` when Google refuses. opentide never deletes detections.
- **Rule ids.** Commit the [deployment state](../concepts/deployment-state.md). A rule with no id is found by its `opentide_uuid` meta before anything is created.
- **What opentide leaves alone.** Curated rules, rule exclusions, reference lists, data tables and retrohunts.
- **Preview.** `opentide deploy --dry-run` shows the assembled rule.

### Drift

In [`opentide drift`](../../cli/drift.md), a deleted rule that is only archived reads `in_sync`. `run_frequency` is compared only when the block sets it.

## Backtest

The backtest is native: Google's test rule replays your rule and stores nothing. It counts detections only when `alerting` is on. See [the limits of each platform](../concepts/alert-budgets.md#platforms).

## Good to know

<details>
<summary>Errors, retries and warnings</summary>

| Code | What happened, and what to do |
|------|-------------------------------|
| `google_secops_tenant_unauthorized` | No token, or a `401` or `403`. The tenant stops |
| `google_secops_rule_duplicated` | Several rules carry this rule's `opentide_uuid`. Nothing is written |
| `google_secops_rule_lookup_failed` | The instance's rules could not be listed. Nothing is created |
| `google_secops_create_unconfirmed` | A create got no answer or a `5xx`. It is not resent; the next run finds the rule |
| `google_secops_rule_conflict` | The rule changed during the deploy. Run it again |
| `google_secops_rule_recreated` | The recorded rule was gone, so deploy created it again |
| `google_secops_deployment_failed` | The rule exists but its run state was not set. The next deploy repairs it |
| `google_secops_rule_execution_limited` | Warning: Google limited or paused the rule |
| `google_secops_rule_compilation_failed` | Warning: the deployed rule no longer compiles on Google's side |

On a rate limit, opentide waits as long as Google asks (at most 300 seconds) and resends three times. `opentide query` returns at most 10,000 rows and warns when a result is cut.

</details>

<details>
<summary>Exclusions on Google SecOps</summary>

An exclusion's `field` starts with an event variable of `events`, such as `$e.principal.hostname`. Put `any` before a repeated field. One entry reads one variable, and `is: 0` and `is: false` are refused. See [what each platform compiles](../concepts/exclusions.md#what-each-platform-compiles).

</details>

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [Alert budgets and backtesting](../concepts/alert-budgets.md)
- [Google SecOps specification](/docs/specifications/specs/platforms/google-secops-1.0/)
