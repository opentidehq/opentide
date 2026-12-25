---
title: opentide drift
description: Find rules on your tenants that no longer match your repository, and put them back in step.
---

# opentide drift

Someone edits, disables or deletes a rule in a console, and your repository no longer tells the truth. `drift` finds those rules without writing to any tenant. [`drift fix`](#opentide-drift-fix) repairs them.

```bash
opentide drift
opentide drift --platform sentinel --tenant prod
opentide drift --format markdown --output opentide-reports/drift.md
```

A rule is **in sync** when the next [`opentide deploy`](./deploy.md) would send it nothing. Drift builds what a `RELEASE` and `PREVIEW` deploy would send, reads the rule back from the tenant, and compares.

## Read the results

Each rule gets one state on each tenant it deploys to.

| State | What it means | Drift |
|-------|---------------|:-----:|
| `in_sync` | The tenant holds what the next deploy would send | |
| `inflight` | The tenant holds [an open pull request's version](#open-pull-requests-inflight-shards) | |
| `drifted` | A field differs, such as a console edit or a failed deploy | ✅ |
| `missing` | The rule should be there but is not | ✅ |
| `lingering` | The rule is `REMOVED` but the tenant still holds it | ✅ |
| `not_deployed` | No id is recorded, so it never deployed or the state was lost | ✅ |
| `unreadable` | The tenant refused this read, or answered something unexpected | |
| `not_reached` | The tenant could not be read at all, such as bad credentials or a network failure | |
| `unsupported` | The platform has no read-back. It is never reported as in sync | |

`not_deployed` applies to platforms whose tenant assigns the rule id. After a `not_reached`, no more requests go to that tenant.

### What a drifted field looks like

A drifted rule lists each field that differs: its path, `changed`, `missing` or `added`, and both values. `added` means the tenant holds a field the repository does not send.

These differences are not listed:

- Fields the platform writes itself, such as ids, timestamps and versions.
- Defaults the platform fills in, lists it sorts, and durations written another way (`PT1H` and `01H00M00S`).
- Values that a dry run cannot know without the tenant.

If the next deploy would still write the rule, it stays `drifted`, with the note `no_field_identified`.

<details><summary>How field paths are written</summary>

Keys are joined by `.` and list positions are `[n]`. A `.`, `[`, `]`, `*` or `\` inside a key is preceded by `\`, so each path reads back one way.

</details>

### What a report never prints

Reports often become issues, which everyone with access to the repository can read.

- Secret fields show only `<redacted>`: Elastic action parameters, a Datadog rule's `message`, and every Splunk `action.*` setting.
- Tenant identifiers, such as subscription, workspace, site, address and key, are masked in values and paths.
- Values are cut at 240 characters.
- A `reason` never holds the vendor's response or a URL: only the error class, HTTP status and a fixed message.

## Choose what to compare

| Option | What it does |
|--------|--------------|
| `--platform <id>` | Only this platform. Repeatable. Default: every enabled platform |
| `--tenant <name>` | Only this tenant. Repeatable. An unknown name exits `2` |
| `--strategy <name>` | Only tenants that accept `PREVIEW` or `RELEASE` (`all` is both). Repeatable |
| `--kind <kind>` | Only this kind of object. Repeatable |
| `--format <name>` | `text` (default), `markdown` or `json` |
| `--output <file>` | Write the `markdown` or `json` report to a file |
| `--allow-drift` | Report drift but exit `0`, if everything was compared |

The kinds are `rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name` and `splunk_search_macro`. The [global options](./global-options.md) `--repo` and `--proxy` also apply.

The nightly CI job passes `--strategy RELEASE` by default, so a staging tenant with a pull request preview is not read as drift.

## Platforms

| Platform | What drift reads back | Note |
|----------|-----------------------|---------------------------|
| [`sentinel`](../usage/platforms/sentinel.md) | The analytics rule | tested on synthetic data |
| [`microsoft_defender`](../usage/platforms/microsoft-defender.md) | The custom detection | |
| [`splunk`](../usage/platforms/splunk.md) | The saved search and search macros | |
| [`elastic`](../usage/platforms/elastic.md) | The detection rule | |
| [`datadog`](../usage/platforms/datadog.md) | The security monitoring rule | tested on synthetic data |
| [`sentinel_one`](../usage/platforms/sentinel-one.md) | The cloud detection rule | not yet qualified |
| [`crowdstrike`](../usage/platforms/crowdstrike.md) | The correlation rule | not yet qualified |
| [`harfanglab`](../usage/platforms/harfanglab.md) | The Sigma rule or YARA file | not yet qualified |
| [`carbon_black_cloud`](../usage/platforms/carbon-black-cloud.md) | The watchlist report | not yet qualified |
| [`sysdig`](../usage/platforms/sysdig.md) | The rule and its policies | not yet qualified |
| [`bitdefender`](../usage/platforms/bitdefender.md) | The custom rule list | not yet qualified |
| [`graylog`](../usage/platforms/graylog.md) | The event definition | not yet qualified |
| [`exabeam`](../usage/platforms/exabeam.md) | The correlation rule | not yet qualified |
| [`google_secops`](../usage/platforms/google-secops.md) | The rule and its deployment | not yet qualified |

Where there is a note, no recorded tenant answer backs the read-back yet, so treat its results with care. Each platform page has the details.

## Exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Everything compared is in sync or `inflight` |
| `0` | `skipped` | | Nothing could be compared. This is not "in sync" |
| `1` | `issues` | `drift_found` | Something drifted, is missing, lingers or was not deployed |
| `1` | `failed` | `drift_incomplete` | No drift, but something could not be read or compiled |
| `2` | `failed` | `usage_*` | A usage error |
| `2` | `failed` | `drift_policy_invalid` | The [drift policy](#the-drift-policy) does not read |
| `2` | `failed` | the cause's code | The comparison could not run or the report could not be written |

Exit `1` always means a finished comparison with a report. Anything else that broke the run exits `2`.

With `--allow-drift`, `drift_found` exits `0` with `status: issues`. A tenant that could not be read still exits `1` with `drift_incomplete`.

<details><summary>A rule that does not compile</summary>

The rule is `unreadable` on each of its tenants, with `reason` `rule not compiled (<code>)`. Other rules are still compared, and the run exits `1`.

Run [`opentide validate`](./validate.md) to see why. If no finding can report it (no tenant, or left out by `--tenant` or `--kind`), the run exits `2`.

</details>

## Exclusions

Drift expects the [exclusions](../usage/concepts/exclusions.md) that apply on the day of the run (UTC). If one ended since the last deploy, the tenant still holds it, so the rule is `drifted`.

It carries the note `exclusion_expired` when the [record of applied exclusions](./exclusions.md) shows it. The nightly `opentide exclusions hygiene` or `drift fix --to tenant` removes it.

A query that may hold a compiled exclusion cannot be written back to the repository (`not_expressible`).

## Open pull requests (inflight shards)

A staging job deploys each pull request with `--strategy PREVIEW`. [`generate inflight`](./generate.md#generate-inflight) then saves that version under `.opentide/inflight/`, in a file called a shard.

A tenant that accepts only `PREVIEW` holds the pull request's version. Drift compares it with both:

| The tenant holds | State |
|------------------|-------|
| The committed version | `in_sync` |
| Only the shard's version | `inflight`, with the pull request's `number`, `url` and `written_at` |
| Neither | `drifted`, with the differences from both versions |

Tenants that accept `RELEASE` never read shards, and nor do rules with a `UNIVERSAL` status. Drift only reads shards.

<details><summary>Stale shards, new rules and inflight records</summary>

- A shard older than `inflight_max_age` days (default 14), or with an unreadable `written_at`, is ignored. The finding has the note `stale_inflight`.
- A pull request closed without merging leaves its shard until `opentide generate inflight prune` removes it.
- A rule that exists only in a shard is `inflight` if the tenant holds it, and no finding otherwise.
- A shard applies when its `metadata.version` is higher than the committed one, or equal in a wrapped shard.
- The [inflight id record](./deploy-state.md#pull-request-runs-the-inflight-id-record) also counts as state on `PREVIEW`-only tenants. An unreadable record makes the rule `unreadable` there.
- The same holds for `.opentide/inflight/sysdig-falco/<tenant>.json` and `splunk-macros/<tenant>.json`. A finding not in sync carries `inflight_record_staged`.

</details>

## The drift policy

`.opentide/configurations/drift.toml` says which side wins when something differs. The sides are `tenant`, `repository` or `report` (fix nothing). You set it by kind, platform, tenant or field.

Each difference shows the `direction` the policy gives it, and `drift fix` follows it. A faulty file stops the run before any tenant is read (`drift_policy_invalid`, exit `2`), naming the line. See [the drift policy keys](../usage/configuration.md#the-drift-policy).

## opentide drift fix

`drift fix` runs the same comparison, then resolves each finding. Without `--yes` it is a dry run that writes nothing.

```bash
# Print the plan
opentide drift fix --to tenant --platform sysdig
# Do it
opentide drift fix --to tenant --platform sysdig --yes
```

| Option | What it does |
|--------|--------------|
| `--to <side>` | `tenant`, `repository` or `report`, for every finding. Overrides the policy |
| `--only <side>` | Resolve only findings going `tenant` or `repository`. Others are `excluded` |
| `--delete` | Allow removing a rule's block from the repository |
| `--yes` | Write. Without it, only the plan is printed |

The options of `drift` also work, after `fix`. Putting them before `fix`, or passing `--allow-drift`, is a usage error. `--only` with `--to report` is too.

### Choose a direction

| Direction | What is true | What `fix` does |
|-----------|--------------|-----------------|
| `tenant` | The repository | Redeploys the drifted objects to the tenant |
| `repository` | The tenant | Edits your files to match the tenant |

A finding takes `--to`, else the policy, else none. With no direction it is only listed, and the run exits `1` with `drift_unresolved`.

If one finding's differences point both ways, it is a `conflict` and nothing is fixed. Nothing is ever written to both sides.

### Fix toward the tenant

This is [`opentide deploy`](./deploy.md), limited to the drifted objects of one tenant. Every deploy rule applies, including `max_changed_rules` and the refusal to create without keeping the id. It never promotes a status.

| State | What happens |
|-------|--------------|
| `drifted` | The object is written |
| `missing` | It is created |
| `lingering` | A rule is deleted, as its status asks. A Falco definition needs a full deploy |
| `not_deployed` | Reported only: a create could leave a second copy |

One deploy runs per tenant. After one fails, the tenants not yet reached are left unchanged.

### Fix toward the repository

Only fields that map back one to one are written, such as a rule's query, condition and severity. Comments, key order, quoting and indentation are kept. The rule's `metadata.modified` becomes today and `metadata.version` goes up one step.

Before writing, `fix` applies the changes to a copy of your workspace and runs `opentide validate`. If it fails, nothing is written and no deploy starts (`drift_fix_invalid`).

A value your files cannot hold is `not_expressible`, with a [reason code](#reason-codes). `--delete` removes the block of a `missing` rule only if deployment state shows opentide deployed it.

<details><summary>Fields that can be written back</summary>

| Platform or kind | Fields |
|------------------|--------|
| All rules | Query or condition, and severity |
| Elastic | Also `risk_score`, into the block's `risk` |
| Sysdig | Falco macro condition, list items, policy ids, policy name (its `name` label) |
| HarfangLab | `action` (from `global_state`), `maturity`, `confidence` and severity |
| Splunk macros | `definition`, `args`, `iseval`, `validation`, `errormsg`, `description`, `sharing` |

- HarfangLab: never `disabled`, never an agent flag alone, and never a setting that the rule's `content` also sets.
- Splunk macros: `sharing` only when `app` or `global`. The entry must name only that tenant.
- Splunk macros: nothing is written if a parent configuration layer sets `[[macros]]` (`layered_entry`).
- Elastic with no `risk` in the block: a severity is written only when the tenant's score matches the level (`Informational` 1, `Low` 21, `Medium` 47, `High` 73, `Critical` 99). Otherwise `derived_field`.

</details>

<details><summary>How fixes affect each other</summary>

- Write-back runs first. If it fails, no deploy starts (`write_back_invalid` or `write_back_failed`).
- A deploy also waits when it would send another object that the run does not settle (`definition_unresolved` or `not_compared`).
- Findings that write one field with different values are all refused (`two_findings_one_field`, or `shared_block` across tenants).
- A finding with some fields written and others refused is `not_expressible`, and lists what it wrote under `files`.
- A secret field that is refused is counted, not named.
- A Falco definition or Splunk macro held only by a pull request's inflight record is reported, not fixed (`held_by_inflight_record`).

</details>

### `drift fix` exit codes

| Exit | `status` | `failure.code` | When |
|-----:|----------|----------------|------|
| `0` | `passed` | | Everything resolved, or nothing drifted. Always with `--to report`, if all was read |
| `0` | `planned` | | A dry run where every finding has an action |
| `0` | `skipped` | | Nothing was compared |
| `1` | `issues` | `drift_unresolved` | Something had no direction, conflicted, could not be written or was only reported |
| `1` | `failed` | `drift_fix_failed` | A deploy or write failed. What landed is reported |
| `1` | `failed` | `drift_fix_invalid` | The edits would fail `validate`. Nothing was written |
| `1` | `failed` | `drift_incomplete` | Some objects could not be read |
| `2` | `failed` | `usage_*`, `drift_policy_invalid` | A usage error or an unreadable policy |
| `2` | `failed` | the cause's code | The comparison or report could not be done |

When several apply, the first of `drift_fix_failed`, `drift_fix_invalid`, `drift_incomplete`, `drift_unresolved` wins.

### Reason codes

A fix that is `not_expressible`, `reported`, `failed` or `not_attempted` has a stable `reason_code`.

<details><summary>All reason codes</summary>

| Code | Why |
|------|-----|
| `bad_date` | The date given to the plan does not read |
| `bad_key` | The finding's key has the wrong form for its kind |
| `baseline_failed` | The rule does not compile for the tenant as it stands |
| `compiled_from_parts` | The platform builds the field from parts of the block |
| `config_unreadable` | The platform configuration or a modifier cannot be read or applied |
| `two_findings_one_field` | Findings write one field with different values |
| `definition_key_unknown` | A Falco definition or Splunk macro key was not understood |
| `definition_unresolved` | The deploy would send an object this run does not resolve |
| `delete_not_given` | Removing a block needs `--delete` |
| `deploy_failed` | The deploy refused or failed to send the object |
| `deploy_sent_nothing` | The deploy sent nothing for the object |
| `derived_field` | Writing the field would also change another compiled field |
| `duplicate_entry` | The entry is in the file more than once |
| `edit_failed` | The file cannot be edited in place |
| `enabled_state` | Enabling follows the status, which is your decision |
| `field_unset` | The key is not set, and unset keys are not added |
| `follows_enabled` | A macro disabled on the tenant: the entry's `enabled` is your decision |
| `forward_normalises` | The text would not compile back to what the tenant holds |
| `full_run_needed` | Only a full deploy deletes a lingering Falco definition |
| `held_by_inflight_record` | Only a pull request's inflight record holds it |
| `label_unset` | The policy table has no `name` label |
| `layered_entry` | A configuration layer replaces the file's entries |
| `lingering` | Keeping the object means choosing a status |
| `membership_by_type` | The policy was chosen by type: the block sets no `policies` |
| `missing` | Absent on the tenant, and removing its block needs `--delete` |
| `no_block` | The rule has no block for the platform |
| `no_change` | The repository already holds the value |
| `no_entry` | The file has no such entry |
| `no_field_identified` | No differing field was found |
| `no_file` | The object's file is not there |
| `no_object` | The repository has no such object |
| `no_policy` | The tenant has no such policy table |
| `no_reverse_mapping` | The field does not map back one to one |
| `no_tenant` | The tenant is not configured |
| `interrupted` | The run was interrupted before the deploy started |
| `not_compared` | The deploy would send an object that was not compared |
| `not_deployed` | Never deployed: a create would leave a second copy |
| `not_held` | The tenant holds no value at the path |
| `not_managed` | opentide does not manage the field, such as a macro's owner |
| `not_own_entry` | The held entry belongs to another rule |
| `not_recorded` | Deployment state does not record the object |
| `outside_schema` | The held value is outside what the block's schema takes |
| `platform_disabled` | The platform disabled the rule itself |
| `policy_required` | The change would empty the block's policies |
| `round_trip` | The written text does not compile back to what the tenant holds |
| `shared_block` | Other tenants or rules read the same block |
| `shared_entry` | The entry names several tenants |
| `shared_field` | Other blocks read the same rule-level field |
| `status_is_a_decision` | Keeping a lingering object means choosing a status |
| `stopped_after_failure` | An earlier tenant's deploy failed |
| `unplanned` | No step of the plan took the finding up |
| `unsettled` | An edit it needed was dropped with another finding's |
| `version_dependent` | The value's meaning depends on the server version |
| `workspace_changed` | A file changed between plan and write |
| `write_back_failed` | The write-back failed |
| `write_back_invalid` | The write-back would fail `opentide validate` |
| `write_failed` | A file could not be written, so earlier writes were undone |
| `write_refused` | The write-back was refused before anything was written |

</details>

## Reports and JSON

The Markdown report starts with `<!-- opentide-drift -->`, so a job can find its earlier issue. It counts each state per tenant, then lists the objects and their differing fields.

The `--json` document has `summary` (counts per state), `platforms` and `findings` (everything not in sync). `drift fix` adds `fixes`.

<details><summary>A finding in JSON</summary>

Illustrative, because a real run needs a live tenant:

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

- `reason` is set only for `unreadable` and `not_reached`.
- `inflight` is `null`, or the shard's `number`, `url` and `written_at`.
- `notes` holds `no_field_identified`, `stale_inflight`, `exclusion_expired` or `harfanglab_rule_leftover`.
- `direction` is `tenant`, `repository` or `null`.
- `expressible` says the field can be written back. The value itself can still be refused.

</details>

<details><summary>A fix in JSON</summary>

Illustrative:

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

| Field | Values |
|-------|--------|
| `uuid` or `key` | A rule has `uuid`; other kinds have `key` |
| `action` | `deploy`, `delete`, `write_back` or `report` |
| `result` | `planned`, `applied`, `failed`, `not_expressible`, `no_direction`, `conflict`, `reported`, `not_attempted` or `excluded` |
| `deploy` | The deploy's result rows, for a tenant fix |
| `files` | Files and paths changed, or that would change |
| `reason_code`, `reason` | Why it was not applied |

`unreadable`, `not_reached` and `unsupported` objects have no entry in `fixes`.

</details>

## Run it nightly in CI

[`opentide setup ci --drift`](./setup.md) adds a nightly job that keeps one issue open while a tenant is out of step. It closes the issue only when the status is `passed`. See [Nightly drift](../usage/workflows/ci-cd-nightly.md#nightly-drift).

## Related

- [`opentide deploy`](./deploy.md)
- [`opentide exclusions`](./exclusions.md)
- [Statuses and strategies](../usage/concepts/statuses-and-strategies.md)
- [Configuration](../usage/configuration.md#the-drift-policy)
