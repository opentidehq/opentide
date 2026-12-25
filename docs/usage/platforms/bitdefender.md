---
title: Bitdefender GravityZone
description: Connect GravityZone, write a custom or YARA detection rule and see what opentide checks and deploys.
---

# Bitdefender GravityZone

A `bitdefender` block becomes a custom detection rule in GravityZone. It holds either field criteria (a Basic rule) or a YARA signature.

| At a glance | Bitdefender |
|-------------|-------------|
| `--platform` id | `bitdefender` |
| Query language | Basic criteria or YARA |
| Offline check | YARA |
| Live check (`--live`) | no |
| `opentide query` | no |
| Backtest | no |
| Exclusions | no |

## Connect a tenant

```bash
opentide setup platforms --bitdefender --yes
```

This writes `.opentide/configurations/platforms/bitdefender.toml` with a commented example. A tenant is one GravityZone company; fill in yours:

```toml title=".opentide/configurations/platforms/bitdefender.toml"
[platform]
enabled = true

[[tenants]]
name = "gravityzone-eu"
strategies = ["PREVIEW", "RELEASE"]

[tenants.setup]
url = "https://cloudgz.gravityzone.bitdefender.com/api"
api_key = "$GRAVITYZONE_API_KEY"
```

| Key | What to set |
|-----|-------------|
| `url` | The Control Center API Access URL, ending in `/api` |
| `api_key` | A `$NAME` variable holding a key with the Incidents API |
| `key_type` | Optional. `personal` (default) or `service` |
| `automatic_actions` | Optional. Set `false` if your subscription has no automatic actions |
| `endpoint_tags`, `companies` | Optional. Aliases for the targets rules can name |
| `targets` | Optional. Default targets for rules that set none |
| `tags` | Optional. Tags added to every rule |
| `company_id` | Optional. On a partner tenant, the company that owns created rules |

The cloud URLs are `cloudgz.gravityzone.bitdefender.com` (instance 1, EU), `cloud.gravityzone.bitdefender.com` (instance 2) and `cloudap.gravityzone.bitdefender.com` (instance 3). Partner consoles have their own.

On-premises GravityZone has no Incidents API, so it fails with `bitdefender_incidents_api_unavailable`.

An endpoint tag alias holds two 24-hex ids:

```toml
[tenants.setup.endpoint_tags]
tier0-servers = { tag_id = "5b680f6fb1a43d860a7b23c8", company_id = "61827b8036492c2fc0718722" }
```

## Write a rule

Set `detection` or `yara`, never both.

<Tabs items={['Basic rule', 'YARA rule']}>
<Tab value="Basic rule">

```yaml title="objects/rules/office-powershell.yaml"
configurations:
  bitdefender:
    schema: platform::bitdefender::1.0
    status: STAGING
    detection:
      target: process
      criteria:
        - field: Process.Parent.Name
          any: [winword.exe, excel.exe, powerpnt.exe]
        - field: Process.Name
          is: powershell.exe
        - field: Process.CommandLine
          contains: "*-enc*"
```

</Tab>
<Tab value="YARA rule">

```yaml title="objects/rules/loader.yaml"
configurations:
  bitdefender:
    schema: platform::bitdefender::1.0
    status: STAGING
    yara:
      signature: |
        import "pe"

        rule Loader_Stage1 {
          strings:
            $cfg = { 43 46 47 21 [4-16] 00 01 }
          condition:
            pe.number_of_sections > 3 and $cfg
        }
```

</Tab>
</Tabs>

All criteria must match. Each has a `field` and exactly one of `is`, `contains` or `any`. `contains` takes `*` and `?` wildcards.

| Key | What it sets |
|-----|--------------|
| `detection` | `target` (such as `process`, `file`, `connection` or `registry`), `criteria`, and optional `alert` |
| `yara` | `signature`, and `on_access` (default `true`; `false` for on-demand scans only) |
| `severity` | `Low`, `Medium` or `High` |
| `targets` | `endpoint_tags` or `companies`, as tenant aliases |
| `actions` | Automatic actions (below) |
| `tags` | Extra GravityZone tags |

<Callout type="warn" title="No targets means the whole company">
A rule with no `targets`, in the block or on the tenant, applies to every endpoint of the company.
</Callout>

Fields depend on the target. See [Bitdefender's criteria list](https://www.bitdefender.com/business/support/en/77209-1486297-detection-and-exclusion-criteria.html) and the [Bitdefender specification](/docs/specifications/specs/platforms/bitdefender-1.0/).

### Add automatic actions

| Action | Value | Allowed on |
|--------|-------|------------|
| `isolate`, `collect_investigation_package`, `risk_scan` | `true` | Any rule |
| `antimalware_scan` | `quick` or `full` | Any rule |
| `kill_process` | `true`, or `{include_parent, include_children}` | Basic rules on processes or files |
| `sandbox`, `quarantine` | `true` (`quarantine` also takes the object above) | YARA, and Basic rules on processes or files |

"On processes or files" means a `process` or `file` target, or a `*.CreatedBy.*` criterion.

## What opentide checks

`opentide validate` checks the block offline. There is no live check: GravityZone has no dry run, so `validate query --live` reports `supported: false`.

| Code | What is wrong |
|------|---------------|
| `bitdefender_rule_kind` | Both or neither of `detection` and `yara` |
| `bitdefender_target` | Unknown detection target |
| `bitdefender_criterion_*` | Wrong shape, field, relation or value in a criterion |
| `bitdefender_criteria_combination` | Criteria GravityZone does not allow together |
| `bitdefender_action_scope` | An action this kind of rule cannot take |
| `bitdefender_name_duplicate` | Two enabled blocks share a rule name |
| `bitdefender_yara_ascii`, `bitdefender_yara_size` | A signature with non-ASCII characters, or over 30,000 characters |

These are warnings:

- `bitdefender_registry_full_hive`: `HKEY_LOCAL_MACHINE\…` never triggers. Write `HKLM`.
- `bitdefender_contains_no_wildcard`: without `*` or `?`, `contains` matches the value as written.
- `bitdefender_severity_collapsed`: `Critical` is sent as `High`, and `Informational` as `Low`.

YARA signatures must not use syntax that only YARA-X has. The modules `pe`, `elf`, `math`, `hash` and `time` are confirmed. To check a `.yar` file:

```bash
opentide validate query --platform bitdefender --file loader.yar
```

## Deploy

`PREVIEW`, `RELEASE` and `UNIVERSAL` create or update the rule with the same content, turned on. `DISABLEMENT` turns it off and `DELETION` deletes it.

- **Edits in GravityZone are overwritten.** Every update sends the whole rule.
- **Rule ids.** Commit the [deployment state](../concepts/deployment-state.md).
- **The marker.** Each rule is tagged `opentide:<uuid>`, plus `opentide`, its ATT&CK ids and the tenant's tags. A rule with no id is found by that tag.
- **Names.** `<`, `>`, `'` and `"` are replaced by look-alike characters. A name is cut at 128 characters and a description at 1,024.
- **Change of kind.** GravityZone cannot turn a YARA rule into a Basic one (`bitdefender_kind_changed`). Deploy it with `DELETION` first.
- **YARA limit.** A company holds 50 YARA rules (`bitdefender_yara_rule_limit`). opentide counts only the rules in deployment state, so rules made in GravityZone add to the total.
- **Make room first.** A deletion frees no place in the same run. Retire old YARA rules, then deploy the new ones.
- **Pace.** Creates and deletes run at most five a minute.
- **Exclusion rules** in GravityZone are never created, changed or deleted.

## Good to know

<details>
<summary>Errors</summary>

| Code | What happened, and what to do |
|------|-------------------------------|
| `bitdefender_tenant_unauthorized` | The key is refused. The tenant stops |
| `bitdefender_target_unknown` | A rule names an alias the tenant does not define |
| `bitdefender_name_conflict` | Another rule has this name, without opentide's tag. Rename one |
| `bitdefender_rule_duplicated` | Several rules carry the tag. Keep one |
| `bitdefender_rule_lookup_failed` | The rules could not be listed. Nothing is written |
| `bitdefender_create_unconfirmed` | A create got no answer and could not be confirmed. Check in GravityZone |
| `bitdefender_create_no_id` | The create returned no id. Check the named rule in GravityZone |
| `bitdefender_actions_unsupported` | Warning: `actions` left out because `automatic_actions = false` |
| `bitdefender_rule_recreated` | The recorded rule was gone, so deploy created it again |

</details>

Exclusions do not work on Bitdefender. An entry that applies to a `bitdefender` block fails the rule with `exclusion_unsupported`.

## Related

- [Deployment state](../concepts/deployment-state.md)
- [Exclusions](../concepts/exclusions.md)
- [Bitdefender specification](/docs/specifications/specs/platforms/bitdefender-1.0/)
