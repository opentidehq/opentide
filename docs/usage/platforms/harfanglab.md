---
title: HarfangLab
description: Connect a HarfangLab manager, write a Sigma or YARA rule, and deploy it with opentide.
---

# HarfangLab

A `harfanglab` block becomes a Sigma rule or a YARA file on your HarfangLab manager. One block holds one of the two, so a threat that needs both takes two rules.

## At a glance

| Topic | HarfangLab |
|-------|------------|
| `--platform` | `harfanglab` |
| Query language | Sigma or YARA |
| Offline query check | YARA, Sigma |
| Live query check (`--live`) | yes (Sigma rules) |
| `opentide query` | telemetry filters |
| Backtest | no |
| Exclusions | available (inline) |

## Connect a tenant

```bash
opentide setup platforms --harfanglab --yes
```

This writes `.opentide/configurations/platforms/harfanglab.toml` with a commented example. Add one tenant for each HarfangLab manager. It takes both kinds. Do not add a second tenant to split them: each would deploy every rule, and post each YARA file twice.

```toml title=".opentide/configurations/platforms/harfanglab.toml"
[[tenants]]
name = "prod"

[tenants.setup]
ssl = true
url = "https://harfanglab.example.com"
api_token = "$HARFANGLAB_API_TOKEN"
sigma_source_id = "your-sigma-source-id"
yara_source_id = "your-yara-source-id"
```

| Key | What to set |
|-----|-------------|
| `url` | The manager's API URL |
| `api_token` | A `$NAME` environment variable that holds the token |
| `sigma_source_id` | The source that receives Sigma rules. Required if you deploy Sigma |
| `yara_source_id` | The source that receives YARA files. Required if you deploy YARA |

Each kind needs its own source. HarfangLab answers `404` when a rule is sent to a source of the other kind. `opentide validate` reports a missing source as `missing_field`.

The token's user needs a role that can read, create, update and delete both Sigma rules and YARA files. `opentide query` also reads telemetry. On HarfangLab 6.3, the console permission for creating rules is "YARA, Sigma EDR, IOC & driver block list engines", under "Threat intelligence".

Check the connection with [`opentide doctor --live`](../../cli/doctor.md#tenant-setup). It writes nothing, and checks the token's access and both sources.

## Write a rule

Add a `harfanglab` block to a [rule](../concepts/object-model.md):

<Tabs items={['Sigma', 'YARA']} groupId="harfanglab-kind">
<Tab value="Sigma">

```yaml title="objects/rules/certutil-download.yaml"
configurations:
  harfanglab:
    schema: platform::harfanglab::1.0
    status: STAGING
    sigma:
      logsource:
        product: windows
        category: process_creation
      selections:
        - name: certutil
          field: Image
          value: \certutil.exe
          modifiers: [endswith]
        - name: certutil
          field: CommandLine
          value: urlcache
          modifiers: [contains]
      condition: certutil
```

</Tab>
<Tab value="YARA">

```yaml title="objects/rules/miner-strings.yaml"
configurations:
  harfanglab:
    schema: platform::harfanglab::1.0
    status: STAGING
    yara:
      meta:
        context: [file]
        os: [Windows, Linux]
      strings: |
        $miner = "stratum+tcp://" ascii
      condition: |
        $miner
```

</Tab>
</Tabs>

Then run `opentide validate`. A block with both `sigma` and `yara` fails (`harfanglab_rule_kind`).

### Choose what the agent does

| Key | Values | Default |
|-----|--------|---------|
| `action` | `Alert`, `Alert & Block`, `Alert, Block & Quarantine` | `Alert` |
| `maturity` | `Stable`, `Testing`, `Experimental` | `Experimental` |
| `confidence` | `Weak`, `Moderate`, `Strong` | `Moderate` |
| `tags` | Sigma tags, or the `tags` line of a decomposed YARA rule | none |

<Callout type="warn" title="Blocking needs a stable rule">
An agent blocks or quarantines only for a rule with `maturity: Stable`. Otherwise it only alerts, and opentide warns `harfanglab_block_not_stable`.
</Callout>

Any other word deploys as the default, with the warning `harfanglab_unknown_setting`.

The Sigma level and YARA score come from the rule's `response.alert_severity`, else medium (score 50). When a rule sets no severity or `confidence`, deploy clears any override made on the tenant.

### Sigma keys

| Key | What to set |
|-----|-------------|
| `logsource.product` | Required: `windows`, `linux` or `macos` |
| `logsource.category`, `logsource.service` | At least one. A `service` is a Windows event log |
| `selections` | Each entry has `name`, `field` and `value`, plus optional `modifiers` |
| `condition` | A Sigma condition over the selection names |
| `false_positives` | Optional notes |

A `value` can be a list, to match any item, or `null`, to match an empty or missing field.

Entries with the same `name` are combined with AND. To combine them with OR, give each set a `group`, on every entry of that name. With a Sigma block, the rule's `name` can be at most 100 characters.

<details>
<summary>Accepted Windows services and modifiers</summary>

`service` is one of `application`, `security`, `system`, `powershell`, `powershell-classic`, `defender`, `terminalservices-remoteconnectionmanager` or `terminalservices-localsessionmanager`. `auditd` and `sysmon` give a warning. Write `defender`, not `windefend`.

A `service` with no `category` takes Windows event fields. Fields that start with `event_data.` or `user_data.` belong only there.

HarfangLab refuses these standard Sigma modifiers: `neq`, the regular expression flags `i`, `m` and `s`, the time modifiers, `exists`, `cased`, `windash`, `wide`, `utf16` and `expand`. Its own `version` modifier works with `lt`, `lte`, `gt` or `gte`; alone it is `sigma_modifier_combination`.

With a `service` and no `category`, `Computer`, `Keywords`, `Level`, `Message`, `Opcode`, `Provider` and `Task` are unknown fields.

An empty `service` is `harfanglab_sigma_empty`. A block with no `category` and no `service` fails validation.

</details>

### YARA: two forms

Write a `yara` block in one of two forms, not both (`harfanglab_yara_form`):

- **Decomposed**: `meta` and `condition`, with optional `strings` and `imports`. opentide assembles the rule.
- **Signature**: `signature` holds a whole YARA text, which is sent unchanged.

In a signature, add `id = "<uuid>"` to the `meta` section, using the rule's `metadata.uuid`. opentide finds the file on the tenant by it. The decomposed form writes it for you.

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
            id = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
            context = "file,memory"
          strings:
            $cfg = { 43 46 47 21 [4-16] 00 01 }
          condition:
            pe.number_of_sections > 3 and $cfg
        }
```

| Decomposed key | What to set |
|----------------|-------------|
| `meta.context` | Required. `file`, `memory`, `process`, `thread`, `file.pe`, `file.elf`, `file.macho` or `file.pdf` |
| `meta.os` | Required. `Windows`, `MacOS` or `Linux`, or a list such as `[Windows, Linux]` |
| `meta.score` | A severity word or 0 to 100. Overrides the score from `response.alert_severity` |
| `meta.arch`, `meta.classification` | Optional |
| `strings`, `condition` | The section bodies, without the `strings:` and `condition:` headers |
| `imports` | YARA modules such as `pe` or `elf` |

`os` can also be written `'Windows,Linux'`, with no space after the comma. The value `file` in `context` becomes the file type of each system: `file.pe`, `file.macho` or `file.elf`. Every key of the block is in the [HarfangLab block specification](/docs/specifications/specs/platforms/harfanglab-1.0/).

## What opentide checks

### Offline

`opentide validate`, `lint`, `validate query` and the editor check the Sigma or YARA text without a tenant. `validate query --file` also takes `.yar`, `.yara` and `.sigma` files. Add `--platform harfanglab` to read `.yml` files as Sigma.

For Sigma, these errors are the common ones:

| Problem | Code |
|---------|------|
| `condition` names a selection that does not exist | `sigma_unknown_identifier`, `sigma_pattern_matches_none` |
| A modifier that does not exist, or that HarfangLab refuses | `sigma_unknown_modifier`, `sigma_modifier_unsupported` |
| A `count()` aggregation | `sigma_aggregation` |
| The same field and modifiers twice in one selection | `sigma_duplicate_key` |
| A field or log source HarfangLab does not have | `sigma_unknown_field`, `sigma_unknown_logsource` |

`sigma_unknown_field` and `sigma_unknown_logsource` are only warnings when it is not confirmed that HarfangLab refuses the name. Warnings fail only with `--strict`.

YARA is checked against YARA-X, with HarfangLab's limits: its agents run YARA 4.2 to 4.5. Errors fail the rule. `opentide lint` also warns when something will not work on every agent.

<details>
<summary>YARA limits and warnings</summary>

Errors:

- Syntax that only YARA-X has (`yara_x_only_syntax`).
- `include` (`yara_include`), a repeated rule name (`yara_duplicate_rule`), a signature with only private or global rules, or none (`yara_empty_signature`).
- A signature written as a YAML alias (`yara_signature_alias`).
- `pe.is_signed`, and the `pe.signatures[i]` members added in YARA 4.3 (`yara_unknown_module_member`).
- In the decomposed form: section or rule headers in `strings` or `condition`, an unknown module, or an empty `strings` key.
- In the decomposed form: a `name` that gives a YARA keyword, has non-ASCII letters or exceeds 128 characters.
- A system in `meta.os` that is misspelled or repeated (`harfanglab_yara_os`), or a score outside 0 to 100 (`harfanglab_yara_score`).

Warnings:

- Features added after YARA 4.2 (`yara_engine_version`). Agents on YARA 4.2 do not load such a rule.
- A rule with no `context` (`yara_meta_missing`), or an unrecognised one (`harfanglab_yara_context`).

A condition can use `filepath`, the path of the scanned file. A rule cannot be named `filepath`.

</details>

Two Sigma rules, or two YARA rules, with the same `name` give [`harfanglab_rule_name_duplicate`](../../cli/diagnostics.md#harfanglab_rule_name_duplicate). HarfangLab cannot tell them apart.

### HarfangLab live validation

```bash
opentide validate query --platform harfanglab --live
```

Each Sigma rule is sent to the tenant as a dry run: HarfangLab compiles it and stores nothing. A refused rule fails with HarfangLab's message. An unclear answer leaves the rule unchecked, and the run exits `2`.

YARA files are never sent, because HarfangLab would store them. The run warns how many it left out (`rules_not_checked` in `--json`). A run with only YARA rules is `skipped` with `supported: false` and exits `0`.

The dry run is known to work on HarfangLab 6.3.25, and opentide verifies it. If your tenant stores the rule anyway, the run fails and names the disabled rule for you to delete.

## Deploy

Run `opentide deploy --dry-run --strategy PREVIEW` to see each request first. What happens depends on the [strategy](../concepts/statuses-and-strategies.md) your rule's status maps to.

| Strategy | On HarfangLab |
|-------------|---------------|
| `PREVIEW`, `RELEASE`, `UNIVERSAL` | The rule or file is created or updated |
| `DISABLEMENT` | Written as disabled, with no blocking. A YARA file is never created this way |
| `DELETION` | The rule or file is deleted |

- **Sigma ids.** A Sigma rule uses your rule's `metadata.uuid` on the tenant.
- **YARA ids.** HarfangLab assigns them. opentide keeps them in [deployment state](../concepts/deployment-state.md): commit those files.
- **Techniques.** No ATT&CK techniques are sent.

### Drift

In [`opentide drift`](../../cli/drift.md):

- A Sigma rule sent as `Testing` that HarfangLab has promoted to stable reads `in_sync`.
- After a change from Sigma to YARA, a finding can note that the old rule is still live (`harfanglab_rule_leftover`).

### When a YARA file already exists on the tenant

With no recorded id, deploy looks for the `id` meta in the files of your YARA source.

| What it finds | What happens |
|---------------|--------------|
| No file | A new file is created. For `DISABLEMENT` or `DELETION`, nothing is written (`external_id_missing`) |
| One file | opentide takes it over (`harfanglab_rule_adopted`) |
| Several files | The rule fails and nothing is written (`harfanglab_rule_duplicated`) |
| An incomplete listing | The rule fails and nothing is written (`harfanglab_rule_lookup_failed`) |

### Change a rule from Sigma to YARA

When you change a rule's kind, the old one stays live on the tenant, also when you retire or disable the rule in the same merge. Delete it in the console. Deploy warns `harfanglab_rule_leftover` when it can see the old one.

## Search telemetry

HarfangLab has no query language. [`opentide query`](../../cli/query.md) takes a source and field filters:

```bash
opentide query --platform harfanglab 'processes process_name=powershell.exe'
```

`--rule` is not supported.

## Backtest

Not available: HarfangLab keeps no history of rule matches to query.

## Good to know

- [Exclusions](../concepts/exclusions.md) apply to Sigma rules only. An entry on a YARA rule fails it (`exclusion_unsupported`).
- `source_id` is deprecated. While set, it is used for both kinds where a kind has no source of its own, and `validate` warns `harfanglab_source_id_deprecated`.
- A tenant has no `type` key. `validate` refuses a leftover one and deploy fails the tenant, so delete it.

## Related

- [Exclusions](../concepts/exclusions.md)
- [Deployment state](../concepts/deployment-state.md)
- [`opentide query`](../../cli/query.md)
- [`opentide doctor`](../../cli/doctor.md)
