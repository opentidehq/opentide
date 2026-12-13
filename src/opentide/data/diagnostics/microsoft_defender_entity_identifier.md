# microsoft_defender_entity_identifier

A Microsoft Defender entity mapping sets more than the four identifier fields Graph accepts.

Severity: error. Reported by `opentide validate` (its `schema` check) and by an editor running `opentide lsp start`, on a `microsoft_defender` block (microsoft-defender-1.0), at `entities.<kind>.<N>`. Graph maps between one and four identifiers to an entity. It creates a rule whose mapping has five, six or seven fields (`201`) and refuses it when the rule is enabled (`400`), observed on 2026-12-11:

```text
Entity 'Machine' must be mapped with between 1 and 4 identifiers, but has 5.
```

(`'User'` for `accounts`.) So a rule with such a mapping deploys disabled and fails on the deploy that enables it. Only `hosts` (five fields) and `accounts` (seven) have more than four fields, so only a mapping that names most of them breaks it. The count is of the fields the mapping sets, whichever they are. The message names the kind and the number of fields.

No kind requires a field now. Until opentide 1.3.0 a `registry_values` mapping had to set `key` (opentide#1884), but a mapping with `value_name` alone was created and enabled on 2026-12-11, so it is valid (microsoft-defender-1.0 1.6, #3500). A mapping needs any one of its kind's fields (`microsoft_defender_entity_mapping`).

## Example

```yaml
configurations:
  microsoft_defender:
    entities:
      hosts:
        - device_id: DeviceId
          name: DeviceName
          dns_domain: DeviceDnsDomain
          netbios_name: DeviceNetBiosName
          nt_domain: DeviceNtDomain
```

## How to fix

Split the mapping in two, each with at most four fields: `hosts: [{device_id: DeviceId, name: DeviceName, dns_domain: DeviceDnsDomain}, {netbios_name: DeviceNetBiosName, nt_domain: DeviceNtDomain}]`. Or drop the fields Defender does not need to find the entity.
