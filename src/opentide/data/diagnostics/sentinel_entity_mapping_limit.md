# sentinel_entity_mapping_limit

A Microsoft Sentinel block has more than 10 entity mappings, or an entity mapping has more than 3 identifiers.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0): on `entities` for more than 10 mappings, on `entities.<n>.mappings` for more than 3 identifiers. Microsoft's [entity mapping docs](https://learn.microsoft.com/en-us/azure/sentinel/map-data-fields-to-entities) (read 2026-12-24) say: "You can define up to 10 entity mappings in a single analytics rule", and "You can define up to three identifiers for a given entity mapping." Its [service limits](https://learn.microsoft.com/en-us/azure/sentinel/sentinel-service-limits) list the first too. The check rests on these pages: the answer a workspace gives a rule past them was not observed.

## Example

```yaml
configurations:
  sentinel:
    entities:
      - entity: Host
        mappings:
          - {identifier: FullName, column: Computer}
          - {identifier: HostName, column: HostName}
          - {identifier: DnsDomain, column: DnsDomain}
          - {identifier: AzureID, column: _ResourceId}
```

## How to fix

Keep the strongest identifiers of each entity, at most 3 (for a host, `FullName`, or `HostName` with `DnsDomain`), and at most 10 mappings: those an analyst would pivot on first. A column that identifies no entity can go in `alert.custom_details`.
