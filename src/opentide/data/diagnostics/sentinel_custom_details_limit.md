# sentinel_custom_details_limit

A Microsoft Sentinel block's `alert.custom_details` has more than 20 details.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `sentinel` block (sentinel-1.0), on `alert.custom_details`. A repeated `key` counts once, as deploy sends it. Microsoft's [custom details docs](https://learn.microsoft.com/en-us/azure/sentinel/surface-custom-details-in-alerts) (read 2026-12-24) say: "You can define up to 20 custom details in a single analytics rule", as do its [service limits](https://learn.microsoft.com/en-us/azure/sentinel/sentinel-service-limits). The check rests on these pages: the answer a workspace gives a rule past them was not observed. Microsoft also drops the values past 2 KB per alert, which opentide cannot check: they are known only when the rule runs.

## Example

```yaml
configurations:
  sentinel:
    alert:
      custom_details:
        - {key: Detail1, column: Column1}
        # Detail2 to Detail20
        - {key: Detail21, column: Column21}
```

## How to fix

Keep the details an analyst needs first, at most 20. Several columns can share one detail: join them in the query (`extend Process = strcat(FileName, " ", CommandLine)`) and map the new column.
