# carbon_black_report_collision

Two Carbon Black Cloud rules would deploy to one report: they have the same name and the same watchlist on a tenant both reach.

Severity: error. Reported by `opentide validate` (its `schema` check) on the `carbon_black_cloud` block of each rule involved (carbon-black-cloud-1.0, 1.4). A rule's report is titled with the rule's `name`, trimmed, and is found by that title in its watchlist (the block's `watchlist`, else the tenant's `setup.watchlist`). Two such rules would each overwrite the other's report. Every block with a query counts, whatever its status: a retirement deletes the report of its title.

## Example

```yaml
# rule-a.yaml: name: Encoded PowerShell
# rule-b.yaml:
name: Encoded PowerShell
configurations:
  carbon_black_cloud:
    status: PRODUCTION
    query: process_cmdline:"-enc"
```

## How to fix

Rename one of the rules, or give one block another `watchlist`.
