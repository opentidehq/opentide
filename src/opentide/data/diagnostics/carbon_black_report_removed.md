# carbon_black_report_removed

A Carbon Black Cloud block still sets `report`, which was removed: each rule deploys as its own report, titled with its name.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `carbon_black_cloud` block (carbon-black-cloud-1.0, 1.4), and by its `configuration` check on a `[[modifiers]]` entry of `platforms/carbon_black_cloud.toml` that writes `report`. Through opentide 1.3, `report` named the report a rule's IOC went to, and several rules could share one. A shared report holds one description, so rules sharing it could never all be in sync. Now each rule's report is titled with the rule's `name` and holds the rule's IOC alone.

## Example

```yaml
configurations:
  carbon_black_cloud:
    status: PRODUCTION
    query: process_name:cmd.exe
    report: Shared detections     # removed
```

## How to fix

Run `opentide migrate carbon-black-report --apply`, or delete the key. On its next deploy the rule creates its own report and takes its IOC out of the report it shared, which is deleted once its last IOC has left.
