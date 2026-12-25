# allow_unused

A `# opentide:allow` comment covers no finding of a code it names.

Severity: info. Reported by `opentide lint` (rules check), at the comment, and shown with `--verbose`. The finding is gone, or the comment is on another line than the finding. It is not reported when the lint did not run there: it is `off`, `--check` left it out, or the query has an error, which `opentide validate` reports.

## Example

```yaml
query: |  # opentide:allow kql_unscoped_search -- the host can appear in any table
  DeviceEvents | where DeviceName == "HOST-0042"
```

## How to fix

Delete the code from the comment, or the whole comment when it names no other. If the finding is still there, move the comment to its line, or for a query to the key that holds it (`query: |`).
