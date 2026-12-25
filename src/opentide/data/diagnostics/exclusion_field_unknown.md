# exclusion_field_unknown

An applicable exclusion's condition is on a field that opentide's catalogue of the platform does not have.

Severity: warning. Reported by `opentide validate` (check `schema`) and the language server.

A tenant can add fields, so the entry still deploys. If the field does not exist, the entry excludes nothing, or, on Sentinel and Defender, the deployed query fails.

The warning is given only where opentide can tell:

| Platform | What is looked up |
|----------|-------------------|
| Sentinel, Defender | The columns of the query's tables, with the columns the query adds and those `visibility.toml` declares. A custom or unknown table, a `_CF` column, a column starting with `_` and the rows of an ASIM parser say nothing |
| Elastic | A near miss of an ECS field, where every index of the rule holds ECS documents. `labels.*` and other custom fields say nothing |
| Splunk (data models), Carbon Black Cloud, Graylog, Exabeam, CrowdStrike, SentinelOne, HarfangLab | What the language's own check says of the field |

Google SecOps and Sysdig refuse an unknown field as an error (`exclusion_query`, `exclusion_field`). Datadog attributes are the tenant's own, so nothing is said.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: ScannerName   # not a column of SigninLogs
        is: scanner-01
```

## How to fix

Name a field of the platform, the near one the message offers when that is what you meant. Where your tenant does have the field, declare the column in `visibility.toml` (Sentinel, Defender and Elastic), or keep the entry as it is.
