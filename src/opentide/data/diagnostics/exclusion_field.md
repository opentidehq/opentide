# exclusion_field

A condition's `field` is not a field name of the block's language.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server.

In a Sentinel or Defender block a field is a column of the query's result (`DeviceName`), or a property of a dynamic column (`AdditionalFields.user_agent`): letters, digits and `_`, not starting with a digit, with `.` between a column and its properties.

The filter of a Sentinel, Defender or Elastic `esql` rule reads the rows the query returns, so a column the query removed (KQL `summarize`, `project`, `project-away`, `project-keep`, `project-rename`; ES|QL `STATS`, `KEEP`, `DROP`, `RENAME`) is refused too: the deployed rule would fail with an unknown column. Exclude on a column the query still has, or filter the value in the query before that stage.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: "DeviceName) or (1==1"   # not a field name
        is: scanner-01
```

## How to fix

Name one column or property. A condition on an expression is a `raw` filter.
