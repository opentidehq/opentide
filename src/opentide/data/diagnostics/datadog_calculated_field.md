# datadog_calculated_field

A Datadog calculated field is set on a rule with no `schedule`, has no `name` or `expression`, or shares its name with another.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). `calculated_fields` defines fields computed from each log (`expression: lower(@domain)`), which the queries read as `#name`. Datadog takes them on scheduled rules only ("Calculated fields are only allowed for Cloud SIEM scheduled rules"), and checks each expression when the rule is sent.

## Example

```yaml
configurations:
  datadog:
    calculated_fields:
      - name: dom
        expression: lower(@domain)
```

## How to fix

Add a `schedule` to the block, or remove `calculated_fields` and search the attribute itself.
