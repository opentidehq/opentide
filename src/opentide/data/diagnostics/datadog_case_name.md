# datadog_case_name

A Datadog rule with more than one case leaves a case unnamed, or names two cases alike.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A block with one case may leave it unnamed. With two or more, Datadog refuses a rule whose case has no name or a blank one ("Case name cannot be empty when there are multiple cases"), and a rule with two cases of one name ("Case name must be unique"). The name shows in the signal and the notification, which tells the cases apart.

## Example

```yaml
configurations:
  datadog:
    cases:
      - name: many failures
        condition: a > 5
      - condition: a > 50
```

## How to fix

Give every case its own name: `name: very many failures` on the second case here.
