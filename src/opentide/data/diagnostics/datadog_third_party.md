# datadog_third_party

A Datadog third-party rule's query sets more than `query` and `group_by`, a case has no `query`, or a case of another method has one.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Under `detection.method: third_party`, each query is a root query: the logs the rule turns into signals, with only `query` and `group_by`. Each case matches those logs with a `query` of its own and sets the signal's `severity`; a case takes no `condition`. The logs no case matches raise a signal of `detection.default_severity`, which is required. Under any other method a case has a `condition` and no `query`.

## Example

```yaml
configurations:
  datadog:
    queries:
      - query: source:guardduty
        group_by: ["@detail.id"]
    detection:
      method: third_party
      default_severity: info
    cases:
      - severity: high
        condition: a > 0
```

## How to fix

Give each case a `query` in place of its `condition` (`query: "@detail.severity:>7"`), and keep only `query` and `group_by` on the root queries.
