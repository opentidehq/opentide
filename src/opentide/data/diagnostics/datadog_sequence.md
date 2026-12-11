# datadog_sequence

A Datadog sequence has fewer than two or more than ten steps, a step named twice, a step condition over an unknown query, a query in no step, or a step after the first without `within`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Under `detection.method: sequence`, `detection.steps` lists the steps in the order they must happen: each has a unique `name`, a `condition` over the block's queries (`failed > 5`), and a `window`; every step after the first has `within`, the time the step may follow the one before it. Datadog takes two to ten steps, each window and each `within` under one day, and refuses a step it cannot place. The cases' conditions name steps, not queries.

## Example

```yaml
configurations:
  datadog:
    detection:
      method: sequence
      steps:
        - name: failures
          condition: failed > 5
          window: 10m
```

## How to fix

Add the step that must follow, with `within`: `- {name: success, condition: ok > 0, window: 5m, within: 30m}`.
