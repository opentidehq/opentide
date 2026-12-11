# datadog_method_unsupported

`detection.method` is not a detection method of `platform::datadog::1.0`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). The block takes `threshold`, `new_value`, `anomaly`, `impossible_travel`, `third_party` and `sequence`, written in lower case. `hardcoded` is the method of Datadog's own built-in rules: Datadog refuses to create one ("Cannot create rule with type log_detection & detection method hardcoded"), so no block can deploy it. Datadog no longer accepts new `signal_correlation` rules: to count other rules' signals, write a query `from: signals`, with `rules` naming them.

## Example

```yaml
configurations:
  datadog:
    detection:
      method: hardcoded
```

## How to fix

Use one of the six methods. To rebuild a built-in rule, write its query as a `threshold` rule.
