# datadog_detection_option

A `detection` key the method does not take, or a `new_value` setting Datadog refuses.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). `learning` goes with `new_value`, `anomaly` and `impossible_travel`; `forget_after` and `learning_threshold` with `new_value`; `bucket` and `tolerance` (a whole number, 1 to 5) with `anomaly`; `baseline_user_locations` and `detect_ip_transitions` with `impossible_travel`. `threshold` takes only `method` and `window`.

A `new_value` rule has no `window` (Datadog refuses one), needs `forget_after`, at least as long as `learning`, and learns either for a duration (`learning`) or until a value is seen a number of times (`learning_threshold`, `0` or `1`), not both. An `impossible_travel` rule with `baseline_user_locations: false` sets no `learning`, which is the baseline's duration.

## Example

```yaml
configurations:
  datadog:
    detection:
      method: new_value
      window: 5m
      forget_after: 7d
```

## How to fix

Remove the key, or use the method it belongs to. A `new_value` rule needs `forget_after`, no shorter than `learning`.
