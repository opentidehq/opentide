# datadog_window_order

The signal durations do not fit the window: `detection.window` is longer than `signal.keep_alive` or `signal.max_duration`, `signal.keep_alive` is longer than `signal.max_duration`, or a threshold window of `0` keeps a signal open.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A signal would close before the window its cases are tested over ends, and Datadog refuses each of these. `keep_alive` defaults to `1h` and `max_duration` to `1d`, so a window of `2h` or more needs a longer `keep_alive`. An `anomaly` window is `30m`. A `new_value` rule has no window, so only the order of `keep_alive` and `max_duration` is checked there (`0` and `0`, as on Datadog's own rules, is fine). A `threshold` rule with `window: 0` needs `keep_alive: 0` and `max_duration: 0`.

## Example

```yaml
configurations:
  datadog:
    detection:
      window: 1h
    signal:
      keep_alive: 30m
```

## How to fix

Make `signal.keep_alive` and `signal.max_duration` at least as long as `detection.window`, and `max_duration` at least `keep_alive`, or shorten the window.
