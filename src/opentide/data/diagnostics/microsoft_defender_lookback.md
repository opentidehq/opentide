# microsoft_defender_lookback

A Microsoft Defender block's `schedule.lookback` is not a duration, is set on a near-real-time rule, is shorter than its frequency, or is over 30 days.

Severity: error. Reported by `opentide validate` (its `schema` check) on a `microsoft_defender` block (microsoft-defender-1.0). `lookback` is beta-only and is `<n>H` or `<n>D`. Graph requires it to be at least `frequency` does not take it with `frequency: NRT` (`1D` counts as `24H`), and refuses one over 30 days (43,200 minutes: `30D` and `720H` pass, `31D` and `721H` do not) when it enables the rule, not when it creates it (`P31D` at `PT1H` was created and refused at its enable, observed on 2026-12-11). The finding is on `schedule.lookback`.

## Example

```yaml
configurations:
  microsoft_defender:
    schedule:
      frequency: NRT
      lookback: 1H
```

## How to fix

Remove `lookback` from a near-real-time rule, make it at least the frequency (`frequency: 1H`, `lookback: 4H`), and keep it to 30 days (`720H`) at most.
