# microsoft_defender_xdr_schedule

A Microsoft Defender rule whose query reads Defender XDR data has a `schedule.frequency` Defender does not run it at, or a `schedule.lookback` Defender does not take.

Severity: warning. Reported by the analysis engine on the KQL query of a `microsoft_defender` block that names a Defender XDR advanced hunting table: `opentide lint` (its `queries` check) and an editor running `opentide lsp start` show it; `opentide validate` does not report it. `lint --strict` fails on it, as on every warning; `microsoft_defender_xdr_schedule = "info"` under `[queries.codes]` in `lint.toml` keeps it reported without failing. Microsoft's [custom detection docs](https://learn.microsoft.com/en-us/defender-xdr/custom-detection-rules) (read 2026-11-30) say a rule runs every 24 hours, every 12 hours, every 3 hours, every hour, or continuously (NRT); a custom frequency "is available if the rule is based only on data that is ingested to Microsoft Sentinel". They also say that for a rule that includes Defender XDR data "a fixed lookback period is applied depending on the rule frequency": 30 days at `24H`, 48 hours at `12H`, 12 hours at `3H` and four hours at `1H`. Only a rule on Microsoft Sentinel data sets its own lookback.

The finding is on `schedule.frequency` when it is none of `NRT`, `1H`, `3H`, `12H` and `24H` (`1D` is `24H`), and on `schedule.lookback` when it is not the one Defender applies to the frequency. A query that names no Defender XDR table may read Microsoft Sentinel data only, whose frequency and lookback are free, so nothing is judged; neither is a frequency or lookback `validate` already refuses. Whether Graph refuses or ignores such a value is not documented, so the rule may still deploy.

## Example

```yaml
configurations:
  microsoft_defender:
    schedule:
      frequency: 6H
      lookback: 8H
    query: |
      DeviceProcessEvents
      | where FileName =~ "powershell.exe"
```

## How to fix

Run the rule at `1H`, `3H`, `12H`, `24H` or `NRT`, and leave `lookback` out, or write the one Defender applies: `4H`, `12H`, `48H` or `720H` (30 days). A rule that needs its own frequency or lookback reads Microsoft Sentinel data only.
