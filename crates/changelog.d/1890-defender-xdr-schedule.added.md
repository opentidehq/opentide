#### `opentide-tide`
- **A Defender rule on Defender XDR data is checked against the fixed schedule** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)). `analyze_queries` warns `microsoft_defender_xdr_schedule` on `schedule.frequency` when the query names a Defender XDR table and it is not `NRT`, `1H`, `3H`, `12H` or `24H`, and on `schedule.lookback` when it is not the one Defender applies to that frequency.
#### `opentide-analysis`
- **`lint_owned` claims `microsoft_defender_xdr_schedule`** ([opentide#1890](https://github.com/opentidehq/opentide/issues/1890)), so `opentide lint` reports it and `validate` does not.
