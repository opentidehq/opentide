- **CQL: a comparison or a calculation no longer reads `true` as 1.** A field that an event sends as the JSON value `true`
  or `false` holds that text in LogScale, which is no number. `x > 0` matched an event with `x` sent as `true`, and so did
  `test(x == 1)`. Arithmetic in `eval()`, `round()`, the `math:` functions, `formatTime()`, `parseTimestamp()` and the
  `time:` functions read it as 1 or 0 too. ([#5689](https://github.com/opentidehq/opentide/issues/5689))
