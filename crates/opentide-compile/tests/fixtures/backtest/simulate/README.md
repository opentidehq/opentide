# Simulator semantics fixtures

One file per alert-model behaviour (`specs/backtest.md`, Platforms; RFC 0023 section 10.2 and
Appendix A), written so the specifications repository can copy them as it does `fixtures/drift/`.
`crates/opentide-compile/tests/backtest_simulate.rs` runs every file.

A file is:

- `behaviour`, `source` (the vendor documentation and the RFC's appendix it comes from) and
  `verified` (`false` while the spec marks the behaviour unverified);
- `window`: `{from, to}`, whole UTC days;
- `model`: the alert model: `unit` (`per_run`, `per_result`, `per_group`, `per_event`), `trigger`
  (`comparator`, `threshold`), `cap` (`n`, `past`), `dedup` (`"none"`, `"by_document"`),
  `suppression` (`duration`, `group_by`), `guardrail` (`outcomes`, `per`, `verified`);
  durations are `30s`, `5m`, `1h`, `1d`;
- `read`: `lookback` and `delay`, giving a run at `t` the read span `[t - delay - lookback, t - delay)`;
- `cases`: each with `runs` (a list of run times, or `{first, every, count}`; none for a
  per-event model), `observations` (`at`, optional `group` by position of the model's columns,
  `id`, and `count` to repeat a row) and `expected`: `daily` (alerts per UTC day of the window by
  run time) and, when true, `would_deactivate`.
