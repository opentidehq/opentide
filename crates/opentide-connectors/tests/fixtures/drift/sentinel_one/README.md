# SentinelOne drift fixtures: provenance

**Every file here is synthetic. None is a recorded tenant answer.** SentinelOne's Management Console
API reference is served behind a sign-in, and no repository cassette records a read of
`GET /web/api/v2.1/cloud-detection/rules`.

- `compiled.json`, `compiled/*.json`: the `{data, filter}` body `opentide deploy --dry-run` compiles
  for a rule (`opentide_compile::sentinel_one::body`), written by hand in that shape.
  `compiled.json` is a single-event rule on a site; `compiled/no-cool-off.json` sets no cool-off;
  `compiled/disable.json` is a DISABLEMENT (`status: Disabled`); `compiled/correlation.json` is a
  correlation rule.
- `held/*.json`: what a console holds, one item of the `data` array of the read, written by hand from
  the members the deploy sends plus the members `sentinel_one::SELF_WRITTEN` and the scope ids
  (`accountId`, `siteId`, `groupId`) name. Their values are invented, and so are `tags` and
  `coolOffSetting` (the singular, which is no member, [#3599](https://github.com/opentidehq/opentide/issues/3599)),
  which stand for "a member added on the tenant"; no vendor document or recording shows the console
  answering them. Ids are near 1.9e18 on purpose: `ids_as_numbers` holds them as JSON numbers.
- `expected/*.json`: the verdict and differences the read-back gives each case today, each checked by
  hand against the case, and held by `tests/drift_parity.rs`.
- A rule the tenant does not hold has no `held/` file: the fixtures describe a rule that is there.
  Its states (`missing`, or `in_sync` when expected disabled; `not_reached`; `unreadable`) are held by
  `tests/sentinel_one_drift.rs` and the unit tests of `sentinel_one::held_rule`.

A recorded answer (a real `GET /web/api/v2.1/cloud-detection/rules?ids=`) replaces a synthetic one
only when it is added here with its origin named in this file. See the PR's "Unverified".
