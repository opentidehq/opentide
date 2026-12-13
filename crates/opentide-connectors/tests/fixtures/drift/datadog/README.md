# Datadog drift fixtures

**Every fixture here is synthetic.** No recorded answer of a Datadog tenant
exists: `compiled.json` is the shape `opentide deploy --dry-run` shows, and
`held/` the shape the read endpoint is believed to answer, written by hand
from the vendor's public API reference. Which members the tenant adds, and in
what form, is not verified against a live tenant.

Cases: `cases.json` names a compiled variant (`compiled/<name>.json`) or
`"disabled": true` where a case needs one. `expected/<case>.json` is the
verdict and the differences the read-back must report.

The not-found answers are not fixtures: they are built in the connector's
tests (`tests/sentinel.rs`, `tests/drift_readback.rs`), and every case
whose answer is not certain to name the rule reads `not_reached`.

Datadog's `404` body names no rule (its API reference gives only
`{"errors": [...]}`), so the read-back lists the org's custom rules once per
tenant per run: a rule the complete list lacks is `missing` (`in_sync` when
expected disabled), and a list that holds it or fails leaves the `404` the
route's, `not_reached`.
