# Bitdefender drift fixtures: provenance

**Every file here is synthetic. None is a recorded GravityZone answer.**

- `compiled.json`, `compiled/*.json`: the JSON-RPC request `opentide deploy --dry-run` compiles for a
  rule (`opentide_compile::bitdefender::request`), written by hand in that shape.
  `compiled.json` is an `updateCustomRule`; `compiled/create-form.json` is a `createCustomRule`
  (what a rule with no recorded id shows); `compiled/disable.json` is a DISABLEMENT
  (`settings.status: 0`); `compiled/no-targets.json` sets no targets (an update sends `{}`);
  `compiled/companies.json` targets a company.
- `held/*.json`: one item of `getCustomRulesList`'s `result.items`, written by hand from the members
  the deploy sends plus the members `bitdefender::unchanged` documents (`id`, `owner`, `companyId`,
  `subtype`, `settings.enableAutomaticActions`). Their values are invented. The cases whose names
  say "read as", "another order", "another names" or "not answered"
  (`targets_read_as_companies`, `tags_in_another_order`, `action_settings_read_by_other_names`,
  `filters_not_answered`, `settings_not_an_object`) stand for read forms the vendor's public pages do
  not settle; they read `drifted` on purpose (uncertain is never `in_sync`).
- `expected/*.json`: the verdict and differences the read-back gives each case today, each checked by
  hand against the case, and held by `tests/drift_parity.rs`.

The parity harness reads one held body per case, so an absent rule, a listing that fails part-way and
the one-listing-per-run cache are held by `tests/bitdefender_drift.rs` over a stand-in server, whose
answers are synthetic too.

A recorded answer (a real `getCustomRulesList` with `type: 1`) replaces a synthetic one only when it
is added here with its origin named in this file. See the PR's "Unverified".
