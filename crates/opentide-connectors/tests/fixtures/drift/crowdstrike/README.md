# CrowdStrike drift fixtures: provenance

**Every file here is synthetic. None is a recorded tenant answer.**

- `compiled.json`, `compiled/*.json`: the body `opentide deploy --dry-run` compiles for a rule
  (`opentide_compile::crowdstrike`), written by hand in that shape. `compiled.json` is an update, a
  one-rule list with the id; `compiled/create-form.json` is a create, the rule alone;
  `compiled/no-tactic.json` is a rule whose block sets no tactic or technique;
  `compiled/disable.json` is a DISABLEMENT (`status: inactive`).
- `held/*.json`: what a tenant holds, written by hand from the members the deploy sends plus the
  server-written members `crowdstrike::WRITTEN_BY_FALCON` names (`id`, `rule_id`, `created_on`,
  `last_updated_on`, `version`, `user_id`, `user_uuid`). The values of those members, and members
  such as `assigned_to` and `search.sample`, are invented to stand for "a member added on the
  tenant"; no vendor document or recording shows Falcon answering them.
- `expected/*.json`: the verdict and differences the read-back gives each case today, each checked
  by hand against the case, and held by `tests/drift_parity.rs`.

A recorded answer (a real `GET /correlation-rules/entities/rules/v1?ids=`) replaces a synthetic
one only when it is added here with its origin named in this file. See the PR's "Unverified".
