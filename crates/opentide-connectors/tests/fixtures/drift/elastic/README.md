# elastic drift fixtures: provenance

**The files named `recorded_*` (and `compiled/recorded-*.json`) are recorded from Kibana 9.3.0. Every other file is synthetic.**

Copied from [opentidehq/opentide](https://github.com/opentidehq/opentide) at commit `70f2bac1e76e2501d309f8ef69046e3b59bd001b` (`development`), `crates/opentide-connectors/tests/fixtures/drift/elastic/`. The only change is in `expected/`: each file is rewritten to the `state` form of [drift 1.6](../../../specs/drift.md#fixtures) (`state` replaces `in_sync`; `differences` is non-empty exactly when `state` is `drifted`). No case is added or changed.

- `compiled.json`, `compiled/<name>.json`: the expected body, and the others `cases.json` maps.
- `held/<case>.json`: the body the tenant holds, written by hand from the members the deploy reads.
- `expected/<case>.json`: the state and differences the read-back gives each case, checked by hand against the case.

A recorded answer replaces a synthetic one only when it is added here with its origin named in this file.

## Recorded from Kibana 9.3.0

Recorded against a real Kibana and Elasticsearch 9.3.0 (Docker, security on, basic licence): `opentide deploy` created each rule, then `GET /api/detection_engine/rules?rule_id=` answered the `held/recorded_*.json` file. The compiled body is the dry run's `api_request` for the same rule (`compiled/recorded-*.json`). Each rule is in sync (`expected/recorded_*.json`) because it was read right after its own deploy.

- Redacted: the rule's `id` and each action's `uuid` (Kibana generates them per write) are replaced, `created_at` and `updated_at` are fixed, and `created_by` and `updated_by` are `elastic`. The connector and exception list ids are those of a throwaway local instance.
- Rules: a KQL query with risk and tags, ES|QL, EQL, Lucene with a severity mapping, a rule disabled by status, a full rule (filters, overrides, suppression, a notify action with a `frequency`, the Timeline, an exception list, a building block), threshold, new terms, an action sent without `frequency`, and an indicator match with filters.
- What the recording shows that a hand-written answer missed: Kibana gives every action a `uuid` of its own on every write, and an action sent without a `frequency` comes back with `{"summary": true, "notifyWhen": "onActiveAlert", "throttle": null}`. A deploy that compared them rewrote the rule on every run (`actions[].uuid`, drift 1.3 and elastic-1.0 1.5's server-owned members).
- `recorded_notify_action_params_changed` and `recorded_action_frequency_set_by_hand` are recorded answers edited by hand: they must stay `drifted`.
- Members a real Kibana answers on every rule that the synthetic files lacked: `output_index: ""`, `severity_mapping: []`, `risk_score_mapping: []`, `author: []`, `references: []`. Members it does not answer when unset: `license`, `meta`, `response_actions`, and `execution_summary` (a rule that never ran has none; one that ran has `last_execution`). The synthetic held files no longer carry the latter.
- Not recorded: `response_actions` (Endpoint and Osquery response actions need a licence above basic).
