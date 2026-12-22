# HarfangLab drift fixtures

**Every fixture here is synthetic. None is a recorded tenant answer.** No HarfangLab tenant was
read to write them; they are what the connector's own deploy code and the REST conventions of the
HarfangLab API (Django REST framework) suggest a read returns. Treat them as a statement of what
the read-back expects, not as evidence of what HarfangLab answers. The platform spec
(`specs/platforms/harfanglab-1.0.md`) states no read answer yet.

Three verdicts rest on what is known of HarfangLab 6.3, stated by
[harfanglab-1.0](../../../specs/platforms/harfanglab-1.0.md#drift-read-back) 1.16. A Sigma `content`
that lacks its final newline is `in_sync`: the stripping was observed live
([opentide#4208](https://github.com/opentidehq/opentide/issues/4208)), though the held answer here is
synthetic. A YARA file's `enabled`, held on the tenant, is not compared, and a YARA answer holds
`block_on_agent` and `quarantine_on_agent`: both are documentation-derived and unconfirmed
([opentide#4209](https://github.com/opentidehq/opentide/issues/4209)).

Copied from [opentidehq/opentide](https://github.com/opentidehq/opentide) at commit `70f2bac1e76e2501d309f8ef69046e3b59bd001b` (`development`), `crates/opentide-connectors/tests/fixtures/drift/harfanglab/`. The only change is in `expected/`: each file is rewritten to the `state` form of [drift 1.6](../../../specs/drift.md#fixtures) (`state` replaces `in_sync`; `differences` is non-empty exactly when `state` is `drifted`). No case is added or changed.

harfanglab-1.0 1.16 changed this set from the copy:

- The `sigma-placeholder` body's source is `<tenant:sigma_source_id>`, the key's new name.
- The YARA bodies in `compiled/` and the YARA answers in `held/` carry `block_on_agent` and `quarantine_on_agent`, and the tenant's YARA source `src-0002` (a Sigma body carries `src-0001`). No body carries `overwrite`.
- The `yara-disablement` body is `disabled` with both flags `false`, and its two answers follow.
- `sigma_content_without_its_final_newline`, `yara_disabled_by_hand` and `yara_enabled_member_held_true` read `in_sync`; `yara_member_added_on_the_tenant` is a `changed` `quarantine_on_agent`; `sigma_content_with_a_trailing_space` is new and stays `drifted` at `content`. The case names are kept, so each still names what the tenant holds.
- `compiled/sigma-source-left-out.json` (was `sigma-no-source.json`) and `compiled/yara-source-null.json` are **not** bodies a deploy compiles: since 1.16 a kind with no source fails `compile_missing_field` ([fixtures/platforms/harfanglab/](../../platforms/harfanglab/)). They stay only as input to the unchanged check, so that a member left out or sent `null` is held to be missing or `null` on the tenant.

Layout, as `tests/drift_parity.rs` reads it:

- `compiled.json`: the dry run's body for a Sigma rule, `[{"method", "url", "body"}]`, one write.
  `compiled/yara.json` is a YARA file's; `compiled/sigma-*.json` and `compiled/yara-disablement.json`
  are the variants `cases.json` names. The bodies are the shape `opentide_compile::harfanglab`
  writes; the uuids and the `hl-tenant.invalid` host are made up.
- `held/<case>.json`: what the tenant answers to `GET .../SigmaRule/{uuid}/` or
  `GET .../YaraFile/{uuid}/`. The members `id`, `creation_date`, `last_update`, `hits` and
  `rule_level` stand for what the tenant writes itself; their names are **unverified**.
- `expected/<case>.json`: the verdict (`harfanglab::unchanged`) and the differences.

A rule that is absent is a state, not a held body, so it is held by
`tests/drift_readback.rs` (a stand-in tenant answering `404 {"detail": ...}`), not here.

## Unverified

What these cases hold, on the same assumption about the read form:

- A `source_id` the tenant holds when the body leaves it out (`sigma_source_id_added_on_the_tenant`) or sends `null` (`yara_source_id_set_on_the_tenant`) is `drifted`: only the two override members may be left out of a body without counting.
- A Sigma `enabled` held as text (`sigma_enabled_held_as_text`) is compared exactly.

The in-sync cases (`*_as_the_tenant_answers`, `*_held_null`, `yara_id_is_the_address_not_a_member`,
the placeholder and disablement cases) rely on the same assumption: a read returns the written
members under the names the write uses.

The reverse fixtures in `reverse/` are synthetic too, copied from opentide `crates/opentide-compile/tests/fixtures/drift/harfanglab/reverse/` at commit `71e1961c31ed947073ef578691924520da53b921`.

Variants: `settings`. In `settings` the platform block sets its own `maturity` and `confidence` (without a variant, it sets neither, and write-back never adds a key). The `action`, `maturity`, `confidence` and `severity` reverse fixtures are copied from opentide `crates/opentide-compile/tests/fixtures/drift/harfanglab/reverse/` on `feat/harfanglab-write-back` (opentide#4243).

## Added by the spec

Two cases are written here first, for [RFC 0043](../../../rfcs/0043-harfanglab-rule-block-corrections.md) (harfanglab-1.0 1.14), and are not yet in opentide's copy ([opentide#4215](https://github.com/opentidehq/opentide/issues/4215)):

- `sigma_hl_status_promoted_to_stable`: the body sends `hl_status: testing` and the tenant holds `stable`, the promotion HarfangLab makes by itself; `in_sync`. **Not copied into opentide yet**: the promotion is not implemented, and [#4215](https://github.com/opentidehq/opentide/issues/4215) adds this case with it.
- `sigma_hl_status_demoted_to_testing` (`compiled/sigma-stable.json`, the same body with `hl_status: stable`): the tenant holds `testing`; `drifted` on `hl_status`.
