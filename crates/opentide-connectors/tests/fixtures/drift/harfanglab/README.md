# HarfangLab drift fixtures

**Every fixture here is synthetic. None is a recorded tenant answer.** No HarfangLab answer was
copied into them; they are what the connector's own deploy code and the REST conventions of the
HarfangLab API (Django REST framework) suggest a read returns. Treat them as a statement of what
the read-back expects, not as evidence of what HarfangLab answers.

Three verdicts rest on what opentide issues report about HarfangLab 6.3.25
([#4208](https://github.com/opentidehq/opentide/issues/4208),
[#4209](https://github.com/opentidehq/opentide/issues/4209)), from the vendor's documentation and
opentide's code run on tenant data, not from a recorded answer: they are **unconfirmed**. They are
stated by
[harfanglab-1.0](../../../specs/platforms/harfanglab-1.0.md#drift-read-back) 1.11: a Sigma `content`
that lacks its final newline is `in_sync` (the tenant strips it); a YARA file's `enabled`, held on
the tenant, is not compared; the YARA body sends `block_on_agent` and `quarantine_on_agent`, so a
YARA answer holds them. The bodies themselves are still synthetic.

Copied from [opentidehq/opentide](https://github.com/opentidehq/opentide) at commit `70f2bac1e76e2501d309f8ef69046e3b59bd001b` (`development`), `crates/opentide-connectors/tests/fixtures/drift/harfanglab/`. `expected/` is in the `state` form of [drift 1.6](../../../specs/drift.md#fixtures) (`state` replaces `in_sync`; `differences` is non-empty exactly when `state` is `drifted`). harfanglab-1.0 1.11 changed this set from the copy: the YARA bodies in `compiled/` and the YARA answers in `held/` carry `block_on_agent` and `quarantine_on_agent` (from `global_state`: `block` is block true; `quarantine` is both true; `alert` and `disabled` are both false); `sigma_content_without_its_final_newline`, `yara_disabled_by_hand` and `yara_enabled_member_held_true` read `in_sync`; `yara_member_added_on_the_tenant` is a `changed` `quarantine_on_agent`; `sigma_content_with_a_trailing_space` is new and stays `drifted` at `content`. The case names are kept, so each still names what the tenant holds. The `compiled/` YARA bodies keep the PUT url at the rule's uuid they were copied with; the spec addresses a YARA file at its recorded id, which no fixture holds.

Layout, as `tests/drift_parity.rs` reads it:

- `compiled.json`: the dry run's body for a Sigma rule, `[{"method", "url", "body"}]`, one write.
  `compiled/yara.json` is a YARA file's; `compiled/sigma-*.json` and `compiled/yara-disablement.json`
  are the variants `cases.json` names. The bodies are the shape `opentide_compile::harfanglab`
  writes; the uuids and the `hl-tenant.invalid` host are made up.
- `held/<case>.json`: what the tenant answers to `GET .../SigmaRule/{uuid}/` or
  `GET .../YaraFile/{recorded id}/`. The members `id`, `creation_date`, `last_update`, `hits` and
  `rule_level` stand for what the tenant writes itself; their names are **unverified**.
- `expected/<case>.json`: the verdict (`harfanglab::unchanged`) and the differences.

A rule that is absent is a state, not a held body, so it is held by
`tests/drift_readback.rs` (a stand-in tenant answering `404 {"detail": ...}`), not here.

## Unverified

A case below reads `changed` or `in_sync` on an assumption the spec states; it is not cited from a recorded answer:

- A Sigma `content` the tenant returns in another form than the final newline stripped
  (`sigma_content_with_a_trailing_space` stays `drifted`), and a Sigma `enabled` held as text
  (`sigma_enabled_held_as_text`): compared as held.
- Whether the tenant strips the final newline of a YARA `content` too: both kinds are compared without it.
- A `source_id` the tenant holds when the body leaves it out (`sigma_source_id_added_on_the_tenant`) or sends `null` (`yara_source_id_set_on_the_tenant`): `drifted`. Only an override the body leaves out (`rule_confidence_override`, `rule_level_override`) is the tenant's to keep.
- That a YaraFile answer carries `block_on_agent` and `quarantine_on_agent` under those names.

The in-sync cases (`*_as_the_tenant_answers`, `*_held_null`, `yara_id_is_the_address_not_a_member`,
the placeholder and disablement cases) rely on the same assumption: a read returns the written
members under the names the write uses.

The reverse fixtures in `reverse/` are synthetic too, copied from opentide `crates/opentide-compile/tests/fixtures/drift/harfanglab/reverse/` at commit `71e1961c31ed947073ef578691924520da53b921`.
