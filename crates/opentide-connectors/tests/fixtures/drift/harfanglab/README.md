# HarfangLab drift fixtures

**Every fixture here is synthetic. None is a recorded tenant answer.** No HarfangLab tenant was
read to write them; they are what the connector's own deploy code and the REST conventions of the
HarfangLab API (Django REST framework) suggest a read returns. Treat them as a statement of what
the read-back expects, not as evidence of what HarfangLab answers. The platform spec
(`specs/platforms/harfanglab-1.0.md`) states no read answer yet.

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

A case below reads `changed` because the read form is not cited; it never reads `in_sync`:

- A YaraFile answer that carries `enabled`, `block_on_agent` or `quarantine_on_agent`
  (`yara_disabled_by_hand`, `yara_enabled_member_held_true`, `yara_member_added_on_the_tenant`):
  the YARA body sends none of them, and `unchanged` rejects a held value there.
- A Sigma `content` that the tenant returns in another form (`sigma_content_without_its_final_newline`),
  and a Sigma `enabled` held as text (`sigma_enabled_held_as_text`): compared exactly.
- A YARA `source_id` the tenant sets when the body sends `null` (`yara_source_id_set_on_the_tenant`).

The in-sync cases (`*_as_the_tenant_answers`, `*_held_null`, `yara_id_is_the_address_not_a_member`,
the placeholder and disablement cases) rely on the same assumption: a read returns the written
members under the names the write uses.
