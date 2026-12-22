# HarfangLab drift fixtures

**Every fixture here is synthetic. None is a recorded tenant answer.** No HarfangLab tenant was
read to write them. They are what the connector's own deploy code and the REST conventions of the
HarfangLab API (Django REST framework) suggest a read returns. Treat them as a statement of what
the read-back expects, not as evidence of what HarfangLab answers.

The same set is the conformance fixture of
[harfanglab-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#drift-read-back)
1.16, in opentidehq/specifications `fixtures/drift/harfanglab/`. A change to a case here changes
the spec's too, and the other way round.

Three verdicts rest on what is known of HarfangLab 6.3:

- A Sigma `content` that lacks its final newlines is `in_sync`. The stripping was observed live
  ([#4208](https://github.com/opentidehq/opentide/issues/4208)), though the held answer here is
  synthetic. A newline is U+000A alone: a held `\r\n` against a sent `\n` is drift.
- A YARA file's `enabled`, held on the tenant, is not compared
  ([#4209](https://github.com/opentidehq/opentide/issues/4209)). This is documentation-derived and
  unconfirmed.
- A YARA answer holds `block_on_agent` and `quarantine_on_agent`. This is also
  documentation-derived and unconfirmed.

## Layout

`tests/drift_parity.rs` reads the files as follows:

- `held/<case>.json`: what the tenant answers to `GET .../SigmaRule/{uuid}/` or
  `GET .../YaraFile/{uuid}/`, one per case. The members `id`, `creation_date`, `last_update`,
  `hits` and `rule_level` stand for what the tenant writes itself. Their names are **unverified**.
- `expected/<case>.json`: the `state` (`in_sync` or `drifted`) and the differences, non-empty
  exactly when the state is `drifted`.
- `compiled.json`: the dry run's body for a Sigma rule, `[{"method", "url", "body"}]`, one write.
  It is what a case is held against unless `cases.json` names another body in `compiled/`.
  - `compiled/yara.json` is a YARA file's.
  - The other files of `compiled/` are variants: placeholders, disablements, a source left out
    or `null`, and another `hl_status`.
  - The bodies are the shape `opentide_compile::harfanglab` writes. The uuids and the
    `hl-tenant.invalid` host are made up.
  - The Sigma bodies send the tenant's Sigma source `src-0001`. The YARA bodies send its YARA source
    `src-0002`, with `block_on_agent` and `quarantine_on_agent`.
  - `sigma-placeholder.json` sends `<tenant:sigma_source_id>`, the placeholder a dry run shows.

`compiled/sigma-source-left-out.json` and `compiled/yara-source-null.json` are **not** bodies a
deploy compiles: a kind with no source fails `compile_missing_field`
([#4207](https://github.com/opentidehq/opentide/issues/4207)). They are kept only as input to the
comparison, so that a member a body leaves out, or sends `null`, is held to be missing or `null`
on the tenant.

A rule that is absent is a state, not a held body. `tests/drift_readback.rs` holds it, with a
stand-in tenant answering `404 {"detail": ...}`.

## Unverified

On the same assumption about the read form, the cases hold:

- A `source_id` the tenant holds when the body leaves it out (`sigma_source_id_added_on_the_tenant`)
  or sends `null` (`yara_source_id_set_on_the_tenant`) is `drifted`. Only the two override members
  (`rule_confidence_override`, `rule_level_override`) may be left out of a body without counting.
- A Sigma `enabled` held as text (`sigma_enabled_held_as_text`) is compared exactly.

The in-sync cases rely on the same assumption: a read returns the written members under the names
the write uses. They are `*_as_the_tenant_answers`, `*_held_null`,
`yara_id_is_the_address_not_a_member`, and the placeholder and disablement cases.

## Not here yet

The spec also has `sigma_hl_status_promoted_to_stable`. In it, the body sends `hl_status: testing`
and the tenant holds `stable`: HarfangLab promotes the rule by itself, and the verdict is
`in_sync`. Drift does not accept the promotion yet, so the case is left out until
[#4215](https://github.com/opentidehq/opentide/issues/4215) implements it.

Its counterpart, `sigma_hl_status_demoted_to_testing`, is here: the body sends `stable`
(`compiled/sigma-stable.json`), the tenant holds `testing`, and the verdict is `drifted` on
`hl_status`.
