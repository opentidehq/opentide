# opentide-schema — agent guide

The Tide model as Rust code (plan D-2): object, platform and configuration models as plain structs
with serde, garde and schemars derives, from which the JSON Schemas, field hints, templates,
snippets, `.pyi` and `.d.ts` are generated. Today it holds the skeleton (UC-1.1, #807): the
conventions, the `Pins` validation context, the typed errors, the 22 `tide.*` metadata keys and
`sample`, their worked example; the vocabularies and pins (UC-1.6, `vocab`); the object models
(UC-1.3, `objects`); the rule platform blocks (UC-1.4, `objects::platform`); and the revision
registry and migrations (UC-1.7, `revisions`, `migration`,
[ADR 0009](../../docs/internal/adr/0009-revision-registry.md)). The conventions are decided in
[ADR 0001](../../docs/internal/adr/0001-tide-model-as-rust-code.md); read it before adding a model.

## Place

foundation, top tier (`xtask/layers.toml`), as the plan's table orders it: it may depend on
opentide-core, -syntax, -highlight and the query crates, and none of them may depend on it. Today it
depends on opentide-core (`codes`, `suggest`). Not published yet (`publish = false` in `Cargo.toml`, with the reason).

## Layout

| Path | What |
| --- | --- |
| `src/keys.rs` | The 22 `tide.*` keys as constants, each with where the retired Python models set it (`Origin`) |
| `src/error.rs` | `SchemaError`, `ErrorKind` (opentide's own codes: `ExpectedType`, `ValueRule`, `name()`) and `code(Surface)` (the CLI's code) |
| `src/pins.rs` | `Pins`: the contracts a revision pins, by field path (`contract`) and by vocabulary (`version`), garde's context; `PinTable`: every revision's, from `src/opentide/data/pins/*.toml` (`bundled`) |
| `src/platforms.rs` | The platform registry (R0): `PLATFORMS`, one row per built-in platform (identifier, label, configuration name, model class, `ExternalId`, deploy/offline/live-check/query-runner capabilities, runner and offline languages, query-file suffixes, a rank per `Order`); `ordered(Order)` (a constant), `ids_where`, `select`, `get`. Every crate reads its platform lists from it: adding a platform is a row here plus its modules |
| `src/vocab/` | Vocabularies (UC-1.6, #812): `Vocabulary` (a `*.vocab.toml` document), `Vocabularies` (the bundle, parsed per file on first use, or a data root's files, plus a workspace's object vocabularies), `Selector`/`Resolved` (what a field accepts: pins, stages, scoped values; `is_valid`, `suggest`, `check` → `Unknown`, the `vocab_unknown` finding), `attack` (the ATT&CK matrix of `info catalog`), `sentinel` (Sentinel's ATT&CK v18 list) |
| `src/vocab/bundled.rs` | The bundled documents, one `include_str!` each; `tests.rs` fails when it and `src/opentide/data/vocabulary` differ |
| `src/revisions/` | The revision registry (UC-1.7, #813, ADR 0009): `SchemaId` (`family::major.minor`, `id.rs`), `REVISIONS` (objects, visibility, the platform blocks, MISP), `lookup`, `newest`; `dispatch.rs`: `select`/`read` on `metadata.schema` into `TideObject`, an unknown revision of the family checked against its newest without the unknown-key check; `tests.rs`: the corpora and the dispatch property |
| `src/migration.rs` | Forward one-step `From` impls (`From<RuleV1_0> for RuleV1_1`, `From<ObjectiveV1_0> for ObjectiveV1_1`), `TideObject::step`, `migrate_to`, `into_newest`, `path` (`SchemaVersionChain`), `stamp_schema_identifier`; `migration/tests.rs`: the migration properties |
| `src/revision.rs` | `revisions!`: one struct per revision, shared fields written once, in groups `@0,` … `@3,` around overridden fields |
| `src/sample.rs` | Every derive and field convention on a two-revision family; not part of the model |
| `src/generate/` | The generated artifacts (UC-1.8, #814): `json` (keys in insertion order, written as Python's `json.dumps(indent=4)`), `annotate`(Markdown to text through `opentide_core::markdown`, its other patterns on `regex`, the sentence end's look-ahead by hand and held to `fancy-regex` in the tests), `router` (`opentide.schema.json`), `model_schemas` (the schema schemars derives from each model, compiled in from `data/catalogs/tide/models/`, which `cargo xtask codegen` writes: ask it for a schema, never `schemars::schema_for!` outside tests, or the deriving code comes back into every program, #4263), `models` (each model's field order, from its derived `Deserialize`: the schemas schemars writes keep their keys sorted), `template` (walking the schemars schema), `snippets`, `schema` (UC-1.8b, #900: each revision's editor schema and `visibility.toml`'s, schemars' schema with opentide's `Transform`s: root extras, pins, platform recomposition, vocabulary and configured enums with their dropdowns and search hints, closure, the pinned identifier, `tide.*` stripped), `configuration` (each configuration file's schema from the configuration models' derived `JsonSchema`, and the router), `workspace` (the `schemas`, `templates` and `snippets` phases from a resolved configuration), `catalog` (UC-3.5d, #933: the language server's `fields.json` and `deprecations.json`, from each revision's model schema and its editor schema without the platform recomposition; one generator for `generate schemas` and the language server, #926), `tests.rs` (the committed platform templates and the tide-corpus templates) |
| `src/objects/` | The object models (UC-1.3, #809): `metadata` (`ObjectMetadata`, `RuleMetadata`, `ObjectReferences`, `Organisation`), `response`, `threat` (`ThreatVectorV1_0`), `objective` (`ObjectiveV1_0`, `ObjectiveV1_1`, and `SignalEntry`: a definition or a `SignalBinding`), `rule` (`RuleV1_0`, `RuleV1_1`, `RuleConfigurations`), `role` (`FieldRole`), `any` (an unchecked value), `checks` (the validators, run by the conversion and by garde), `tests.rs` (ported from 0.28.0's `tests/test_models/`, which left with the retired Python models in UC-6.2) |
| `src/objects/platform/` | The platform blocks (UC-1.4, #810): one module per platform with its nested models (`platform_block!` puts `PlatformConfigBase`'s fields first), `PLATFORM_CONFIG_MODELS` (closed), `LEGACY_KEYS` (the retired Python models declares none to tolerate), the named checks `elastic_rule_shape` and `sysdig_rule_shape` (`NAMED_CHECKS`, each block's before-validator: codes judged on the raw block, one `value_error` naming them), `QueryText`, the Sentinel ATT&CK v18 and duration checks, `durations` (Elastic; `opentide_core::duration` re-exported), `falco_text` (the retired Python models' `resolve_list` and macro scan; Falco's terms are `opentide_core::falco`'s), `schema`, `deprecation` (`deprecated_field`), `table.rs` (`tests/oracle/platform_cases.toml` against the retired Python models) and `tests.rs` (the ported Python tests) |
| `tests/platform.rs` | Every block of `tests/fixtures/sysdig` and `tests/fixtures/elastic` |
| `src/node.rs` | The YAML node tree (UC-1.2), re-exported from `opentide_core::node` (#850: saphyr-parser's events, saphyr's YAML 1.2 core-schema scalars, every node's position, `locate` placing a field path), and `node/dump.rs`, which writes a model (serde-saphyr) |
| `src/from_node.rs` | `FromNode` and what `#[derive(FromNode)]` (`opentide-schema-derive`) expands to: every structural error collected, with its path and position |
| `src/configuration/` | The configuration TOML files (UC-1.5): `toml` (toml_edit into the node tree, with positions), `models` (one per file, `#[derive(FromNode)]`), `types` (constraints, with the retired Python models' messages), `errors` (`model_errors`: union branches dropped as the retired Python models drops them), `merge` and `resolve` (the layering, once per run), `checks` (`configuration_text_issues`, the buffer and workspace checks), `sharing`, `lint`, `repr` (values quoted as the CLI quotes them), `bundled` (the bundled files, compiled in from `src/opentide/data/`) |
| `tests/configuration.rs` | `tests/oracle/config_cases.toml` against the retired Python models (`config_table.json`, from `config_table.py`): findings, resolved JSON, lint settings, sharing findings; the bundled list; no panic (proptest) |
| `YAML.md` | Generated: every YAML case read by the retired Python models (PyYAML, YAML 1.1) and by `node` (YAML 1.2), with each difference and its reason |
| `tests/yaml_table.rs` | `tests/oracle/yaml_cases.toml` against the retired Python models (`yaml_table.json`, from `yaml_table.py`); writes `YAML.md` |
| `tests/from_node_table.rs` | `tests/oracle/from_node_cases.toml` against the retired Python models (`from_node_table.json`, from `from_node_table.py`); the Rust results are the insta snapshot |
| `src/objects/table.rs` (a unit test: rules read under `cfg(test)`; no disk reads) | `tests/oracle/objects_cases.toml` and every object file of `tests/fixtures/tide_corpus` and the VS Code fixture against the retired Python models (`objects_table.json`, from `objects_table.py`); the Rust results are the insta snapshot |
| `tests/objects_table_files.rs` | The table holds every corpus object file as it is on disk; each `[[difference]]` has its entry in CHANGELOG.md or a `changelog.d/` or `crates/changelog.d/` fragment |
| `tests/round_trip_property.rs`, `tests/from_node_api.rs` | proptest round trip and the API. The `from_node` fuzz target's seeds and saved crashes are replayed by `crates/opentide-fuzz` (`from_node_saved`) |
| `tests/roundtrip.rs` | YAML → struct → YAML byte for byte; optional, defaulted, alias, closure, pins |
| `tests/json_schema.rs` | The derived schema (insta snapshot) and its `tide.*` keys |
| `tests/adr.rs` | ADR 0001's key table matches `keys::ALL` |

## Invariants

- The models of the retired Python SDK (`src/opentide/models` at the frozen tag) are what a model here is held to: a model here is
  the same shape: field names, serialised names, order, optional and defaulted fields, closure,
  constraints, metadata keys. A difference is deliberate, with its `CHANGELOG.md` entry (or the fragment that becomes it), or a bug
  (the approved-diffs ledger was retired with the Pydantic models' recordings, #1142).
- One concrete struct per revision (a revision is a struct, not a generic model: the classes of a
  host are generated from the structs, [ADR 0018](../../docs/internal/adr/0018-python-binding-outside-the-model-crate.md)).
- **No host in the model crate.** No `pyo3`, no `#[pyclass]`, no `python` or `stubs` feature, no
  host attribute (`Model::CLASS`, the schema's title, is the one name a host reads): the Python classes are wrappers in `bindings/python`
  (`src/models/`, generated by `cargo xtask codegen` from `Model::CLASS`, `FIELDS` and
  `FIELD_TYPES`, `DOC` and `FIELD_DOCS`, which `#[derive(FromNode)]` writes behind the `reflect` feature that only xtask turns on: no engine build carries them). `cargo xtask check-layers` fails on `pyo3*`
  in any engine crate (`forbid_external`, `xtask/layers.toml`). A field's Rust name is the
  Pydantic attribute (`r#type`, not `kind`), and a free-form mapping is an `IndexMap`, in the
  document's order as a Python `dict` is. A model a Python class must wrap is a row of
  `xtask/src/pymodels.rs`; a new type a field holds that is not a class is a row there too.
  `tests/test_models/test_native_models.py` runs the classes (names, validation errors, dumps,
  copies, pickling), `tests/test_package/test_public_api.py` holds `opentide.models` to them, and
  `cargo xtask stubs` regenerates the stub after a change. The tests that compare error types with
  the Pydantic models' recordings include the binding's one table of the SDK's error names
  (`bindings/python/src/models/error_types.rs`, by path).
- A `tide.*` key keeps its name and value: `#[schemars(extend("tide.…" = …))]`, and the key is in
  `keys::ALL`. A new key is a new row in the ADR's table and in `keys.rs` (`tests/adr.rs` checks).
- Identifiers stay `String`, checked where the retired Python models checked them (`invalid_uuid` is a workspace
  check, not a schema error).
- Errors are `SchemaError`; codes are the CLI's, as constants (`error::codes`, which re-exports
  `opentide_core::codes::SCHEMA_VALIDATION`): never mint one, never a second string at a call site.
- **No Python or Pydantic shape in the engine** (#2486). An error is named by `ErrorKind::name()`
  (`ExpectedType` and `ValueRule` codes, opentide's own), never by a pydantic-core `type`. What the
  Python SDK needs spelled otherwise, `ValidationError.errors()`'s `type`, is mapped in
  `src/python.rs` (`sdk_error_type`), the one table, and nowhere else; a new code is a new arm there
  (the match is exhaustive). `xtask/tests/engine_vocabulary.rs` fails on the word "pydantic" in
  `crates/*/src` outside `python.rs` and `python/`. The recorded comparison tables (`tests/oracle/`) are read
  through that table. The messages are still the retired Python models' wording
  (`from_node::messages`, `configuration::types`, `objects::checks`): moving them to opentide's own
  is the open part of #2486, and a new message is written in opentide's words.
- No `std::fs` in `src/` (`scripts/engine/check-io-free.sh`). The derives compile for wasm32.
- Suggestions are `opentide_core::suggest`'s (strsim), never a port of Python's `difflib`: where
  one differs from the retired Python models', the difference was reviewed when `vocab diff` ran (retired, #1142).
  Accepted values and validity never differ.
- YAML is YAML 1.2, read by the saphyr crates; never re-implement a YAML 1.1 rule to match the
  oracle. A case where the retired Python models read YAML differently names a `[[difference]]` in
  `tests/oracle/yaml_cases.toml` (reason, CHANGELOG lead); `YAML.md` shows them all.
- Configuration TOML is read by `toml_edit` (TOML 1.0), never by a hand-written parser; a case of
  `tests/oracle/config_cases.toml` where the result differs from the retired Python models names its
  `[[difference]]`. Regenerate the table with `<oracle python> -I tests/oracle/config_table.py`.
- A field takes its declared type, without the retired Python models' lax coercion; a case of
  `tests/oracle/from_node_cases.toml` or `objects_cases.toml` where the result differs from the
  oracle names its `[[difference]]`.
- A validator is written once (`objects::checks`) and run by both hosts: the structural
  conversion (`#[from_node(with = ...)]`, so its error sits among the others in the retired Python models' order)
  and garde (`#[garde(custom(...))]`).
- A platform block's checks are the retired Python models', with their messages: a before-validator's codes are
  judged on the raw block in the retired Python models' terms (Python's truthiness, `isinstance(x, int)` taking
  a boolean) and reported as one `value_error` on the block (`<Model> validation failed with
  code(s): a, b`); a block without `status` is left to "missing required field". A case of
  `tests/oracle/platform_cases.toml` where the result differs from the retired Python models names its
  `[[difference]]`.
- Falco's terms (operators, modifiers, priorities, keywords, the name rule) and the Elastic
  duration grammar are `opentide_core::falco` and `opentide_core::duration`, shared with
  opentide-analysis's `tide::sysdig` and `tide::elastic` (the language server): never a second table here. This
  crate is the one Sysdig constraint engine: it is checked against the retired Python models
  (`tests/oracle/platform_cases.toml`) and `opentide validate` reports it, the language server
  with it (UC-2.6, #821). The language server's own walk of the block, and
  `xtask/tests/sysdig_engines.rs`, which held the two engines together, went with that;
  opentide-analysis's `tide::sysdig` keeps only `sysdig_list_self_reference`, the advisory `lint` owns.
- A generated template, snippet file or router schema was held byte for byte to what the retired Python models
  writes, and a generated JSON Schema by verdict (UC-1.8b, #900), until the recordings were retired
  (#1142); the CLI's `generate` snapshots, `tests/generate_files.rs` and `cargo xtask codegen
  --check` hold them now. Its text (titles, descriptions, key order, `type` arrays for the retired Python models'
  `anyOf` with `null`, the dropdown Markdown) is schemars'. Never port the retired Python models' schema pipeline to close
  a text difference; adapt schemars' output with a `Transform`. A model a template or schema reaches is listed in `generate::models` (its field
  order); `generate::tests` fails on one it does not list. A Python `Literal` is written in place
  (`literal_enum!`'s `inline_schema`), as the retired Python models wrote it: the template offers its first value.
- `metadata.schema` is read through `revisions` (`select`, `read`), never matched by hand; a new
  revision is a row of `REVISIONS`, its struct, its `From` step and its arm of `TideObject::step`.
  `objects::checks::REGISTERED` is the registry's object and configuration rows
  (`revisions::tests::the_object_registry_is_the_registered_object_revisions`).

## Test

```bash
cargo nextest run -p opentide-schema
cargo build -p opentide-schema --target wasm32-unknown-unknown
cargo nextest run -p opentide-schema vocab                 # the vocabularies, 13k misspellings
cargo nextest run -p opentide-schema objects::table        # the object models against the retired Python models' table
cargo nextest run -p opentide-schema platform              # the platform blocks, against the retired Python models' table too
cargo xtask corpus faults --check --engine rust --only platforms
cargo nextest run -p opentide-schema revision migration    # the registry, dispatch and migrations (properties)
cargo xtask corpus faults --check --engine rust --only objects
cargo nextest run -p opentide-schema generate             # the generated templates, snippets, router
cargo xtask codegen --check                                # the committed artifacts are current
```

The tables of the retired Python models are regenerated with their interpreter (opentide 0.28.1's wheel):
`<oracle python> tests/oracle/yaml_table.py`, `from_node_table.py` and `objects_table.py`; after a change to what the
loader reads, `UPDATE_YAML_TABLE=1 cargo test -p opentide-schema --test yaml_table` rewrites
`YAML.md`. After an intended schema change, `cargo insta review`.

## Do not

- Turn on schemars' `preserve_order` here without checking the workspace: it enables
  `serde_json/preserve_order` for every crate, which changes the key order of every JSON document
  the engine writes (ADR 0001, "Consequences").
- Parse an identifier into a new type where that changes what is accepted or written.
- Start a later Phase 1 item here before UC-0.5, UC-0.6 and UC-0.7 are merged (epic #790).

## Work items that change this crate

UC-1.2 (#808) collect-all structural errors from the saphyr tree (`opentide-schema-derive`); UC-1.3
(#809) object models; UC-1.4 (#810) platform blocks; UC-1.5 (#811) configuration models; UC-1.6
(#812) vocabularies and pins; UC-1.7 (#813) revisions and migrations; UC-1.8 (#814) generated
artifacts; UC-1.9 (#815) Python exposure (since #2498 in `bindings/python`); UC-5.3 (#838) TypeScript types behind `wasm`.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
