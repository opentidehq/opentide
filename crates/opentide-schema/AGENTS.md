# opentide-schema — agent guide

The Tide model as Rust code: the object, platform and configuration models, as plain structs with
serde, garde and schemars derives. The JSON Schemas, templates, snippets, field hints and the Python
classes are generated from them. Read
[ADR 0001](../../docs/internal/adr/0001-tide-model-as-rust-code.md) before you add a model.

## Place

foundation, top tier (`xtask/layers.toml`): it may use opentide-core and the query crates, and none
of them may depend on it.

## Rules

**Models**

- One concrete struct per revision, never a generic model. Fields shared by revisions are written
  once, in `revisions!`.
- A field's name, serialised name, order, default, constraints and `tide.*` keys are its revision's
  contract. Only a new revision changes them, or a deliberate fix with a changelog fragment.
- A new revision is a row of `REVISIONS`, its struct, its one-step `From` and its arm of
  `TideObject::step`. Read `metadata.schema` through `revisions` (`select`, `read`), never by hand.
- A new `tide.*` key is a row in ADR 0001's table and in `keys.rs`; `tests/adr.rs` checks. An
  existing key keeps its name and value.
- A new platform is a row of `PLATFORMS` (`platforms.rs`) plus its modules. Every crate reads its
  platform lists from there.
- Identifiers stay `String`. A malformed UUID is a workspace check, not a schema error. Do not parse
  one into a new type where that changes what is accepted or written.
- `src/sample.rs` shows every convention on a small family. It is not part of the model.

**No host in the model crate**

- No PyO3 (`check-layers` fails on it), no `#[pyclass]`, no `python` or `stubs` feature. The Python
  classes are wrappers in `bindings/python`, which `cargo xtask codegen` writes from the models.
- A field's Rust name is the Python attribute (`r#type`, not `kind`). A free-form mapping is an
  `IndexMap`, in the document's order.
- A model that Python wraps, or a new type a field holds, is a row of `xtask/src/pymodels.rs`. Then
  run `cargo xtask codegen` and `cargo xtask stubs`.
- `objects/platform/harfanglab/document` is the one builder of the Sigma and YARA documents
  HarfangLab's deploy sends: `opentide-compile` writes it into a `String`, `opentide-analysis`
  into a source map. A change to either document is made there, never in a host.
- No Pydantic word in the engine (`xtask/tests/engine_vocabulary.rs`). An error is named by
  `ErrorKind::name()`. The Python SDK's names are mapped in one table,
  `bindings/python/src/models/error_types.rs`: a new code is a new arm there.

**Errors and checks**

- Errors are `SchemaError`, with codes from `error::codes`. Never invent a code or write one as a
  second string at a call site. Write a new message in opentide's own words.
- Write a validator once, in `objects::checks`. The conversion from YAML (`#[from_node(with = ...)]`)
  and garde (`#[garde(custom(...))]`) both run it.
- A check that runs before a platform block is read judges the raw block, and reports all its codes
  as one `value_error` on the block. A block without `status` is left to "missing required field".
- This crate is the one engine for Sysdig's constraints. Falco's terms and Elastic's durations are
  `opentide_core::falco` and `opentide_core::duration`: never a second table here.
- Suggestions are `opentide_core::suggest`'s.

**Reading**

- No `std::fs` in `src/`. The derives compile for wasm32.
- YAML is YAML 1.2, read by the saphyr crates. Never add a YAML 1.1 rule.
- Configuration TOML is read by `toml_edit`, never by a parser of our own.
- A field takes its declared type: `"42"` is not a number.

**Generated files**

- Ask `generate::model_schemas` for a schema, never `schemars::schema_for!` outside tests: that
  brings the deriving code back into every program.
- To change a schema's text, adapt schemars' output with a `Transform`.
- List a model that a template or a schema reaches in `generate::models`; `generate::tests` fails on
  one that is missing.
- Do not turn on schemars' `preserve_order`: it changes the key order of every JSON document the
  workspace writes (ADR 0001, "Consequences").

## Map

| Path | What |
| --- | --- |
| `src/objects/` | Threats, objectives, rules, metadata; `checks.rs`, their validators |
| `src/objects/platform/` | One module per platform's block |
| `src/configuration/` | The configuration files: models, layering, checks |
| `src/platforms.rs` | The platform registry |
| `src/revisions/`, `migration.rs`, `revision.rs` | The revision registry, migrations, `revisions!` ([ADR 0009](../../docs/internal/adr/0009-revision-registry.md)) |
| `src/vocab/`, `pins.rs` | Vocabularies, and the contracts each revision pins |
| `src/node.rs`, `from_node.rs` | The YAML tree with positions, and the conversion that collects every error |
| `src/generate/` | Everything generated: schemas, templates, snippets, the language server's catalog |
| `src/error.rs`, `keys.rs` | The errors, and the `tide.*` keys |

## Test

```bash
cargo nextest run -p opentide-schema
cargo build -p opentide-schema --target wasm32-unknown-unknown
cargo xtask codegen --check          # the committed artifacts are current
cargo xtask corpus faults --check    # the fault catalogue, on the command line
```

Four tables in `tests/oracle/` compare what this crate reads with the Python package's last Pydantic
models (0.28.1): `yaml_cases`, `config_cases`, `from_node_cases`, `objects_cases`. A fifth,
`platform_cases`, covers the platform blocks.

- A case whose result differs names its `[[difference]]`, with the reason and its changelog entry.
- Each table's script (`yaml_table.py` and its neighbours) says how to record it again.
- `UPDATE_YAML_TABLE=1 cargo test -p opentide-schema --test yaml_table` rewrites
  [`YAML.md`](YAML.md) after a change to what the loader reads. Never edit it by hand.
- After an intended schema change: `cargo insta review`.

## Every engine crate

Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md). Rust conventions: the
[rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
