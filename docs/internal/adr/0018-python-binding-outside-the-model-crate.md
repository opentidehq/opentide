---
title: "0018: The Python binding lives in bindings/python"
description: "#2498: the Tide models reach Python through generated PyO3 wrapper classes in bindings/python around Arc<opentide-schema type>; opentide-schema and every other engine crate carry no PyO3. Supersedes ADR 0011's decision 1, its method table's home and decision 3's inputs."
---

# 0018: The Python binding lives in bindings/python

| | |
|---|---|
| Status | Proposed |
| Date | 2026-12-02 |
| Decision | #2498 (follows #2486) |
| Issues | [#2498](https://github.com/opentidehq/opentide/issues/2498), [#2486](https://github.com/opentidehq/opentide/issues/2486), epic [#790](https://github.com/opentidehq/opentide/issues/790) |
| Supersedes | [ADR 0011](./0011-python-models.md), decision 1 (the classes are `#[pyclass]`es on the Rust structs), the place of decision 2's methods (`opentide-schema/src/python.rs`) and decision 3's inputs (the stub is introspected from the model crate's features). The rest of 0011 (the Python surface: names, methods, errors, `opentide.models`, the delegation helpers) stands. |

## Context

[ADR 0011](./0011-python-models.md) made the fastest replacement for the Pydantic models: a PyO3 `#[pyclass]` on each Rust struct of `opentide-schema`. It worked, and it left the Python binding inside the engine's model crate:

- 182 `#[cfg_attr(feature = "python", pyo3::pyclass(frozen, get_all, eq, name = "<Pydantic class name>", module = "opentide._native.models"))]` on the structs, hard-coding the retired Pydantic names and the Python module;
- 90 `#[cfg_attr(feature = "python", expect(clippy::unsafe_derive_deserialize, ...))]`, needed only because PyO3's FFI glue trips that lint on the model types;
- a `pyo3` dependency and the `python` and `stubs` features, so the one model crate has two build configurations to build and test;
- field names and order constrained by what Python sees (`get_all`; `r#type` exposed as `type`);
- `python.rs` (the methods macro, `ValidationError`, the readers of Python values, `sdk_error_type`), a binding concern in a foundation crate;
- an inconsistency: the Node binding (`bindings/node`) puts nothing in the core crate and converts with serde at the boundary.

Owner policy: no binding or legacy Python shape in the Rust core; compatibility lives in the binding. The two shapes that can satisfy it are:

- **(a) Wrapper classes.** `bindings/python` defines one `#[pyclass]` per model around `Arc<opentide_schema::T>`, with getters that lift nested values (a nested model becomes its wrapper, a list a list of wrappers, ...). The wrappers are generated from the Rust types by `cargo xtask`, not written by hand.
- **(b) Conversion at the boundary.** The binding validates in Rust, converts the result with serde into Python values, and builds plain Python (frozen, slotted) dataclasses generated from the JSON Schema.

### Measurement

A prototype of each design, on the three models the issue names, against the current implementation on `development` (the `#[pyclass]` on the struct, "baseline"): `DetectionRule_v1_1` (the corpus's Sentinel rule, as `rule::1.1` with `reviewed`), `ObjectMetadata` and `SentinelConfig`. The prototypes are committed (`docs/internal/adr/0018-prototypes/`) and `scripts/bench_models.py` runs the operations: the best of five loops, nanoseconds per call, this container, Python 3.13. **Every Rust figure is the `develop` profile** (the workspace's `profile.develop`: release, no LTO, 16 codegen units), the baseline's too. Differences under about 30% at tens of nanoseconds are inside the harness's noise (two runs of the same build differ by that much), so the table gives the range of two runs.

| ns per call | baseline (struct is the class) | (a) wrapper, clone per access | (a) wrapper, nested wrapper cached | (b) dataclass |
|---|--:|--:|--:|--:|
| scalar attribute (`rule.name`) | 56-60 | 70-80 | 70-80 | 40 |
| list attribute (`rule.techniques`) | 77-97 | 89-94 | 89-94 | 40 |
| nested model (`rule.metadata`) | 235-279 | 246-317 | **25-32** | **41** |
| nested model (`meta.organisation`) | 96-116 | 101-115 | **30-32** | **32** |
| `rule.configurations` (a large nested block) | 329-415 | 229-291 | n/a | 41 |
| `model_validate(rule)` | 16,300 | same path | same path | 60,800 (Rust validation, dump, build) |
| `model_validate(ObjectMetadata)` | 4,500 | same path | same path | 8,000 |
| `model_validate(SentinelConfig)` | 4,600 | same path | same path | 22,800 |
| `model_dump(rule)` | 20,500 | 29,000 through the getters; **4,700 through `Dump`** | same | 5,700 (Python walk) |
| `==` (rule) | 116 | `Arc` compare | `Arc` compare | 1,800 (dataclass tuple compare) |
| `hash` | 5,500 | as baseline | as baseline | unhashable: `dict`/`list` fields, needs custom code |
| pickle round trip | 59,900 | 67,600 through the getters; **35,500 through `Dump`** | same | 49,900 |

What the table says:

- **Attribute access.** A wrapper getter costs 10 to 20 ns more than `get_all` on the struct (the `Arc` indirection and one more allocation for a nested value): the same order. A nested getter that builds a new wrapper each time costs what the baseline does; **caching the built nested wrapper** (a `PyOnceLock` in the frozen wrapper) makes it 25 to 32 ns, as fast as a plain Python attribute, because a frozen model never changes. The dataclass wins plain attribute access by a few ns only.
- **`model_validate`.** (a) keeps the baseline's path (the structural conversion reads the Python value, the wrapper is `Arc::new(model)`). (b) pays Rust validation, converting to Python values, and one Python constructor call per nested object: 2 to 5 times slower on the three models, and the SDK's loaders are `model_validate`.
- **`model_dump`.** Walking the fields by `getattr`, as the baseline does, is not design-neutral for (a): every nested getter builds a wrapper (a clone of the subtree and an `Arc`), and the walk does it at every level, so it costs 29 µs (+40%). The decision is that (a) does not walk by `getattr`: a `Dump` trait, next to `Lift`, writes the Python data straight from the `Arc`'d value (no clone, no wrapper object, no `getattr`), and `model_dump`, `model_dump_json`, pickling, `model_copy` and `deepcopy` all use it: 4.7 µs for the rule, 4.4 times faster than the baseline and as fast as (b)'s Python walk.
- **Equality and hashing.** (a) compares `Arc`s by value in Rust; (b) needs hand-written `__eq__` and `__hash__` for the `dict` and `list` fields, plus a Rust copy of the same rules for the models it takes from Python (`Opentide.render_rule`).

A design that was not measured: a wrapper holding `Arc<Root>` and a projection (`fn(&Root) -> &Child`) in place of an owned clone, which makes a nested getter an `Arc` clone and a pointer. It removes the deep clone the cache also removes, but `Vec` and `IndexMap` elements need a projection by index or key, `Lift` becomes a tree of closures, and a cache already gives the same 25 to 32 ns without it. It is not chosen here; the cache is the follow-up for nested access (it changes `rule.metadata is rule.metadata` to true, which the SDK never relied on).

### Stubs for `ty`

- (a) The stub is introspected from the compiled extension (PyO3's `experimental-inspect`), as it is today: every getter's type is the return type's `OUTPUT_TYPE`, so the stub is exact where the wrapper types say so, and the stub has no `__getattr__`.
- (b) The stub is the dataclass source itself, which `ty` reads natively; the generator writes the annotations from the JSON Schema. It is the better stub for plain fields, and no better for the unions with model members, the ordered free-form mappings (`dict` in the document's order) and the Rust-only classes (`ValidationError`), which the generator has to describe by hand either way.

### Maintenance

- (a) One generator input (the Rust field types and docs, read from the models' derive: `Model::FIELD_TYPES`, `DOC`, `FIELD_DOCS`) and one macro (`py_models!`, the existing methods macro, adapted to wrapper structs). Everything else a model needs, in Rust, is already there: the validators, the repr rules and the readers of Python values are the binding's one copy.
- (b) A second type system in Python (dataclass classes, `__eq__`, `__hash__`, `__repr__`, `__reduce__`, `model_dump`, `model_copy`, the `schema` aliases) beside the Rust one, with a generator from JSON Schema that has to know which `anyOf`s are model unions. Anything the facade takes from Python (`Opentide.render_rule`, the plugins' payloads) goes back through the Python-to-node reader, per call. Pickling by class path ties the class's `__module__` to a Python module, which `opentide._native.models` is not.

## Decision

1. **The binding is design (a).** `bindings/python` defines the classes: one frozen `#[pyclass]` per model, named as the Pydantic class (`DetectionRule_v1_1`, `ObjectMetadata`, ...), in `opentide._native.models`, around `Arc<opentide_schema::T>`. `opentide-schema` knows nothing of them: no `pyo3`, no `python` or `stubs` feature, no `pyclass` or `unsafe_derive_deserialize` attribute, and its description no longer mentions PyO3.
2. **Generated, not hand-written.** `cargo xtask codegen` writes `bindings/python/src/models/generated.rs` from the models' Rust types: for each model, its class name, its fields (attribute and serialised name, in declaration order) and each field's Rust type, read from the derive's `Model` trait (`CLASS`, `FIELDS`, `FIELD_TYPES`). `cargo xtask codegen --check` fails when the file is stale, as it does for the other generated artifacts. The classes are listed once, in `xtask/src/pymodels.rs`, with the types that are values and not classes (the literal enums and the unions); a field whose type neither list names fails the generation with the model and the field, and a test holds every registered platform block to a class.
3. **A getter lifts its field.** `Lift` (in the binding) maps a core type to the Python-facing one: a scalar to itself, `Option`, `Vec` and `IndexMap` to the same container of the lifted element, a model to its wrapper (`Arc::new(value.clone())`), a core value that is none of those (`Any`, `Version`, the literal enums, the unions) to a newtype of the binding that converts it. The getter's declared return type is the lifted type, so PyO3's introspection writes the stub from it. The unions with a model member (`SeverityChoice`, `RiskChoice`, `IntegrationChoice`, `ProcessAction`, `GraylogEventField`) convert in the binding, as they did in `python.rs`.
4. **Everything Python moves.** The methods macro (`py_models!`), `ValidationError` and its constructor, the readers of Python values (`Reader`, `leaf`, `temporal`), `serde`-to-Python, `sdk_error_type` (the pydantic-core names `ValidationError.errors()` reports), the stub generation (`cargo xtask stubs`, now with no feature of the model crate) and the embedded-CPython tests all live in `bindings/python`. The facade loses its `python` and `stubs` features and `opentide::python`; `bindings/python` depends on `opentide-schema` for the types it wraps.
5. **Pydantic names stay Python's.** The engine reports its own codes (`ErrorKind::name()`); the binding maps them to the names the SDK has always reported. The model crate's own tests compare codes against the engine's names; the comparison with the recorded Pydantic `type`s is the binding's.
6. **The guard.** `cargo xtask check-layers` reads a `forbid_external` list per layer of `xtask/layers.toml`: no crate of the foundation, domain, application or facade layer may declare `pyo3`, `pyo3-*` or `pyo3_*`, in any dependency section. `bindings/python` is the one crate that depends on the model crate besides the facade (`also_may_depend_on`: its classes wrap the models, which the facade re-exports in part). `crates/opentide-schema/AGENTS.md` says so.
7. **`model_dump` and what uses it walk the Rust value** (`Dump`, generated by `py_model!` beside `Lift` from the same rows), never the getters.
8. **Docstrings** are the Rust doc comments, as they were: the model derive records each struct's and field's doc comment (`Model::DOC`, `FIELD_DOCS`) and the field types (`FIELD_TYPES`) behind the model crate's `reflect` feature, which only xtask turns on, so no engine build carries the strings; the generator writes them as `#[doc]` on the generated classes and getters, and the generated stub keeps its docstrings. A `syn` reader of the sources cannot see the structs the `revisions!` and `platform_block!` macros write (about two thirds of the models), nor resolve their field types; the derive sees them expanded.
9. **Caching nested wrappers** is a follow-up, not part of this change: it changes `rule.metadata is rule.metadata` to true and is not needed to restore parity.

## Consequences

- Python's behaviour is the same: class names, attributes, docstrings (the class's and each getter's, and the stub's), `model_validate`, `model_dump`, `model_copy`, `errors()`, `repr`, equality, hashing and pickling. `tests/test_package/test_public_api.py`, the SDK suite and the embedded-CPython tests (moved to the binding) pass unchanged in what they assert; the before/after differential over the corpus's object files and the oracle cases is in the pull request.
- The core crate has one build configuration, and `Model::FIELD_TYPES`, `DOC` and `FIELD_DOCS` are what the binding's generator asks of it, behind a `reflect` feature only xtask enables. They are reflection (the types and the docs as written), usable by the other generators (TypeScript's `.d.ts`), not a Python shape.
- The wrapper structs are not the model structs: Rust code outside the binding never sees them, and the facade's Python-facing functions that take a model (`render_rule`, `document_rule`) read the wrapper's `Arc`.
- Measured on the implementation (`scripts/bench_models.py`, same container and profile as the baseline): `model_validate` is the same (rule 14.8 µs against 16.3 µs), attribute access is 10 to 30 ns slower, and `model_dump` is 4.4 times faster (rule 4.7 µs against 20.5 µs; `by_alias, exclude_none` 2.6 µs against 16.8 µs), pickling 1.7 times and `model_copy` 2 times faster. The pull request has the full table.
- The generated file is committed (`--check` keeps it current), as `codegen`'s artifacts are. A new model is a row in the xtask's table and a regenerate; a missing row fails the completeness test.

## Evidence

- [#2498](https://github.com/opentidehq/opentide/issues/2498), [#2486](https://github.com/opentidehq/opentide/issues/2486); [ADR 0011](./0011-python-models.md), [ADR 0005](./0005-opentide-facade-crate.md).
- `scripts/bench_models.py` and `docs/internal/adr/0018-prototypes/`: the figures above (a prototype of each design, `development`'s classes as the baseline, one profile), and the same script before and after the change in its pull request.
- [ADR 0005](./0005-opentide-facade-crate.md), amended: `bindings/python` also depends on `opentide-schema`.
- PyO3 type stubs and return annotations: <https://pyo3.rs/v0.30.1/type-stub.html>.
