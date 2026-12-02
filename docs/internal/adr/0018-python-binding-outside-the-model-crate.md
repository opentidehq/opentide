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

A prototype of each, on the three models the issue names, against the current implementation on `development` (the `#[pyclass]` on the struct, "baseline"): `DetectionRule_v1_1` (the corpus's Sentinel rule, as `rule::1.1` with `reviewed`), `ObjectMetadata` and `SentinelConfig`. `scripts/bench_models.py` runs the operations (best of five loops; nanoseconds per call; this container, Python 3.13, the `develop` profile for the baseline and `release` for the prototype):

| ns per call | baseline (struct is the class) | (a) wrapper, clone per access | (a) wrapper, nested wrapper cached | (b) dataclass |
|---|--:|--:|--:|--:|
| scalar attribute (`rule.name`) | 35–45 | 46–59 | 46–59 | 40 |
| list attribute (`rule.techniques`) | 52–64 | 73–89 | 73–89 | 40 |
| nested model (`rule.metadata`) | 220–320 | 236–298 | **29–34** | **41** |
| nested model (`meta.organisation`) | 80–112 | 100–116 | **29–44** | **32** |
| `rule.configurations` (a large nested block) | 460–530 | 216–268 | n/a | 41 |
| `model_validate(rule)` | 16,300 | same path | same path | 60,800 (Rust validation, dump, build) |
| `model_validate(ObjectMetadata)` | 4,500 | same path | same path | 8,000 |
| `model_validate(SentinelConfig)` | 4,600 | same path | same path | 22,800 |
| `model_dump(rule)` | 20,500 | same getters | same getters | 5,700 (Python walk) |
| `==` (rule) | 116 | `Arc` compare | `Arc` compare | 1,800 (dataclass tuple compare) |
| `hash` | 5,500 | as baseline | as baseline | unhashable: `dict`/`list` fields, needs custom code |
| pickle round trip | 59,900 | as baseline | as baseline | 49,900 |

What the table says:

- **Attribute access.** A wrapper getter costs about 10 to 20 ns more than `get_all` on the struct (the `Arc` indirection and one more allocation for a nested value): the same order. A nested model a getter clones each time costs the same as the baseline; **caching the built nested wrapper** (a `PyOnceLock` in the frozen wrapper, the child built once) makes it 29 to 44 ns, as fast as a plain Python attribute, because a frozen model never changes. The dataclass wins plain attribute access by a few ns only; the cache closes the nested gap.
- **`model_validate`.** (a) keeps the baseline's path (the structural conversion reads the Python value, the wrapper is `Arc::new(model)`): 16 µs for a rule. (b) pays Rust validation, then converting to Python values, then one Python constructor call per nested object: 2 to 5 times slower on the three models, and the whole workload of the SDK's loaders and validation is `model_validate`.
- **`model_dump`.** The baseline walks the fields by `getattr`, which is slow whatever the design; the dataclass number shows what a direct walk costs (5.7 µs). (a) keeps the walk in this change (the classes' behaviour is the point of it); dumping straight from the `Arc`'d value, through serde, is an optimisation the design leaves open and (b) does not offer.
- **Equality and hashing.** (a) compares `Arc`s by value in Rust; (b) needs hand-written `__eq__` and `__hash__` for the `dict` and `list` fields, plus `Rust`'s own copy of the same rules for the models it takes from Python (`Opentide.render_rule`).

### Stubs for `ty`

- (a) The stub is introspected from the compiled extension (PyO3's `experimental-inspect`), as it is today: every getter's type is the return type's `OUTPUT_TYPE`, so the stub is exact where the wrapper types say so, and the stub has no `__getattr__`.
- (b) The stub is the dataclass source itself, which `ty` reads natively; the generator writes the annotations from the JSON Schema. It is the better stub for plain fields, and no better for the unions with model members, the ordered free-form mappings (`dict` in the document's order) and the Rust-only classes (`ValidationError`), which the generator has to describe by hand either way.

### Maintenance

- (a) One generator input (the Rust field types, read from the models' derive: `Model::FIELD_TYPES`) and one macro (`py_models!`, the existing methods macro, adapted to wrapper structs). Everything else a model needs, in Rust, is already there: the validators, the repr rules and the readers of Python values are the binding's one copy.
- (b) A second type system in Python (dataclass classes, `__eq__`, `__hash__`, `__repr__`, `__reduce__`, `model_dump`, `model_copy`, the `schema` aliases) beside the Rust one, with a generator from JSON Schema that has to know which `anyOf`s are model unions. Anything the facade takes from Python (`Opentide.render_rule`, the plugins' payloads) goes back through the Python-to-node reader, per call. Pickling by class path ties the class's `__module__` to a Python module, which `opentide._native.models` is not.

## Decision

1. **The binding is design (a).** `bindings/python` defines the classes: one frozen `#[pyclass]` per model, named as the Pydantic class (`DetectionRule_v1_1`, `ObjectMetadata`, ...), in `opentide._native.models`, around `Arc<opentide_schema::T>`. `opentide-schema` knows nothing of them: no `pyo3`, no `python` or `stubs` feature, no `pyclass` or `unsafe_derive_deserialize` attribute, and its description no longer mentions PyO3.
2. **Generated, not hand-written.** `cargo xtask codegen` writes `bindings/python/src/models/generated.rs` from the models' Rust types: for each model, its class name, its fields (attribute and serialised name, in declaration order) and each field's Rust type, read from the derive's `Model` trait (`CLASS`, `FIELDS`, `FIELD_TYPES`). `cargo xtask codegen --check` fails when the file is stale, as it does for the other generated artifacts. The classes are listed once, in `xtask/src/pymodels.rs`, with the types that are values and not classes (the literal enums and the unions); a field whose type neither list names fails the generation with the model and the field, and a test holds every registered platform block to a class.
3. **A getter lifts its field.** `Lift` (in the binding) maps a core type to the Python-facing one: a scalar to itself, `Option`, `Vec` and `IndexMap` to the same container of the lifted element, a model to its wrapper (`Arc::new(value.clone())`), a core value that is none of those (`Any`, `Version`, the literal enums, the unions) to a newtype of the binding that converts it. The getter's declared return type is the lifted type, so PyO3's introspection writes the stub from it. The unions with a model member (`SeverityChoice`, `RiskChoice`, `IntegrationChoice`, `ProcessAction`, `GraylogEventField`) convert in the binding, as they did in `python.rs`.
4. **Everything Python moves.** The methods macro (`py_models!`), `ValidationError` and its constructor, the readers of Python values (`Reader`, `leaf`, `temporal`), `serde`-to-Python, `sdk_error_type` (the pydantic-core names `ValidationError.errors()` reports), the stub generation (`cargo xtask stubs`, now with no feature of the model crate) and the embedded-CPython tests all live in `bindings/python`. The facade loses its `python` and `stubs` features and `opentide::python`; `bindings/python` depends on `opentide-schema` for the types it wraps.
5. **Pydantic names stay Python's.** The engine reports its own codes (`ErrorKind::name()`); the binding maps them to the names the SDK has always reported. The model crate's own tests compare codes against the engine's names; the comparison with the recorded Pydantic `type`s is the binding's.
6. **The guard.** `cargo xtask check-layers` reads a `forbid_external` list per layer of `xtask/layers.toml`: no crate of the foundation, domain, application or facade layer may declare `pyo3`, `pyo3-*` or `pyo3_*`, in any dependency section. `bindings/python` is the one crate that depends on the model crate besides the facade (`also_may_depend_on`: its classes wrap the models, which the facade re-exports in part). `crates/opentide-schema/AGENTS.md` says so.
7. **Caching nested wrappers** is not part of this change: the first implementation keeps the baseline's behaviour, a nested getter builds a new object each time. The measurement above shows the `PyOnceLock` per nested field takes a nested access from 250 ns to 30 ns; it changes `rule.metadata is rule.metadata` to true, which the SDK never relied on, and is a follow-up the generator already has the information for.

## Consequences

- Python's behaviour is the same: class names, attributes, `model_validate`, `model_dump`, `model_copy`, `errors()`, `repr`, equality, hashing and pickling. `tests/test_package/test_public_api.py`, the SDK suite and the embedded-CPython tests (moved to the binding) pass unchanged in what they assert; the before/after differential over the corpus's object files and the oracle cases is in the pull request.
- The core crate has one build configuration, and `Model::FIELD_TYPES` is the one thing the binding's generator asks of it. It is reflection (the type as written), usable by the other generators (TypeScript's `.d.ts`), not a Python shape.
- The wrapper structs are not the model structs: Rust code outside the binding never sees them, and the facade's Python-facing functions that take a model (`render_rule`, `document_rule`) read the wrapper's `Arc`.
- Measured on the implementation (`scripts/bench_models.py`, same container): `model_validate` is the same (rule 15.0 µs against 16.3 µs, within noise), attribute access is 10 to 30 ns slower, and `model_dump` is up to 40% slower (rule 29 µs against 20.5 µs, `by_alias, exclude_none` 23.5 µs against 16.8 µs), because every field goes through a getter that clones it. Dumping from the `Arc`'d value through serde, which the design leaves open, removes that; it and the nested-wrapper cache of decision 7 are the follow-ups.
- The generated file is committed (`--check` keeps it current), as `codegen`'s artifacts are. A new model is a row in the xtask's table and a regenerate; a missing row fails the completeness test.

## Evidence

- [#2498](https://github.com/opentidehq/opentide/issues/2498), [#2486](https://github.com/opentidehq/opentide/issues/2486); [ADR 0011](./0011-python-models.md), [ADR 0005](./0005-opentide-facade-crate.md).
- `scripts/bench_models.py`: the figures above (a prototype of each design, `development`'s classes as the baseline), and the same script before and after the change in its pull request.
- PyO3 type stubs and return annotations: <https://pyo3.rs/v0.30.1/type-stub.html>.
