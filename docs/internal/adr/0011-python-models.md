---
title: "0011: The Rust models in Python"
description: "UC-1.9: the Tide models are frozen PyO3 classes under their Pydantic names, re-exported by opentide.models, with the Pydantic methods SDK code calls, deprecation shims, delegation helpers and generated stubs; the CLI keeps its Pydantic models in the private opentide._models until UC-2 and UC-3."
---

# 0011: The Rust models in Python

| | |
|---|---|
| Status | Accepted (amended 2026-12-02: [#2486](https://github.com/opentidehq/opentide/issues/2486)). Partly superseded by [ADR 0018](./0018-python-binding-outside-the-model-crate.md): the classes are wrappers in `bindings/python`, not `#[pyclass]`es on the model crate's structs (decision 1), and the methods and the stub's inputs live there (decisions 2 and 3). The Python surface it decides stands. |
| Date | 2026-11-10 |
| Decision | UC-1.9 |
| Issues | [#815](https://github.com/opentidehq/opentide/issues/815), epic [#790](https://github.com/opentidehq/opentide/issues/790) |

## Context

The Tide model is Rust code ([ADR 0001](./0001-tide-model-as-rust-code.md)): `opentide-schema` holds every object model and platform block (UC-1.3, UC-1.4). Python reaches them nowhere yet. Invariant 7 of the plan keeps the SDK's import paths for one deprecation cycle, `opentide.models.*` among them, and UC-1.9 is the item that puts the Rust structs behind those names.

What SDK code calls on a model, found by searching `docs/sdk`, `tests/` and `src/opentide` (opentide 0.23):

| Pydantic surface | Where it is used |
|------------------|------------------|
| Field access, nested models, `metadata.schema` and a block's `.schema` (read-only aliases of `schema_id` and `platform_schema`) | `docs/sdk/models.md`, everywhere |
| `model_validate(dict)`, raising `ValidationError` with `errors()` | 28 test calls, 17 in `src` (the loaders, validation) |
| `model_dump(by_alias=..., exclude_none=...)` | 4 in tests, 16 in `src`; `docs/sdk/models.md` documents `model_dump(by_alias=True)["schema"]` |
| `model_dump(mode="json", ...)` | a platform block's in `deployment/preview.py`; 4 in tests (`test_flatten_mapping.py`) |
| `model_copy(update=..., deep=...)` | 11 in `src` (`bind_registry`, migrations, fixes) |
| `model_json_schema()`, `model_json_schema(by_alias=True)` | 4 in tests (`test_threat.py` passes `by_alias=True`), 6 in `src` (the generation pipeline) |
| `model_fields` (`FieldInfo`: annotation, default, `json_schema_extra`, docstring) | 13 in tests, 18 in `src` (generation, `core.object_fields` roles, `platform_statuses`) |
| `__schema_identifier__`, `schema_identifier()` | `docs/sdk/models.md`, the registry |
| Equality, hashing (frozen models), `repr`, pickling (`multiprocessing` in validation) | tests, `validation/session.py` |
| `DetectionRule.platform_statuses`, `displayed_severity`, `alert_severity` (properties), `platform_configs()` | deploy, documentation |
| Delegation: `bind_registry`, `validate`, `validate_query`, `run_query`, `deploy`, `document`, `promote`, `from_yaml_dict` | `docs/sdk/models.md`, `Opentide.Rules[...]` |
| `isinstance(rule, DetectionRule_v1_1)` → also a `DetectionRule` (Pydantic subclass) | `platforms/plugins.py`, plugins |

The Python CLI is still built on the Pydantic classes: 126 modules of `src/opentide` import `opentide.models`, the validation pipeline reads Pydantic's `ValidationError`, and the generation pipeline (`generation/`, 5.2k lines) reads `model_fields` and Pydantic's JSON Schema. `crates/AGENTS.md` keeps Pydantic as the CLI's authority for Tide objects until the workspace (UC-2) and the CLI (UC-3) move to Rust.

## Decision

1. **The classes.** Every object model, metadata model and platform block of `opentide-schema` (103 classes) is `#[pyclass(frozen, get_all, eq, name = "<Pydantic name>", module = "opentide._native.models")]` behind the crate's `python` feature: `DetectionRule`, `DetectionRule_v1_1`, `DetectionObjective`, `ThreatVector`, `ObjectMetadata`, `RuleMetadata`, `RuleConfigurations`, `SentinelConfig`, … Each one's attributes are Pydantic's, in Pydantic's order, under Pydantic's names (`objective.type`: the Rust field is `r#type`), which `tests/test_models/test_native_models.py` checks class by class. The binding (`bindings/python/`) exports them as `opentide._native.models`, registered in `sys.modules`.
2. **The methods** (`crates/opentide-schema/src/python.rs`, one macro for every class, so no class differs):

   | Pydantic | Rust class |
   |----------|------------|
   | field access | `get_all`: a nested model is its class, a union member that is a model is its class (`ElasticConfig.severity`), anything free-form is plain Python data (`dict` in the document's order, `list`, `str`, `int`, `float`, `bool`, `None`) |
   | `.schema` aliases | a read-only `schema` property on the eleven classes whose serialised name differs from the attribute (`ObjectMetadata`, `RuleMetadata`, the nine platform blocks); the Python suite checks that every such field has one. No `__getattr__`: a misspelt attribute is an `AttributeError` at run time and an error for `ty` |
   | `model_validate(obj)` | the structural conversion (UC-1.2): every error, with Pydantic's `type`, `loc` and `msg`; raises `opentide._native.models.ValidationError`, a `ValueError` with `errors()`, `error_count()` and `title`. A `date` or `datetime` reads as `core.io` writes it (ISO 8601, a UTC offset as `Z`); a model (Rust or Pydantic) reads as its `model_dump(by_alias=True, exclude_none=True)`. A value no document can hold is a `ValidationError` too, at its location, never an `OverflowError` or a `TypeError`: an `int` outside 64 bits (`int_parsing_size`), a `str` with lone surrogates (`string_unicode`, Pydantic's), any other type (`is_instance_of`), a value nested past the reader's depth limit or holding itself (`recursion_loop`); the other errors of the input are still reported |
   | `model_validate_json(text)` | `json.loads`, then `model_validate` |
   | `model_dump(mode=, by_alias=, exclude_none=)`, `model_dump_json(..., indent=)` | the same dictionaries as Pydantic's, checked on every fixture object. `mode="json"` and `mode="python"` give the same values: every field already holds what JSON holds (`DetectionRule.file` is a `str`, dates are the loader's text); another mode is a `ValueError`. `model_dump_json` keeps non-ASCII text as it is |
   | `model_copy(update=, deep=)` | the dump with `update` applied, **validated** (Pydantic does not validate `update`); an unknown field is a `ValueError`. `deep` changes nothing: the models are immutable |
   | `model_json_schema(by_alias=True, mode="validation")` | schemars' schema (draft 2020-12), the one UC-1.8 generates from; it is not Pydantic's. It names fields by their serialised names, which is Pydantic's default `by_alias=True`; `by_alias=False` is a `ValueError`. `mode` is `"validation"` or `"serialization"`, which describe the same document |
   | `__schema_identifier__`, `schema_identifier()` | on the four object revisions and the nine platform blocks |
   | `==`, `hash`, `repr`, pickling | by value: `hash` is consistent with `==` (mappings in another order are equal and hash alike, as `dict`s); `repr` is Pydantic's text, field by field; pickling rebuilds through `model_validate` |
   | `platform_statuses`, `displayed_severity`, `alert_severity`, `platform_configs()` | the same, on `DetectionRule` and `DetectionRule_v1_1` |
   | `model_fields`, `model_construct`, `model_rebuild`, `model_post_init` | deprecation shims for one minor release, each with a `DeprecationWarning` naming the class and what replaces it: `model_fields` (a descriptor, so `Model.model_fields` warns) maps each attribute to its serialised name (`__tide_fields__` lists them; the field metadata is in `model_json_schema()`); `model_construct(**values)` is `model_validate(values)`, validated; `model_rebuild()` and `model_post_init()` do nothing |

3. **The stubs are generated.** PyO3 compiles a description of every class into the extension when its `experimental-inspect` feature is on (`opentide-native`'s `stubs` feature, never in a wheel); `cargo xtask stubs` builds that extension, reads it back with `pyo3-introspection` (the crate `maturin generate-stubs` uses) and writes `src/opentide/_native/models.pyi`. The stub is complete: it declares every class and `ValidationError`, has an `__all__`, and no `__getattr__` on the module or a class, so `ty` reports a misspelt attribute or an import of a name the module does not have. `src/opentide/_native.pyi` became `src/opentide/_native/__init__.pyi` (still written by hand for the engine's functions) so that the generated module has a file of its own. `ty` reads the stub; CI's `schema` workflow runs `cargo xtask stubs --check`.
4. **`opentide.models` re-exports the Rust classes; the CLI's Pydantic models are `opentide._models`.** The Pydantic package moved, unchanged, to the private `opentide._models`, and every CLI module imports it from there (a rename: no CLI code reads a Rust class). `opentide.models` is a new package of Python modules that import from `opentide._native.models`:
   - `opentide.models` and its submodules `rule`, `objective`, `threat`, `metadata`, `platform`, `platform_configs` and `response` export the Rust class of each Pydantic class those modules held, and `ValidationError`.
   - Their other names are the Pydantic package's: the result models and object-type constants (`ValidationResult`, `CORE_OBJECT_TYPES`, …) as they were; the Pydantic machinery (`TideModel`, `TideField`, `field_json_schema_extra`, `TideRegistry`, `PlatformConfigBase`, `PLATFORM_CONFIG_MODELS`, …) through a module `__getattr__` with a `DeprecationWarning`, for one minor release.
   - A submodule the package does not define (`opentide.models.results`, `.configuration`, `.deployment_enums`, `.object_types`, `.schema_registry`, …: none holds a Tide model) is the `opentide._models` module of that name, the same module object, through a meta-path finder (`opentide/models/_compat.py`). The language server's catalog script and plugins that import them keep working, and their classes are the CLI's.
   - Importing the package loads neither Pydantic nor `opentide._models`: about 8 ms, against 200 ms before. The finder avoids `importlib.abc`, which alone costs about 18 ms.
5. **The delegation helpers are functions** (`opentide.models.delegation`): a frozen PyO3 class cannot be subclassed, so `rule.validate()`, `validate_query`, `run_query`, `deploy`, `document` and `promote` become `validate(rule, *, registry=None)` and so on, and `from_yaml_dict(document, *, file=None)` reads a document into the Rust class its `metadata.schema` names. Each is thin: `to_pydantic(model)` hands the CLI's code the same object as its Pydantic model (the dump, validated by the Pydantic class of the same name; a rule keeps its `file`), and the helper returns what the Pydantic method returns. The facade's `Opentide.render_rule`, `document_rule` and `validate_rule` take a Rust rule too.

## Consequences

- SDK code that imports a Tide model from `opentide.models` gets the Rust class; the CHANGELOG's **Upgrade** and **Breaking** entries list what changes. `import opentide.models` takes about 8 ms (`python -X importtime`), within the 30 ms budget.
- Differences from the Pydantic classes, each tested:
  - `DetectionRule_v1_1` is not a subclass of `DetectionRule` (a PyO3 class can extend another only by embedding its struct, and the two revisions' `metadata` types differ); `isinstance(rule, (DetectionRule, DetectionRule_v1_1))` replaces `isinstance(rule, DetectionRule)`.
  - `DetectionRule.file` is a `str`, where Pydantic holds a `Path`.
  - `model_copy(update=...)` validates the copy.
  - `model_json_schema()` is schemars' document, not Pydantic's (UC-1.8 owns the generated schemas).
  - `ValidationError` is not Pydantic's: `errors()` holds `type`, `loc`, `msg`, and `input` and `ctx` where the Rust model records them; Pydantic's `url` is not there.
  - Free-form mappings (`platforms`, Sentinel's and Defender's `let`, Elastic's `meta`, `query`, `notify`, `respond`, `filters`, `references.internal`, threat `chaining`) are ordered maps (`IndexMap`) in Rust too, so they read back in the document's order, as a Python `dict` does; they were `BTreeMap`s, sorted by key.
  - A value no document can hold (above) reports Pydantic's location, with the type and message of the Rust reader: Pydantic accepts an integer of any size, and names the expected type of the field rather than the value's.
  - `model_json_schema(by_alias=False)` is refused: the schema is generated with the serialised names.
- ValidationError is a `create_exception!` type: abi3 below Python 3.12 cannot subclass an exception with a Rust class, so `errors()`, `error_count()` and `title` are attributes of the instance, and PyO3's introspection cannot describe the class. The module exports it through a value whose type is `type[ValueError]` (`ValidationErrorClass` in `python.rs`), so the stub declares `ValidationError: Final[type[ValueError]]`: `except ValidationError` type-checks, and `errors()` on the caught error is an attribute a type checker does not see (the Python suite reads it with a `ty: ignore` and its reason).
- `isinstance(rule, DetectionRule)` for a `DetectionRule_v1_1` cannot be shimmed: an `isinstance` override needs a metaclass, which a PyO3 class cannot have. It is a difference, listed above, and an **Upgrade** entry.
- The registry (`Opentide.Rules`, `Threats`, `Objectives`) and the loaders still build the CLI's Pydantic models: `isinstance(Opentide.Rules[uuid], opentide.models.DetectionRule)` is false. The `docs/sdk` snippets that read objects through the registry read Pydantic objects with the same attributes; the ones that name a class read the Rust class. The registry builds Rust objects when the workspace moves to Rust (UC-2).
- The stub build compiles PyO3 a second time with another feature set, in the `develop` profile `uv sync` uses, so locally only PyO3, `opentide-schema` and the extension rebuild.

## Amendment (#2486): the Pydantic shape stays in the binding

ADR 0011 kept Pydantic's public surface so SDK code kept working, and that compatibility leaked into the engine: it named its errors in pydantic-core's vocabulary and worded its messages the way pydantic-core does. The owner's policy since: **no legacy Python shape in the Rust core; any compatibility the Python SDK needs lives in the Python binding** (`crates/opentide-schema/src/python.rs`, `bindings/python/`, `src/opentide/`). What this ADR decided about the SDK's surface stands; what changes is where it is implemented.

- **The engine has its own error codes.** `ErrorKind::name()` is opentide's code: `ExpectedType` (`expected_string`, `unparsable_integer`, ...) and `ValueRule` (`not_a_literal`, `too_few_items`, ...); a missing key is `missing_field` and an unknown one `unknown_key`, the CLI's codes.
- **One table maps them for the SDK.** `opentide_schema::python::sdk_error_type` gives `ValidationError.errors()` the pydantic-core `type` it has always shown, so SDK output is unchanged. It is the only place that spells those names. `xtask/tests/engine_vocabulary.rs` fails on the word in `crates/*/src` outside the Python layer.
- **The deprecation shims are gone** (decision 3's `model_fields`, `model_construct`, `model_rebuild`, `model_post_init`): they had one minor release.
- **Still open:** the messages are the retired Python models' wording, and `errors()` reports them as `msg`; moving them to opentide's own wording, with the binding rendering the SDK's `msg`, is the rest of #2486.

## Needs a maintainer

- The registry and the loaders build Pydantic objects until UC-2: SDK code that reads `Opentide.Rules[uuid]` and checks it against `opentide.models.DetectionRule` sees a different class. Either accept that for the releases between this item and UC-2 (the CHANGELOG's **Upgrade** entry says so), or have the facade return Rust objects earlier, which moves the registry's callers (deploy, documentation, validation) onto them.
- The Pydantic methods SDK code calls on registry objects are unchanged; the shims are on the Rust classes only.

## Evidence

- Plan §3 invariant 7, §4 "The model", D-2; [ADR 0001](./0001-tide-model-as-rust-code.md).
- `tests/test_models/test_native_models.py`: every Rust class against its Pydantic class (names, fields, serialised names, identifiers); every object file under `tests/fixtures` (50) read by both, with equal `model_dump` in four modes and equal `repr`; 221 cases of `objects_cases.toml` and `platform_cases.toml` with identical errors (`type`, `loc`, `msg`).
- `crates/opentide-schema/tests/python_models.rs`: the classes in an embedded CPython: frozen (a compile-time assertion and `setattr`), equality and hashing, pickling, copies (an update names attributes: `schema` is refused before validation), every error at once, the message's count and `<root>`, `input` and `ctx`, values no document holds, `mode` and `by_alias`, non-ASCII JSON.
- `tests/test_models/test_native_models.py` also compares each error's `input` and `ctx` with Pydantic's on the oracle cases, and checks the stub is complete (no `__getattr__`, `ValidationError` declared, `__all__`).
- `cargo test -p xtask stubs`: `--check` passes on the generated text only; a stale or missing stub is reported with the diff from the file to the generated text.
- Import time, `python -X importtime -c "import opentide.models"`: 8.0 ms to 8.8 ms (warm, five runs), against 200 ms to 250 ms with the Pydantic package; `tests/test_models/test_public_models.py` checks that the import loads no Pydantic, PyYAML, `opentide._models`, `opentide.core` or `opentide.loading`.
- `tests/test_models/test_public_models.py`: every Rust class exported by the package and by the module its Pydantic class was in; the kept, deprecated and aliased names; the delegation helpers against a recording registry; the facade with a Rust rule. `crates/opentide-schema/tests/python_models.rs`: each deprecated method warns, names its class and still works.
- PyO3 type stubs: <https://pyo3.rs/v0.30.1/type-stub.html>; abi3 and exception subclasses: <https://pyo3.rs/v0.30.1/building-and-distribution.html#py_limited_apiabi3>.
