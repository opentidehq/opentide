#### `opentide-schema`
- **`opentide-schema` and the engine crates depend on no PyO3** ([opentide#2498](https://github.com/opentidehq/opentide/issues/2498)). The model crate lost its `python` and `stubs` features, its `pyo3` dependency and every `pyclass` attribute; the facade lost its `python` and `stubs` features and `opentide::python`. `cargo xtask check-layers` fails on `pyo3*` in any engine crate.
  - `opentide_schema::from_node::Model` has a new required constant, `FIELD_TYPES`: each field's Rust type as the struct writes it, which `#[derive(FromNode)]` writes
