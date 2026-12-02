# ADR 0018's prototypes

Throwaway code the design was chosen on ([ADR 0018](../0018-python-binding-outside-the-model-crate.md)); nothing here is built by the workspace.

- `wrapper_prototype.rs`: design (a), hand-written wrappers of `ObjectMetadata`, `Organisation`, `RuleMetadata` and `RuleV1_1`, with the nested wrapper built per access and cached (`PyOnceLock`). Build it as a `cdylib` named `_proto` in a package of its own (`[workspace]` empty, `pyo3` 0.30 with `abi3-py311` and `indexmap`, `opentide-schema` by path, `serde_json`) with `cargo build --profile develop`, the workspace's `profile.develop`.
- `bench_wrapper_prototype.py <dir with _proto.so>`: its attribute access beside the baseline classes.
- `gen_dataclasses.py`: design (b), the frozen dataclasses generated from the classes' JSON Schema, run with the baseline extension importable; `scripts/bench_models.py --module <the generated module>` measures it.
