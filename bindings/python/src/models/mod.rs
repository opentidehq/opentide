//! The Tide models as Python classes (UC-1.9, #815; ADR 0011, ADR 0018):
//! every object model and platform block of `opentide-schema` as a frozen
//! `#[pyclass]` wrapper under its Pydantic name, with the Pydantic methods SDK
//! users call (`model_dump`, `model_dump_json`, `model_validate`,
//! `model_validate_json`, `model_copy`, `model_json_schema`), value equality and
//! hashing, a Pydantic-style `__repr__`, pickling, and the serialised names as
//! read-only aliases (`metadata.schema`).
//!
//! `opentide-schema` carries none of this: a wrapper holds `Arc<model>` and its
//! getters [`Lift`](lift::Lift) the fields. The classes are written by
//! `cargo xtask codegen` (`generated.rs`, from the models' derive); the methods
//! they share are [`methods::py_model`], and everything that reads a Python value
//! or reports an error is in this module too.
//!
//! Validation is the structural conversion (`opentide_schema::from_node`): a
//! Python value becomes a node tree and the model is built from it, so
//! `model_validate` reports every error with Pydantic's type, location and
//! message, raised as [`ValidationError`] (a `ValueError`, as Pydantic's is).
//!
//! The module `_native` exports [`models`] as `opentide._native.models`; the stub
//! is generated from it (`cargo xtask stubs`).

use pyo3::prelude::*;

pub mod error_types;
mod errors;
mod generated;
mod lift;
mod methods;
pub(crate) mod read;

#[allow(
    unused_imports,
    reason = "the SDK's one table of error names, read by the binding's tests"
)]
pub use error_types::sdk_error_type;
pub use errors::ValidationErrorClass;
pub use generated::models;

/// The module the classes say they belong to (`__module__`), which pickling
/// imports them from.
pub const MODULE: &str = "opentide._native.models";

/// Names the exported `models` submodule [`MODULE`] and puts it in
/// `sys.modules`, so `import opentide._native.models` and pickling find it.
/// `_native`'s initialisation calls it.
pub fn register(models: &Bound<'_, PyModule>) -> PyResult<()> {
    models.setattr("__name__", MODULE)?;
    models
        .py()
        .import("sys")?
        .getattr("modules")?
        .set_item(MODULE, models)
}
