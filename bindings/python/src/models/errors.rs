//! `ValidationError`, the exception `model_validate` raises: a `ValueError`
//! whose instances carry `errors()`, `error_count()` and `title`.

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyTuple, PyType};

use opentide_schema::error::{PathSegment, SchemaError};

pyo3::create_exception!(
    opentide._native.models,
    ValidationError,
    PyValueError,
    "A model's input does not fit it. `errors()` lists every error as Pydantic's \
     `ValidationError.errors()` does (`type`, `loc`, `msg`, and `input` and `ctx` when the error \
     has them), `error_count()` counts them and `title` names the class."
);

fn error_dict<'py>(py: Python<'py>, error: &SchemaError) -> PyResult<Bound<'py, PyDict>> {
    let dict = PyDict::new(py);
    dict.set_item(
        "type",
        super::error_types::sdk_error_type(error.kind).unwrap_or("value_error"),
    )?;
    let mut location = Vec::with_capacity(error.path.len());
    for segment in &error.path {
        location.push(match segment {
            PathSegment::Key(key) => key.into_pyobject(py)?.into_any(),
            PathSegment::Index(index) => index.into_pyobject(py)?.into_any(),
        });
    }
    dict.set_item("loc", PyTuple::new(py, location)?)?;
    dict.set_item("msg", super::error_types::sdk_message(error))?;
    if let Some(input) = &error.input {
        dict.set_item("input", input)?;
    }
    if !error.context.is_empty() {
        let context = PyDict::new(py);
        for (key, value) in &error.context {
            context.set_item(key, value)?;
        }
        dict.set_item("ctx", context)?;
    }
    Ok(dict)
}

/// The exception's text: one line per error, its dotted location and its
/// message (the message alone at the root). `errors()` holds each error's
/// type, location and context.
fn message(errors: &[SchemaError]) -> String {
    errors
        .iter()
        .map(|error| {
            if error.path.is_empty() {
                super::error_types::sdk_message(error)
            } else {
                format!(
                    "{}: {}",
                    error.field_path().join("."),
                    super::error_types::sdk_message(error)
                )
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The [`ValidationError`] for `errors`, with `errors()`, `error_count()`
/// and `title` (abi3 cannot subclass an exception with a Rust class, so they
/// are attributes of the instance).
pub(super) fn raise(py: Python<'_>, title: &str, errors: &[SchemaError]) -> PyErr {
    let build = || -> PyResult<PyErr> {
        let list = PyList::empty(py);
        for error in errors {
            list.append(error_dict(py, error)?)?;
        }
        let error = ValidationError::new_err(message(errors));
        let value = error.value(py);
        let functools = py.import("functools")?;
        let deepcopy = py.import("copy")?.getattr("deepcopy")?;
        value.setattr(
            "errors",
            functools.call_method1("partial", (deepcopy, &list))?,
        )?;
        value.setattr(
            "error_count",
            functools.call_method1("partial", (py.import("builtins")?.getattr("len")?, &list))?,
        )?;
        value.setattr("title", title)?;
        Ok(error)
    };
    build().unwrap_or_else(|error| error)
}

/// [`ValidationError`]'s class, as `opentide._native.models` exports it.
///
/// PyO3's introspection cannot describe a `create_exception!` type (and
/// abi3 below Python 3.12 cannot subclass an exception with a `#[pyclass]`),
/// so the module exports the class through this value, whose type hint
/// (`type[ValueError]`) declares it in the generated stub: the stub stays
/// complete, without a module `__getattr__` that would type every unknown
/// name. `errors()`, `error_count()` and `title` are attributes of each
/// instance (see [`raise`]).
#[doc(hidden)]
pub struct ValidationErrorClass;

impl<'py> IntoPyObject<'py> for ValidationErrorClass {
    type Target = PyType;
    type Output = Bound<'py, PyType>;
    type Error = std::convert::Infallible;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = pyo3::type_hint_subscript!(
        pyo3::type_hint_identifier!("builtins", "type"),
        pyo3::type_hint_identifier!("builtins", "ValueError")
    );

    fn into_pyobject(self, py: Python<'py>) -> Result<Self::Output, Self::Error> {
        Ok(py.get_type::<ValidationError>())
    }
}
