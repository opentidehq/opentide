//! The methods every model class has (`py_models!`) and the functions they
//! call. One macro for every class, so no class differs.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyType};
use serde::Serialize;

use opentide_schema::from_node::{Context, FromNode, Model};

use super::errors::raise;
use super::read::{Reader, json_to_py};
use super::MODULE;

/// A wrapper class: the model it holds, behind an `Arc` (a frozen class is
/// cloned by reference count).
pub trait Wrapper: PyClass<Frozen = pyo3::pyclass::boolean_struct::True> + Sync + Clone {
    /// The model crate's type.
    type Core: FromNode + Model + Serialize + schemars::JsonSchema + Clone;

    /// The model.
    fn core(&self) -> &Self::Core;

    /// The wrapper of `core`.
    fn wrap(core: Self::Core) -> Self;
}

/// `model_dump`: every field by attribute name (by serialised name with
/// `by_alias`), nested models dumped, `None` kept unless `exclude_none`.
pub fn dump<'py, W: Wrapper>(
    this: &Bound<'py, PyAny>,
    by_alias: bool,
    exclude_none: bool,
) -> PyResult<Bound<'py, PyDict>> {
    let py = this.py();
    let dict = PyDict::new(py);
    for (attribute, serialised) in <W::Core as Model>::FIELDS {
        let value = this.getattr(*attribute)?;
        if exclude_none && value.is_none() {
            continue;
        }
        let key = if by_alias { serialised } else { attribute };
        dict.set_item(*key, dump_value(&value, by_alias, exclude_none)?)?;
    }
    Ok(dict)
}

fn dump_value<'py>(
    value: &Bound<'py, PyAny>,
    by_alias: bool,
    exclude_none: bool,
) -> PyResult<Bound<'py, PyAny>> {
    let py = value.py();
    if value.get_type().module()?.to_str()? == MODULE && value.hasattr("model_dump")? {
        let options = PyDict::new(py);
        options.set_item("by_alias", by_alias)?;
        options.set_item("exclude_none", exclude_none)?;
        return value.call_method("model_dump", (), Some(&options));
    }
    if let Ok(list) = value.cast::<PyList>() {
        let out = PyList::empty(py);
        for item in list.iter() {
            out.append(dump_value(&item, by_alias, exclude_none)?)?;
        }
        return Ok(out.into_any());
    }
    if let Ok(dict) = value.cast::<PyDict>() {
        let out = PyDict::new(py);
        for (key, item) in dict.iter() {
            out.set_item(key, dump_value(&item, by_alias, exclude_none)?)?;
        }
        return Ok(out.into_any());
    }
    Ok(value.clone())
}

/// `ClassName(field=value, ...)`, each value's `repr`, as Pydantic writes it.
pub fn repr<W: Wrapper>(this: &Bound<'_, PyAny>) -> PyResult<String> {
    let mut parts = Vec::with_capacity(<W::Core as Model>::FIELDS.len());
    for (attribute, _) in <W::Core as Model>::FIELDS {
        let value = this.getattr(*attribute)?;
        parts.push(format!("{attribute}={}", value.repr()?.to_str()?));
    }
    Ok(format!(
        "{}({})",
        <W::Core as Model>::CLASS,
        parts.join(", ")
    ))
}

/// A hash of the value, consistent with `==`: equal models serialise alike.
pub fn hash_of<W: Wrapper>(value: &W) -> PyResult<u64> {
    // Through `serde_json::Value`, whose maps sort their keys: two mappings
    // equal in another order (`==` ignores it, as for a `dict`) hash alike.
    let text = serde_json::to_value(value.core())
        .map_err(|error| PyValueError::new_err(error.to_string()))?
        .to_string();
    let mut hasher = DefaultHasher::new();
    text.hash(&mut hasher);
    Ok(hasher.finish())
}

/// `model_validate`: an instance of the class as is; anything else read
/// through the structural conversion, every error raised at once.
pub fn validate<W: Wrapper>(class: &Bound<'_, PyType>, value: &Bound<'_, PyAny>) -> PyResult<W> {
    if let Ok(same) = value.cast::<W>() {
        return Ok(same.get().clone());
    }
    let mut reader = Reader::default();
    let node = reader.read(value, 0)?;
    let mut cx = Context::new();
    let model = <W::Core as FromNode>::from_node(&node, &mut cx);
    let errors = reader.merge(cx.into_errors());
    match model {
        Some(model) if errors.is_empty() => Ok(W::wrap(model)),
        _ => Err(raise(class.py(), <W::Core as Model>::CLASS, &errors)),
    }
}

/// `model_copy`: the dump, `update` applied over it, validated again. A
/// copy that does not fit the model raises rather than holding an invalid
/// value (Pydantic does not validate `update`).
pub fn copy<W: Wrapper>(this: &Bound<'_, W>, update: Option<&Bound<'_, PyDict>>) -> PyResult<W> {
    let Some(update) = update.filter(|update| !update.is_empty()) else {
        return Ok(this.get().clone());
    };
    let dumped = dump::<W>(this.as_any(), false, true)?;
    for (key, value) in update.iter() {
        let key: String = key.extract()?;
        // An update names attributes; the conversion reads the serialised
        // names, and takes an alias's attribute name too.
        if !<W::Core as Model>::FIELDS
            .iter()
            .any(|(attribute, _)| *attribute == key)
        {
            return Err(PyValueError::new_err(format!(
                "{} has no field {key:?}",
                <W::Core as Model>::CLASS
            )));
        }
        dumped.set_item(key, value)?;
    }
    validate::<W>(&this.as_any().get_type(), dumped.as_any())
}

/// The model's JSON Schema (schemars, draft 2020-12).
pub fn json_schema<W: Wrapper>(py: Python<'_>) -> PyResult<Bound<'_, PyDict>> {
    let schema = schemars::schema_for!(W::Core);
    Ok(json_to_py(py, schema.as_value())?.cast_into::<PyDict>()?)
}

/// `model_dump`'s and `model_dump_json`'s `mode`: `"python"` or `"json"`.
/// The two give the same values: every field already holds what JSON holds
/// (`DetectionRule.file` is a `str`, a date the text the loader writes).
pub fn dump_mode(mode: &str) -> PyResult<()> {
    match mode {
        "python" | "json" => Ok(()),
        other => Err(PyValueError::new_err(format!(
            "mode must be 'python' or 'json', not {other:?}"
        ))),
    }
}

/// `model_json_schema`'s arguments: the schema names the fields by their
/// serialised names (`by_alias=True`, Pydantic's default) and describes what
/// validation reads and serialisation writes alike.
pub fn json_schema_options(by_alias: bool, mode: &str) -> PyResult<()> {
    if !by_alias {
        return Err(PyValueError::new_err(
            "model_json_schema names the fields by their serialised names only (by_alias=True)",
        ));
    }
    match mode {
        "validation" | "serialization" => Ok(()),
        other => Err(PyValueError::new_err(format!(
            "mode must be 'validation' or 'serialization', not {other:?}"
        ))),
    }
}

/// One model class: its wrapper, the Pydantic methods, and a getter for each
/// field. Written by `cargo xtask codegen` in `generated.rs`:
///
/// ```ignore
/// py_model! {
///     RuleV1_1 = schema::objects::rule::RuleV1_1, "DetectionRule_v1_1";
///     identifier = schema::objects::rule::RuleV1_1::SCHEMA_IDENTIFIER;
///     schema_alias = ;
///     rule = true;
///     fields { name: String, metadata: schema::objects::metadata::RuleMetadata, }
/// }
/// ```
///
/// `identifier` (an expression, or nothing) gives the class `__schema_identifier__` and
/// `schema_identifier()`; `schema_alias = field: type` gives it `schema`,
/// the serialised name of `field`, as a read-only attribute; `rule = true` the
/// rule's properties (`platform_statuses`, `displayed_severity`,
/// `alert_severity`, `platform_configs()`).
macro_rules! py_model {
    (
        $wrapper:ident = $core:ty, $class:literal;
        identifier = $($identifier:expr)?;
        schema_alias = $($alias_field:ident : $alias_ty:ty)?;
        rule = $rule:tt;
        fields { $($field:ident : $field_ty:ty,)* }
    ) => {
        #[doc = concat!("`", $class, "`: a frozen wrapper of [`", stringify!($core), "`].")]
        #[::pyo3::pyclass(frozen, eq, name = $class, module = "opentide._native.models")]
        #[derive(Clone, PartialEq)]
        pub struct $wrapper(pub ::std::sync::Arc<$core>);

        impl $crate::models::methods::Wrapper for $wrapper {
            type Core = $core;

            fn core(&self) -> &$core {
                &self.0
            }

            fn wrap(core: $core) -> Self {
                Self(::std::sync::Arc::new(core))
            }
        }

        impl $crate::models::lift::Lift for $core {
            type Out = $wrapper;

            fn lift(&self) -> $wrapper {
                $wrapper(::std::sync::Arc::new(::std::clone::Clone::clone(self)))
            }
        }

        $crate::models::methods::py_model!(@identifier $wrapper $($identifier)?);
        $crate::models::methods::py_model!(@alias $wrapper $($alias_field : $alias_ty)?);
        $crate::models::methods::py_model!(@rule $wrapper $rule);

        #[::pyo3::pymethods]
        impl $wrapper {
            $(
                #[getter]
                fn $field(&self) -> <$field_ty as $crate::models::lift::Lift>::Out {
                    <$field_ty as $crate::models::lift::Lift>::lift(&self.0.$field)
                }
            )*

            /// Each field's attribute and serialised name, in order.
            #[classattr]
            fn __tide_fields__() -> &'static [(&'static str, &'static str)] {
                <$core as ::opentide_schema::from_node::Model>::FIELDS
            }

            fn __repr__(slf: &::pyo3::Bound<'_, Self>) -> ::pyo3::PyResult<String> {
                $crate::models::methods::repr::<Self>(slf.as_any())
            }

            fn __hash__(&self) -> ::pyo3::PyResult<u64> {
                $crate::models::methods::hash_of(self)
            }

            fn __reduce__<'py>(
                slf: &::pyo3::Bound<'py, Self>,
            ) -> ::pyo3::PyResult<(::pyo3::Bound<'py, ::pyo3::PyAny>, (::pyo3::Bound<'py, ::pyo3::types::PyDict>,))> {
                let validate = slf.get_type().getattr("model_validate")?;
                let state = $crate::models::methods::dump::<Self>(slf.as_any(), true, true)?;
                Ok((validate, (state,)))
            }

            /// The fields as a dict: attribute names (`by_alias`: the
            /// serialised ones), nested models as dicts. `mode` is
            /// `"python"` or `"json"`, which give the same values.
            #[pyo3(signature = (*, mode = "python", by_alias = false, exclude_none = false))]
            fn model_dump<'py>(
                slf: &::pyo3::Bound<'py, Self>,
                mode: &str,
                by_alias: bool,
                exclude_none: bool,
            ) -> ::pyo3::PyResult<::pyo3::Bound<'py, ::pyo3::types::PyDict>> {
                $crate::models::methods::dump_mode(mode)?;
                $crate::models::methods::dump::<Self>(slf.as_any(), by_alias, exclude_none)
            }

            /// `model_dump` as JSON text, non-ASCII characters as they are.
            #[pyo3(signature = (*, by_alias = false, exclude_none = false, indent = None))]
            fn model_dump_json(
                slf: &::pyo3::Bound<'_, Self>,
                by_alias: bool,
                exclude_none: bool,
                indent: Option<usize>,
            ) -> ::pyo3::PyResult<String> {
                let py = slf.py();
                let dumped = $crate::models::methods::dump::<Self>(slf.as_any(), by_alias, exclude_none)?;
                let options = ::pyo3::types::PyDict::new(py);
                options.set_item("indent", indent)?;
                options.set_item("ensure_ascii", false)?;
                py.import("json")?.call_method("dumps", (dumped,), Some(&options))?.extract()
            }

            /// Builds the model from a dict (or a model), checked; raises
            /// `ValidationError` with every error.
            #[classmethod]
            fn model_validate(
                class: &::pyo3::Bound<'_, ::pyo3::types::PyType>,
                obj: &::pyo3::Bound<'_, ::pyo3::PyAny>,
            ) -> ::pyo3::PyResult<Self> {
                $crate::models::methods::validate::<Self>(class, obj)
            }

            /// `model_validate` of a JSON document.
            #[classmethod]
            fn model_validate_json(
                class: &::pyo3::Bound<'_, ::pyo3::types::PyType>,
                json_data: &str,
            ) -> ::pyo3::PyResult<Self> {
                let value = class.py().import("json")?.call_method1("loads", (json_data,))?;
                $crate::models::methods::validate::<Self>(class, &value)
            }

            /// A copy, with `update`'s fields replaced; the result is
            /// validated. Models are frozen, so `deep` changes nothing.
            #[pyo3(signature = (update = None, *, deep = false))]
            fn model_copy(
                slf: &::pyo3::Bound<'_, Self>,
                update: Option<&::pyo3::Bound<'_, ::pyo3::types::PyDict>>,
                deep: bool,
            ) -> ::pyo3::PyResult<Self> {
                let _ = deep;
                $crate::models::methods::copy::<Self>(slf, update)
            }

            /// The model's JSON Schema, the fields under their serialised
            /// names (`by_alias=True` only); `mode` is `"validation"` or
            /// `"serialization"`, which describe the same document.
            #[classmethod]
            #[pyo3(signature = (by_alias = true, mode = "validation"))]
            fn model_json_schema<'py>(
                class: &::pyo3::Bound<'py, ::pyo3::types::PyType>,
                by_alias: bool,
                mode: &str,
            ) -> ::pyo3::PyResult<::pyo3::Bound<'py, ::pyo3::types::PyDict>> {
                $crate::models::methods::json_schema_options(by_alias, mode)?;
                $crate::models::methods::json_schema::<Self>(class.py())
            }
        }
    };

    (@identifier $wrapper:ident) => {};
    (@identifier $wrapper:ident $identifier:expr) => {
        #[::pyo3::pymethods]
        impl $wrapper {
            #[classattr]
            #[pyo3(name = "__schema_identifier__")]
            fn py_schema_identifier_attribute() -> &'static str {
                $identifier
            }

            /// The canonical schema identifier (`rule::1.0`).
            #[classmethod]
            fn schema_identifier(_class: &::pyo3::Bound<'_, ::pyo3::types::PyType>) -> &'static str {
                $identifier
            }
        }
    };

    (@alias $wrapper:ident) => {};
    (@alias $wrapper:ident $field:ident : $field_ty:ty) => {
        #[::pyo3::pymethods]
        impl $wrapper {
            /// The serialised name of the schema identifier field,
            /// read-only (`metadata.schema`, `block.schema`).
            #[getter(schema)]
            fn py_schema_alias(&self) -> <$field_ty as $crate::models::lift::Lift>::Out {
                <$field_ty as $crate::models::lift::Lift>::lift(&self.0.$field)
            }
        }
    };

    (@rule $wrapper:ident false) => {};
    (@rule $wrapper:ident true) => {
        #[::pyo3::pymethods]
        impl $wrapper {
            /// Each set block's `status`, keyed by platform, in the
            /// container's order: what deploy and promotion use.
            #[getter(platform_statuses)]
            fn py_platform_statuses(&self) -> ::indexmap::IndexMap<&'static str, String> {
                self.0
                    .configurations
                    .as_ref()
                    .map(|configurations| {
                        configurations
                            .platform_statuses()
                            .into_iter()
                            .map(|(platform, status)| (platform, status.to_owned()))
                            .collect()
                    })
                    .unwrap_or_default()
            }

            /// The severity a page shows: `response.alert_severity`,
            /// else the authored `severity`.
            #[getter(displayed_severity)]
            fn py_displayed_severity(&self) -> Option<&str> {
                self.0.displayed_severity()
            }

            /// `response.alert_severity`, or its default without a
            /// response.
            #[getter(alert_severity)]
            fn py_alert_severity(&self) -> &str {
                self.0.alert_severity()
            }

            /// `configurations`, or a `ValueError` naming the rule when
            /// it has none.
            fn platform_configs(&self) -> ::pyo3::PyResult<RuleConfigurations> {
                self.0
                    .configurations
                    .as_ref()
                    .map(<_ as $crate::models::lift::Lift>::lift)
                    .ok_or_else(|| {
                        ::pyo3::exceptions::PyValueError::new_err(format!(
                            "Rule {} ({}) has no configurations block",
                            self.0.metadata.uuid, self.0.name
                        ))
                    })
            }
        }
    };
}

pub(super) use py_model;
