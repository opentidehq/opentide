//! What a getter returns: the model crate's value as the Python-facing one.
//!
//! `opentide-schema` knows nothing of Python, so a getter cannot hand its field
//! to PyO3 as is (a foreign trait for a foreign type is not ours to implement).
//! [`Lift`] maps each field type of a model to a value PyO3 converts:
//!
//! - a scalar to itself, `Option`, `Vec` and `IndexMap` to the same container of
//!   the lifted element;
//! - a model to its wrapper class (`Arc::new(value.clone())`, in
//!   `generated.rs`);
//! - a value that is not a class (a literal enum, a union of scalars, the
//!   free-form [`Any`]) to [`Plain`], which converts through serde to the
//!   `str`, `int`, `bool`, `list` or `dict` the loader would hold ([`PyHint`]
//!   gives the stub's type for it);
//! - the unions with a model member to the enums below, which build the class.
//!
//! The generator (`cargo xtask codegen`) writes the rows of `generated.rs`; this
//! file is what they rest on.

use std::collections::BTreeMap;

use indexmap::IndexMap;
use pyo3::IntoPyObjectExt;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyDict, PyList};
use serde::Serialize;

use opentide_schema::objects::Any;
use opentide_schema::objects::objective::SignalEntry;
use opentide_schema::objects::platform::bitdefender::ProcessAction;
use opentide_schema::objects::platform::elastic::{IntegrationChoice, RiskChoice, SeverityChoice};
use opentide_schema::objects::platform::graylog::GraylogEventField;

use super::generated::{
    BitdefenderProcessScope, DetectionSignal, ElasticIntegration, ElasticRisk, ElasticSeverity,
    GraylogEventLookup, GraylogEventTemplate, SignalBinding,
};
use super::read::{node_to_py, serde_to_py};
#[cfg(feature = "stubs")]
use pyo3::type_hint_union;

/// A model-crate type as the value a getter returns.
pub trait Lift {
    /// The Python-facing value: what PyO3 converts, and describes in the stub.
    type Out;

    /// The value, cloned out of the model.
    fn lift(&self) -> Self::Out;
}

macro_rules! scalar {
    ($($ty:ty),+) => {$(
        impl Lift for $ty {
            type Out = $ty;

            fn lift(&self) -> $ty {
                self.clone()
            }
        }
    )+};
}

scalar!(
    String, bool, u8, u16, u32, u64, i8, i16, i32, i64, usize, f32, f64
);

impl<T: Lift> Lift for Option<T> {
    type Out = Option<T::Out>;

    fn lift(&self) -> Self::Out {
        self.as_ref().map(T::lift)
    }
}

impl<T: Lift> Lift for Vec<T> {
    type Out = Vec<T::Out>;

    fn lift(&self) -> Self::Out {
        self.iter().map(T::lift).collect()
    }
}

impl<K: Ord + Clone, T: Lift> Lift for BTreeMap<K, T> {
    type Out = BTreeMap<K, T::Out>;

    fn lift(&self) -> Self::Out {
        self.iter()
            .map(|(key, value)| (key.clone(), value.lift()))
            .collect()
    }
}

impl<T: Lift> Lift for IndexMap<String, T> {
    type Out = IndexMap<String, T::Out>;

    fn lift(&self) -> Self::Out {
        self.iter()
            .map(|(key, value)| (key.clone(), value.lift()))
            .collect()
    }
}

/// A model-crate value as the plain Python data `model_dump` returns, walked
/// straight from the Rust value: no clone, no wrapper object, no `getattr`.
pub trait Dump {
    /// The value as `dict`, `list`, `str`, `int`, `float`, `bool` or `None`,
    /// the keys by attribute name (`by_alias`: by serialised name) and a
    /// field that is `None` left out under `exclude_none`.
    ///
    /// # Errors
    ///
    /// When Python cannot build the value (out of memory).
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>>;

    /// Whether the value is `None` (a field that `exclude_none` leaves out).
    fn is_null(&self) -> bool {
        false
    }
}

macro_rules! scalar_dump {
    ($($ty:ty),+) => {$(
        impl Dump for $ty {
            fn dump<'py>(&self, py: Python<'py>, _: bool, _: bool) -> PyResult<Bound<'py, PyAny>> {
                self.into_bound_py_any(py)
            }
        }
    )+};
}

scalar_dump!(
    String, bool, u8, u16, u32, u64, i8, i16, i32, i64, usize, f32, f64
);

impl<T: Dump> Dump for Option<T> {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Some(value) => value.dump(py, by_alias, exclude_none),
            None => Ok(py.None().into_bound(py)),
        }
    }

    fn is_null(&self) -> bool {
        self.is_none()
    }
}

impl<T: Dump> Dump for Vec<T> {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        let list = PyList::empty(py);
        for item in self {
            list.append(item.dump(py, by_alias, exclude_none)?)?;
        }
        Ok(list.into_any())
    }
}

impl<K: Clone + for<'a> IntoPyObject<'a>, T: Dump> Dump for IndexMap<K, T> {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        let dict = PyDict::new(py);
        for (key, value) in self {
            dict.set_item(key.clone(), value.dump(py, by_alias, exclude_none)?)?;
        }
        Ok(dict.into_any())
    }
}

impl<K: Clone + for<'a> IntoPyObject<'a>, T: Dump> Dump for BTreeMap<K, T> {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        let dict = PyDict::new(py);
        for (key, value) in self {
            dict.set_item(key.clone(), value.dump(py, by_alias, exclude_none)?)?;
        }
        Ok(dict.into_any())
    }
}

/// The stub's type for a [`Plain`] value of `Self`.
pub trait PyHint {
    /// The PyO3 type-hint expression (`str | int`).
    #[cfg(feature = "stubs")]
    const HINT: pyo3::inspect::PyStaticExpr;
}

/// A value that is not a class, converted through its serde form: the `str`,
/// `int`, `bool`, `list` or `dict` Pydantic's model held.
pub struct Plain<T>(pub T);

impl<'py, T: Serialize + PyHint> IntoPyObject<'py> for Plain<T> {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = T::HINT;

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        serde_to_py(py, &self.0)
    }
}

/// `PyHint` and `Lift` for the types of the model crate that are not classes.
macro_rules! plain {
    ($($ty:ty => $hint:expr),+ $(,)?) => {$(
        impl $crate::models::lift::PyHint for $ty {
            #[cfg(feature = "stubs")]
            const HINT: pyo3::inspect::PyStaticExpr = $hint;
        }

        impl $crate::models::lift::Dump for $ty {
            fn dump<'py>(
                &self,
                py: ::pyo3::Python<'py>,
                _: bool,
                _: bool,
            ) -> ::pyo3::PyResult<::pyo3::Bound<'py, ::pyo3::PyAny>> {
                $crate::models::read::serde_to_py(py, self)
            }
        }

        impl $crate::models::lift::Lift for $ty {
            type Out = $crate::models::lift::Plain<$ty>;

            fn lift(&self) -> $crate::models::lift::Plain<$ty> {
                $crate::models::lift::Plain(self.clone())
            }
        }
    )+};
}

pub(super) use plain;

/// The stub's building blocks: `str`, `int`, `bool`, `float`, `list[str]`, ...
#[cfg(feature = "stubs")]
#[allow(
    clippy::wildcard_imports,
    reason = "the type_hint macros name each other unqualified"
)]
pub(super) mod hint {
    use pyo3::inspect::PyStaticExpr;
    use pyo3::{type_hint_identifier, type_hint_subscript, type_hint_union};

    pub const STR: PyStaticExpr = type_hint_identifier!("builtins", "str");
    pub const INT: PyStaticExpr = type_hint_identifier!("builtins", "int");
    pub const BOOL: PyStaticExpr = type_hint_identifier!("builtins", "bool");
    pub const DICT: PyStaticExpr = type_hint_identifier!("builtins", "dict");
    pub const FLOAT: PyStaticExpr = type_hint_identifier!("builtins", "float");
    pub const STRS: PyStaticExpr =
        type_hint_subscript!(type_hint_identifier!("builtins", "list"), STR);
    pub const INTS: PyStaticExpr =
        type_hint_subscript!(type_hint_identifier!("builtins", "list"), INT);
    pub const SCALARS: PyStaticExpr = type_hint_subscript!(
        type_hint_identifier!("builtins", "list"),
        type_hint_union!(STR, INT, FLOAT)
    );
    pub const NONE: PyStaticExpr = PyStaticExpr::Constant {
        value: pyo3::inspect::PyStaticConstant::None,
    };
    /// A HarfangLab selection's list: `list[str | int | float | None]`.
    pub const SELECTION_ITEMS: PyStaticExpr = type_hint_subscript!(
        type_hint_identifier!("builtins", "list"),
        type_hint_union!(STR, INT, FLOAT, NONE)
    );
}

/// A free-form value (`Any`): `None`, `bool`, `int`, `float`, `str`, `list`
/// or `dict` (in the document's order).
pub struct AnyValue(Any);

impl Lift for Any {
    type Out = AnyValue;

    fn lift(&self) -> AnyValue {
        AnyValue(self.clone())
    }
}

impl<'py> IntoPyObject<'py> for AnyValue {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = pyo3::type_hint_identifier!("typing", "Any");

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        node_to_py(py, self.0.node())
    }
}

impl Dump for Any {
    fn dump<'py>(&self, py: Python<'py>, _: bool, _: bool) -> PyResult<Bound<'py, PyAny>> {
        node_to_py(py, self.node())
    }
}

/// `str | ElasticSeverity`: the level's name, or the class instance.
pub enum SeverityOut {
    /// A level.
    Level(String),
    /// A mapped severity.
    Mapped(ElasticSeverity),
}

impl Lift for SeverityChoice {
    type Out = SeverityOut;

    fn lift(&self) -> SeverityOut {
        match self {
            Self::Level(level) => SeverityOut::Level(level.clone()),
            Self::Mapped(model) => SeverityOut::Mapped(model.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for SeverityOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr =
        type_hint_union!(hint::STR, <ElasticSeverity as pyo3::PyTypeInfo>::TYPE_HINT);

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::Level(level) => Ok(level.into_pyobject(py)?.into_any()),
            Self::Mapped(model) => Ok(Bound::new(py, model)?.into_any()),
        }
    }
}

impl Dump for SeverityChoice {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::Level(value) => value.into_bound_py_any(py),
            Self::Mapped(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}

/// `DetectionSignal | SignalBinding`: an `objective.signals` entry of `objective::1.1`, the
/// definition's class instance or the binding's.
pub enum SignalEntryOut {
    /// A signal this objective defines.
    Definition(DetectionSignal),
    /// A signal another objective defines.
    Binding(SignalBinding),
}

impl Lift for SignalEntry {
    type Out = SignalEntryOut;

    fn lift(&self) -> SignalEntryOut {
        match self {
            Self::Definition(signal) => SignalEntryOut::Definition(signal.lift()),
            Self::Binding(binding) => SignalEntryOut::Binding(binding.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for SignalEntryOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = type_hint_union!(
        <DetectionSignal as pyo3::PyTypeInfo>::TYPE_HINT,
        <SignalBinding as pyo3::PyTypeInfo>::TYPE_HINT
    );

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::Definition(signal) => Ok(Bound::new(py, signal)?.into_any()),
            Self::Binding(binding) => Ok(Bound::new(py, binding)?.into_any()),
        }
    }
}

impl Dump for SignalEntry {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::Definition(model) => model.dump(py, by_alias, exclude_none),
            Self::Binding(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}

/// `int | ElasticRisk`: the score, or the class instance.
pub enum RiskOut {
    /// A score.
    Score(i64),
    /// A mapped risk score.
    Mapped(ElasticRisk),
}

impl Lift for RiskChoice {
    type Out = RiskOut;

    fn lift(&self) -> RiskOut {
        match self {
            Self::Score(score) => RiskOut::Score(*score),
            Self::Mapped(model) => RiskOut::Mapped(model.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for RiskOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr =
        type_hint_union!(hint::INT, <ElasticRisk as pyo3::PyTypeInfo>::TYPE_HINT);

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::Score(score) => Ok(score.into_pyobject(py)?.into_any()),
            Self::Mapped(model) => Ok(Bound::new(py, model)?.into_any()),
        }
    }
}

impl Dump for RiskChoice {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::Score(value) => value.into_bound_py_any(py),
            Self::Mapped(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}

/// `str | ElasticIntegration`: the package's name, or the class instance.
pub enum IntegrationOut {
    /// A package name.
    Package(String),
    /// A detailed integration.
    Detailed(ElasticIntegration),
}

impl Lift for IntegrationChoice {
    type Out = IntegrationOut;

    fn lift(&self) -> IntegrationOut {
        match self {
            Self::Package(package) => IntegrationOut::Package(package.clone()),
            Self::Detailed(model) => IntegrationOut::Detailed(model.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for IntegrationOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = type_hint_union!(
        hint::STR,
        <ElasticIntegration as pyo3::PyTypeInfo>::TYPE_HINT
    );

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::Package(package) => Ok(package.into_pyobject(py)?.into_any()),
            Self::Detailed(model) => Ok(Bound::new(py, model)?.into_any()),
        }
    }
}

impl Dump for IntegrationChoice {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::Package(value) => value.into_bound_py_any(py),
            Self::Detailed(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}

/// `Literal[True] | BitdefenderProcessScope`: `True`, or the scope's class
/// instance, as Pydantic holds it.
pub enum ProcessActionOut {
    /// `true`.
    On(bool),
    /// A scope.
    Scoped(BitdefenderProcessScope),
}

impl Lift for ProcessAction {
    type Out = ProcessActionOut;

    fn lift(&self) -> ProcessActionOut {
        match self {
            Self::On(flag) => ProcessActionOut::On(*flag),
            Self::Scoped(scope) => ProcessActionOut::Scoped(scope.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for ProcessActionOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = type_hint_union!(
        hint::BOOL,
        <BitdefenderProcessScope as pyo3::PyTypeInfo>::TYPE_HINT
    );

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::On(flag) => Ok(PyBool::new(py, flag).to_owned().into_any()),
            Self::Scoped(scope) => Ok(Bound::new(py, scope)?.into_any()),
        }
    }
}

impl Dump for ProcessAction {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::On(value) => value.into_bound_py_any(py),
            Self::Scoped(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}

/// `GraylogEventField`: a field name or template string, or one of its two
/// models' instances, as Pydantic holds them.
pub enum EventFieldOut {
    /// A name or template string.
    Text(String),
    /// A template.
    Template(GraylogEventTemplate),
    /// A lookup.
    Lookup(GraylogEventLookup),
}

impl Lift for GraylogEventField {
    type Out = EventFieldOut;

    fn lift(&self) -> EventFieldOut {
        match self {
            Self::Text(text) => EventFieldOut::Text(text.clone()),
            Self::Template(model) => EventFieldOut::Template(model.lift()),
            Self::Lookup(model) => EventFieldOut::Lookup(model.lift()),
        }
    }
}

impl<'py> IntoPyObject<'py> for EventFieldOut {
    type Target = PyAny;
    type Output = Bound<'py, PyAny>;
    type Error = PyErr;

    #[cfg(feature = "stubs")]
    const OUTPUT_TYPE: pyo3::inspect::PyStaticExpr = type_hint_union!(
        hint::STR,
        <GraylogEventTemplate as pyo3::PyTypeInfo>::TYPE_HINT,
        <GraylogEventLookup as pyo3::PyTypeInfo>::TYPE_HINT
    );

    fn into_pyobject(self, py: Python<'py>) -> PyResult<Self::Output> {
        match self {
            Self::Text(text) => Ok(text.into_pyobject(py)?.into_any()),
            Self::Template(model) => Ok(Bound::new(py, model)?.into_any()),
            Self::Lookup(model) => Ok(Bound::new(py, model)?.into_any()),
        }
    }
}

impl Dump for GraylogEventField {
    fn dump<'py>(
        &self,
        py: Python<'py>,
        by_alias: bool,
        exclude_none: bool,
    ) -> PyResult<Bound<'py, PyAny>> {
        match self {
            Self::Text(text) => text.into_bound_py_any(py),
            Self::Template(model) => model.dump(py, by_alias, exclude_none),
            Self::Lookup(model) => model.dump(py, by_alias, exclude_none),
        }
    }
}
