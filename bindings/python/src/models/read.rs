//! Python values as the structural conversion reads them (`Reader`), and
//! serde data and nodes as Python values.

use std::sync::Arc;

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyDict, PyFloat, PyInt, PyList, PyString, PyTuple};
use serde::Serialize;

use opentide_schema::error::{ErrorKind, ExpectedType, PathSegment, SchemaError, ValueRule};
use opentide_schema::node::{Entry, MAX_DEPTH, Mark, Node, Value};

// ---------------------------------------------------------------------------
// Values: serde data and nodes to Python, Python to nodes.
// ---------------------------------------------------------------------------

/// A JSON value as the matching Python value: `None`, `bool`, `int`,
/// `float`, `str`, `list` or `dict`.
pub(super) fn json_to_py<'py>(
    py: Python<'py>,
    value: &serde_json::Value,
) -> PyResult<Bound<'py, PyAny>> {
    Ok(match value {
        serde_json::Value::Null => py.None().into_bound(py),
        serde_json::Value::Bool(flag) => PyBool::new(py, *flag).to_owned().into_any(),
        serde_json::Value::Number(number) => {
            if let Some(integer) = number.as_i64() {
                integer.into_pyobject(py)?.into_any()
            } else if let Some(integer) = number.as_u64() {
                integer.into_pyobject(py)?.into_any()
            } else {
                number
                    .as_f64()
                    .unwrap_or(f64::NAN)
                    .into_pyobject(py)?
                    .into_any()
            }
        }
        serde_json::Value::String(text) => PyString::new(py, text).into_any(),
        serde_json::Value::Array(items) => {
            let list = PyList::empty(py);
            for item in items {
                list.append(json_to_py(py, item)?)?;
            }
            list.into_any()
        }
        serde_json::Value::Object(entries) => {
            let dict = PyDict::new(py);
            for (key, item) in entries {
                dict.set_item(key, json_to_py(py, item)?)?;
            }
            dict.into_any()
        }
    })
}

/// A serde value as a Python value, through its JSON form.
pub(crate) fn serde_to_py<'py, T: Serialize + ?Sized>(
    py: Python<'py>,
    value: &T,
) -> PyResult<Bound<'py, PyAny>> {
    let json =
        serde_json::to_value(value).map_err(|error| PyValueError::new_err(error.to_string()))?;
    json_to_py(py, &json)
}

/// A node as the Python value the YAML loader gives: `None`, `bool`, `int`,
/// `float`, `str`, `list` or `dict` (in the document's order).
pub(super) fn node_to_py<'py>(py: Python<'py>, node: &Node) -> PyResult<Bound<'py, PyAny>> {
    Ok(match &node.value {
        Value::Null => py.None().into_bound(py),
        Value::Bool(flag) => PyBool::new(py, *flag).to_owned().into_any(),
        Value::Int(integer) => integer.into_pyobject(py)?.into_any(),
        Value::Float(float) => PyFloat::new(py, *float).into_any(),
        Value::Str(text) | Value::Datetime(text) => PyString::new(py, text).into_any(),
        Value::Seq(items) => {
            let list = PyList::empty(py);
            for item in items {
                list.append(node_to_py(py, item)?)?;
            }
            list.into_any()
        }
        Value::Map(entries) => {
            let dict = PyDict::new(py);
            for entry in entries {
                dict.set_item(node_to_py(py, &entry.key)?, node_to_py(py, &entry.value)?)?;
            }
            dict.into_any()
        }
    })
}

fn at(value: Value) -> Arc<Node> {
    Arc::new(Node {
        value,
        start: Mark::default(),
        end: Mark::default(),
        text: None,
    })
}

/// Reads a Python value as a node tree, and records each value it cannot
/// read as a [`SchemaError`] at its location: an `int` outside 64 bits, a
/// `str` that is not UTF-8, a type a Tide document cannot hold, a value nested
/// deeper than [`MAX_DEPTH`]. Such a value reads as `null`, so the conversion
/// still reports every other error; [`validate`] then replaces what it says
/// at that location with the recorded error. Pydantic raises its
/// `ValidationError` for these values too, never an `OverflowError` or a
/// `TypeError`.
#[derive(Default)]
pub(super) struct Reader {
    path: Vec<PathSegment>,
    unreadable: Vec<SchemaError>,
}

impl Reader {
    /// A Python value as a node: `None`, `bool`, `int` (64 bits), `float`,
    /// `str`, a `date`, `datetime` or `time`, a sequence (`list`, `tuple`), a
    /// mapping (`dict`), or a model (its `model_dump(by_alias=True,
    /// exclude_none=True)`: a Pydantic model too).
    pub(super) fn read(&mut self, value: &Bound<'_, PyAny>, depth: usize) -> PyResult<Arc<Node>> {
        // The recursion keeps its frame small (the conversions of a leaf are
        // functions of their own), so the deepest value it reads fits a
        // thread's stack in a debug build too.
        if depth > MAX_DEPTH {
            self.refuse(too_deep());
            return Ok(at(Value::Null));
        }
        if let Ok(dict) = value.cast::<PyDict>() {
            let mut entries = Vec::with_capacity(dict.len());
            for (key, item) in dict.iter() {
                let refused = self.unreadable.len();
                let key = self.read(&key, depth + 1)?;
                let segment = PathSegment::Key(segment(&key));
                // A key that cannot be read is refused where the conversion
                // reports the entry it reads as `None`.
                for error in &mut self.unreadable[refused..] {
                    error.path.insert(self.path.len(), segment.clone());
                }
                self.path.push(segment);
                let item = self.read(&item, depth + 1);
                self.path.pop();
                entries.push(Entry { key, value: item? });
            }
            return Ok(at(Value::Map(entries)));
        }
        if value.is_instance_of::<PyList>() || value.is_instance_of::<PyTuple>() {
            let mut items = Vec::new();
            for (index, item) in value.try_iter()?.enumerate() {
                self.path.push(PathSegment::Index(index));
                let item = item.and_then(|item| self.read(&item, depth + 1));
                self.path.pop();
                items.push(item?);
            }
            return Ok(at(Value::Seq(items)));
        }
        match leaf(value)? {
            Leaf::Value(value) => Ok(at(value)),
            Leaf::Model(dumped) => self.read(&dumped, depth + 1),
            Leaf::Unreadable(error) => {
                self.refuse(error);
                Ok(at(Value::Null))
            }
        }
    }

    /// Records `error` at the current location.
    fn refuse(&mut self, (kind, message): (ErrorKind, String)) {
        self.unreadable
            .push(SchemaError::new(kind, self.path.clone(), message));
    }

    /// The conversion's `errors` with the recorded ones: what the conversion
    /// says at a location it read as `null` (which holds nothing, so nothing
    /// under it has an error) gives way to the recorded error there.
    pub(super) fn merge(self, mut errors: Vec<SchemaError>) -> Vec<SchemaError> {
        if self.unreadable.is_empty() {
            return errors;
        }
        errors.retain(|error| {
            !self
                .unreadable
                .iter()
                .any(|refused| refused.path == error.path)
        });
        errors.extend(self.unreadable);
        errors
    }
}

/// A mapping key as a location segment, as the conversion names it: a
/// string key's text, else the value's text (`null` for `None`).
fn segment(key: &Node) -> String {
    key.value
        .as_str()
        .map_or_else(|| key.value.to_string(), str::to_owned)
}

#[inline(never)]
fn too_deep() -> (ErrorKind, String) {
    (
        ErrorKind::InvalidValue(ValueRule::TooDeep),
        format!("Input should nest at most {MAX_DEPTH} levels deep"),
    )
}

/// What a value that is not a collection reads as.
enum Leaf<'py> {
    /// A scalar.
    Value(Value),
    /// A model's `model_dump(by_alias=True, exclude_none=True)`.
    Model(Bound<'py, PyAny>),
    /// A value no Tide document holds: the error's kind and message.
    Unreadable((ErrorKind, String)),
}

#[inline(never)]
fn leaf<'py>(value: &Bound<'py, PyAny>) -> PyResult<Leaf<'py>> {
    if value.is_none() {
        return Ok(Leaf::Value(Value::Null));
    }
    if let Ok(flag) = value.cast::<PyBool>() {
        return Ok(Leaf::Value(Value::Bool(flag.is_true())));
    }
    if value.is_instance_of::<PyInt>() {
        return Ok(match value.extract::<i64>() {
            Ok(integer) => Leaf::Value(Value::Int(integer)),
            Err(_) => Leaf::Unreadable((
                ErrorKind::InvalidValue(ValueRule::IntegerOutOfRange),
                "Input should be an integer from -2**63 to 2**63 - 1".to_owned(),
            )),
        });
    }
    if let Ok(float) = value.cast::<PyFloat>() {
        return Ok(Leaf::Value(Value::Float(float.value())));
    }
    if let Ok(text) = value.cast::<PyString>() {
        return Ok(match text.to_str() {
            Ok(text) => Leaf::Value(Value::Str(text.into())),
            // Pydantic's type and message for a `str` with lone surrogates.
            Err(_) => Leaf::Unreadable((
                ErrorKind::InvalidType(ExpectedType::UnicodeString),
                "Input should be a valid string, unable to parse raw data as a unicode string"
                    .to_owned(),
            )),
        });
    }
    if let Some(text) = temporal(value)? {
        return Ok(Leaf::Value(Value::Str(text.into())));
    }
    if value.hasattr("model_dump")? {
        let options = PyDict::new(value.py());
        options.set_item("by_alias", true)?;
        options.set_item("exclude_none", true)?;
        return Ok(Leaf::Model(value.call_method(
            "model_dump",
            (),
            Some(&options),
        )?));
    }
    Ok(Leaf::Unreadable((
        ErrorKind::InvalidType(ExpectedType::Instance),
        format!(
            "Input should be None, a bool, int, float, str, date, time, list, tuple, dict or \
             model, not {}",
            value.get_type().name()?
        ),
    )))
}

/// A `datetime`, `date` or `time` as the loader writes it
/// (`core.io.stringify_yaml_temporals`): ISO 8601, a UTC offset as `Z`.
fn temporal(value: &Bound<'_, PyAny>) -> PyResult<Option<String>> {
    let datetime = value.py().import("datetime")?;
    let is = |name: &str| -> PyResult<bool> { value.is_instance(&datetime.getattr(name)?) };
    if !(is("date")? || is("time")?) {
        return Ok(None);
    }
    let text: String = value.call_method0("isoformat")?.extract()?;
    if is("datetime")?
        && let Some(utc) = text.strip_suffix("+00:00")
    {
        return Ok(Some(format!("{utc}Z")));
    }
    Ok(Some(text))
}
