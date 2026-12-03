//! Python values as the structural conversion reads them (`Reader`), and
//! serde data and nodes as Python values.

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyDict, PyFloat, PyInt, PyList, PyString, PyTuple};
use serde::Serialize;

use opentide_schema::error::{ErrorKind, ExpectedType, PathSegment, SchemaError, ValueRule};
use opentide_schema::node::MAX_DEPTH;
use opentide_schema::tree::{Builder, Node, NodeRef, Scalar, Value};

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
pub(super) fn node_to_py<'py>(py: Python<'py>, node: Node<'_>) -> PyResult<Bound<'py, PyAny>> {
    Ok(match node.value() {
        Value::Null => py.None().into_bound(py),
        Value::Bool(flag) => PyBool::new(py, flag).to_owned().into_any(),
        Value::Int(integer) => integer.into_pyobject(py)?.into_any(),
        Value::Float(float) => PyFloat::new(py, float).into_any(),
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
                dict.set_item(node_to_py(py, entry.key)?, node_to_py(py, entry.value)?)?;
            }
            dict.into_any()
        }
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
    /// A Python value as a node tree ([`Reader::read`]).
    pub(super) fn tree(&mut self, value: &Bound<'_, PyAny>) -> PyResult<NodeRef> {
        let mut out = Builder::new();
        self.read(value, 0, &mut out)?;
        out.finish()
            .map_err(|error| PyValueError::new_err(error.to_string()))
    }

    /// A Python value as the next node of `out`: `None`, `bool`, `int` (64
    /// bits), `float`, `str`, a `date`, `datetime` or `time`, a sequence
    /// (`list`, `tuple`), a mapping (`dict`), or a model (its
    /// `model_dump(by_alias=True, exclude_none=True)`: a Pydantic model too).
    fn read(&mut self, value: &Bound<'_, PyAny>, depth: usize, out: &mut Builder) -> PyResult<()> {
        // The recursion keeps its frame small (the conversions of a leaf are
        // functions of their own), so the deepest value it reads fits a
        // thread's stack in a debug build too.
        if depth > MAX_DEPTH {
            self.refuse(too_deep());
            out.scalar(Scalar::Null);
            return Ok(());
        }
        if let Ok(dict) = value.cast::<PyDict>() {
            out.map();
            for (key, item) in dict.iter() {
                let refused = self.unreadable.len();
                let mut read_key = Builder::new();
                self.read(&key, depth + 1, &mut read_key)?;
                let key = read_key
                    .finish()
                    .map_err(|error| PyValueError::new_err(error.to_string()))?;
                let segment = PathSegment::Key(segment(key.node()));
                // A key that cannot be read is refused where the conversion
                // reports the entry it reads as `None`.
                for error in &mut self.unreadable[refused..] {
                    error.path.insert(self.path.len(), segment.clone());
                }
                let collection = matches!(key.node().value(), Value::Seq(_) | Value::Map(_));
                place_key(key.node(), out);
                self.path.push(segment);
                if collection {
                    // Refused here, as the conversion refuses it on a model,
                    // so that a free-form field (`Any`) refuses it too
                    // rather than keep its text as a string key.
                    self.refuse((
                        ErrorKind::InvalidType(ExpectedType::MappingKey),
                        opentide_schema::from_node::messages::INVALID_KEY.to_owned(),
                    ));
                }
                let item = self.read(&item, depth + 1, out);
                self.path.pop();
                item?;
            }
            out.end();
            return Ok(());
        }
        if value.is_instance_of::<PyList>() || value.is_instance_of::<PyTuple>() {
            out.seq();
            for (index, item) in value.try_iter()?.enumerate() {
                self.path.push(PathSegment::Index(index));
                let item = item.and_then(|item| self.read(&item, depth + 1, out));
                self.path.pop();
                item?;
            }
            out.end();
            return Ok(());
        }
        match leaf(value)? {
            Leaf::Value(value) => {
                out.scalar(value.scalar());
                Ok(())
            }
            Leaf::Model(dumped) => self.read(&dumped, depth + 1, out),
            Leaf::Unreadable(error) => {
                self.refuse(error);
                out.scalar(Scalar::Null);
                Ok(())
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
        // A key refused as a collection stands for the conversion's error on
        // the key itself (`[key]`, a typed mapping's): one error per key.
        let key_segment = PathSegment::Key("[key]".to_owned());
        errors.retain(|error| {
            !self.unreadable.iter().any(|refused| {
                refused.path == error.path
                    || (refused.kind == ErrorKind::InvalidType(ExpectedType::MappingKey)
                        && error.path.len() == refused.path.len() + 1
                        && error.path.starts_with(&refused.path)
                        && error.path.last() == Some(&key_segment))
            })
        });
        errors.extend(self.unreadable);
        errors
    }
}

/// A mapping key as a location segment, as the conversion names it: a
/// string key's text, else the value's text (`null` for `None`).
fn segment(key: Node<'_>) -> String {
    key.as_str().map_or_else(|| key.to_string(), str::to_owned)
}

/// `key` as the next mapping key of `out`. A tree's keys are scalars, and a
/// Python key can be a `tuple` (or a hashable model): such a key stands as
/// the scalar that reads as it does, no string, written as YAML writes a
/// collection (`[...]`, `{...}`), at the location the conversion names; the
/// reader refuses it there (`invalid_mapping_key`), so it never reaches a
/// value as a string key.
fn place_key(key: Node<'_>, out: &mut Builder) {
    match key.value() {
        Value::Seq(_) | Value::Map(_) => {
            out.scalar(Scalar::Datetime(&key.to_string()));
        }
        _ => {
            out.graft(key);
        }
    }
}

/// A scalar a Python value reads as, owned.
enum Plain {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
}

impl Plain {
    fn scalar(&self) -> Scalar<'_> {
        match self {
            Self::Null => Scalar::Null,
            Self::Bool(flag) => Scalar::Bool(*flag),
            Self::Int(integer) => Scalar::Int(*integer),
            Self::Float(float) => Scalar::Float(*float),
            Self::Str(text) => Scalar::Str(text),
        }
    }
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
    Value(Plain),
    /// A model's `model_dump(by_alias=True, exclude_none=True)`.
    Model(Bound<'py, PyAny>),
    /// A value no Tide document holds: the error's kind and message.
    Unreadable((ErrorKind, String)),
}

#[inline(never)]
fn leaf<'py>(value: &Bound<'py, PyAny>) -> PyResult<Leaf<'py>> {
    if value.is_none() {
        return Ok(Leaf::Value(Plain::Null));
    }
    if let Ok(flag) = value.cast::<PyBool>() {
        return Ok(Leaf::Value(Plain::Bool(flag.is_true())));
    }
    if value.is_instance_of::<PyInt>() {
        return Ok(match value.extract::<i64>() {
            Ok(integer) => Leaf::Value(Plain::Int(integer)),
            Err(_) => Leaf::Unreadable((
                ErrorKind::InvalidValue(ValueRule::IntegerOutOfRange),
                "Input should be an integer from -2**63 to 2**63 - 1".to_owned(),
            )),
        });
    }
    if let Ok(float) = value.cast::<PyFloat>() {
        return Ok(Leaf::Value(Plain::Float(float.value())));
    }
    if let Ok(text) = value.cast::<PyString>() {
        return Ok(match text.to_str() {
            Ok(text) => Leaf::Value(Plain::Str(text.to_owned())),
            // Pydantic's type and message for a `str` with lone surrogates.
            Err(_) => Leaf::Unreadable((
                ErrorKind::InvalidType(ExpectedType::UnicodeString),
                "Input should be a valid string, unable to parse raw data as a unicode string"
                    .to_owned(),
            )),
        });
    }
    if let Some(text) = temporal(value)? {
        return Ok(Leaf::Value(Plain::Str(text)));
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
