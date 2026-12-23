//! The data model of the S1QL catalogues (#1743).
//!
//! Shared by the crate (`catalog.rs` reads the models) and by its build script (`#[path]`), which
//! parses the catalogue files once and stores them pre-parsed: this file depends on `serde` and
//! on nothing else of the crate.
//!
//! Verus: out of scope (rule 5): the data model of the vendor's catalogues

use serde::{Deserialize, Serialize};

/// One field of SentinelOne's schema (`data/catalogs/s1ql/fields.toml`): facts and a summary
/// written for opentide.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Field {
    /// The path: `src.process.name`.
    pub name: String,
    /// `string`, `number`, `boolean` or `timestamp`.
    #[serde(rename = "type")]
    pub ty: String,
    /// What the field holds.
    pub summary: String,
}

/// One documented value of `event.type` or `event.category`
/// (`data/catalogs/s1ql/values.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnumValue {
    /// `event.type` or `event.category`.
    pub field: String,
    /// The value, as SentinelOne spells it: `Process Creation`.
    pub value: String,
    /// What the value means.
    pub summary: String,
}

/// Where a function can be called (`data/catalogs/s1ql/functions.toml`'s `kind`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FunctionKind {
    /// Anywhere: the only kind a rule body can call.
    Scalar,
    /// On the rows of a group: `group` and `top`.
    Aggregate,
    /// On the rows of the result, or on the query's own time range.
    Window,
    /// On an array, as a method or by its `array_` name.
    Array,
}

/// One command of a hunt's pipeline (`data/catalogs/s1ql/commands.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Command {
    /// The name, lower case: `filter`.
    pub name: String,
    /// What the command does.
    pub summary: String,
}

/// One function or method (`data/catalogs/s1ql/functions.toml`). A name can have a row of several
/// kinds: `min` is a scalar of two values, an aggregate and a method of an array.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    /// The name, lower case: `net_ipsubnet`.
    pub name: String,
    /// Where it can be called.
    pub kind: FunctionKind,
    /// The fewest arguments (the receiver of a method call is not counted).
    pub min_args: i32,
    /// The most arguments; `-1` is variadic.
    pub max_args: i32,
    /// What the function does.
    pub summary: String,
}

/// One shortcut field (`data/catalogs/s1ql/shortcuts.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Shortcut {
    /// The name without its `#`: `hash`.
    pub name: String,
    /// What the shortcut searches.
    pub summary: String,
}

/// One text operator (`data/catalogs/s1ql/operators.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Operator {
    /// The keyword, lower case: `contains`.
    pub name: String,
    /// The modifiers it takes after a colon: `matchcase`, `anycase`.
    pub modifiers: Vec<String>,
    /// What the operator does.
    pub summary: String,
}
