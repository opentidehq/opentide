//! Verus: out of scope (rule 4): the serde form `build.rs` writes and `catalog.rs` reads back.
//!
//! Included by `build.rs` as well, so it depends on serde alone.

use serde::{Deserialize, Serialize};

/// What one value of a field may be.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum ItemModel {
    /// A boolean.
    Bool,
    /// A string.
    Str,
    /// A number.
    Number,
    /// A whole number of 64 bits.
    Int,
    /// An RFC 3339 time.
    DateTime,
    /// A string, number or boolean (the provider's `interface {}`).
    Scalar,
    /// A value of the enum with this index.
    Enum(u32),
    /// An object of the group with this index.
    Object(u32),
}

/// The shape of a field's value.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum ShapeModel {
    /// One item.
    One(ItemModel),
    /// A non-empty list of items.
    List(ItemModel),
    /// The top level's `and` and `or`: a non-empty list of groups.
    Groups(u32),
}

/// A filter group (keys hold together) or a filter kind (operators).
#[derive(Debug, Serialize, Deserialize)]
pub struct GroupModel {
    /// The dotted path of a group (empty for the top level), or the kind's name.
    pub name: String,
    /// Whether the fields are a filter kind's operators.
    pub operators: bool,
    /// The fields, by name.
    pub fields: Vec<(String, ShapeModel)>,
}

/// An enum's name and values; `None` when it is open.
pub type EnumModel = (String, Option<Vec<String>>);

/// The whole catalogue: the provider it was generated from, the groups (the
/// top level first) and the enums.
#[derive(Debug, Serialize, Deserialize)]
pub struct Model {
    /// The provider version the catalogue records.
    pub provider: String,
    /// Groups and kinds; index 0 is the top level.
    pub groups: Vec<GroupModel>,
    /// The enums.
    pub enums: Vec<EnumModel>,
    /// The raw records: their origins and top-level fields.
    pub records: Vec<(Vec<String>, Vec<String>)>,
}
