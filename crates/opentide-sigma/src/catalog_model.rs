//! The data model of the Sigma catalogs (`data/catalogs/sigma/`, ADR 0013, #1743).
//!
//! Shared by the crate (`catalog.rs` reads the models) and by its build script (`#[path]`), which
//! parses the catalog files once and stores them pre-parsed: this file depends on `serde` and on
//! nothing else of the crate. Every row mirrors a table of one file, key for key.
//!
//! Verus: out of scope (rule 5): the data model of the catalogues

use serde::{Deserialize, Serialize};

/// The kind of a Sigma document, which decides the attributes it may have.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Document {
    /// A detection rule: `logsource` and `detection`.
    Detection,
    /// A correlation rule: a `correlation` section.
    Correlation,
    /// A filter: a `filter` section.
    Filter,
}

/// What an attribute holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AttributeType {
    /// Text.
    String,
    /// Text, or a list of texts (`detection.condition`).
    StringOrList,
    /// A UUID (`id`).
    Uuid,
    /// An ISO 8601 date, `YYYY-MM-DD`.
    Date,
    /// A number and a unit letter (`1h`).
    Timespan,
    /// A whole number.
    Integer,
    /// `true` or `false`.
    Boolean,
    /// A sequence.
    List,
    /// A mapping.
    Map,
}

/// One attribute of a Sigma document (`rule.toml`, `[[attributes]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Attribute {
    /// The kind of document the attribute belongs to.
    pub document: Document,
    /// Its dotted key path from the document's root; `[]` marks the elements of a list
    /// (`related[].type`).
    pub path: String,
    /// What it holds.
    #[serde(rename = "type")]
    pub kind: AttributeType,
    /// The specification requires it.
    pub required: bool,
    /// What it means.
    pub summary: String,
}

/// One enumerated value of an attribute (`rule.toml`, `[[values]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AllowedValue {
    /// The kind of document.
    pub document: Document,
    /// The attribute's path, as in [`Attribute::path`].
    pub path: String,
    /// The value.
    pub value: String,
    /// What it means.
    pub summary: String,
}

/// A correlation type and what it needs (`rule.toml`, `[[correlation_types]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorrelationType {
    /// The type's name (`event_count`).
    pub name: String,
    /// The keys under `correlation` the type requires.
    pub requires: Vec<String>,
    /// The type requires `field` in the condition.
    pub condition_field: bool,
}

/// The class of a modifier, as the specification's appendix groups them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModifierClass {
    /// Applies to every value (`all`, `contains`, `exists`, `cased`, `neq`).
    Generic,
    /// Applies to strings (`windash`).
    String,
    /// The regular expression modifier (`re`).
    Regex,
    /// A flag of `re` (`i`, `m`, `s`).
    RegexFlag,
    /// An encoding (`base64`, `utf16le`).
    Encoding,
    /// A numeric comparison (`lt`, `gte`).
    Numeric,
    /// Extracts a part of a date (`hour`).
    Time,
    /// Applies to IP values (`cidr`).
    Ip,
    /// `expand` and `fieldref`.
    Specific,
}

/// What a modifier makes of its value, or needs it to be.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ModifierValue {
    /// Any value.
    Any,
    /// Text.
    String,
    /// A regular expression.
    Regex,
    /// A number.
    Number,
    /// A date.
    Date,
    /// An IP address or network.
    Ip,
    /// `true` or `false`.
    Boolean,
    /// The name of a field.
    Field,
}

/// One modifier of the specification (`modifiers.toml`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Modifier {
    /// The modifier's name, as written after the pipe.
    pub name: String,
    /// The appendix's group.
    pub class: ModifierClass,
    /// What it makes of the value, or needs it to be.
    pub value_type: ModifierValue,
    /// Modifiers that must all come before it (`re` for `i`).
    #[serde(default)]
    pub requires: Vec<String>,
    /// Modifiers of which at least one must come before it (`base64`, `base64offset` for
    /// `utf16le`).
    #[serde(default)]
    pub requires_any: Vec<String>,
    /// It needs more than one value (`all`).
    #[serde(default)]
    pub needs_list: bool,
    /// The modifier it is an alias of (`wide` of `utf16le`).
    #[serde(default)]
    pub alias_of: Option<String>,
    /// Modifiers it is usually followed by.
    #[serde(default)]
    pub suggests: Vec<String>,
    /// What it does.
    pub summary: String,
}

/// A product of a dialect (`taxonomy.toml` and `harfanglab.toml`, `[[products]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Product {
    /// The product's name, as `logsource.product` writes it.
    pub name: String,
    /// What it is.
    pub summary: String,
    /// Fields every log source of the product has.
    #[serde(default)]
    pub common: Vec<String>,
}

/// A log source of the standard taxonomy (`taxonomy.toml`, `[[logsources]]`): a product,
/// category and service, each of them optional.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Logsource {
    /// `logsource.product`.
    #[serde(default)]
    pub product: Option<String>,
    /// `logsource.category`.
    #[serde(default)]
    pub category: Option<String>,
    /// `logsource.service`.
    #[serde(default)]
    pub service: Option<String>,
    /// What it holds.
    pub summary: String,
    /// The event IDs of the events it holds, from the appendix.
    #[serde(default)]
    pub event_ids: Vec<u32>,
    /// The event log channels it reads, from the appendix.
    #[serde(default)]
    pub channels: Vec<String>,
    /// Free text of the appendix.
    #[serde(default)]
    pub note: String,
    /// The field names the taxonomy lists for it, without the product's common ones; empty when
    /// the taxonomy lists none.
    #[serde(default)]
    pub fields: Vec<String>,
}

/// What a field of the standard taxonomy means (`taxonomy.toml`, `[[fields]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FieldSummary {
    /// The field's name.
    pub name: String,
    /// What it holds.
    pub summary: String,
}

/// A category of a HarfangLab product (`harfanglab.toml`, `[[categories]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Category {
    /// The product it belongs to.
    pub product: String,
    /// The category's name.
    pub name: String,
    /// What events it holds.
    pub summary: String,
    /// `false` for a category HarfangLab's stock rules use but its documentation does not list.
    #[serde(default = "documented")]
    pub documented: bool,
    /// The shared field families (`[[field_sets]]`) its events carry, by name.
    #[serde(default)]
    pub field_sets: Vec<String>,
}

/// A category is documented unless its row says otherwise.
fn documented() -> bool {
    true
}

/// A family of fields many HarfangLab categories share (`harfanglab.toml`, `[[field_sets]]`):
/// `Process*`, `Session*`, `Agent*`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DialectFieldSet {
    /// The family's name, as categories refer to it.
    pub name: String,
    /// What its fields describe.
    pub summary: String,
    /// Every field whose name starts with one of these belongs to the family, until its members
    /// are listed (`[[set_fields]]`).
    #[serde(default)]
    pub prefixes: Vec<String>,
}

/// A member of a HarfangLab field family (`harfanglab.toml`, `[[set_fields]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SetField {
    /// The family it belongs to.
    pub set: String,
    /// The field's name.
    pub name: String,
    /// What it holds.
    pub summary: String,
}

/// A field of a HarfangLab (product, category) (`harfanglab.toml`, `[[fields]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CategoryField {
    /// The product.
    pub product: String,
    /// The category.
    pub category: String,
    /// The field's name.
    pub name: String,
    /// HarfangLab's description.
    pub summary: String,
}

/// A modifier HarfangLab's engine accepts (`harfanglab.toml`, `[[modifiers]]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DialectModifier {
    /// The modifier's name.
    pub name: String,
    /// HarfangLab's description.
    pub summary: String,
}
