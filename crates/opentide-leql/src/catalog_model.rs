//! The catalogue's form on disk: the event types of Rapid7's schemas and their keys.
//!
//! Verus: out of scope (rule 1): data

use serde::{Deserialize, Serialize};

/// The version of the catalogue's form. A catalogue of another version is not read.
pub const FORMAT: u32 = 1;

/// The file a sync writes, under [`CACHE_DIR`].
pub const CATALOG_FILE: &str = "leql-catalog.toml";

/// Where the host keeps the synced catalogue, under its cache directory.
pub const CACHE_DIR: &str = "catalogs/rapid7";

/// A synced catalogue.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CatalogData {
    /// [`FORMAT`].
    pub format: u32,
    /// The day the schemas were fetched, `YYYY-MM-DD`.
    pub fetched: String,
    /// One per event type.
    #[serde(default, rename = "event_type")]
    pub event_types: Vec<EventType>,
}

/// One event type and its schema.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EventType {
    /// Its name, as `from(event_type = …)` writes it.
    pub name: String,
    /// Where its schema was fetched from.
    pub url: String,
    /// The SHA-256 of the schema's bytes, in lower-case hex.
    pub sha256: String,
    /// The schema's description.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    /// Its keys.
    #[serde(default, rename = "key")]
    pub keys: Vec<Key>,
}

/// What a key holds.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum KeyType {
    /// Text.
    #[default]
    Text,
    /// A number, or text that is only digits.
    Number,
    /// `true` or `false`.
    Boolean,
    /// An IP address, or an address that may be a host name.
    Address,
    /// A date and time.
    Datetime,
    /// Holds keys of its own.
    Object,
}

/// One key of an event type.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Key {
    /// Its dotted path.
    pub path: String,
    /// What it holds.
    #[serde(default, rename = "type")]
    pub kind: KeyType,
    /// The schema's `format` (`date-time`, `ipv4`); several alternatives' are joined with a
    /// comma. Empty when it gives none.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub format: String,
    /// Its closed list of values, empty when any value goes.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub values: Vec<String>,
    /// Other names of its last segment.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub aliases: Vec<String>,
    /// Whether any key below it is taken.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub open: bool,
    /// Whether it holds a list: an index may follow it.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub array: bool,
    /// Whether Rapid7 fills it in by user attribution.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub attributed: bool,
    /// Rapid7's description, for hover.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
}
