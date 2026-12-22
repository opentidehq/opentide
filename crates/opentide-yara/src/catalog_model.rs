//! The data model of the YARA catalogs (#1743).
//!
//! Shared by the crate (`catalog.rs` reads the models) and by its build script (`#[path]`), which
//! parses the two catalog files once and stores them pre-parsed: this file depends on `serde` and
//! on nothing else of the crate.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Whether the platform takes syntax only YARA-X has (`with`, digit
/// separators, float meta values, `\"\"\"` strings, booleans in `of` tuples, hex or octal
/// jump bounds, `.len()`). While `Refused`, using it is the error
/// `yara_x_only_syntax`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum YaraXSyntax {
    /// YARA-X's syntax is the language: a raw `.yar` file.
    #[default]
    Allowed,
    /// The platform's engine is not known to take it: the profile's start.
    Refused,
}

/// A scalar type, or the shape of a module member.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Kind {
    Integer,
    Float,
    String,
    Boolean,
    Regexp,
    Struct,
    Array,
    Dict,
    Function,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Overload {
    /// One letter per argument: `i`, `f`, `s`, `r`, `b` (`?` a structure).
    pub args: String,
    pub ret: String,
    #[serde(default)]
    pub doc: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Member {
    pub module: String,
    /// `sections[].name`: `[]` is an array element, `{}` a dictionary value.
    pub path: String,
    pub kind: Kind,
    #[serde(default)]
    pub element: Option<Kind>,
    #[serde(default)]
    pub doc: Option<String>,
    #[serde(default, rename = "overload")]
    pub overloads: Vec<Overload>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProfileData {
    /// `allowed` or `refused`: whether YARA-X-only syntax is taken. Any
    /// other value fails the catalog's load (and its tests), never a silent
    /// `refused`.
    pub yara_x_syntax: YaraXSyntax,
    pub ascii_only: bool,
    #[serde(default)]
    pub max_characters: Option<usize>,
    pub confirmed_modules: Vec<String>,
    pub recommended_meta: Vec<String>,
    #[serde(default)]
    pub context_values: Vec<String>,
    /// The libyara versions the platform's agents run, as `major.minor`
    /// (`["4.5", "4.3", "4.2"]`). Empty: not recorded, no engine check.
    #[serde(default)]
    pub engines: Vec<String>,
    /// Which of the platform's agents run each engine of `engines`, by engine
    /// (`"4.5" = "3.7 or later"`): what `yara_engine_version` names. An engine
    /// missing here is named by its version alone.
    #[serde(default)]
    pub engine_agents: BTreeMap<String, String>,
    /// Members of confirmed modules the platform's agents lack, as `module.path`
    /// (`pe.signatures[].verified`): using one is `yara_unknown_module_member`.
    #[serde(default)]
    pub absent_members: Vec<String>,
    /// The external variables the platform's agents define, by name, with their type
    /// (`filepath = "string"`): a rule may use them as identifiers.
    #[serde(default)]
    pub variables: BTreeMap<String, Kind>,
}
