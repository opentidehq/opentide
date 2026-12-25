//! What a lint's page holds (`specs/linting.md`, "Pages"). `build.rs` compiles
//! this file too, to read the pages once at build time, so it depends on serde
//! alone.
//!
//! Verus: out of scope (rule 3): fields read from a file, no decision.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// The documentation page of one lint, `data/catalogs/lints/pages/<code>.toml`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LintPage {
    /// The lint.
    pub code: String,
    /// Its name in a few words.
    pub title: String,
    /// What goes wrong.
    pub why: String,
    /// How it is found.
    pub how: String,
    /// What to do.
    pub fix: String,
    /// When a finding is safe to allow.
    pub ignore: String,
    /// The platforms it can report on; none written when it can on each.
    #[serde(default)]
    pub platforms: Vec<String>,
    /// The codes it takes over, by language or platform.
    #[serde(default)]
    pub replaces: BTreeMap<String, Vec<String>>,
    /// The vendor's documentation it rests on.
    #[serde(default)]
    pub sources: Vec<String>,
    /// Whose idea it is, when it is not ours.
    #[serde(default)]
    pub credit: Option<String>,
    /// Texts it reports.
    pub finds: Vec<Example>,
    /// Texts it leaves alone.
    pub accepts: Vec<Example>,
    /// What was measured on public rules.
    #[serde(default)]
    pub evidence: Vec<Evidence>,
}

/// A text a lint reports, or leaves alone. The tests run each one.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Example {
    /// The query language, `yaml` for a part of an object, or `toml` for a
    /// configuration.
    pub language: String,
    /// The text.
    pub text: String,
    /// What it shows.
    pub note: String,
}

/// What a lint found on a set of public rules.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    /// The rules, by the repository they are in.
    pub corpus: String,
    /// How many there were.
    pub rules: u32,
    /// How many findings.
    pub hits: u32,
    /// How many findings a person read.
    #[serde(default)]
    pub read: Option<u32>,
    /// How many of those were real.
    #[serde(default)]
    pub real: Option<u32>,
    /// What to know about the numbers.
    #[serde(default)]
    pub note: Option<String>,
}
