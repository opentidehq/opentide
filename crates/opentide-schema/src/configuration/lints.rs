//! The catalogue of lints (`data/catalogs/lints/catalogue.toml`): each code
//! `opentide lint` reports with its group, its check and its default level
//! (`specs/linting.md`, "The catalogue"), and the codes only `opentide
//! validate` reports, which no setting changes.
//!
//! [`CATALOGUE`] is the one list. Every code of `opentide explain` that is not
//! retired is in exactly one half of it: a test of the command line fails for a
//! code that is in neither.
//!
//! Verus: pending #5360

use std::sync::LazyLock;

use indexmap::{IndexMap, IndexSet};
use serde::Deserialize;

use super::level::Level;

/// The groups, in the order of the specification.
pub const GROUPS: [&str; 8] = [
    "reliability",
    "evasion",
    "performance",
    "noise",
    "triage",
    "tests",
    "hygiene",
    "portability",
];

/// The levels a setting names, the most severe first. `off` is one, except for
/// a check's `severity`.
pub const LEVELS: [Level; 5] = [
    Level::Error,
    Level::Warning,
    Level::Advisory,
    Level::Info,
    Level::Off,
];

impl Level {
    /// The level as `lint.toml` and `lint --json` write it.
    #[must_use]
    // unproved(no-decision): the name of each level, one row each
    pub const fn name(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Advisory => "advisory",
            Self::Info => "info",
            Self::Off => "off",
        }
    }

    /// The level called `name`.
    #[must_use]
    // unproved(pending #5360)
    pub fn parse(name: &str) -> Option<Self> {
        LEVELS.into_iter().find(|level| level.name() == name)
    }

    /// The more severe of two levels.
    #[must_use]
    pub const fn most_severe(self, other: Self) -> Self {
        super::level::most_severe(self, other)
    }
}

impl<'de> Deserialize<'de> for Level {
    // unproved(library): serde reads the text, and `Level::parse` decides
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        Self::parse(&name).ok_or_else(|| serde::de::Error::custom(format!("{name} is not a level")))
    }
}

/// What a finding of a lint is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Judged {
    /// One platform block.
    Block,
    /// The whole object.
    Object,
    /// The workspace, with the places it was found.
    Workspace,
}

/// A kind of finding of a lint with a level of its own.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    /// The case, as a sentence.
    pub when: String,
    /// The level its findings start from.
    pub level: Level,
    /// Whether the findings the engine reports as a note are this case.
    #[serde(default)]
    pub engine_note: bool,
    /// Whether every finding is this case in a workspace that has no
    /// `visibility.toml`.
    #[serde(default)]
    pub no_visibility: bool,
}

/// One lint.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    /// Its code.
    pub code: String,
    /// Its group, one of [`GROUPS`].
    pub group: String,
    /// The check that reports it, one of
    /// [`CHECK_NAMES`](super::lint::CHECK_NAMES).
    pub check: String,
    /// Its default level.
    pub level: Level,
    /// The kinds of finding with a level of their own.
    #[serde(default)]
    pub cases: Vec<Case>,
    /// The codes that are reported instead when they find the same mistake at
    /// the same place.
    #[serde(default)]
    pub yields_to: Vec<String>,
    /// What its findings are about.
    pub judged: Judged,
    /// What it reads.
    pub needs: Vec<String>,
    /// The RFC that defines it, or `shipped`.
    pub rfc: String,
    /// One sentence; none for a code of the engines, whose sentence `opentide
    /// explain` has.
    #[serde(default)]
    pub summary: Option<String>,
    /// The codes it takes over, by language or platform: a setting on one of
    /// them counts for this lint there.
    #[serde(default)]
    pub replaces: IndexMap<String, Vec<String>>,
}

impl Entry {
    /// The codes it takes over in `language` or on `platform`.
    // unproved(pending #5360)
    pub fn replaced<'a>(
        &'a self,
        language: Option<&'a str>,
        platform: Option<&'a str>,
    ) -> impl Iterator<Item = &'a str> {
        self.replaces
            .iter()
            .filter(move |(scope, _)| {
                Some(scope.as_str()) == language || Some(scope.as_str()) == platform
            })
            .flat_map(|(_, codes)| codes.iter().map(String::as_str))
    }

    /// Whether this version reports it: the catalogue also holds the lints
    /// that the specification defines and that are still to be built. One that
    /// needs a tenant is no code of the engine: the commands that ask a tenant
    /// report it.
    #[must_use]
    // unproved(pending #5360)
    pub fn is_reported(&self) -> bool {
        self.rfc == "shipped"
            || self.needs.iter().any(|need| need == "tenant")
            || opentide_core::codes::ALL.contains(&self.code.as_str())
    }

    /// The case of the findings the engine reports as a note.
    #[must_use]
    // unproved(pending #5360)
    pub fn note_case(&self) -> Option<&Case> {
        self.cases.iter().find(|case| case.engine_note)
    }

    /// The case of the findings in a workspace that has no `visibility.toml`.
    #[must_use]
    // unproved(pending #5360)
    pub fn undeclared_case(&self) -> Option<&Case> {
        self.cases.iter().find(|case| case.no_visibility)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    lints: Vec<Entry>,
    validate_only: IndexSet<String>,
}

/// The catalogue.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Catalogue {
    /// Every lint, by its code, in the order of the file.
    pub lints: IndexMap<String, Entry>,
    /// The codes that only `opentide validate` reports.
    pub validate_only: IndexSet<String>,
}

impl Catalogue {
    /// Reads a catalogue.
    ///
    /// # Errors
    ///
    /// The text is not one, or lists a lint twice.
    // unproved(pending #5360)
    pub fn parse(text: &str) -> Result<Self, toml::de::Error> {
        let file: File = toml::from_str(text)?;
        let mut lints = IndexMap::with_capacity(file.lints.len());
        for lint in file.lints {
            if let Some(first) = lints.insert(lint.code.clone(), lint) {
                return Err(serde::de::Error::custom(format!(
                    "{} is listed twice",
                    first.code
                )));
            }
        }
        Ok(Self {
            lints,
            validate_only: file.validate_only,
        })
    }

    /// The lint called `code`.
    #[must_use]
    pub fn lint(&self, code: &str) -> Option<&Entry> {
        self.lints.get(code)
    }

    /// Every code a setting may name: a lint's, or one only `validate`
    /// reports.
    pub fn codes(&self) -> impl Iterator<Item = &str> {
        self.lints
            .keys()
            .chain(&self.validate_only)
            .map(String::as_str)
    }
}

/// The catalogue opentide ships.
#[expect(
    clippy::expect_used,
    reason = "a file compiled in: a bad one fails the tests, never a user's document"
)]
pub static CATALOGUE: LazyLock<Catalogue> = LazyLock::new(|| {
    Catalogue::parse(opentide_dataset::text!(
        "data/catalogs/lints/catalogue.toml"
    ))
    .expect("the catalogue of lints is valid")
});
