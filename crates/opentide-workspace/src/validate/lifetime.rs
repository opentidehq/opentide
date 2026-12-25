//! What `max_lifetime` bounds (exclusions, "Expiry"): the `expires` of an entry
//! added or changed against the base (the merge base with the default branch,
//! or, for a push to it, the commit before the push), compared with the
//! date of the head commit, as `exclusion_lifetime` (error). With no base to
//! compare, every entry is held to it by the run's date, as a warning.
//!
//! Reading a repository is above this crate, so the host gives the base
//! ([`ReadBase`], `opentide-compile`'s `git::lifetime_base`). It is read only
//! when an entry has an `expires` to judge.
//!
//! Verus: out of scope (rule 3): a comparison of dates and parsed values, tested at its boundaries

use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use jiff::civil::Date;
use opentide_core::json::Json;
use opentide_schema::configuration::exclusions::{WorkspaceExclusion, read_layers};
use opentide_schema::tree::Node;

use crate::diagnostic::Severity;
use crate::load::{self, Parsed};

/// A file as the base revision holds it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Committed {
    /// The base's text of it.
    Text(String),
    /// The base has no such file: what it holds now was added.
    Absent,
    /// The file is not the repository's to compare (outside the checkout, or
    /// an object that cannot be read).
    Unknown,
}

/// The commit the checked-out one is compared with: its merge base with the
/// default branch, or for a push to that branch the commit before the push.
pub trait BaseRevision: fmt::Debug + Send + Sync {
    /// The date of the head commit (UTC), which a lifetime counts from.
    fn head_date(&self) -> Date;

    /// The file at `path` as the base holds it.
    fn file(&self, path: &Path) -> Committed;

    /// The text of each YAML file of the workspace in the base that names
    /// `uuid`: where a rule was before its file moved.
    fn holding(&self, uuid: &str) -> Vec<String>;
}

/// The host's reader of the base of the checkout at a workspace's root; `None`
/// without a checkout, a commit, a default branch or a merge base with it.
pub type ReadBase = fn(&Path) -> Option<Box<dyn BaseRevision>>;

/// The base of one run, opened when an entry first needs it.
#[derive(Debug, Default)]
pub struct Base {
    read: Option<ReadBase>,
    root: PathBuf,
    opened: OnceLock<Option<Box<dyn BaseRevision>>>,
}

/// Where an entry is written, which names it in the base, and what it says.
#[derive(Debug, Clone, Copy)]
pub(super) enum Written<'a> {
    /// In the `platform` block of rule `uuid`, in the file at `path`.
    Rule {
        path: &'a Path,
        uuid: &'a str,
        platform: &'a str,
        entry: &'a Json,
    },
    /// In the layer of `exclusions.toml` at `path`.
    File {
        path: &'a Path,
        entry: &'a WorkspaceExclusion,
    },
}

impl Base {
    /// The base `read` gives of the workspace at `root`.
    pub fn new(read: Option<ReadBase>, root: &Path) -> Self {
        Self {
            read,
            root: root.to_path_buf(),
            opened: OnceLock::new(),
        }
    }

    fn opened(&self) -> Option<&dyn BaseRevision> {
        self.opened
            .get_or_init(|| self.read.and_then(|read| read(&self.root)))
            .as_deref()
    }

    /// `exclusion_lifetime` of the entry `name`, written at `at`, that expires
    /// on `expires`: its severity and its sentence, on `today` with
    /// `max_lifetime` of `days`.
    pub(super) fn judge(
        &self,
        at: Written<'_>,
        name: &str,
        expires: Date,
        today: Date,
        days: i32,
    ) -> Option<(Severity, String)> {
        let beyond = |from: Date| super::exclusions::days_between(from, expires) > days;
        let sentence = |from: Date| {
            format!("exclusion `{name}` expires {expires}, more than {days} days after {from}")
        };
        if let Some(base) = self.opened() {
            let head = base.head_date();
            if !beyond(head) {
                return None;
            }
            if let Some(unchanged) = unchanged(base, at) {
                return (!unchanged).then(|| (Severity::Error, sentence(head)));
            }
        }
        beyond(today).then(|| {
            let message = format!(
                "{} (there is no merge base with the default branch to tell whether it is new)",
                sentence(today)
            );
            (Severity::Warning, message)
        })
    }
}

/// Whether the base holds the entry `at` as it is written now: its parsed
/// value, whatever its formatting, so that any other change (a wider `match`,
/// another name) is one. `None` when the base cannot say.
fn unchanged(base: &dyn BaseRevision, at: Written<'_>) -> Option<bool> {
    match at {
        Written::File { path, entry } => match base.file(path) {
            Committed::Text(text) => Some(
                read_layers([("exclusions.toml", text.as_str())])
                    .entries
                    .into_iter()
                    .any(|before| {
                        // Its place in the file is not part of what it says.
                        let place = entry.place;
                        WorkspaceExclusion { place, ..before } == *entry
                    }),
            ),
            Committed::Absent => Some(false),
            Committed::Unknown => None,
        },
        Written::Rule {
            path,
            uuid,
            platform,
            entry,
        } => {
            let here = base.file(path);
            if here == Committed::Unknown {
                return None;
            }
            if let Committed::Text(text) = &here
                && let Some(entries) = of_rule(text, uuid, platform)
            {
                return Some(entries.contains(entry));
            }
            // The file is new, or held another rule: the rule may have moved.
            Some(
                base.holding(uuid)
                    .iter()
                    .find_map(|text| of_rule(text, uuid, platform))
                    .is_some_and(|entries| entries.contains(entry)),
            )
        }
    }
}

/// The entries of the `platform` block of `text`, when it is rule `uuid`'s.
fn of_rule(text: &str, uuid: &str, platform: &str) -> Option<Vec<Json>> {
    let Parsed::Document(document) = load::parse(text.as_bytes()) else {
        return None;
    };
    let root = document.root_node()?;
    let written = root.get("metadata")?.get("uuid")?.as_str()?;
    if !written.eq_ignore_ascii_case(uuid) {
        return None;
    }
    let items = root
        .get("configurations")
        .and_then(|blocks| blocks.get(platform))
        .and_then(|block| block.get("exclusions"))
        .and_then(Node::items)
        .unwrap_or_default();
    Some(items.into_iter().map(Json::from_node).collect())
}
