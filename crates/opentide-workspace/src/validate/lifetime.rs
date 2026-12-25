//! What `max_lifetime` bounds (exclusions, "Expiry"): an `expires` added or
//! changed against the merge base with the default branch, compared with the
//! date of the head commit, as `exclusion_lifetime` (error). With no base to
//! compare, every entry is held to it by the run's date, as a warning.
//!
//! Reading a repository is above this crate, so the host gives the base
//! ([`ReadBase`], `opentide-compile`'s `git::lifetime_base`). It is read only
//! when an entry has an `expires` to judge.
//!
//! Verus: out of scope (rule 3): a comparison of dates and names, tested at its boundaries

use std::fmt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use jiff::civil::Date;
use opentide_core::json::Json;
use opentide_schema::configuration::exclusions::read_layers;
use opentide_schema::objects::platform::exclusion;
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

/// The merge base of the checked-out commit with the default branch.
pub trait BaseRevision: fmt::Debug + Send + Sync {
    /// The date of the head commit (UTC), which a lifetime counts from.
    fn head_date(&self) -> Date;

    /// The file at `path` as the base holds it.
    fn file(&self, path: &Path) -> Committed;

    /// The text of each YAML file of the workspace in the base that contains
    /// `needle`: where a rule was before its file moved.
    fn holding(&self, needle: &str) -> Vec<String>;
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

/// Where an entry is written, which names it in the base.
#[derive(Debug, Clone, Copy)]
pub(super) enum Written<'a> {
    /// In the `platform` block of rule `uuid`, in the file at `path`.
    Rule {
        path: &'a Path,
        uuid: &'a str,
        platform: &'a str,
    },
    /// In the layer of `exclusions.toml` at `path`.
    File { path: &'a Path },
}

/// The `name` and `expires` of each entry a base holds.
type Entries = Vec<(String, Option<String>)>;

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
            if let Some(entries) = entries(base, at) {
                let unchanged = entries.iter().any(|(other, before)| {
                    other == name && before.as_deref().and_then(exclusion::date) == Some(expires)
                });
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

/// The entries the base holds where `at` is written now; `None` when the base
/// cannot say.
fn entries(base: &dyn BaseRevision, at: Written<'_>) -> Option<Entries> {
    match at {
        Written::File { path } => match base.file(path) {
            Committed::Text(text) => Some(
                read_layers([("exclusions.toml", text.as_str())])
                    .entries
                    .into_iter()
                    .map(|entry| (entry.name, entry.expires))
                    .collect(),
            ),
            Committed::Absent => Some(Vec::new()),
            Committed::Unknown => None,
        },
        Written::Rule {
            path,
            uuid,
            platform,
        } => {
            let here = base.file(path);
            if here == Committed::Unknown {
                return None;
            }
            if let Committed::Text(text) = &here
                && let Some(entries) = of_rule(text, uuid, platform)
            {
                return Some(entries);
            }
            // The file is new, or held another rule: the rule may have moved.
            Some(
                base.holding(uuid)
                    .iter()
                    .find_map(|text| of_rule(text, uuid, platform))
                    .unwrap_or_default(),
            )
        }
    }
}

/// The entries of the `platform` block of `text`, when it is rule `uuid`'s.
fn of_rule(text: &str, uuid: &str, platform: &str) -> Option<Entries> {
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
    Some(
        items
            .into_iter()
            .filter_map(|item| {
                let item = Json::from_node(item);
                let text = |key: &str| item.get(key).and_then(Json::as_str).map(str::to_owned);
                Some((text("name")?, text("expires")))
            })
            .collect(),
    )
}
