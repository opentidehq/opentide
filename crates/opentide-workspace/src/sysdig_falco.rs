//! An organisation's Falco macros and lists for Sysdig, as deploy reads them
//! (sysdig-falco-1.0, `sysdig.falco::1.0`, RFC 0029, #3457): the entries of
//! `.opentide/configurations/platforms/sysdig-falco.toml`, each naming the
//! Sysdig tenants it is defined on, and the Sysdig ids deploy keeps per
//! tenant in `.opentide/states/sysdig-falco/<tenant>.json`
//! (`sysdig.falco.state::1.0`, keyed by kind, name and append flag).
//!
//! [`read`] loads the file and reports every constraint the spec lists
//! ([`Issue`]); a run deploys nothing for Sysdig while one stands.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fs::{FileSystem, WriteFs};
use crate::state::shard::StateError;

/// The file, relative to the workspace.
pub const FILE: &str = ".opentide/configurations/platforms/sysdig-falco.toml";
/// The folder of the per-tenant state files, relative to the workspace.
pub const STATE_DIR: &str = ".opentide/states/sysdig-falco";
/// The state file's `schema`.
pub const STATE_SCHEMA: &str = "sysdig.falco.state::1.0";

/// A byte range of `sysdig-falco.toml`.
pub type Span = std::ops::Range<usize>;

/// A macro or a list. Ordered as the state file sorts them: `list`, `macro`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    /// A list (`[[lists]]`, `/api/secure/falco/lists`).
    List,
    /// A macro (`[[macros]]`, `/api/secure/falco/macros`).
    Macro,
}

impl Kind {
    /// The text a state file and a row use.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::List => "list",
            Self::Macro => "macro",
        }
    }

    /// The kind written as *text*.
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "list" => Some(Self::List),
            "macro" => Some(Self::Macro),
            _ => None,
        }
    }
}

/// What an entry holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A macro's condition, its lines joined with single spaces.
    Condition(String),
    /// A list's items, in order.
    Items(Vec<String>),
}

/// One `[[lists]]` or `[[macros]]` entry. It is the same entry on each of its
/// tenants.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Entry {
    /// Its name.
    pub name: String,
    /// The Sysdig tenants it is defined on.
    pub tenants: Vec<String>,
    /// Why it exists; never sent.
    pub description: Option<String>,
    /// What it holds.
    pub body: Body,
    /// Whether it appends to the definition of that name.
    pub append: bool,
    /// `false` reads the entry as absent.
    pub enabled: bool,
    /// The bytes of its table header (`[[lists]]` or `[[macros]]`).
    pub span: Span,
    /// The bytes of its `name` value.
    pub name_span: Span,
    /// The bytes of its `condition` or `items` value.
    pub body_span: Span,
    /// The bytes of its `tenants` value.
    pub tenants_span: Span,
}

impl Entry {
    /// Whether it is a macro or a list.
    #[must_use]
    pub fn kind(&self) -> Kind {
        match self.body {
            Body::Condition(_) => Kind::Macro,
            Body::Items(_) => Kind::List,
        }
    }

    /// The key deploy addresses it by: kind, name and append flag.
    #[must_use]
    pub fn key(&self) -> Key {
        Key {
            kind: self.kind(),
            name: self.name.clone(),
            append: self.append,
        }
    }

    /// The names its text reads: what an entry after it needs.
    #[must_use]
    pub fn reads(&self) -> Vec<String> {
        match &self.body {
            Body::Condition(text) => identifiers(text),
            Body::Items(items) => items.iter().flat_map(|item| identifiers(item)).collect(),
        }
    }
}

/// The key of an entry on a tenant: its kind, its name and whether it
/// appends. A renamed entry, or one that changes kind or append flag, is a
/// new key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Key {
    /// Macro or list.
    pub kind: Kind,
    /// The name.
    pub name: String,
    /// Whether the entry appends.
    pub append: bool,
}

/// A constraint of the file that does not hold ([`read`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    /// The code (`sysdig_falco_config`, `sysdig_falco_tenant`,
    /// `falco_definition_name`, `falco_append_condition`,
    /// `sysdig_falco_duplicate`, `falco_definition_cycle`).
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
    /// The bytes of the file it points at: the offending key or value, or the
    /// entry's table when there is no finer place.
    pub span: Span,
}

impl Issue {
    fn new(code: &'static str, message: impl Into<String>, span: &Span) -> Self {
        Self {
            code,
            message: message.into(),
            span: span.clone(),
        }
    }
}

/// What reading the file found.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Read {
    /// Every entry, in file order: `[[lists]]` first, then `[[macros]]`
    /// (empty while the file's shape is wrong).
    pub entries: Vec<Entry>,
    /// What the file breaks; deploy sends nothing for Sysdig while any stands.
    pub issues: Vec<Issue>,
}

impl Read {
    /// The enabled entries defined on *tenant*, in file order.
    pub fn on<'a>(&'a self, tenant: &'a str) -> impl Iterator<Item = &'a Entry> + 'a {
        self.entries
            .iter()
            .filter(move |entry| entry.enabled && entry.tenants.iter().any(|named| named == tenant))
    }

    /// The tenants the enabled entries name, sorted.
    #[must_use]
    pub fn tenants(&self) -> Vec<&str> {
        let named: BTreeSet<&str> = self
            .entries
            .iter()
            .filter(|entry| entry.enabled)
            .flat_map(|entry| entry.tenants.iter().map(String::as_str))
            .collect();
        named.into_iter().collect()
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    #[serde(default)]
    lists: Vec<toml::Spanned<RawList>>,
    #[serde(default)]
    macros: Vec<toml::Spanned<RawMacro>>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum RawItem {
    Text(String),
    Int(i64),
    Float(f64),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawList {
    name: toml::Spanned<String>,
    tenants: toml::Spanned<Vec<String>>,
    description: Option<String>,
    items: toml::Spanned<Vec<RawItem>>,
    #[serde(default)]
    append: bool,
    #[serde(default = "yes")]
    enabled: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawMacro {
    name: toml::Spanned<String>,
    tenants: toml::Spanned<Vec<String>>,
    description: Option<String>,
    condition: toml::Spanned<String>,
    #[serde(default)]
    append: bool,
    #[serde(default = "yes")]
    enabled: bool,
}

fn yes() -> bool {
    true
}

/// Falco's operators and keywords: not a name (`falco_definition_name`).
const KEYWORDS: [&str; 22] = [
    "and",
    "or",
    "not",
    "in",
    "exists",
    "val",
    "contains",
    "icontains",
    "startswith",
    "endswith",
    "glob",
    "iglob",
    "pmatch",
    "bcontains",
    "bstartswith",
    "intersects",
    "in_cidr",
    "regex",
    "len",
    "all",
    "any",
    "none",
];

/// Whether *name* is a Falco identifier that is no operator or keyword.
#[must_use]
pub fn is_name(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        && !KEYWORDS.contains(&name)
}

/// The identifiers in *text*, as a reference to another entry looks.
#[must_use]
pub fn identifiers(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut word = String::new();
    for ch in text.chars().chain(std::iter::once(' ')) {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            word.push(ch);
        } else if !word.is_empty() {
            if word.starts_with(|first: char| first.is_ascii_digit()) {
                word.clear();
            } else {
                found.push(std::mem::take(&mut word));
            }
        }
    }
    found
}

/// The file of the workspace at *root*, checked against *sysdig_tenants*, the
/// Sysdig tenants of `platforms/sysdig.toml`. A missing file defines nothing.
pub fn read(fs: &dyn FileSystem, root: &Path, sysdig_tenants: &[String]) -> Read {
    let Ok(bytes) = fs.read(&root.join(FILE)) else {
        return Read::default();
    };
    let mut found = Read::default();
    let text = match String::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => {
            found.issues.push(Issue::new(
                "sysdig_falco_config",
                format!("{FILE}: {error}"),
                &(0..0),
            ));
            return found;
        }
    };
    let file = match toml::from_str::<File>(&text) {
        Ok(file) => file,
        Err(error) => {
            found.issues.push(Issue::new(
                "sysdig_falco_config",
                format!("{FILE}: {}", error.message()),
                &error.span().unwrap_or(0..0),
            ));
            return found;
        }
    };
    for table in file.lists {
        let span = table.span();
        let list = table.into_inner();
        found.entries.push(Entry {
            name_span: list.name.span(),
            tenants_span: list.tenants.span(),
            body_span: list.items.span(),
            span,
            name: list.name.into_inner(),
            tenants: list.tenants.into_inner(),
            description: list.description,
            body: Body::Items(
                list.items
                    .into_inner()
                    .into_iter()
                    .map(|item| match item {
                        RawItem::Text(text) => text,
                        RawItem::Int(number) => number.to_string(),
                        RawItem::Float(number) => number.to_string(),
                    })
                    .collect(),
            ),
            append: list.append,
            enabled: list.enabled,
        });
    }
    for table in file.macros {
        let span = table.span();
        let item = table.into_inner();
        found.entries.push(Entry {
            name_span: item.name.span(),
            tenants_span: item.tenants.span(),
            body_span: item.condition.span(),
            span,
            name: item.name.into_inner(),
            tenants: item.tenants.into_inner(),
            description: item.description,
            body: Body::Condition(join_lines(item.condition.get_ref())),
            append: item.append,
            enabled: item.enabled,
        });
    }
    check(&found.entries, sysdig_tenants, &mut found.issues);
    found
}

/// A multi-line condition with its lines joined by single spaces.
fn join_lines(condition: &str) -> String {
    condition
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

fn check(entries: &[Entry], sysdig_tenants: &[String], issues: &mut Vec<Issue>) {
    for entry in entries {
        let label = format!("{} '{}'", entry.kind().as_str(), entry.name);
        if entry.tenants.is_empty() {
            issues.push(Issue::new(
                "sysdig_falco_config",
                format!("the {label} names no tenant: `tenants` is non-empty"),
                &entry.tenants_span,
            ));
        }
        match &entry.body {
            Body::Condition(condition) if condition.trim().is_empty() => issues.push(Issue::new(
                "sysdig_falco_config",
                format!("the {label} has a blank `condition`"),
                &entry.body_span,
            )),
            Body::Items(items) if entry.append && items.is_empty() => issues.push(Issue::new(
                "sysdig_falco_config",
                format!("the appended {label} adds no item"),
                &entry.body_span,
            )),
            _ => {}
        }
        for tenant in &entry.tenants {
            if !sysdig_tenants.contains(tenant) {
                issues.push(Issue::new(
                    "sysdig_falco_tenant",
                    format!("the {label} names tenant '{tenant}', which is no Sysdig tenant of platforms/sysdig.toml"),
                    &entry.tenants_span,
                ));
            }
        }
        if !is_name(&entry.name) {
            issues.push(Issue::new(
                "falco_definition_name",
                format!(
                    "'{}' is not a Falco identifier (`[A-Za-z_][A-Za-z0-9_]*`) or is an operator or keyword",
                    entry.name
                ),
                &entry.name_span,
            ));
        }
        if let (true, Body::Condition(condition)) = (entry.append, &entry.body) {
            let first = condition.split_whitespace().next().unwrap_or_default();
            if first != "and" && first != "or" {
                issues.push(Issue::new(
                    "falco_append_condition",
                    format!(
                        "the appended {label}'s condition starts with 'and' or 'or', not '{first}'"
                    ),
                    &entry.body_span,
                ));
            }
        }
    }
    duplicates(entries, issues);
    cycles(entries, issues);
}

/// Among the enabled entries, a key appears at most once per tenant, and a
/// macro and a list do not share a name on a tenant.
fn duplicates(entries: &[Entry], issues: &mut Vec<Issue>) {
    let mut seen: BTreeMap<(&str, Key), (usize, Span)> = BTreeMap::new();
    let mut kinds: BTreeMap<(&str, &str), Kind> = BTreeMap::new();
    let mut told: BTreeSet<String> = BTreeSet::new();
    for entry in entries.iter().filter(|entry| entry.enabled) {
        for tenant in &entry.tenants {
            let held = seen
                .entry((tenant, entry.key()))
                .or_insert((0, entry.name_span.clone()));
            held.0 += 1;
            held.1.clone_from(&entry.name_span);
            let clash = kinds
                .insert((tenant, &entry.name), entry.kind())
                .is_some_and(|other| other != entry.kind());
            if clash && told.insert(format!("kind {tenant} {}", entry.name)) {
                issues.push(Issue::new(
                    "sysdig_falco_duplicate",
                    format!(
                        "'{}' is both a macro and a list on tenant '{tenant}'",
                        entry.name
                    ),
                    &entry.name_span,
                ));
            }
        }
    }
    for ((tenant, key), (count, span)) in seen {
        if count > 1 {
            issues.push(Issue::new(
                "sysdig_falco_duplicate",
                format!(
                    "{} {} '{}' is defined {count} times on tenant '{tenant}'{}",
                    if key.append { "the appended" } else { "the" },
                    key.kind.as_str(),
                    key.name,
                    if key.append {
                        "; merge the appends into one entry"
                    } else {
                        ""
                    }
                ),
                &span,
            ));
        }
    }
}

/// On a tenant, the enabled entries do not name each other in a cycle.
fn cycles(entries: &[Entry], issues: &mut Vec<Issue>) {
    let tenants: BTreeSet<&str> = entries
        .iter()
        .filter(|entry| entry.enabled)
        .flat_map(|entry| entry.tenants.iter().map(String::as_str))
        .collect();
    for tenant in tenants {
        let mine: Vec<&Entry> = entries
            .iter()
            .filter(|entry| entry.enabled && entry.tenants.iter().any(|named| named == tenant))
            .collect();
        let mut edges: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
        for entry in &mine {
            edges
                .entry(entry.name.as_str())
                .or_default()
                .extend(entry.reads().into_iter().filter(|read| *read != entry.name));
        }
        let mut state: BTreeMap<&str, u8> = BTreeMap::new();
        for start in edges.keys().copied() {
            if cyclic(start, &edges, &mut state) {
                issues.push(Issue::new(
                    "falco_definition_cycle",
                    format!("the entries on tenant '{tenant}' name each other in a cycle through '{start}'"),
                    &mine
                        .iter()
                        .find(|entry| entry.name == start)
                        .map_or(0..0, |entry| entry.name_span.clone()),
                ));
                break;
            }
        }
    }
}

fn cyclic<'a>(
    at: &'a str,
    edges: &'a BTreeMap<&'a str, BTreeSet<String>>,
    state: &mut BTreeMap<&'a str, u8>,
) -> bool {
    match state.get(at) {
        Some(1) => return true,
        Some(_) => return false,
        None => {}
    }
    state.insert(at, 1);
    if let Some(next) = edges.get(at) {
        for name in next {
            if let Some((key, _)) = edges.get_key_value(name.as_str())
                && cyclic(key, edges, state)
            {
                return true;
            }
        }
    }
    state.insert(at, 2);
    false
}

// --------------------------------------------------------------- state file

/// One entry of a tenant's state file: what deploy wrote or a person adopted.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
#[serde(deny_unknown_fields)]
pub struct StateEntry {
    /// Whether the entry appends.
    pub append: bool,
    /// The Sysdig id, a canonical decimal integer.
    pub id: String,
    /// `macro` or `list`.
    pub kind: String,
    /// The name.
    pub name: String,
    /// The `version` deploy last left; absent on an adopted entry until its
    /// first write.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub version: Option<u64>,
}

impl StateEntry {
    /// The entry *id*, of *key*, at *version*.
    pub fn new(key: &Key, id: impl Into<String>, version: Option<u64>) -> Self {
        Self {
            append: key.append,
            id: id.into(),
            kind: key.kind.as_str().to_owned(),
            name: key.name.clone(),
            version,
        }
    }

    /// The key it is addressed by; `None` when its kind is neither.
    #[must_use]
    pub fn key(&self) -> Option<Key> {
        Some(Key {
            kind: Kind::parse(&self.kind)?,
            name: self.name.clone(),
            append: self.append,
        })
    }
}

/// A tenant's state file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[non_exhaustive]
#[serde(deny_unknown_fields)]
pub struct State {
    /// The entries, sorted by kind, name, then append (`false` first).
    pub entries: Vec<StateEntry>,
    /// `sysdig.falco.state::1.0`.
    pub schema: String,
    /// The tenant, equal to the file's stem.
    pub tenant: String,
}

impl State {
    /// A state with no entry, for *tenant*.
    #[must_use]
    pub fn empty(tenant: &str) -> Self {
        Self {
            entries: Vec::new(),
            schema: STATE_SCHEMA.to_owned(),
            tenant: tenant.to_owned(),
        }
    }

    /// The entry of *key*.
    #[must_use]
    pub fn get(&self, key: &Key) -> Option<&StateEntry> {
        self.entries
            .iter()
            .find(|entry| entry.key().as_ref() == Some(key))
    }

    /// Records *entry*, replacing the one of its key, and keeps the order.
    pub fn put(&mut self, entry: StateEntry) {
        let key = entry.key();
        self.entries.retain(|held| held.key() != key);
        self.entries.push(entry);
        self.entries
            .sort_by(|a, b| (&a.kind, &a.name, a.append).cmp(&(&b.kind, &b.name, b.append)));
    }

    /// Removes the entry of *key*, which it held.
    pub fn remove(&mut self, key: &Key) -> Option<StateEntry> {
        let at = self
            .entries
            .iter()
            .position(|entry| entry.key().as_ref() == Some(key))?;
        Some(self.entries.remove(at))
    }
}

/// The state file of *tenant* at *root*.
#[must_use]
pub fn state_path(root: &Path, tenant: &str) -> PathBuf {
    root.join(STATE_DIR).join(format!("{tenant}.json"))
}

fn shape(path: &Path, detail: &str) -> StateError {
    StateError::new(
        "deployment_state_shape",
        format!("{} {detail}", path.display()),
    )
}

/// *tenant*'s state file in the workspace at *root*; none recorded is an empty
/// state.
///
/// # Errors
///
/// `deployment_state_shape`: the file is not JSON, breaks
/// `sysdig.falco.state::1.0`, names another tenant than its stem, holds a
/// key twice, or is not sorted.
pub fn load_state(fs: &dyn FileSystem, root: &Path, tenant: &str) -> Result<State, StateError> {
    let path = state_path(root, tenant);
    let Ok(bytes) = fs.read(&path) else {
        return Ok(State::empty(tenant));
    };
    let state: State = serde_json::from_slice(&bytes)
        .map_err(|error| shape(&path, &format!("cannot be read: {error}")))?;
    if state.schema != STATE_SCHEMA {
        return Err(shape(
            &path,
            &format!("has schema {:?}, expected {STATE_SCHEMA:?}", state.schema),
        ));
    }
    if state.tenant != tenant {
        return Err(shape(
            &path,
            &format!(
                "records tenant {:?}, but its file name is {tenant:?}",
                state.tenant
            ),
        ));
    }
    if state.entries.is_empty() {
        return Err(shape(&path, "has no entries; a file with none is deleted"));
    }
    let mut previous: Option<(String, String, bool)> = None;
    for entry in &state.entries {
        if entry.key().is_none() {
            return Err(shape(
                &path,
                &format!(
                    "has kind {:?}, which is neither \"macro\" nor \"list\"",
                    entry.kind
                ),
            ));
        }
        if !is_name_pattern(&entry.name) {
            return Err(shape(
                &path,
                &format!("has name {:?}, which is no Falco name", entry.name),
            ));
        }
        if !canonical_decimal(&entry.id) {
            return Err(shape(
                &path,
                &format!(
                    "has id {:?}, which is no canonical decimal integer",
                    entry.id
                ),
            ));
        }
        if entry.version == Some(0) {
            return Err(shape(&path, "has version 0"));
        }
        let here = (entry.kind.clone(), entry.name.clone(), entry.append);
        if let Some(before) = &previous {
            match before.cmp(&here) {
                std::cmp::Ordering::Equal => {
                    return Err(shape(
                        &path,
                        &format!("holds {} '{}' twice", entry.kind, entry.name),
                    ));
                }
                std::cmp::Ordering::Greater => {
                    return Err(shape(
                        &path,
                        "is not sorted by kind, name, then append (false first)",
                    ));
                }
                std::cmp::Ordering::Less => {}
            }
        }
        previous = Some(here);
    }
    Ok(state)
}

/// Whether *id* is a canonical decimal integer: `0`, or digits with no
/// leading zero.
fn canonical_decimal(id: &str) -> bool {
    id == "0"
        || (!id.is_empty() && !id.starts_with('0') && id.chars().all(|ch| ch.is_ascii_digit()))
}

fn is_name_pattern(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

/// Writes *state* durably through *fs* (sorted keys, two-space indent, one
/// trailing newline), or removes the file when it holds no entry.
///
/// # Errors
///
/// The file cannot be written or removed.
pub fn save_state(fs: &dyn WriteFs, root: &Path, state: &State) -> io::Result<()> {
    let path = state_path(root, &state.tenant);
    if state.entries.is_empty() {
        // Both filesystems accept a file that is already gone.
        return fs.remove_durable(&path);
    }
    let mut text = serde_json::to_string_pretty(state).map_err(io::Error::other)?;
    text.push('\n');
    fs.write_durable(&path, text.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::MemoryFs;

    fn config(text: &str) -> Read {
        let fs = MemoryFs::new();
        fs.write(format!("/ws/{FILE}"), text);
        read(&fs, Path::new("/ws"), &["eu3".to_owned(), "us2".to_owned()])
    }

    fn codes(read: &Read) -> Vec<&'static str> {
        read.issues.iter().map(|issue| issue.code).collect()
    }

    #[test]
    fn state_names_follow_the_falco_identifier_pattern() {
        for (name, valid) in [
            ("a", true),
            ("_x1", true),
            ("Z9_", true),
            ("", false),
            ("9a", false),
            ("-a", false),
            ("a-b", false),
            ("a b", false),
        ] {
            assert_eq!(is_name_pattern(name), valid, "{name:?}");
        }
    }

    #[test]
    fn removing_a_state_entry_keeps_the_others() {
        let key = |name: &str| Key {
            kind: Kind::List,
            name: name.into(),
            append: false,
        };
        let mut state = State::empty("eu3");
        state.put(StateEntry::new(&key("a"), "1", None));
        state.put(StateEntry::new(&key("b"), "2", None));
        assert_eq!(state.remove(&key("b")).map(|e| e.id), Some("2".to_owned()));
        assert!(state.get(&key("a")).is_some());
        assert!(state.get(&key("b")).is_none());
        assert!(state.remove(&key("c")).is_none());
        assert!(state.get(&key("a")).is_some());
    }

    #[test]
    fn cycles_are_found_per_tenant_and_self_or_unknown_names_are_not_cycles() {
        let one = |extra: &str| codes(&config(extra));
        let cyc = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"a\"\n";
        assert_eq!(one(cyc), ["falco_definition_cycle"]);
        let split = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"us2\"]\ncondition = \"a\"\n";
        assert!(one(split).is_empty());
        let selfish = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"a and x\"\n";
        assert!(one(selfish).is_empty());
        let chain = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"c\"\n[[macros]]\nname = \"c\"\ntenants = [\"eu3\"]\ncondition = \"x\"\n";
        assert!(one(chain).is_empty());
        let disabled = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"a\"\nenabled = false\n";
        assert!(one(disabled).is_empty());
        let longer = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"c\"\n[[macros]]\nname = \"c\"\ntenants = [\"eu3\"]\ncondition = \"a\"\n";
        assert_eq!(one(longer), ["falco_definition_cycle"]);
    }

    #[test]
    fn a_cycle_is_reported_at_the_name_it_starts_from() {
        let text = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"a\"\n";
        let read = config(text);
        let issue = &read.issues[0];
        assert_eq!(text.get(issue.span.clone()), Some("\"a\""));
    }

    #[test]
    fn an_empty_list_is_an_issue_only_when_it_appends() {
        let list = |append: bool| {
            config(&format!(
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = []\nappend = {append}\n"
            ))
        };
        assert!(codes(&list(false)).is_empty());
        assert_eq!(codes(&list(true)), ["sysdig_falco_config"]);
    }

    #[test]
    fn spans_point_at_the_text_they_name() {
        let text = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [\"a\"]\n\n[[macros]]\nname = \"user_hook\"\ntenants = [\"nope\"]\ncondition = \"proc.name = x\"\n";
        let at = |span: &Span| text.get(span.clone()).unwrap_or("<out of range>");
        let read = config(text);
        let list = &read.entries[0];
        assert_eq!(at(&list.span), "[[lists]]");
        assert_eq!(at(&list.name_span), "\"ci_runners\"");
        assert_eq!(at(&list.tenants_span), "[\"eu3\"]");
        assert_eq!(at(&list.body_span), "[\"a\"]");
        let mac = &read.entries[1];
        assert_eq!(at(&mac.span), "[[macros]]");
        assert_eq!(at(&mac.body_span), "\"proc.name = x\"");
        let issue = read
            .issues
            .iter()
            .find(|issue| issue.code == "sysdig_falco_tenant")
            .expect("a tenant issue");
        assert_eq!(at(&issue.span), "[\"nope\"]");
    }

    #[test]
    fn an_entry_reads_with_its_tenants_and_a_multi_line_condition_on_one_line() {
        let read = config(
            r#"
[[lists]]
name = "ci_runners"
tenants = ["eu3"]
items = ["gitlab-runner", 7, 1.5]

[[macros]]
name = "user_hook"
tenants = ["eu3", "us2"]
append = true
condition = """
or (proc.pname in (ci_runners)
and container.image.repository startswith registry.example.com/ci/)"""
"#,
        );
        assert!(read.issues.is_empty(), "{:?}", read.issues);
        assert_eq!(read.entries.len(), 2);
        assert_eq!(
            read.entries[0].body,
            Body::Items(vec!["gitlab-runner".into(), "7".into(), "1.5".into()])
        );
        assert_eq!(
            read.entries[1].body,
            Body::Condition(
                "or (proc.pname in (ci_runners) and container.image.repository startswith registry.example.com/ci/)"
                    .into()
            )
        );
        assert!(read.entries[1].append && read.entries[1].enabled);
        assert_eq!(read.on("us2").count(), 1);
        assert_eq!(read.tenants(), ["eu3", "us2"]);
        assert_eq!(read.entries[1].key().kind, Kind::Macro);
    }

    #[test]
    fn a_missing_file_defines_nothing() {
        let read = read(&MemoryFs::new(), Path::new("/ws"), &[]);
        assert_eq!(read, Read::default());
    }

    #[test]
    fn each_constraint_has_its_code() {
        for (text, code) in [
            (
                "[[lists]]\nname = \"a\"\nitems = [\"x\"]\n",
                "sysdig_falco_config",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = []\nitems = [\"x\"]\n",
                "sysdig_falco_config",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\nbogus = 1\n",
                "sysdig_falco_config",
            ),
            ("[other]\nx = 1\n", "sysdig_falco_config"),
            (
                "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \" \"\n",
                "sysdig_falco_config",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = []\nappend = true\n",
                "sysdig_falco_config",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"nowhere\"]\nitems = [\"x\"]\n",
                "sysdig_falco_tenant",
            ),
            (
                "[[lists]]\nname = \"and\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
                "falco_definition_name",
            ),
            (
                "[[lists]]\nname = \"1a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
                "falco_definition_name",
            ),
            (
                "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"proc.name = x\"\n",
                "falco_append_condition",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"us2\"]\nitems = [\"y\"]\n",
                "sysdig_falco_duplicate",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\nappend = true\n[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"y\"]\nappend = true\n",
                "sysdig_falco_duplicate",
            ),
            (
                "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"y\"\n",
                "sysdig_falco_duplicate",
            ),
            (
                "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"a\"\n",
                "falco_definition_cycle",
            ),
        ] {
            let read = config(text);
            assert!(codes(&read).contains(&code), "{text}: {:?}", read.issues);
        }
        // One name on disjoint tenants, a disabled duplicate, and an entry
        // that names itself are all fine.
        let read = config(
            "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n[[lists]]\nname = \"a\"\ntenants = [\"us2\"]\nitems = [\"y\"]\n[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"z\"]\nenabled = false\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"m\"\n",
        );
        assert!(read.issues.is_empty(), "{:?}", read.issues);
    }

    #[test]
    fn a_state_file_round_trips_sorted_and_an_empty_one_is_removed() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        let mut state = State::empty("eu3");
        let list = Key {
            kind: Kind::List,
            name: "ci".into(),
            append: false,
        };
        let hook = Key {
            kind: Kind::Macro,
            name: "hook".into(),
            append: true,
        };
        state.put(StateEntry::new(&hook, "7302", Some(1)));
        state.put(StateEntry::new(&list, "7311", None));
        state.put(StateEntry::new(&list, "7312", Some(2)));
        save_state(&fs, root, &state).unwrap();
        let text = String::from_utf8(fs.read(&state_path(root, "eu3")).unwrap()).unwrap();
        assert_eq!(
            text,
            "{\n  \"entries\": [\n    {\n      \"append\": false,\n      \"id\": \"7312\",\n      \"kind\": \"list\",\n      \"name\": \"ci\",\n      \"version\": 2\n    },\n    {\n      \"append\": true,\n      \"id\": \"7302\",\n      \"kind\": \"macro\",\n      \"name\": \"hook\",\n      \"version\": 1\n    }\n  ],\n  \"schema\": \"sysdig.falco.state::1.0\",\n  \"tenant\": \"eu3\"\n}\n"
        );
        let loaded = load_state(&fs, root, "eu3").unwrap();
        assert_eq!(loaded, state);
        assert_eq!(
            loaded.get(&hook).map(|entry| entry.id.as_str()),
            Some("7302")
        );
        let mut loaded = loaded;
        assert!(loaded.remove(&list).is_some() && loaded.remove(&list).is_none());
        loaded.remove(&hook);
        save_state(&fs, root, &loaded).unwrap();
        assert!(fs.read(&state_path(root, "eu3")).is_err());
        assert_eq!(load_state(&fs, root, "eu3").unwrap(), State::empty("eu3"));
    }

    /// The specifications' fixtures of deployment-state 1.16
    /// (`fixtures/deployment/sysdig-falco/`).
    #[test]
    fn a_state_file_out_of_shape_is_refused() {
        let state = |text: &str| {
            let fs = MemoryFs::new();
            fs.write("/ws/.opentide/states/sysdig-falco/sysdig-eu3.json", text);
            load_state(&fs, Path::new("/ws"), "sysdig-eu3")
        };
        let entry = |name: &str, kind: &str, id: &str| {
            format!(
                r#"{{"append": false, "id": "{id}", "kind": "{kind}", "name": "{name}", "version": 2}}"#
            )
        };
        let file = |entries: &[String], tenant: &str| {
            format!(
                r#"{{"entries": [{}], "schema": "sysdig.falco.state::1.0", "tenant": "{tenant}"}}"#,
                entries.join(",")
            )
        };
        let valid = file(&[entry("ci_runners", "list", "7311")], "sysdig-eu3");
        assert_eq!(state(&valid).unwrap().entries.len(), 1);
        for (text, says) in [
            (
                file(
                    &[entry("a", "list", "1"), entry("a", "list", "2")],
                    "sysdig-eu3",
                ),
                "twice",
            ),
            (file(&[entry("a", "rule", "1")], "sysdig-eu3"), "neither"),
            (file(&[entry("a", "list", "01")], "sysdig-eu3"), "canonical"),
            (
                file(
                    &[entry("b", "list", "1"), entry("a", "list", "2")],
                    "sysdig-eu3",
                ),
                "sorted",
            ),
            (
                file(&[entry("a", "list", "1")], "sysdig-us2"),
                "records tenant",
            ),
            (file(&[], "sysdig-eu3"), "no entries"),
            ("{".to_owned(), "cannot be read"),
        ] {
            let error = state(&text).unwrap_err();
            assert_eq!(error.code, "deployment_state_shape", "{text}");
            assert!(error.message.contains(says), "{text}: {}", error.message);
        }
        // A number for the id is no string.
        assert!(state(r#"{"entries": [{"append": false, "id": 7311, "kind": "list", "name": "a"}], "schema": "sysdig.falco.state::1.0", "tenant": "sysdig-eu3"}"#).is_err());
    }
}
