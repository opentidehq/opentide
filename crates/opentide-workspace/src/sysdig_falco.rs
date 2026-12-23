//! An organisation's Falco macros and lists for Sysdig, as deploy reads them
//! (sysdig-falco-1.0 rev. 3, `sysdig.falco::1.0`, RFC 0029, #3457, #3560):
//! the top-level `[[macros]]` and `[[lists]]` of
//! `.opentide/configurations/platforms/sysdig.toml`, beside the `[[tenants]]`
//! they name, each entry naming the Sysdig tenants it is defined on, and the
//! Sysdig ids deploy keeps per tenant in
//! `.opentide/states/sysdig-falco/<tenant>.json` (`sysdig.falco.state::1.0`,
//! keyed by kind, name and append flag).
//!
//! [`read`] (and [`parse`], for text not on disk) loads the entries and
//! reports every constraint the spec lists ([`Issue`]); a run deploys nothing
//! for Sysdig while one stands. The rest of `sysdig.toml` is the platform
//! file's model's to check. 1.3.0 kept the entries in a file of their own,
//! `platforms/sysdig-falco.toml` ([`MOVED_FILE`]): a workspace that still has
//! it is refused (`sysdig_falco_file_moved`), and the file is never read.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::fs::{FileSystem, WriteFs};
use crate::state::shard::StateError;

/// The file that holds the entries, relative to the workspace: the Sysdig
/// platform file.
pub const FILE: &str = ".opentide/configurations/platforms/sysdig.toml";
/// The file 1.3.0 kept the entries in, relative to the workspace: never
/// read, and refused while it stands (`sysdig_falco_file_moved`).
pub const MOVED_FILE: &str = ".opentide/configurations/platforms/sysdig-falco.toml";
/// The code of a workspace that still has [`MOVED_FILE`].
pub const MOVED_CODE: &str = opentide_core::codes::SYSDIG_FALCO_FILE_MOVED;
/// The folder of the per-tenant state files, relative to the workspace.
pub const STATE_DIR: &str = ".opentide/states/sysdig-falco";
/// The state file's `schema`.
pub const STATE_SCHEMA: &str = "sysdig.falco.state::1.0";

/// A byte range of `sysdig.toml`.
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
    /// The bytes of each tenant, in the order of `tenants`.
    pub tenant_spans: Vec<Span>,
    /// The bytes of each item of a list, in the order of its items.
    pub item_spans: Vec<Span>,
    /// Whether a condition is a TOML literal string (`'...'`, no escapes)
    /// rather than a basic one (`"..."`); `body_span` is the whole value.
    pub literal: bool,
    /// The bytes of its `description` value.
    pub description_span: Option<Span>,
    /// The bytes of its `append` value.
    pub append_span: Option<Span>,
    /// The bytes of its `enabled` value.
    pub enabled_span: Option<Span>,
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
            Body::Condition(text) => references(text),
            // Falco reads an item as a name only when it is one whole.
            Body::Items(items) => items
                .iter()
                .filter(|item| is_name_pattern(item))
                .cloned()
                .collect(),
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
    /// `sysdig_falco_duplicate`, `falco_definition_cycle`,
    /// `sysdig_falco_file_moved`).
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
    /// The bytes of the file it points at ([`Issue::file`]): the offending
    /// key or value, or the entry's table when there is no finer place.
    pub span: Span,
}

impl Issue {
    /// The file the issue is in, relative to the workspace: [`MOVED_FILE`]
    /// for `sysdig_falco_file_moved` (at its start), [`FILE`] for the rest.
    #[must_use]
    pub fn file(&self) -> &'static str {
        if self.code == MOVED_CODE {
            MOVED_FILE
        } else {
            FILE
        }
    }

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

/// The entries of the workspace at *root*, checked against *sysdig_tenants*,
/// the Sysdig tenants of `platforms/sysdig.toml`. A missing file defines
/// nothing; a file that cannot be read is an issue. A workspace that still
/// has [`MOVED_FILE`] has the issue [`moved`] first; that file is never read.
pub fn read(fs: &dyn FileSystem, root: &Path, sysdig_tenants: &[String]) -> Read {
    let mut found = match fs.read(&root.join(FILE)) {
        Ok(bytes) => match String::from_utf8(bytes) {
            Ok(text) => parse(&text, sysdig_tenants),
            Err(error) => unreadable(&error),
        },
        Err(error) if error.kind() == io::ErrorKind::NotFound => Read::default(),
        Err(error) => unreadable(&error),
    };
    if let Some(issue) = moved(fs, root) {
        found.issues.insert(0, issue);
    }
    found
}

/// The issue of a workspace at *root* that still has [`MOVED_FILE`]
/// (`sysdig_falco_file_moved`), at its start; `None` without one. Only
/// whether the file is there is looked at: it is never read.
#[must_use]
pub fn moved(fs: &dyn FileSystem, root: &Path) -> Option<Issue> {
    fs.is_file(&root.join(MOVED_FILE)).then(moved_issue)
}

/// The `sysdig_falco_file_moved` issue, at the start of [`MOVED_FILE`].
#[must_use]
pub fn moved_issue() -> Issue {
    Issue::new(MOVED_CODE, MOVED_MESSAGE, &(0..0))
}

/// What `sysdig_falco_file_moved` says.
pub const MOVED_MESSAGE: &str = opentide_schema::configuration::checks::MOVED_FALCO_FILE_MESSAGE;

fn unreadable(error: &dyn std::fmt::Display) -> Read {
    let mut found = Read::default();
    found.issues.push(Issue::new(
        "sysdig_falco_config",
        format!("{FILE}: {error}"),
        &(0..0),
    ));
    found
}

/// Whether *name* is a Falco identifier that is no operator or keyword: the
/// engine's `sysdig_definition_name` rule, so a rule block's `macros` and
/// this file agree.
#[must_use]
pub fn is_name(name: &str) -> bool {
    opentide_core::falco::definition_name_ok(name)
}

/// The identifiers in *text*: every word, quoted or not. This is the wide net
/// for a caller that must not miss a reference (a rule's text). Entries read
/// each other through [`references`].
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

/// Whether *ch* can be part of one Falco token (a name, a field, a path, a
/// value written bare).
fn token_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric()
        || matches!(
            ch,
            '_' | '.' | '-' | '/' | ':' | '*' | '@' | '%' | '[' | ']'
        )
}

/// The names a condition reads: its bare tokens that are identifiers. A
/// quoted string, a field (`proc.name`), a path or a number is no name.
#[must_use]
pub fn references(condition: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut chars = condition.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '"' || ch == '\'' {
            while let Some(next) = chars.next() {
                if next == '\\' {
                    chars.next();
                } else if next == ch {
                    break;
                }
            }
        } else if token_char(ch) {
            let mut token = String::from(ch);
            while let Some(next) = chars.next_if(|next| token_char(*next)) {
                token.push(next);
            }
            if is_name_pattern(&token) {
                found.push(token);
            }
        }
    }
    found
}

/// The `[[macros]]` and `[[lists]]` of `sysdig.toml`'s *text* (the disk's or
/// an editor buffer's), checked against *sysdig_tenants*, the Sysdig tenants
/// of `platforms/sysdig.toml`. The file's other keys (`[platform]`,
/// `[[tenants]]`, `[[modifiers]]`) are its model's to check, not read here.
///
/// Every fault is its own [`Issue`], and the entries that are well formed
/// are kept, so one typo does not hide the rest of the file. Text that is no
/// TOML at all yields one issue and no entry.
#[must_use]
pub fn parse(text: &str, sysdig_tenants: &[String]) -> Read {
    let mut found = Read::default();
    let doc = match toml_edit::Document::parse(text) {
        Ok(doc) => doc,
        Err(error) => {
            found.issues.push(Issue::new(
                "sysdig_falco_config",
                format!("{FILE}: {}", error.message()),
                &error.span().unwrap_or(0..0),
            ));
            return found;
        }
    };
    let root = doc.as_table();
    for (key, kind) in [("lists", Kind::List), ("macros", Kind::Macro)] {
        let Some(item) = root.get(key) else { continue };
        for (table, span) in tables(item, key, &mut found.issues) {
            if let Some(entry) = entry(kind, table, &span, text, &mut found.issues) {
                found.entries.push(entry);
            }
        }
    }
    check(&found.entries, sysdig_tenants, &mut found.issues);
    found
}

/// The tables of *item* (an array of tables, or an array of inline tables),
/// each with its span.
fn tables<'a>(
    item: &'a toml_edit::Item,
    key: &str,
    issues: &mut Vec<Issue>,
) -> Vec<(&'a dyn toml_edit::TableLike, Span)> {
    let mut out: Vec<(&dyn toml_edit::TableLike, Span)> = Vec::new();
    if let Some(array) = item.as_array_of_tables() {
        for table in array {
            out.push((table, table.span().unwrap_or(0..0)));
        }
    } else if let Some(array) = item.as_value().and_then(toml_edit::Value::as_array) {
        for value in array {
            if let Some(table) = value.as_inline_table() {
                out.push((table, table.span().unwrap_or(0..0)));
            } else {
                issues.push(Issue::new(
                    "sysdig_falco_config",
                    format!("`{key}` holds tables"),
                    &value.span().unwrap_or(0..0),
                ));
            }
        }
    } else {
        issues.push(Issue::new(
            "sysdig_falco_config",
            format!("`{key}` is an array of tables (`[[{key}]]`)"),
            &item.span().unwrap_or(0..0),
        ));
    }
    out
}

/// A string value: its text, its span, and whether it is a literal string
/// (`'...'` or `'''...'''`, no escapes) rather than a basic one.
fn string_of(item: &toml_edit::Item, text: &str) -> Option<(String, Span, bool)> {
    let value = item.as_value()?;
    let at = value.span()?;
    let literal = text.get(at.clone())?.starts_with('\'');
    Some((value.as_str()?.to_owned(), at, literal))
}

/// One `[[lists]]` or `[[macros]]` table; `None` (with its issues) when it
/// cannot be an entry.
#[expect(
    clippy::too_many_lines,
    reason = "one pass over the keys of a table, one arm per key"
)]
fn entry(
    kind: Kind,
    table: &dyn toml_edit::TableLike,
    table_span: &Span,
    text: &str,
    issues: &mut Vec<Issue>,
) -> Option<Entry> {
    let header = match kind {
        Kind::List => "[[lists]]",
        Kind::Macro => "[[macros]]",
    };
    // The header is the entry's own span: a table's span runs on to its last
    // key.
    let span = if text
        .get(table_span.start..)
        .is_some_and(|rest| rest.starts_with(header))
    {
        table_span.start..table_span.start + header.len()
    } else {
        table_span.clone()
    };
    let mut fault = |message: String, at: &Span| {
        issues.push(Issue::new("sysdig_falco_config", message, at));
    };
    let mut ok = true;
    let mut name = None;
    let mut tenants: Vec<String> = Vec::new();
    let mut tenant_spans: Vec<Span> = Vec::new();
    let mut tenants_span = None;
    let mut description = None;
    let mut description_span = None;
    let mut body = None;
    let mut body_span = None;
    let mut item_spans: Vec<Span> = Vec::new();
    let mut literal = false;
    let mut append = (false, None);
    let mut enabled = (true, None);
    for (key, item) in table.iter() {
        let key_at = table
            .get_key_value(key)
            .and_then(|(held, _)| held.span())
            .unwrap_or_else(|| span.clone());
        let value_at = item.span().unwrap_or_else(|| key_at.clone());
        match (key, kind) {
            ("name", _) => match string_of(item, text) {
                Some((value, at, _)) => name = Some((value, at)),
                None => {
                    ok = false;
                    fault("`name` is a string".to_owned(), &value_at);
                }
            },
            ("description", _) => match string_of(item, text) {
                Some((value, at, _)) => {
                    description = Some(value);
                    description_span = Some(at);
                }
                None => {
                    ok = false;
                    fault("`description` is a string".to_owned(), &value_at);
                }
            },
            ("append" | "enabled", _) => {
                match (item.as_value().and_then(toml_edit::Value::as_bool), key) {
                    (Some(value), "append") => append = (value, Some(value_at)),
                    (Some(value), _) => enabled = (value, Some(value_at)),
                    (None, _) => {
                        ok = false;
                        fault(format!("`{key}` is true or false"), &value_at);
                    }
                }
            }
            ("tenants", _) => {
                tenants_span = Some(value_at.clone());
                let array = item.as_value().and_then(toml_edit::Value::as_array);
                let Some(array) = array else {
                    ok = false;
                    fault(
                        "`tenants` is an array of tenant names".to_owned(),
                        &value_at,
                    );
                    continue;
                };
                for element in array {
                    let at = element.span().unwrap_or_else(|| value_at.clone());
                    match element.as_str() {
                        Some(tenant) if tenants.iter().any(|held| held == tenant) => {
                            ok = false;
                            fault(format!("tenant '{tenant}' is named twice"), &at);
                        }
                        Some(tenant) => {
                            tenants.push(tenant.to_owned());
                            tenant_spans.push(at);
                        }
                        None => {
                            ok = false;
                            fault("a tenant is a string".to_owned(), &at);
                        }
                    }
                }
            }
            ("items", Kind::List) => {
                body_span = Some(value_at.clone());
                let array = item.as_value().and_then(toml_edit::Value::as_array);
                let Some(array) = array else {
                    ok = false;
                    fault("`items` is an array".to_owned(), &value_at);
                    continue;
                };
                let mut items = Vec::new();
                for element in array {
                    let at = element.span().unwrap_or_else(|| value_at.clone());
                    // A number is kept as the file writes it: `1.50`, `0x1F`.
                    let kept = match element {
                        toml_edit::Value::String(string) => Some(string.value().clone()),
                        toml_edit::Value::Integer(_) | toml_edit::Value::Float(_) => {
                            text.get(at.clone()).map(|source| source.trim().to_owned())
                        }
                        _ => None,
                    };
                    if let Some(kept) = kept {
                        items.push(kept);
                        item_spans.push(at);
                    } else {
                        ok = false;
                        fault("an item is a string or a number".to_owned(), &at);
                    }
                }
                body = Some(Body::Items(items));
            }
            ("condition", Kind::Macro) => match string_of(item, text) {
                Some((value, at, is_literal)) => {
                    literal = is_literal;
                    body_span = Some(at);
                    body = Some(Body::Condition(join_lines(&value)));
                }
                None => {
                    ok = false;
                    fault("`condition` is a string".to_owned(), &value_at);
                }
            },
            (other, _) => {
                ok = false;
                let known = match kind {
                    Kind::List => "name, tenants, items, description, append, enabled",
                    Kind::Macro => "name, tenants, condition, description, append, enabled",
                };
                fault(
                    format!("unknown key `{other}` in {header}; it takes {known}"),
                    &key_at,
                );
            }
        }
    }
    let wants = match kind {
        Kind::List => "items",
        Kind::Macro => "condition",
    };
    for needed in ["name", "tenants", wants] {
        if table.get(needed).is_none() {
            ok = false;
            fault(format!("{header} needs `{needed}`"), &span);
        }
    }
    if !ok {
        return None;
    }
    let (name, name_span) = name?;
    Some(Entry {
        name,
        tenants,
        description,
        body: body?,
        append: append.0,
        enabled: enabled.0,
        name_span,
        body_span: body_span?,
        tenants_span: tenants_span?,
        tenant_spans,
        item_spans,
        literal,
        description_span,
        append_span: append.1,
        enabled_span: enabled.1,
        span,
    })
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
        let blank =
            matches!(&entry.body, Body::Condition(condition) if condition.trim().is_empty());
        match &entry.body {
            Body::Condition(_) if blank => issues.push(Issue::new(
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
        for (tenant, at) in entry.tenants.iter().zip(&entry.tenant_spans) {
            if !sysdig_tenants.contains(tenant) {
                issues.push(Issue::new(
                    "sysdig_falco_tenant",
                    format!("the {label} names tenant '{tenant}', which is no Sysdig tenant of platforms/sysdig.toml"),
                    at,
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
        if let (true, false, Body::Condition(condition)) = (entry.append, blank, &entry.body) {
            let first: String = condition
                .trim_start()
                .chars()
                .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
                .collect();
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
            if let Some(back) = cyclic(start, &edges, &mut state) {
                issues.push(Issue::new(
                    "falco_definition_cycle",
                    format!("the entries on tenant '{tenant}' name each other in a cycle through '{back}'"),
                    &mine
                        .iter()
                        .find(|entry| entry.name == back)
                        .map_or(0..0, |entry| entry.name_span.clone()),
                ));
                break;
            }
        }
    }
}

/// The name a depth-first walk from *at* meets again while it is still on
/// the path: a node of a cycle.
fn cyclic<'a>(
    at: &'a str,
    edges: &'a BTreeMap<&'a str, BTreeSet<String>>,
    state: &mut BTreeMap<&'a str, u8>,
) -> Option<&'a str> {
    match state.get(at) {
        Some(1) => return Some(at),
        Some(_) => return None,
        None => {}
    }
    state.insert(at, 1);
    if let Some(next) = edges.get(at) {
        for name in next {
            if let Some((key, _)) = edges.get_key_value(name.as_str())
                && let Some(back) = cyclic(key, edges, state)
            {
                return Some(back);
            }
        }
    }
    state.insert(at, 2);
    None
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

/// *tenant*'s state file in the workspace at *root*; none recorded (no file)
/// is an empty state.
///
/// # Errors
///
/// `deployment_state_shape`: the file exists but cannot be read, is not JSON, breaks
/// `sysdig.falco.state::1.0`, names another tenant than its stem, holds a
/// key twice, or is not sorted.
pub fn load_state(fs: &dyn FileSystem, root: &Path, tenant: &str) -> Result<State, StateError> {
    let path = state_path(root, tenant);
    // Only a missing file is an empty state: one that cannot be read is not,
    // or the next write would replace what it holds.
    let bytes = match fs.read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Ok(State::empty(tenant));
        }
        Err(error) => return Err(shape(&path, &format!("cannot be read: {error}"))),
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
/// leading zero (a Sysdig id, in the state file and the inflight record).
pub(crate) fn canonical_decimal(id: &str) -> bool {
    id == "0"
        || (!id.is_empty() && !id.starts_with('0') && id.chars().all(|ch| ch.is_ascii_digit()))
}

/// Whether *name* is a Falco name: `^[A-Za-z_][A-Za-z0-9_]*$`.
pub(crate) fn is_name_pattern(name: &str) -> bool {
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
        assert_eq!(at(&issue.span), "\"nope\"");
    }

    #[test]
    fn each_tenant_item_and_scalar_has_its_own_span() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"nope\", \"gone\"]\nitems = [\"x\", 7, 1.50]\ndescription = \"d\"\nappend = true\nenabled = false\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = 'a\\b'\n";
        let at = |span: &Span| text.get(span.clone()).unwrap_or("<out of range>");
        let read = config(text);
        let list = &read.entries[0];
        let tenants: Vec<&str> = list.tenant_spans.iter().map(at).collect();
        assert_eq!(tenants, ["\"eu3\"", "\"nope\"", "\"gone\""]);
        let items: Vec<&str> = list.item_spans.iter().map(at).collect();
        assert_eq!(items, ["\"x\"", "7", "1.50"]);
        assert_eq!(
            list.body,
            Body::Items(vec!["x".into(), "7".into(), "1.50".into()])
        );
        assert_eq!(at(list.description_span.as_ref().unwrap()), "\"d\"");
        assert_eq!(at(list.append_span.as_ref().unwrap()), "true");
        assert_eq!(at(list.enabled_span.as_ref().unwrap()), "false");
        let bad: Vec<&str> = read
            .issues
            .iter()
            .filter(|issue| issue.code == "sysdig_falco_tenant")
            .map(|issue| at(&issue.span))
            .collect();
        assert_eq!(bad, ["\"nope\"", "\"gone\""]);
        assert!(!read.entries[0].literal);
        let mac = &read.entries[1];
        assert!(mac.literal);
        assert_eq!(at(&mac.body_span), "'a\\b'");
        assert_eq!(mac.body, Body::Condition("a\\b".into()));
    }

    #[test]
    fn every_fault_is_reported_and_the_good_entries_are_kept() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\nbogus = 1\n[[lists]]\nname = \"and\"\ntenants = [\"nope\"]\nitems = []\nappend = true\n[[macros]]\nname = \"good\"\ntenants = [\"eu3\"]\ncondition = \"x\"\n[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\nitems = [\"y\"]\n";
        let read = config(text);
        let names: Vec<&str> = read
            .entries
            .iter()
            .map(|entry| entry.name.as_str())
            .collect();
        assert_eq!(names, ["and", "good"]);
        let code_at: Vec<(&str, &str)> = read
            .issues
            .iter()
            .map(|issue| (issue.code, text.get(issue.span.clone()).unwrap_or("?")))
            .collect();
        assert!(
            code_at.contains(&("sysdig_falco_config", "bogus")),
            "{code_at:?}"
        );
        assert!(
            code_at.contains(&("sysdig_falco_config", "items")),
            "{code_at:?}"
        );
        assert!(
            code_at.contains(&("sysdig_falco_tenant", "\"nope\"")),
            "{code_at:?}"
        );
        assert!(
            code_at.contains(&("falco_definition_name", "\"and\"")),
            "{code_at:?}"
        );
        assert!(
            code_at
                .iter()
                .any(|(code, at)| *code == "sysdig_falco_config" && *at == "[[macros]]"),
            "a macro without a condition: {code_at:?}"
        );
    }

    #[test]
    fn wrong_types_and_repeats_are_issues_at_the_element() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"eu3\", 4]\nitems = [true]\n[[lists]]\nname = 7\ntenants = \"eu3\"\nitems = \"x\"\nappend = 1\n";
        let read = config(text);
        assert!(read.entries.is_empty());
        let at: Vec<&str> = read
            .issues
            .iter()
            .map(|issue| text.get(issue.span.clone()).unwrap_or("?"))
            .collect();
        for expected in ["\"eu3\"", "4", "true", "7", "1"] {
            assert!(at.contains(&expected), "{expected}: {at:?}");
        }
        assert!(!codes(&read).contains(&"sysdig_falco_duplicate"));
    }

    #[test]
    fn text_that_is_no_toml_is_one_issue_and_parse_takes_a_buffer() {
        let read = parse("[[lists\nname", &[]);
        assert_eq!(codes(&read), ["sysdig_falco_config"]);
        assert!(read.entries.is_empty());
        let ok = parse(
            "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = []\n",
            &["eu3".into()],
        );
        assert!(ok.issues.is_empty() && ok.entries.len() == 1);
    }

    #[test]
    fn a_file_that_cannot_be_read_is_an_issue_but_a_missing_one_is_not() {
        let fs = MemoryFs::new();
        fs.write(format!("/ws/{FILE}"), vec![0xFF, 0xFE]);
        let read = read(&fs, Path::new("/ws"), &[]);
        assert_eq!(codes(&read), ["sysdig_falco_config"]);
    }

    #[test]
    fn cycles_follow_names_not_word_fragments() {
        let one = |text: &str| codes(&config(text));
        let list = |name: &str, item: &str| {
            format!("[[lists]]\nname = \"{name}\"\ntenants = [\"eu3\"]\nitems = [\"{item}\"]\n")
        };
        let mac = |name: &str, cond: &str| {
            format!("[[macros]]\nname = \"{name}\"\ntenants = [\"eu3\"]\ncondition = '{cond}'\n")
        };
        assert!(one(&(list("a", "/opt/b") + &list("b", "/opt/a"))).is_empty());
        assert!(one(&(mac("a", "proc.name = \"b\"") + &mac("b", "proc.name = \"a\""))).is_empty());
        assert!(one(&(mac("m", "x in (l)") + &list("l", "/m"))).is_empty());
        assert!(one(&(mac("a", "proc.b = 1") + &mac("b", "proc.a = 1"))).is_empty());
        assert_eq!(
            one(&(mac("m", "x in (l)") + &list("l", "m"))),
            ["falco_definition_cycle"]
        );
        assert_eq!(
            references("a and b.c in (d, \"e\", f-g) or 7 and h/i"),
            ["a", "and", "in", "d", "or", "and"]
        );
    }

    #[test]
    fn a_cycle_is_reported_at_a_node_of_the_cycle() {
        let text = "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n[[macros]]\nname = \"b\"\ntenants = [\"eu3\"]\ncondition = \"c\"\n[[macros]]\nname = \"c\"\ntenants = [\"eu3\"]\ncondition = \"b\"\n";
        let read = config(text);
        let issue = &read.issues[0];
        assert_eq!(issue.code, "falco_definition_cycle");
        assert!(issue.message.contains("through 'b'"), "{}", issue.message);
        assert_eq!(text.get(issue.span.clone()), Some("\"b\""));
    }

    #[test]
    fn an_append_may_start_with_or_followed_by_a_paren_and_a_blank_one_is_one_issue() {
        let mac = |cond: &str| {
            config(&format!(
                "[[macros]]\nname = \"a\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"{cond}\"\n"
            ))
        };
        assert!(mac("or(proc.name = x)").issues.is_empty());
        assert!(mac("and(proc.name = x)").issues.is_empty());
        assert_eq!(codes(&mac("orx = 1")), ["falco_append_condition"]);
        assert_eq!(codes(&mac(" ")), ["sysdig_falco_config"]);
    }

    #[test]
    fn identifiers_are_the_words_that_start_with_a_letter_or_underscore() {
        assert_eq!(
            identifiers("a_b 12x c9 -d_ (e,f) 7 _g"),
            ["a_b", "c9", "d_", "e", "f", "_g"]
        );
        assert!(identifiers("").is_empty());
        assert_eq!(identifiers("x"), ["x"]);
    }

    #[test]
    fn references_skip_quoted_text_of_either_quote() {
        assert_eq!(
            references("a = 'b' and c = \"d\" or e"),
            ["a", "and", "c", "or", "e"]
        );
        assert_eq!(references("'x \\' y' z"), ["z"]);
        assert_eq!(references("\"x \\\" y\" z"), ["z"]);
    }

    #[test]
    fn a_directory_where_the_file_belongs_is_an_issue_not_no_file() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(FILE)).unwrap();
        let read = read(&crate::OsFs, dir.path(), &[]);
        assert_eq!(codes(&read), ["sysdig_falco_config"]);
    }

    #[test]
    fn a_tenant_named_twice_is_one_issue_at_the_second_and_drops_the_entry() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"eu3\"]\nitems = [\"x\"]\n";
        let read = config(text);
        assert!(read.entries.is_empty());
        assert_eq!(codes(&read), ["sysdig_falco_config"]);
        assert!(read.issues[0].message.contains("named twice"));
        let second = text.rfind("\"eu3\"").unwrap();
        assert_eq!(read.issues[0].span, second..second + 5);
    }

    #[test]
    fn names_follow_the_engines_rule() {
        for word in ["len", "all", "any", "none", "in_cidr"] {
            assert!(is_name(word), "{word}");
        }
        for word in [
            "and",
            "or",
            "not",
            "in",
            "exists",
            "val",
            "contains",
            "startswith",
        ] {
            assert!(!is_name(word), "{word}");
        }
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

    /// #3560: the entries are the top-level `[[macros]]` and `[[lists]]` of
    /// the Sysdig platform file; its other keys are the model's, not read
    /// here, and every span is the platform file's.
    #[test]
    fn the_entries_are_read_beside_the_platform_files_own_keys() {
        let text = "[platform]\nenabled = true\n\n[[modifiers]]\nname = \"m\"\n[modifiers.conditions]\ntenants = [\"eu3\"]\n\n[[tenants]]\nname = \"eu3\"\n[tenants.setup]\nurl = \"https://eu3.invalid\"\n\n[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [\"gitlab-runner\"]\n\n[[macros]]\nname = \"ci_shell\"\ntenants = [\"eu3\", \"nope\"]\ncondition = \"proc.pname in (ci_runners)\"\n";
        let read = config(text);
        let names: Vec<&str> = read.entries.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(names, ["ci_runners", "ci_shell"]);
        let at = |span: &Span| text.get(span.clone()).unwrap_or("<out of range>");
        assert_eq!(at(&read.entries[0].span), "[[lists]]");
        assert_eq!(at(&read.entries[1].name_span), "\"ci_shell\"");
        let issues: Vec<(&str, &str)> = read
            .issues
            .iter()
            .map(|issue| (issue.code, at(&issue.span)))
            .collect();
        assert_eq!(issues, [("sysdig_falco_tenant", "\"nope\"")]);
        assert!(read.issues.iter().all(|issue| issue.file() == FILE));
    }

    /// #3560: 1.3.0's `platforms/sysdig-falco.toml` is refused while it
    /// stands, whatever it holds (it is never read), before the entries of
    /// `sysdig.toml`, which are still read.
    #[test]
    fn a_workspace_that_still_has_the_moved_file_is_refused_and_the_file_is_not_read() {
        let fs = MemoryFs::new();
        let root = Path::new("/ws");
        // Not UTF-8, not TOML: it would be an issue of its own if read.
        fs.write(format!("/ws/{MOVED_FILE}"), vec![0xFF, b'[', b'[']);
        fs.write(
            format!("/ws/{FILE}"),
            "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [\"x\"]\n",
        );
        let found = read(&fs, root, &["eu3".to_owned()]);
        assert_eq!(codes(&found), [MOVED_CODE]);
        let issue = &found.issues[0];
        assert_eq!(issue.file(), MOVED_FILE);
        assert_eq!(issue.span, 0..0);
        assert!(
            issue
                .message
                .contains("`platforms/sysdig-falco.toml` is no longer read")
                && issue.message.contains("into `platforms/sysdig.toml`"),
            "{}",
            issue.message
        );
        assert_eq!(found.entries.len(), 1);
        assert_eq!(moved(&fs, root), Some(moved_issue()));
        // Without `sysdig.toml`, the moved file is still the one issue.
        let alone = MemoryFs::new();
        alone.write(format!("/ws/{MOVED_FILE}"), "[[lists]]\n");
        assert_eq!(codes(&read(&alone, root, &[])), [MOVED_CODE]);
        // A folder of that name is no file.
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(dir.path().join(MOVED_FILE)).unwrap();
        assert!(moved(&crate::OsFs, dir.path()).is_none());
        assert!(moved(&MemoryFs::new(), root).is_none());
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
            ("macros = 1\n", "sysdig_falco_config"),
            ("lists = [1]\n", "sysdig_falco_config"),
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

    /// A state file that is there but cannot be read is refused, not taken
    /// for none: the next write would replace every entry it holds.
    #[test]
    fn a_state_file_that_cannot_be_read_is_refused_not_empty() {
        let dir = tempfile::tempdir().unwrap();
        // A folder where the file goes: reading it fails, and not as missing.
        std::fs::create_dir_all(state_path(dir.path(), "eu3")).unwrap();
        let error = load_state(&crate::OsFs, dir.path(), "eu3").unwrap_err();
        assert_eq!(error.code, "deployment_state_shape");
        assert!(
            error.message.contains("cannot be read"),
            "{}",
            error.message
        );
        let missing = tempfile::tempdir().unwrap();
        assert_eq!(
            load_state(&crate::OsFs, missing.path(), "eu3").unwrap(),
            State::empty("eu3")
        );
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
