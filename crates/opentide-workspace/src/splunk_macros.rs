//! An organisation's Splunk search macros (splunk-macros-1.0,
//! `splunk.macros::1.0`, RFC 0033, #3554): the top-level `[[macros]]` of
//! `.opentide/configurations/platforms/splunk.toml`, beside the `[[tenants]]`
//! they name, each entry naming the Splunk tenants it is defined on.
//!
//! [`read`] (and [`parse`], for text not on disk) loads the entries and
//! reports every constraint of the file the spec lists ([`Issue`]):
//! `splunk_macro_config`, `_tenant`, `_name`, `_args`, `_duplicate` and
//! `_cycle`. A definition's parse (`splunk_macro_definition`) needs the SPL
//! engine and is `opentide_analysis::splunk_macros`'. The rest of
//! `splunk.toml` is the platform file's model's to check.
//!
//! [`workspace`] gives what a rule's calls resolve against
//! ([`opentide_core::splunk_macros::MacroWorkspace`]): the enabled entries,
//! the configured tenants with their apps, and their snapshots
//! ([`crate::catalogs::splunk`]).

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::Path;

use opentide_core::codes;
use opentide_core::splunk_macros::{Macro, MacroWorkspace, Origin, Sharing, Tenant, file_cycle};

use crate::fs::FileSystem;
use crate::root::Roots;

/// The file that holds the entries, relative to the workspace: the Splunk
/// platform file.
pub const FILE: &str = ".opentide/configurations/platforms/splunk.toml";

/// The keys a `[[macros]]` entry takes.
pub const KEYS: [&str; 11] = [
    "name",
    "args",
    "definition",
    "iseval",
    "validation",
    "errormsg",
    "description",
    "app",
    "sharing",
    "tenants",
    "enabled",
];

/// A byte range of `splunk.toml`.
pub type Span = std::ops::Range<usize>;

/// A string value of an entry: its text, its span (quotes included), and
/// whether it is a literal string (`'...'`, no escapes).
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Text {
    /// The value.
    pub value: String,
    /// Its bytes, quotes included.
    pub span: Span,
    /// A literal string rather than a basic one.
    pub literal: bool,
}

/// One `[[macros]]` entry. It is the same entry on each of its tenants.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Entry {
    /// Its name.
    pub name: String,
    /// The argument names.
    pub args: Vec<String>,
    /// Its definition.
    pub definition: Text,
    /// The definition is an eval expression.
    pub iseval: bool,
    /// Its validation expression, when it has one.
    pub validation: Option<Text>,
    /// The message of a failing validation.
    pub errormsg: String,
    /// Why it exists.
    pub description: String,
    /// The app it is written to; `None`: each tenant's own.
    pub app: Option<String>,
    /// App or global.
    pub sharing: Sharing,
    /// The Splunk tenants it is defined on.
    pub tenants: Vec<String>,
    /// `false` reads the entry as absent.
    pub enabled: bool,
    /// The bytes of its table header (`[[macros]]`).
    pub span: Span,
    /// The bytes of its `name` value.
    pub name_span: Span,
    /// The bytes of its `args` value, when it has one.
    pub args_span: Option<Span>,
    /// The bytes of each argument name.
    pub arg_spans: Vec<Span>,
    /// The bytes of its `tenants` value.
    pub tenants_span: Span,
    /// The bytes of each tenant, in the order of `tenants`.
    pub tenant_spans: Vec<Span>,
}

impl Entry {
    /// The number of arguments.
    #[must_use]
    pub fn arity(&self) -> usize {
        self.args.len()
    }

    /// Splunk's stanza name: `name`, or `name(n)`.
    #[must_use]
    pub fn stanza(&self) -> String {
        opentide_core::splunk_macros::stanza(&self.name, self.arity())
    }

    /// The entry as resolution reads it, `index` being its place among the
    /// file's entries.
    #[must_use]
    pub fn as_macro(&self, index: usize) -> Macro {
        Macro {
            name: self.name.clone(),
            args: self.args.clone(),
            definition: self.definition.value.clone(),
            iseval: self.iseval,
            validation: self
                .validation
                .as_ref()
                .map(|v| v.value.clone())
                .unwrap_or_default(),
            description: self.description.clone(),
            app: self.app.clone(),
            sharing: self.sharing,
            tenants: self.tenants.clone(),
            origin: Origin::File(index),
        }
    }
}

/// A constraint of the file that does not hold ([`read`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    /// The code (`splunk_macro_config`, `_tenant`, `_name`, `_args`,
    /// `_duplicate`, `_cycle`).
    pub code: &'static str,
    /// What is wrong.
    pub message: String,
    /// The bytes of the file it points at: the offending key or value, or
    /// the entry's table when there is no finer place.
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
    /// Every well-formed entry, in file order (disabled ones included).
    pub entries: Vec<Entry>,
    /// What the file breaks.
    pub issues: Vec<Issue>,
}

impl Read {
    /// The enabled entries as resolution reads them, in file order.
    #[must_use]
    pub fn macros(&self) -> Vec<Macro> {
        self.entries
            .iter()
            .enumerate()
            .filter(|(_, entry)| entry.enabled)
            .map(|(index, entry)| entry.as_macro(index))
            .collect()
    }
}

/// The Splunk tenants of the resolved configuration (`platforms.splunk`'s
/// `[[tenants]]`), each with its `setup.app` as written, in order, a name
/// once.
#[must_use]
pub fn configured_tenants(resolved: opentide_schema::tree::Node<'_>) -> Vec<Tenant> {
    let Some(opentide_schema::tree::Value::Seq(tenants)) = resolved
        .get("platforms")
        .and_then(|platforms| platforms.get("splunk"))
        .and_then(|splunk| splunk.get("tenants"))
        .map(opentide_schema::tree::Node::value)
    else {
        return Vec::new();
    };
    let mut out: Vec<Tenant> = Vec::new();
    for tenant in tenants {
        let Some(name) = tenant.get("name").and_then(|n| n.as_str()) else {
            continue;
        };
        if out.iter().any(|held| held.name == name) {
            continue;
        }
        let app = tenant
            .get("setup")
            .and_then(|setup| setup.get("app"))
            .and_then(|app| app.as_str())
            .unwrap_or_default();
        out.push(Tenant {
            name: name.to_owned(),
            app: app.to_owned(),
        });
    }
    out
}

/// The entries of the workspace at `root`, checked against `tenants`, the
/// Splunk tenants of `platforms/splunk.toml`. A missing file defines
/// nothing; a file that cannot be read is an issue.
pub fn read(fs: &dyn FileSystem, root: &Path, tenants: &[Tenant]) -> Read {
    match fs.read(&root.join(FILE)) {
        Ok(bytes) => match String::from_utf8(bytes) {
            Ok(text) => parse(&text, tenants),
            Err(error) => unreadable(&error),
        },
        Err(error) if error.kind() == io::ErrorKind::NotFound => Read::default(),
        Err(error) => unreadable(&error),
    }
}

fn unreadable(error: &dyn std::fmt::Display) -> Read {
    Read {
        entries: Vec::new(),
        issues: vec![Issue::new(
            codes::SPLUNK_MACRO_CONFIG,
            format!("{FILE}: {error}"),
            &(0..0),
        )],
    }
}

/// What a rule's calls resolve against in the workspace at `root`: the
/// enabled entries of [`FILE`], the configured Splunk tenants with their
/// apps, and each tenant's committed snapshot. A snapshot that does not
/// read is given to `unread` and left out.
///
/// # Errors
///
/// The workspace's configuration cannot be used ([`crate::config::ConfigError`]).
pub fn workspace(
    fs: &dyn FileSystem,
    root: &Path,
    unread: impl FnMut(&str, &crate::catalogs::splunk::SnapshotError),
) -> Result<MacroWorkspace, crate::config::ConfigError> {
    let roots = Roots {
        repo: root.to_path_buf(),
        workspace: root.to_path_buf(),
        tide_workspace: false,
        ceilings: Vec::new(),
    };
    let configuration = crate::config::load(fs, &roots)?;
    let tenants = configured_tenants(configuration.resolved.tree.node());
    let read = read(fs, root, &tenants);
    Ok(MacroWorkspace {
        macros: read.macros().into(),
        tenants,
        snapshots: crate::catalogs::splunk::resolvable(fs, root, unread),
        path: FILE.to_owned(),
    })
}

/// Whether `name` is a macro or argument name: `^[A-Za-z0-9_-]+$`.
#[must_use]
pub fn is_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// The `[[macros]]` of `splunk.toml`'s `text` (the disk's or an editor
/// buffer's), checked against `tenants`, the Splunk tenants of
/// `platforms/splunk.toml`. Every fault is its own [`Issue`], and the
/// well-formed entries are kept. Text that is no TOML yields one issue.
#[must_use]
pub fn parse(text: &str, tenants: &[Tenant]) -> Read {
    let mut found = Read::default();
    let doc = match toml_edit::Document::parse(text) {
        Ok(doc) => doc,
        Err(error) => {
            found.issues.push(Issue::new(
                codes::SPLUNK_MACRO_CONFIG,
                format!("{FILE}: {}", error.message()),
                &error.span().unwrap_or(0..0),
            ));
            return found;
        }
    };
    if let Some(item) = doc.as_table().get("macros") {
        for (table, span) in tables(item, &mut found.issues) {
            if let Some(entry) = entry(table, &span, text, &mut found.issues) {
                found.entries.push(entry);
            }
        }
    }
    check(&found.entries, tenants, &mut found.issues);
    found
}

fn tables<'a>(
    item: &'a toml_edit::Item,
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
                    codes::SPLUNK_MACRO_CONFIG,
                    "`macros` holds tables",
                    &value.span().unwrap_or(0..0),
                ));
            }
        }
    } else {
        issues.push(Issue::new(
            codes::SPLUNK_MACRO_CONFIG,
            "`macros` is an array of tables (`[[macros]]`)",
            &item.span().unwrap_or(0..0),
        ));
    }
    out
}

fn text_of(item: &toml_edit::Item, text: &str) -> Option<Text> {
    let value = item.as_value()?;
    let span = value.span()?;
    let literal = text.get(span.clone())?.starts_with('\'');
    Some(Text {
        value: value.as_str()?.to_owned(),
        span,
        literal,
    })
}

/// The strings of an array value, each with its span; `None` when it is no
/// array of strings (each element that is not a string is an issue).
fn strings(
    item: &toml_edit::Item,
    key: &str,
    at: &Span,
    issues: &mut Vec<Issue>,
) -> Option<Vec<(String, Span)>> {
    let Some(array) = item.as_value().and_then(toml_edit::Value::as_array) else {
        issues.push(Issue::new(
            codes::SPLUNK_MACRO_CONFIG,
            format!("`{key}` is an array of strings"),
            at,
        ));
        return None;
    };
    let mut out = Vec::new();
    let mut ok = true;
    for element in array {
        let span = element.span().unwrap_or_else(|| at.clone());
        if let Some(value) = element.as_str() {
            out.push((value.to_owned(), span));
        } else {
            ok = false;
            issues.push(Issue::new(
                codes::SPLUNK_MACRO_CONFIG,
                format!("an element of `{key}` is a string"),
                &span,
            ));
        }
    }
    ok.then_some(out)
}

/// One `[[macros]]` table; `None` (with its issues) when it cannot be an
/// entry.
#[expect(
    clippy::too_many_lines,
    reason = "one pass over the keys of a table, one arm per key"
)]
fn entry(
    table: &dyn toml_edit::TableLike,
    table_span: &Span,
    text: &str,
    issues: &mut Vec<Issue>,
) -> Option<Entry> {
    const HEADER: &str = "[[macros]]";
    let span = if text
        .get(table_span.start..)
        .is_some_and(|rest| rest.starts_with(HEADER))
    {
        table_span.start..table_span.start + HEADER.len()
    } else {
        table_span.clone()
    };
    let before = issues.len();
    let mut fault = |message: String, at: &Span| {
        issues.push(Issue::new(codes::SPLUNK_MACRO_CONFIG, message, at));
    };
    let mut name: Option<(String, Span)> = None;
    let mut args: (Vec<(String, Span)>, Option<Span>) = (Vec::new(), None);
    let mut definition: Option<Text> = None;
    let mut validation: Option<Text> = None;
    let mut errormsg = (String::new(), None);
    let mut description = String::new();
    let mut app: Option<String> = None;
    let mut sharing = Sharing::App;
    let mut tenants: Option<(Vec<(String, Span)>, Span)> = None;
    let mut iseval = false;
    let mut enabled = true;
    let mut lists: Vec<(&str, &toml_edit::Item, Span)> = Vec::new();
    for (key, item) in table.iter() {
        let key_at = table
            .get_key_value(key)
            .and_then(|(held, _)| held.span())
            .unwrap_or_else(|| span.clone());
        let value_at = item.span().unwrap_or_else(|| key_at.clone());
        let string = text_of(item, text);
        match key {
            "name" | "definition" | "validation" | "errormsg" | "description" | "app"
            | "sharing" => {
                let Some(string) = string else {
                    fault(format!("`{key}` is a string"), &value_at);
                    continue;
                };
                match key {
                    "name" => name = Some((string.value, string.span)),
                    "definition" => {
                        if string.value.trim().is_empty() {
                            fault("`definition` is not blank".to_owned(), &string.span);
                        }
                        definition = Some(string);
                    }
                    "validation" => validation = Some(string),
                    "errormsg" => errormsg = (string.value, Some(string.span)),
                    "description" => description = string.value,
                    "app" => {
                        if string.value.trim().is_empty() {
                            fault("`app` is not blank".to_owned(), &string.span);
                        }
                        app = Some(string.value);
                    }
                    _ => match Sharing::parse(&string.value) {
                        Some(value) => sharing = value,
                        None => fault(
                            format!(
                                "`sharing` is \"app\" or \"global\", not {:?}: a private macro cannot be called by the saved searches opentide deploys",
                                string.value
                            ),
                            &string.span,
                        ),
                    },
                }
            }
            "iseval" | "enabled" => match item.as_value().and_then(toml_edit::Value::as_bool) {
                Some(value) if key == "iseval" => iseval = value,
                Some(value) => enabled = value,
                None => fault(format!("`{key}` is true or false"), &value_at),
            },
            "args" | "tenants" => lists.push((key, item, value_at)),
            other => fault(
                format!(
                    "unknown key `{other}` in [[macros]]; it takes {}",
                    KEYS.join(", ")
                ),
                &key_at,
            ),
        }
    }
    for (key, item, at) in lists {
        let Some(values) = strings(item, key, &at, issues) else {
            continue;
        };
        if key == "args" {
            args = (values, Some(at));
        } else {
            tenants = Some((values, at));
        }
    }
    for needed in ["name", "definition", "tenants"] {
        if table.get(needed).is_none() {
            issues.push(Issue::new(
                codes::SPLUNK_MACRO_CONFIG,
                format!("[[macros]] needs `{needed}`"),
                &span,
            ));
        }
    }
    if let Some((tenants, at)) = &tenants {
        if tenants.is_empty() {
            issues.push(Issue::new(
                codes::SPLUNK_MACRO_CONFIG,
                "`tenants` names at least one tenant",
                at,
            ));
        }
        let mut seen = BTreeSet::new();
        for (tenant, at) in tenants {
            if !seen.insert(tenant) {
                issues.push(Issue::new(
                    codes::SPLUNK_MACRO_CONFIG,
                    format!("tenant '{tenant}' is named twice"),
                    at,
                ));
            }
        }
    }
    let validates = validation
        .as_ref()
        .is_some_and(|v| !v.value.trim().is_empty());
    if let (false, Some(at)) = (validates || errormsg.0.is_empty(), &errormsg.1) {
        issues.push(Issue::new(
            codes::SPLUNK_MACRO_CONFIG,
            "`errormsg` is only for a non-blank `validation`",
            at,
        ));
    }
    if issues.len() > before {
        return None;
    }
    let (name, name_span) = name?;
    let (tenants, tenants_span) = tenants?;
    let (tenants, tenant_spans) = tenants.into_iter().unzip();
    let (args, args_span) = args;
    let (args, arg_spans) = args.into_iter().unzip();
    Some(Entry {
        name,
        args,
        definition: definition?,
        iseval,
        validation: validation.filter(|v| !v.value.trim().is_empty()),
        errormsg: errormsg.0,
        description,
        app,
        sharing,
        tenants,
        enabled,
        span,
        name_span,
        args_span,
        arg_spans,
        tenants_span,
        tenant_spans,
    })
}

fn check(entries: &[Entry], tenants: &[Tenant], issues: &mut Vec<Issue>) {
    for entry in entries {
        for (tenant, at) in entry.tenants.iter().zip(&entry.tenant_spans) {
            if !tenants.iter().any(|held| &held.name == tenant) {
                issues.push(Issue::new(
                    codes::SPLUNK_MACRO_TENANT,
                    format!(
                        "the macro '{}' names tenant '{tenant}', which is no Splunk tenant of platforms/splunk.toml",
                        entry.name
                    ),
                    at,
                ));
            }
        }
        if !is_name(&entry.name) {
            issues.push(Issue::new(
                codes::SPLUNK_MACRO_NAME,
                format!(
                    "'{}' is not a macro name (`[A-Za-z0-9_-]+`): write the arguments in `args`, not the count in the name",
                    entry.name
                ),
                &entry.name_span,
            ));
        }
        let mut seen = BTreeSet::new();
        for (arg, at) in entry.args.iter().zip(&entry.arg_spans) {
            if !is_name(arg) {
                issues.push(Issue::new(
                    codes::SPLUNK_MACRO_ARGS,
                    format!("'{arg}' is not an argument name (`[A-Za-z0-9_-]+`)"),
                    at,
                ));
            } else if !seen.insert(arg) {
                issues.push(Issue::new(
                    codes::SPLUNK_MACRO_ARGS,
                    format!(
                        "the argument '{arg}' of macro '{}' is named twice",
                        entry.name
                    ),
                    at,
                ));
            }
        }
    }
    duplicates(entries, tenants, issues);
    cycles(entries, tenants, issues);
}

/// The app of `entry` on `tenant`: its own `app`, else the tenant's.
fn app_on<'a>(entry: &'a Entry, tenant: &'a str, tenants: &'a [Tenant]) -> &'a str {
    entry.app.as_deref().unwrap_or_else(|| {
        tenants
            .iter()
            .find(|held| held.name == tenant)
            .map_or("", |held| held.app.as_str())
    })
}

/// Among the enabled entries on a tenant, an identity (name, arity, app)
/// appears once, and a (name, arity) has one global entry.
fn duplicates(entries: &[Entry], tenants: &[Tenant], issues: &mut Vec<Issue>) {
    type Seen<'a> = BTreeMap<(&'a str, &'a str, usize, String), usize>;
    let mut identities: Seen<'_> = BTreeMap::new();
    let mut globals: Seen<'_> = BTreeMap::new();
    for (at, entry) in entries.iter().enumerate().filter(|(_, e)| e.enabled) {
        for tenant in &entry.tenants {
            let app = app_on(entry, tenant, tenants).to_owned();
            let identity = (tenant.as_str(), entry.name.as_str(), entry.arity(), app);
            if let Some(first) = identities.insert(identity.clone(), at) {
                identities.insert(identity, first);
                issues.push(Issue::new(
                    codes::SPLUNK_MACRO_DUPLICATE,
                    format!(
                        "the macro `{}` is defined twice in app '{}' on tenant '{tenant}'",
                        entry.stanza(),
                        app_on(entry, tenant, tenants)
                    ),
                    &entry.name_span,
                ));
                continue;
            }
            if entry.sharing == Sharing::Global {
                let global = (
                    tenant.as_str(),
                    entry.name.as_str(),
                    entry.arity(),
                    String::new(),
                );
                if globals.insert(global, at).is_some() {
                    issues.push(Issue::new(
                        codes::SPLUNK_MACRO_DUPLICATE,
                        format!(
                            "the macro `{}` is global twice on tenant '{tenant}': one global macro of a name and argument count per tenant",
                            entry.stanza()
                        ),
                        &entry.name_span,
                    ));
                }
            }
        }
    }
}

/// On a tenant, the enabled entries do not call each other in a cycle.
fn cycles(entries: &[Entry], tenants: &[Tenant], issues: &mut Vec<Issue>) {
    let named: BTreeSet<&str> = entries
        .iter()
        .filter(|entry| entry.enabled)
        .flat_map(|entry| entry.tenants.iter().map(String::as_str))
        .collect();
    let mut told: BTreeSet<usize> = BTreeSet::new();
    for name in named {
        let tenant = tenants
            .iter()
            .find(|held| held.name == name)
            .cloned()
            .unwrap_or_else(|| Tenant {
                name: name.to_owned(),
                app: String::new(),
            });
        let mine: Vec<(usize, Macro)> = entries
            .iter()
            .enumerate()
            .filter(|(_, entry)| entry.enabled && entry.tenants.iter().any(|t| t == name))
            .map(|(index, entry)| (index, entry.as_macro(index)))
            .collect();
        let macros: Vec<&Macro> = mine.iter().map(|(_, m)| m).collect();
        let Some(cycle) = file_cycle(&macros, &tenant) else {
            continue;
        };
        let Some(&(first, _)) = cycle.first().and_then(|at| mine.get(*at)) else {
            continue;
        };
        if !told.insert(first) {
            continue;
        }
        let path: Vec<String> = cycle
            .iter()
            .chain(cycle.first())
            .filter_map(|at| macros.get(*at).map(|m| m.stanza()))
            .collect();
        if let Some(entry) = entries.get(first) {
            issues.push(Issue::new(
                codes::SPLUNK_MACRO_CYCLE,
                format!(
                    "the macros on tenant '{name}' call each other in a cycle: `{}`",
                    path.join("` → `")
                ),
                &entry.name_span,
            ));
        }
    }
}

#[cfg(test)]
mod tests;
