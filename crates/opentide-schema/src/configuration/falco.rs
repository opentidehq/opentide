//! `platforms/sysdig-falco.toml`: the Falco macros and lists an organisation
//! keeps for its Sysdig tenants (sysdig-1.1 1.13, #3493).
//!
//! ```toml
//! [[lists]]
//! name = "corp_admin_hosts"
//! tenants = ["eu3"]
//! items = ["10.20.0.4"]
//!
//! [[macros]]
//! name = "user_known_shell_spawn_activities"
//! tenants = ["eu3"]
//! append = true
//! condition = "and proc.pname in (corp_admin_tools)"
//! ```
//!
//! An entry has a `name`, the `tenants` it is for (at least one, each a
//! configured Sysdig tenant), an optional `description`, `append` (default
//! false) and `enabled` (default true; a disabled entry is absent), and a
//! macro's `condition` or a list's `items`. The same name appears in several
//! entries only for disjoint tenants. Every way the file is wrong is a
//! [`Finding`] at the key it concerns; [`read`] returns the entries that read
//! and the findings together.

use opentide_core::codes;
use opentide_core::sysdig::{Definition, DefinitionKind};

use super::{Finding, Severity};
use crate::tree::{Node, Value};

/// The file's key in the configuration (`platforms/<stem>.toml`).
pub const FILE_KEY: &str = "platforms/sysdig-falco.toml";

/// The file's name stem, the key of its table in the resolved `platforms`.
pub const STEM: &str = "sysdig-falco";

/// The keys an entry may hold, by kind.
const COMMON_KEYS: [&str; 5] = ["name", "tenants", "description", "append", "enabled"];

/// What [`read`] makes of the file.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Read {
    /// The enabled entries that read, lists then macros, each in file order
    /// (the order appends are joined in).
    pub definitions: Vec<Definition>,
    /// Everything wrong with the file.
    pub findings: Vec<Finding>,
}

/// The entries of the file's resolved table `document`, checked against the
/// tenants `configured` (`None`: unknown, so no tenant is refused); `path` is
/// the file as definitions show it.
pub fn read(document: Node<'_>, configured: Option<&[String]>, path: &str) -> Read {
    let mut out = Read::default();
    let Value::Map(entries) = document.value() else {
        return out;
    };
    for entry in entries {
        let key = entry.key.to_string();
        if key != "lists" && key != "macros" {
            out.findings.push(config(
                &[&key],
                format!("`{key}` is not a key of this file: it holds `[[lists]]` and `[[macros]]`"),
            ));
        }
    }
    let mut seen: Vec<(DefinitionKind, String, bool, String)> = Vec::new();
    let mut places: Vec<(usize, String, usize)> = Vec::new();
    for (table, kind) in [
        ("lists", DefinitionKind::List),
        ("macros", DefinitionKind::Macro),
    ] {
        let Some(node) = document.get(table) else {
            continue;
        };
        let Value::Seq(items) = node.value() else {
            out.findings.push(config(
                &[table],
                format!("`{table}` is a list of `[[{table}]]` tables"),
            ));
            continue;
        };
        for (index, item) in items.iter().enumerate() {
            let at = Place {
                table,
                index: index.to_string(),
            };
            if let Some(definition) = entry(kind, item, &at, configured, path, &mut out.findings) {
                for tenant in &definition.tenants {
                    // A macro and a list share no name on a tenant.
                    let other = seen
                        .iter()
                        .any(|(k, n, _, t)| *k != kind && *n == definition.name && t == tenant);
                    let key = (
                        kind,
                        definition.name.clone(),
                        definition.append,
                        tenant.clone(),
                    );
                    if other {
                        out.findings.push(finding(
                            codes::SYSDIG_FALCO_DUPLICATE,
                            at.path(&["name"]),
                            format!(
                                "`{}` is both a macro and a list for tenant `{tenant}`: a name is one or the other on a tenant",
                                definition.name
                            ),
                        ));
                    } else if seen.contains(&key) {
                        out.findings.push(finding(
                            codes::SYSDIG_FALCO_DUPLICATE,
                            at.path(&["name"]),
                            format!(
                                "`{}` is {} for tenant `{tenant}` in another entry: a name has one {} per tenant, so give each variant its own tenants",
                                definition.name,
                                if definition.append { "appended" } else { "defined" },
                                if definition.append { "append" } else { "base" },
                            ),
                        ));
                    } else {
                        seen.push(key);
                    }
                }
                places.push((out.definitions.len(), table.to_owned(), index));
                out.definitions.push(definition);
            }
        }
    }
    cycles(&out.definitions, &places, &mut out.findings);
    out
}

/// `falco_definition_cycle`: on a tenant, entries that name each other (a
/// macro through its condition, a list through its items) in a cycle, found
/// at the entry that closes it. A name is a bare identifier (no dot) that an
/// entry of the tenant defines.
fn cycles(definitions: &[Definition], places: &[(usize, String, usize)], found: &mut Vec<Finding>) {
    let mut tenants: Vec<&str> = Vec::new();
    for d in definitions {
        for t in &d.tenants {
            if !tenants.contains(&t.as_str()) {
                tenants.push(t);
            }
        }
    }
    let mut reported: Vec<usize> = Vec::new();
    for tenant in tenants {
        let here: Vec<usize> = (0..definitions.len())
            .filter(|i| definitions[*i].deploys_to(tenant))
            .collect();
        let named = |i: usize| -> Vec<usize> {
            let d = &definitions[i];
            let text: Vec<&str> = if d.kind == DefinitionKind::Macro {
                vec![d.condition.as_str()]
            } else {
                d.items.iter().map(String::as_str).collect()
            };
            let mut out: Vec<usize> = Vec::new();
            for text in text {
                for word in text
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                    .filter(|w| !w.is_empty() && !w.contains('.'))
                {
                    for &j in &here {
                        if definitions[j].name == word && !out.contains(&j) {
                            out.push(j);
                        }
                    }
                }
            }
            out
        };
        // From each entry, follow the names it holds: reaching the entry
        // again closes a cycle.
        for &start in &here {
            let mut visited: Vec<usize> = Vec::new();
            let mut todo = named(start);
            let mut closes = false;
            while let Some(next) = todo.pop() {
                if next == start {
                    closes = true;
                    break;
                }
                if !visited.contains(&next) {
                    visited.push(next);
                    todo.extend(named(next));
                }
            }
            // One finding per cycle: at its first entry in the file.
            if closes
                && !reported.contains(&start)
                && !visited.iter().any(|v| reported.contains(v))
                && let Some((_, table, index)) = places.iter().find(|(i, ..)| *i == start)
            {
                reported.push(start);
                found.push(finding(
                    codes::FALCO_DEFINITION_CYCLE,
                    vec![table.clone(), index.to_string(), "name".to_owned()],
                    format!(
                        "`{}` names itself through the entries of tenant `{tenant}`: no order deploys them",
                        definitions[start].name
                    ),
                ));
            }
        }
    }
}

/// The span of the value a [`Finding`]'s `field_path` names in `document`:
/// where an editor points the diagnostic. A path that leads nowhere (a
/// missing key) stops at the deepest node it reaches.
pub fn locate(
    document: Node<'_>,
    field_path: &[String],
) -> (opentide_core::node::Mark, opentide_core::node::Mark) {
    let mut node = document;
    for step in field_path {
        let next = match node.value() {
            Value::Map(_) => node.get(step),
            Value::Seq(items) => step.parse::<usize>().ok().and_then(|i| items.get(i)),
            _ => None,
        };
        let Some(next) = next else {
            break;
        };
        node = next;
    }
    (node.start(), node.end())
}

/// Where an entry sits in the file.
struct Place<'a> {
    table: &'a str,
    index: String,
}

impl Place<'_> {
    fn path(&self, rest: &[&str]) -> Vec<String> {
        let mut path = vec![self.table.to_owned(), self.index.clone()];
        path.extend(rest.iter().map(|s| (*s).to_owned()));
        path
    }
}

fn finding(code: &str, field_path: Vec<String>, message: String) -> Finding {
    Finding::new(code, Severity::Error, field_path, message, None)
}

fn config(path: &[&str], message: String) -> Finding {
    finding(
        codes::SYSDIG_FALCO_CONFIG,
        path.iter().map(|s| (*s).to_owned()).collect(),
        message,
    )
}

/// One entry, `None` when it is disabled or too wrong to be one.
fn entry(
    kind: DefinitionKind,
    node: Node<'_>,
    at: &Place<'_>,
    configured: Option<&[String]>,
    path: &str,
    found: &mut Vec<Finding>,
) -> Option<Definition> {
    let Value::Map(entries) = node.value() else {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&[]),
            "an entry is a table".to_owned(),
        ));
        return None;
    };
    let before = found.len();
    let kind_keys: &[&str] = match kind {
        DefinitionKind::Macro => &["condition"],
        DefinitionKind::List => &["items"],
    };
    for e in entries {
        let key = e.key.to_string();
        if COMMON_KEYS.contains(&key.as_str()) || kind_keys.contains(&key.as_str()) {
            continue;
        }
        let message = match (kind, key.as_str()) {
            (DefinitionKind::Macro, "items") => "a macro has a `condition`, not `items`".to_owned(),
            (DefinitionKind::List, "condition") => {
                "a list has `items`, not a `condition`".to_owned()
            }
            _ => format!("`{key}` is not a key of an entry"),
        };
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&[&key]),
            message,
        ));
    }
    let name = name_of(node, at, found);
    let flag = |key: &str, default: bool, found: &mut Vec<Finding>| match node.get(key) {
        None => default,
        Some(n) => match n.value() {
            Value::Bool(b) => b,
            _ => {
                found.push(finding(
                    codes::SYSDIG_FALCO_CONFIG,
                    at.path(&[key]),
                    format!("`{key}` is true or false"),
                ));
                default
            }
        },
    };
    let append = flag("append", false, found);
    let enabled = flag("enabled", true, found);
    if let Some(d) = node.get("description")
        && !matches!(d.value(), Value::Str(_))
    {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&["description"]),
            "`description` is a string".to_owned(),
        ));
    }
    let tenants = tenants_of(node, at, configured, found);
    let (condition, items) = match kind {
        DefinitionKind::Macro => (condition_of(node, at, append, found), Vec::new()),
        DefinitionKind::List => (Some(String::new()), items_of(node, at, append, found)),
    };
    if found.len() > before || !enabled {
        return None;
    }
    Some(Definition {
        kind,
        name: name?,
        append,
        condition: condition?,
        items,
        tenants: tenants?,
        path: path.to_owned(),
    })
}

/// The entry's `name`: a string, a Falco identifier and no keyword.
fn name_of(node: Node<'_>, at: &Place<'_>, found: &mut Vec<Finding>) -> Option<String> {
    match node.get("name").map(|n| (n, n.value())) {
        Some((_, Value::Str(name))) if !name.trim().is_empty() => {
            if !opentide_core::falco::definition_name_ok(name) {
                found.push(finding(
                    codes::FALCO_DEFINITION_NAME,
                    at.path(&["name"]),
                    format!(
                        "`{name}` is not a Falco name: `[A-Za-z_][A-Za-z0-9_]*`, and no operator or keyword"
                    ),
                ));
            }
            Some(name.to_owned())
        }
        Some(_) => {
            found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&["name"]),
                "`name` is the macro's or list's name, a string".to_owned(),
            ));
            None
        }
        None => {
            found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&[]),
                "an entry needs a `name`".to_owned(),
            ));
            None
        }
    }
}

/// The entry's `tenants`: at least one, each a string; each must be
/// configured when `configured` is known.
fn tenants_of(
    node: Node<'_>,
    at: &Place<'_>,
    configured: Option<&[String]>,
    found: &mut Vec<Finding>,
) -> Option<Vec<String>> {
    let Some(tenants) = node.get("tenants") else {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&[]),
            "an entry needs `tenants`: the Sysdig tenants it is for".to_owned(),
        ));
        return None;
    };
    let Value::Seq(items) = tenants.value() else {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&["tenants"]),
            "`tenants` is a list of tenant names".to_owned(),
        ));
        return None;
    };
    if items.is_empty() {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&["tenants"]),
            "`tenants` names at least one tenant".to_owned(),
        ));
        return None;
    }
    let mut out: Vec<String> = Vec::new();
    let mut ok = true;
    for (i, tenant) in items.iter().enumerate() {
        let position = i.to_string();
        let Value::Str(name) = tenant.value() else {
            found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&["tenants", &position]),
                "a tenant is its name, a string".to_owned(),
            ));
            ok = false;
            continue;
        };
        if configured.is_some_and(|c| !c.iter().any(|t| t == name)) {
            found.push(finding(
                codes::SYSDIG_FALCO_TENANT,
                at.path(&["tenants", &position]),
                format!("`{name}` is not a Sysdig tenant of `platforms/sysdig.toml`"),
            ));
            ok = false;
        }
        if !out.iter().any(|t| t == name) {
            out.push(name.to_owned());
        }
    }
    ok.then_some(out)
}

/// A macro's `condition`: a non-blank string, and an appended one starts with
/// `and` or `or`.
fn condition_of(
    node: Node<'_>,
    at: &Place<'_>,
    append: bool,
    found: &mut Vec<Finding>,
) -> Option<String> {
    match node.get("condition").map(Node::value) {
        Some(Value::Str(text)) if !text.trim().is_empty() => {
            if append && !starts_with_join(text) {
                found.push(finding(
                    codes::FALCO_APPEND_CONDITION,
                    at.path(&["condition"]),
                    "an appended macro's condition starts with `and` or `or`: Sysdig joins it to the base's with a single space".to_owned(),
                ));
            }
            // Lines are joined with a single space, as deploy sends them.
            Some(
                text.lines()
                    .map(str::trim)
                    .filter(|line| !line.is_empty())
                    .collect::<Vec<_>>()
                    .join(" "),
            )
        }
        Some(_) => {
            found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&["condition"]),
                "`condition` is a non-blank string".to_owned(),
            ));
            None
        }
        None => {
            found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&[]),
                "a macro needs a `condition`".to_owned(),
            ));
            None
        }
    }
}

/// A list's `items`: strings and numbers (a boolean is neither); an appended
/// list adds at least one.
fn items_of(node: Node<'_>, at: &Place<'_>, append: bool, found: &mut Vec<Finding>) -> Vec<String> {
    let Some(items) = node.get("items") else {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&[]),
            "a list needs `items`".to_owned(),
        ));
        return Vec::new();
    };
    let Value::Seq(seq) = items.value() else {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&["items"]),
            "`items` is a list".to_owned(),
        ));
        return Vec::new();
    };
    let mut out = Vec::new();
    for (i, item) in seq.iter().enumerate() {
        match item.value() {
            Value::Str(text) => out.push(text.to_owned()),
            Value::Int(n) => out.push(n.to_string()),
            Value::Float(n) => out.push(n.to_string()),
            _ => found.push(finding(
                codes::SYSDIG_FALCO_CONFIG,
                at.path(&["items", &i.to_string()]),
                "an item is a string or a number".to_owned(),
            )),
        }
    }
    if append && seq.is_empty() {
        found.push(finding(
            codes::SYSDIG_FALCO_CONFIG,
            at.path(&["items"]),
            "an appended list adds at least one item".to_owned(),
        ));
    }
    out
}

fn starts_with_join(condition: &str) -> bool {
    let word: String = condition
        .trim_start()
        .chars()
        .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
        .collect();
    word == "and" || word == "or"
}
