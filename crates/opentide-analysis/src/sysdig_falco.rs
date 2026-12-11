//! `.opentide/configurations/platforms/sysdig-falco.toml`: an organisation's
//! Falco macros and lists for its Sysdig tenants (#3493), as an editor reads
//! them.
//!
//! The file holds `[[lists]]` and `[[macros]]` tables: `name`, `tenants`,
//! `description`, `enabled`, `append`, and `items` (a list's) or `condition`
//! (a macro's). Here:
//!
//! - findings, placed by field path: Falco's own findings on each macro's
//!   `condition` (an appended condition is a fragment that starts with `and`
//!   or `or`; a whole one may not), a `tenants` value the workspace's
//!   `sysdig.toml` does not configure ([`SYSDIG_FALCO_TENANT`]), the same
//!   name defined twice for one tenant ([`SYSDIG_FALCO_DUPLICATE`]), and a
//!   table of the wrong shape ([`SYSDIG_FALCO_CONFIG`]);
//! - completion of a `tenants` array offers the configured Sysdig tenants;
//! - hover over a `name` says what the entry is and where it deploys.
//!
//! The file is read here with `toml_edit`, so the loader that deploy and
//! `validate` use ([`opentide_workspace`]'s) is not a dependency of the editor;
//! the tables' shape is the spec's, and a table this reads that the loader does
//! not is the loader's finding. Nothing here reads a file.

use std::collections::BTreeMap;

use opentide_core::{CompletionItem, Diagnostic, Severity};
use toml_edit::{Document, Item, Table, Value};

use crate::ConfigIssue;

/// The path of the file this module reads, under `.opentide/configurations/`.
pub const SYSDIG_FALCO_CONFIGURATION: &str = "platforms/sysdig-falco.toml";

/// A table of the file that does not have the shape the spec gives.
pub const SYSDIG_FALCO_CONFIG: &str = "sysdig_falco_config";
/// A `tenants` value that no configured Sysdig tenant has.
pub const SYSDIG_FALCO_TENANT: &str = "sysdig_falco_tenant";
/// A name defined twice for one tenant.
pub const SYSDIG_FALCO_DUPLICATE: &str = "sysdig_falco_duplicate";

/// Whether `path` is a workspace's Sysdig Falco configuration.
pub fn is_falco_configuration(path: &str) -> bool {
    path.replace('\\', "/").ends_with(&format!(
        ".opentide/configurations/{SYSDIG_FALCO_CONFIGURATION}"
    ))
}

/// The tenants `sysdig.toml` configures (`[[tenants]]`'s `name`), in file
/// order. A file that does not parse names none.
pub fn configured_tenants(sysdig_toml: &str) -> Vec<String> {
    let Ok(document) = Document::parse(sysdig_toml) else {
        return Vec::new();
    };
    document
        .get("tenants")
        .and_then(Item::as_array_of_tables)
        .map(|tenants| {
            tenants
                .iter()
                .filter_map(|tenant| tenant.get("name").and_then(Item::as_str))
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

/// The kind of an entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    List,
    Macro,
}

impl Kind {
    fn table(self) -> &'static str {
        match self {
            Self::List => "lists",
            Self::Macro => "macros",
        }
    }

    fn word(self) -> &'static str {
        match self {
            Self::List => "list",
            Self::Macro => "macro",
        }
    }
}

/// One `[[lists]]` or `[[macros]]` table, where it is.
struct Entry<'a> {
    kind: Kind,
    index: usize,
    table: &'a Table,
}

impl Entry<'_> {
    fn path(&self, rest: &[&str]) -> Vec<String> {
        let mut path = vec![self.kind.table().to_owned(), self.index.to_string()];
        path.extend(rest.iter().map(|part| (*part).to_owned()));
        path
    }

    fn name(&self) -> Option<&str> {
        self.table.get("name").and_then(Item::as_str)
    }

    fn append(&self) -> bool {
        self.table
            .get("append")
            .and_then(Item::as_bool)
            .unwrap_or(false)
    }

    /// The tenants it names: `None` for every configured tenant.
    fn tenants(&self) -> Option<Vec<&str>> {
        self.table
            .get("tenants")
            .and_then(Item::as_array)
            .map(|array| array.iter().filter_map(Value::as_str).collect())
    }
}

fn entries<'a>(document: &'a Document<&str>) -> Vec<Entry<'a>> {
    let mut out = Vec::new();
    for kind in [Kind::List, Kind::Macro] {
        let Some(tables) = document
            .get(kind.table())
            .and_then(Item::as_array_of_tables)
        else {
            continue;
        };
        out.extend(
            tables
                .iter()
                .enumerate()
                .map(|(index, table)| Entry { kind, index, table }),
        );
    }
    out
}

fn issue(path: Vec<String>, code: &str, severity: Severity, message: String) -> ConfigIssue {
    ConfigIssue {
        code: code.to_owned(),
        field_path: path,
        severity,
        message,
    }
}

/// A Falco finding on a condition as the issue at the condition's value.
fn falco_issue(entry: &Entry<'_>, finding: &Diagnostic) -> ConfigIssue {
    ConfigIssue {
        code: finding.code.clone(),
        field_path: entry.path(&["condition"]),
        severity: finding.severity,
        message: finding.message.clone(),
    }
}

/// The findings of the file against the tenants `sysdig.toml` configures,
/// placed by field path (`macros.<n>.condition`).
pub fn issues(text: &str, configured: &[String]) -> Vec<ConfigIssue> {
    let Ok(document) = Document::parse(text) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    // (kind, name, tenant) of each definition, to find one defined twice.
    let mut defined: BTreeMap<(&'static str, String, String), usize> = BTreeMap::new();
    for entry in entries(&document) {
        let Some(name) = entry.name().filter(|name| !name.trim().is_empty()) else {
            out.push(issue(
                entry.path(&["name"]),
                SYSDIG_FALCO_CONFIG,
                Severity::Error,
                format!("a {} needs a `name`", entry.kind.word()),
            ));
            continue;
        };
        let condition = entry.table.get("condition").and_then(Item::as_str);
        let has_items = entry.table.get("items").is_some();
        match (entry.kind, condition, has_items) {
            (Kind::Macro, None | Some(""), _) => out.push(issue(
                entry.path(&["condition"]),
                SYSDIG_FALCO_CONFIG,
                Severity::Error,
                format!("the macro `{name}` needs a `condition`"),
            )),
            (Kind::Macro, Some(_), true) => out.push(issue(
                entry.path(&["items"]),
                SYSDIG_FALCO_CONFIG,
                Severity::Error,
                format!("the macro `{name}` has `items`: only a list does"),
            )),
            (Kind::List, _, _) if condition.is_some() => out.push(issue(
                entry.path(&["condition"]),
                SYSDIG_FALCO_CONFIG,
                Severity::Error,
                format!("the list `{name}` has a `condition`: only a macro does"),
            )),
            (Kind::List, None, false) => out.push(issue(
                entry.path(&["items"]),
                SYSDIG_FALCO_CONFIG,
                Severity::Error,
                format!("the list `{name}` needs `items`"),
            )),
            _ => {}
        }
        if entry.kind == Kind::Macro
            && let Some(condition) = condition.filter(|condition| !condition.trim().is_empty())
        {
            let context = opentide_falco::Context {
                sysdig: true,
                macro_condition: true,
                append: Some(entry.append()),
                ..opentide_falco::Context::default()
            };
            out.extend(
                opentide_falco::analyze_with(condition, &context)
                    .diagnostics
                    .iter()
                    .map(|finding| falco_issue(&entry, finding)),
            );
        }
        let named = entry.tenants();
        for (position, tenant) in named.iter().flatten().enumerate() {
            if !configured.is_empty() && !configured.iter().any(|known| known == tenant) {
                out.push(issue(
                    entry.path(&["tenants", &position.to_string()]),
                    SYSDIG_FALCO_TENANT,
                    Severity::Error,
                    format!("`{tenant}` is not a tenant of `sysdig.toml`: name one it configures"),
                ));
            }
        }
        // An append adds to a definition; only a base is defined once.
        if !entry.append() {
            let reaches: Vec<String> = match named {
                Some(named) => named.iter().map(|tenant| (*tenant).to_owned()).collect(),
                None => configured.to_vec(),
            };
            for tenant in reaches {
                let key = (entry.kind.word(), name.to_owned(), tenant.clone());
                if defined.insert(key, entry.index).is_some() {
                    out.push(issue(
                        entry.path(&["name"]),
                        SYSDIG_FALCO_DUPLICATE,
                        Severity::Error,
                        format!(
                            "the {} `{name}` is defined twice for `{tenant}`: Sysdig takes one definition of a name, and later ones are appends (`append = true`)",
                            entry.kind.word()
                        ),
                    ));
                    break;
                }
            }
        }
    }
    out
}

/// What hovering over the `name` of an entry says.
pub fn hover(text: &str, offset: usize, configured: &[String]) -> Option<String> {
    let document = Document::parse(text).ok()?;
    for entry in entries(&document) {
        let value = entry.table.get("name").and_then(Item::as_value)?;
        let span = value.span()?;
        if offset < span.start || offset > span.end {
            continue;
        }
        let name = value.as_str()?;
        let what = match (entry.kind, entry.append()) {
            (Kind::List, false) => "Falco list",
            (Kind::List, true) => "Falco list, an append",
            (Kind::Macro, false) => "Falco macro",
            (Kind::Macro, true) => "Falco macro, an append",
        };
        let reach = match entry.tenants() {
            Some(named) => format!("deploys to {}", join_code(&named)),
            None if configured.is_empty() => "deploys to every Sysdig tenant".to_owned(),
            None => format!(
                "deploys to every Sysdig tenant ({})",
                join_code(&configured.iter().map(String::as_str).collect::<Vec<_>>())
            ),
        };
        let size = match entry.kind {
            Kind::List => {
                let items = entry
                    .table
                    .get("items")
                    .and_then(Item::as_array)
                    .map_or(0, toml_edit::Array::len);
                format!(", {items} item{}", if items == 1 { "" } else { "s" })
            }
            Kind::Macro => String::new(),
        };
        return Some(format!("**{name}** · {what}{size}\n\n{reach}"));
    }
    None
}

fn join_code(names: &[&str]) -> String {
    names
        .iter()
        .map(|name| format!("`{name}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Completion in a `tenants` array: the tenants `sysdig.toml` configures that
/// the array does not name yet, each inserted as a TOML string. `None` outside
/// one.
pub fn completions(
    text: &str,
    offset: usize,
    configured: &[String],
) -> Option<Vec<CompletionItem>> {
    let document = Document::parse(text).ok()?;
    for entry in entries(&document) {
        let Some(array) = entry.table.get("tenants").and_then(Item::as_array) else {
            continue;
        };
        let Some(span) = array.span() else {
            continue;
        };
        if offset <= span.start || offset >= span.end {
            continue;
        }
        let named: Vec<&str> = array.iter().filter_map(Value::as_str).collect();
        return Some(
            configured
                .iter()
                .filter(|tenant| !named.contains(&tenant.as_str()))
                .map(|tenant| {
                    CompletionItem::new(tenant.clone(), "value")
                        .with_detail("Sysdig tenant")
                        .with_insert_text(format!("\"{}\"", tenant.replace('"', "\\\"")))
                })
                .collect(),
        );
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    const TENANTS: [&str; 2] = ["eu3", "lab"];

    fn tenants() -> Vec<String> {
        TENANTS.iter().map(|t| (*t).to_owned()).collect()
    }

    fn found(text: &str) -> Vec<(String, String)> {
        issues(text, &tenants())
            .into_iter()
            .map(|issue| (issue.code, issue.field_path.join(".")))
            .collect()
    }

    #[test]
    fn the_configured_tenants_are_read_in_file_order() {
        assert_eq!(
            configured_tenants(
                "[[tenants]]\nname = \"b\"\n[[tenants]]\nname = \"a\"\n[[tenants]]\n"
            ),
            ["b", "a"]
        );
        assert!(configured_tenants("not = [toml").is_empty());
    }

    #[test]
    fn the_path_is_the_platforms_sysdig_falco_file() {
        assert!(is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig-falco.toml"
        ));
        assert!(is_falco_configuration(
            "C:\\w\\.opentide\\configurations\\platforms\\sysdig-falco.toml"
        ));
        assert!(!is_falco_configuration(
            "/w/.opentide/configurations/platforms/sysdig.toml"
        ));
        assert!(!is_falco_configuration("/w/platforms/sysdig-falco.toml"));
    }

    #[test]
    fn a_valid_file_has_no_finding() {
        let text = "[[lists]]\nname = \"ci_runners\"\nitems = [\"gitlab-runner\", 8080]\n\n[[macros]]\nname = \"ci_build\"\ntenants = [\"eu3\"]\ncondition = \"\"\"\ncontainer.image.repository startswith registry.example.com/ci/\n\"\"\"\n\n[[macros]]\nname = \"ci_build\"\nappend = true\ncondition = \"and proc.name = make\"\n";
        assert_eq!(found(text), []);
    }

    #[test]
    fn falco_checks_a_macros_condition_as_whole_or_as_a_fragment() {
        let whole = "[[macros]]\nname = \"m\"\ncondition = \"container.nope = 1\"\n";
        assert_eq!(
            found(whole),
            [(
                "falco_unknown_field".to_owned(),
                "macros.0.condition".to_owned()
            )]
        );
        let lead = "[[macros]]\nname = \"m\"\ncondition = \"and container.id != host\"\n";
        assert_eq!(
            found(lead),
            [(
                "falco_append_condition".to_owned(),
                "macros.0.condition".to_owned()
            )]
        );
        let append =
            "[[macros]]\nname = \"m\"\nappend = true\ncondition = \"and container.id != host\"\n";
        assert_eq!(found(append), []);
        let bare =
            "[[macros]]\nname = \"m\"\nappend = true\ncondition = \"container.id != host\"\n";
        assert_eq!(
            found(bare),
            [(
                "falco_append_condition".to_owned(),
                "macros.0.condition".to_owned()
            )]
        );
    }

    #[test]
    fn a_table_of_the_wrong_shape_is_a_config_finding() {
        let text = "[[lists]]\nitems = [1]\n[[lists]]\nname = \"a\"\n[[lists]]\nname = \"b\"\nitems = [1]\ncondition = \"x\"\n[[macros]]\nname = \"c\"\n[[macros]]\nname = \"d\"\ncondition = \"container.id != host\"\nitems = [1]\n";
        let codes: Vec<(String, String)> = found(text)
            .into_iter()
            .filter(|(code, _)| code == SYSDIG_FALCO_CONFIG)
            .collect();
        assert_eq!(
            codes,
            [
                (SYSDIG_FALCO_CONFIG.to_owned(), "lists.0.name".to_owned()),
                (SYSDIG_FALCO_CONFIG.to_owned(), "lists.1.items".to_owned()),
                (
                    SYSDIG_FALCO_CONFIG.to_owned(),
                    "lists.2.condition".to_owned()
                ),
                (
                    SYSDIG_FALCO_CONFIG.to_owned(),
                    "macros.0.condition".to_owned()
                ),
                (SYSDIG_FALCO_CONFIG.to_owned(), "macros.1.items".to_owned()),
            ]
        );
    }

    #[test]
    fn a_tenant_the_sysdig_file_does_not_configure_is_found_where_it_is_written() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", \"prod\"]\nitems = [1]\n";
        assert_eq!(
            found(text),
            [(
                SYSDIG_FALCO_TENANT.to_owned(),
                "lists.0.tenants.1".to_owned()
            )]
        );
        // No configured tenant is known: nothing to check against.
        assert!(issues(text, &[]).is_empty());
    }

    #[test]
    fn a_name_is_defined_once_for_each_tenant_and_kind() {
        let twice = "[[lists]]\nname = \"a\"\nitems = [1]\n[[lists]]\nname = \"a\"\ntenants = [\"lab\"]\nitems = [2]\n";
        assert_eq!(
            found(twice),
            [(SYSDIG_FALCO_DUPLICATE.to_owned(), "lists.1.name".to_owned())]
        );
        // Another tenant, another kind, or an append: not a second definition.
        let apart = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\"]\nitems = [1]\n[[lists]]\nname = \"a\"\ntenants = [\"lab\"]\nitems = [1]\n[[macros]]\nname = \"a\"\ncondition = \"container.id != host\"\n[[lists]]\nname = \"a\"\nappend = true\nitems = [3]\n";
        assert_eq!(found(apart), []);
    }

    #[test]
    fn hover_over_a_name_says_what_it_is_and_where_it_deploys() {
        let text = "[[lists]]\nname = \"ci_runners\"\ntenants = [\"eu3\"]\nitems = [1, 2]\n[[macros]]\nname = \"m\"\nappend = true\ncondition = \"and container.id != host\"\n";
        let at = |needle: &str| text.find(needle).unwrap() + 1;
        assert_eq!(
            hover(text, at("ci_runners"), &tenants()).unwrap(),
            "**ci_runners** · Falco list, 2 items\n\ndeploys to `eu3`"
        );
        assert_eq!(
            hover(text, at("\"m\""), &tenants()).unwrap(),
            "**m** · Falco macro, an append\n\ndeploys to every Sysdig tenant (`eu3`, `lab`)"
        );
        assert_eq!(hover(text, at("items"), &tenants()), None);
    }

    #[test]
    fn a_tenants_array_offers_the_configured_tenants_not_yet_named() {
        let text = "[[lists]]\nname = \"a\"\ntenants = [\"eu3\", ]\nitems = [1]\n";
        let at = text.find(", ]").unwrap() + 2;
        let items = completions(text, at, &tenants()).unwrap();
        let labels: Vec<&str> = items.iter().map(|item| item.label.as_str()).collect();
        assert_eq!(labels, ["lab"]);
        assert_eq!(items[0].insert_text.as_deref(), Some("\"lab\""));
        // Outside the array: none.
        assert!(completions(text, 3, &tenants()).is_none());
        assert!(completions(text, text.find("items").unwrap() + 3, &tenants()).is_none());
    }
}
