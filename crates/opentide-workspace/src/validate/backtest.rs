//! The checks of `backtest.toml` that need the workspace's catalogue
//! (`specs/backtest.md`, Validation): `backtest_unknown_selector`,
//! `backtest_peak_below_mean`, `backtest_exception_overlap` and
//! `backtest_exception_stale`.
//!
//! The decision is the host's ([`super::CompileCheck::backtest`], by default no
//! finding): it resolves budgets, which `opentide-compile` does, and that
//! crate sits above this one, as the compile check's does. What lives here is the plumbing: a finding names the
//! `[[overrides]]` or `[[exceptions]]` entry it is about, and this module
//! places it in the file of the layer that entry stands in, with the position
//! of the key.

use opentide_schema::configuration::{Finding, Severity};
use opentide_schema::tree::Node;

/// Which array of the file an entry is in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Array {
    /// `[[overrides]]`.
    Overrides,
    /// `[[exceptions]]`.
    Exceptions,
}

impl Array {
    /// The key it is under.
    pub const fn key(self) -> &'static str {
        match self {
            Self::Overrides => "overrides",
            Self::Exceptions => "exceptions",
        }
    }
}

/// One finding of [`super::CompileCheck::backtest`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BacktestFinding {
    /// The code (`backtest_*`).
    pub code: &'static str,
    /// `error`, or `warning` for `backtest_exception_stale`.
    pub severity: Severity,
    /// What is wrong.
    pub message: String,
    /// The entry it is about, by array and name; `None` for the file's
    /// `[budget]`.
    pub entry: Option<(Array, String)>,
    /// The key path inside the entry (or inside `[budget]`): `conditions`,
    /// `severity`, `0`; list indexes as decimal strings.
    pub path: Vec<String>,
}

/// A layer of the file: the file as shown, and its parsed document.
pub(crate) struct Layer<'a> {
    pub(crate) file: &'a str,
    pub(crate) node: Node<'a>,
}

/// Where `finding` is: the last layer that has the entry by that name (the
/// one whose entry stands, since a later layer replaces an earlier one
/// whole), and the key path in that layer's file.
fn locate(finding: &BacktestFinding, layers: &[Layer<'_>]) -> (Option<String>, Vec<String>) {
    let Some((array, name)) = &finding.entry else {
        // `[budget]`: the last layer that has the table.
        let file = layers
            .iter()
            .rev()
            .find(|layer| layer.node.get("budget").is_some())
            .map(|layer| layer.file.to_owned());
        let mut path = vec!["budget".to_owned()];
        path.extend(finding.path.iter().cloned());
        return (file, path);
    };
    for layer in layers.iter().rev() {
        let Some(items) = layer.node.get(array.key()).and_then(Node::items) else {
            continue;
        };
        let Some(index) = items
            .iter()
            .position(|item| item.get("name").and_then(Node::as_str) == Some(name.as_str()))
        else {
            continue;
        };
        let mut path = vec![array.key().to_owned(), index.to_string()];
        path.extend(finding.path.iter().cloned());
        return (Some(layer.file.to_owned()), path);
    }
    (None, finding.path.clone())
}

/// Where a key path is in the file, as a sort key: `[budget]`, then
/// `[[overrides]]`, then `[[exceptions]]`, each by entry (a number, so entry 10
/// follows entry 9), then by the key inside it.
fn position(path: &[String]) -> (u8, u64, Vec<String>) {
    match path {
        [table, rest @ ..] if table == "budget" => (0, 0, rest.to_vec()),
        [table, index, rest @ ..] if table == "overrides" || table == "exceptions" => (
            if table == "overrides" { 1 } else { 2 },
            index.parse().unwrap_or(u64::MAX),
            rest.to_vec(),
        ),
        _ => (3, 0, path.to_vec()),
    }
}

/// `findings` as configuration findings in their files, sorted by file, then
/// position in it, then code, so the order never depends on the order the host
/// found them in.
pub(crate) fn placed(findings: Vec<BacktestFinding>, layers: &[Layer<'_>]) -> Vec<Finding> {
    let mut out: Vec<Finding> = findings
        .into_iter()
        .map(|found| {
            let (file, path) = locate(&found, layers);
            Finding::new(
                found.code,
                found.severity,
                path,
                found.message,
                file.as_deref(),
            )
            .with("file", "backtest.toml")
        })
        .collect();
    out.sort_by_cached_key(|finding| {
        (
            finding.file_path.clone(),
            position(&finding.field_path),
            finding.code.clone(),
        )
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(text: &str) -> opentide_schema::tree::NodeRef {
        opentide_schema::configuration::toml::parse(text).unwrap()
    }

    fn at(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|part| (*part).to_owned()).collect()
    }

    #[test]
    fn a_position_orders_the_budget_then_overrides_then_exceptions_by_entry_number() {
        let mut paths = vec![
            at(&["exceptions", "0", "daily_mean"]),
            at(&["overrides", "10", "conditions"]),
            at(&["overrides", "9", "conditions"]),
            at(&["budget", "daily_mean"]),
            at(&["exceptions", "0", "tenants", "1"]),
            at(&["elsewhere"]),
            at(&["elsewhere", "0", "x"]),
        ];
        paths.sort_by_key(|path| position(path));
        assert_eq!(
            paths,
            [
                at(&["budget", "daily_mean"]),
                at(&["overrides", "9", "conditions"]),
                at(&["overrides", "10", "conditions"]),
                at(&["exceptions", "0", "daily_mean"]),
                at(&["exceptions", "0", "tenants", "1"]),
                at(&["elsewhere"]),
                at(&["elsewhere", "0", "x"]),
            ]
        );
    }

    /// A path of another table, however long, is placed last, whole; the two
    /// tables that hold entries are told apart by their names.
    #[test]
    fn a_path_in_no_known_table_is_placed_last_whole() {
        assert_eq!(
            position(&at(&["elsewhere", "0", "x"])),
            (3, 0, at(&["elsewhere", "0", "x"]))
        );
        assert_eq!(position(&at(&["overrides", "2", "x"])), (1, 2, at(&["x"])));
        assert_eq!(position(&at(&["exceptions", "2", "x"])), (2, 2, at(&["x"])));
        assert_eq!(position(&at(&["exceptions", "n"])), (2, u64::MAX, vec![]));
    }

    fn finding(entry: Option<(Array, &str)>, path: &[&str]) -> BacktestFinding {
        BacktestFinding {
            code: "backtest_unknown_selector",
            severity: Severity::Error,
            message: String::new(),
            entry: entry.map(|(array, name)| (array, name.to_owned())),
            path: at(path),
        }
    }

    #[test]
    fn an_entry_is_placed_in_the_last_layer_that_has_its_name_and_at_its_index_there() {
        let first = parse("[[overrides]]\nname = \"a\"\n[[overrides]]\nname = \"b\"\n");
        let second = parse("[[overrides]]\nname = \"b\"\n");
        let layers = [
            Layer {
                file: "first.toml",
                node: first.node(),
            },
            Layer {
                file: "second.toml",
                node: second.node(),
            },
        ];
        let found = placed(
            vec![
                finding(
                    Some((Array::Overrides, "b")),
                    &["conditions", "severity", "0"],
                ),
                finding(Some((Array::Overrides, "a")), &["conditions"]),
                finding(Some((Array::Overrides, "gone")), &["x"]),
            ],
            &layers,
        );
        let got: Vec<(Option<&str>, Vec<String>)> = found
            .iter()
            .map(|f| (f.file_path.as_deref(), f.field_path.clone()))
            .collect();
        assert_eq!(
            got,
            [
                (None, at(&["x"])),
                (Some("first.toml"), at(&["overrides", "0", "conditions"])),
                (
                    Some("second.toml"),
                    at(&["overrides", "0", "conditions", "severity", "0"])
                ),
            ]
        );
    }

    #[test]
    fn a_budget_finding_is_in_the_last_layer_with_a_budget_table() {
        let first = parse("[budget]\ndaily_mean = 1\n");
        let second = parse("[backtest]\nwindow = \"7d\"\n");
        let layers = [
            Layer {
                file: "first.toml",
                node: first.node(),
            },
            Layer {
                file: "second.toml",
                node: second.node(),
            },
        ];
        let found = placed(vec![finding(None, &["daily_mean"])], &layers);
        assert_eq!(found[0].file_path.as_deref(), Some("first.toml"));
        assert_eq!(found[0].field_path, at(&["budget", "daily_mean"]));
        assert_eq!(found[0].context["file"], "backtest.toml");
    }
}
