//! The parse as the corpus gate of `opentide-analysis` reads it (#3604): each
//! grammar's `debug_kinds`, `debug_error_kinds` and node kinds, held to each
//! other on every input.
//!
//! The gate (`crates/opentide-analysis/tests/corpus_gate.rs`) decides from these
//! whether a corpus fixture parses and in which production an invalid one fails;
//! nothing else reads them, so the target's other checks would pass an answer of
//! nothing. What the replay holds, for SPL, ES|QL, EQL, Kibana KQL and Exabeam:
//!
//! - `nodes`: the node kinds the grammar declares leave its error node out.
//! - `root`: the kinds of a parse are not empty, and the first is the root, a kind
//!   the grammar declares as a node (`debug_node_kinds`, `production_names`).
//! - `errors`: the parse says it has an error exactly when it lists one.
//! - `parses`: ES|QL's `parses`, the parse alone, says so exactly when the parse has
//!   no error.
//! - `within`: each error was recorded in nodes, root first, each a node kind the
//!   grammar declares or its error node.
//! - `cover`: ES|QL's kinds name every node of the root and of its query (the
//!   commands), and a comment, as the lossless tree has them: the walk does not
//!   stop at the root.
//! - `tree`: Kibana KQL's `debug_parse` prints the tree of the whole text, root
//!   first.
//!
//! KQL's gate reads another interface (`inspect::tree_kinds`) and is not held here.

use std::collections::BTreeSet;

use opentide_analysis::LanguageId;

use crate::known;

/// One parse as the gate reads it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Read {
    /// The kinds the grammar declares as nodes, its error node left out.
    pub nodes: BTreeSet<String>,
    /// The name of the grammar's error node, which an error may be recorded in.
    pub error: &'static str,
    /// Whether the parse has an error, and the kinds of its tree in preorder.
    pub kinds: (bool, Vec<String>),
    /// For each error, the nodes it was recorded in, root first.
    pub within: Vec<Vec<String>>,
    /// The fewest kinds a parse has: for ES|QL, the root, each node the root
    /// holds and each node its `QUERY` holds, and the comments among them
    /// (none for the other languages).
    pub at_least: usize,
    /// What ES|QL's `parses` answers (not read for the other languages).
    pub parses: Option<bool>,
    /// Kibana KQL's tree as text (`debug_parse`), for the languages that print one.
    pub tree: Option<String>,
}

fn owned<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    names.into_iter().map(str::to_owned).collect()
}

/// The fewest kinds the ES|QL parse of `text` has: the root, each node (and
/// comment) the root holds, and each node (and comment) a `QUERY` among them
/// holds. Read off the lossless tree, so a walk that stops at the root, or at
/// the first level, gives fewer.
fn esql_cover(text: &str) -> usize {
    use opentide_esql::SyntaxKind;
    let held = |node: &opentide_esql::SyntaxNode| {
        node.children_with_tokens()
            .filter(|e| {
                e.as_node()
                    .is_some_and(|n| n.kind() != SyntaxKind::NAMED_PARAMETERS)
                    || e.as_token()
                        .is_some_and(|t| t.kind() == SyntaxKind::COMMENT)
            })
            .count()
    };
    let root = opentide_esql::syntax_tree(text);
    let queries: usize = root
        .children()
        .filter(|n| n.kind() == SyntaxKind::QUERY)
        .map(|query| held(&query))
        .sum();
    1 + held(&root) + queries
}

/// The gate's reading of `text` in `language`; `None` for a language not held here.
#[must_use]
pub fn read(language: LanguageId, text: &str) -> Option<Read> {
    Some(match language {
        LanguageId::Kuery => Read {
            nodes: opentide_kuery::debug_node_kinds().into_iter().collect(),
            error: "Error",
            kinds: opentide_kuery::debug_kinds(text),
            within: opentide_kuery::debug_error_kinds(text),
            at_least: 0,
            parses: None,
            tree: Some(opentide_kuery::debug_parse(text)),
        },
        LanguageId::Eql => Read {
            nodes: opentide_eql::debug_node_kinds().into_iter().collect(),
            error: "ERROR",
            kinds: opentide_eql::debug_kinds(text),
            within: opentide_eql::debug_error_kinds(text),
            at_least: 0,
            parses: None,
            tree: None,
        },
        LanguageId::Spl => Read {
            nodes: opentide_spl::debug_node_kinds().into_iter().collect(),
            error: "ERROR",
            kinds: opentide_spl::debug_kinds(text),
            within: opentide_spl::debug_error_kinds(text),
            at_least: 0,
            parses: None,
            tree: None,
        },
        LanguageId::Exabeam => Read {
            nodes: opentide_exabeam::debug_node_kinds().into_iter().collect(),
            error: "Error",
            kinds: opentide_exabeam::debug_kinds(text),
            within: opentide_exabeam::debug_error_kinds(text),
            at_least: 0,
            parses: None,
            tree: None,
        },
        LanguageId::Esql => {
            let (error, kinds) = opentide_esql::debug_kinds(text);
            Read {
                nodes: opentide_esql::production_names()
                    .into_iter()
                    .map(str::to_owned)
                    .collect(),
                error: "ERROR",
                kinds: (error, owned(kinds)),
                within: opentide_esql::debug_error_kinds(text)
                    .into_iter()
                    .map(owned)
                    .collect(),
                at_least: esql_cover(text),
                parses: Some(opentide_esql::parses(text)),
                tree: None,
            }
        }
        _ => return None,
    })
}

/// What the reading of `text` says wrong, if it does (the module's header).
#[must_use]
pub fn fault(text: &str, read: &Read) -> Option<String> {
    if read.nodes.contains(read.error) {
        return Some(format!(
            "nodes: the declared node kinds hold the error node `{}`",
            read.error
        ));
    }
    let (has_error, kinds) = &read.kinds;
    let Some(root) = kinds.first() else {
        return Some("root: the parse has no kinds".to_owned());
    };
    if !read.nodes.contains(root) {
        return Some(format!(
            "root: the root `{root}` is no node kind the grammar declares"
        ));
    }
    if kinds.len() < read.at_least {
        return Some(format!(
            "cover: the parse has {} kinds, and its tree holds at least {}",
            kinds.len(),
            read.at_least
        ));
    }
    if *has_error == read.within.is_empty() {
        return Some(format!(
            "errors: the parse says {} error and lists {}",
            if *has_error { "it has an" } else { "it has no" },
            read.within.len()
        ));
    }
    if read.parses == Some(*has_error) {
        return Some(format!(
            "parses: `parses` says {has_error}, and the parse has {} error",
            if *has_error { "an" } else { "no" },
        ));
    }
    let node = |name: &String| read.nodes.contains(name) || name == read.error;
    for (at, within) in read.within.iter().enumerate() {
        if within.first() != Some(root) {
            return Some(format!(
                "within: error {at} was recorded in {within:?}, not under the root `{root}`"
            ));
        }
        if let Some(other) = within.iter().find(|name| !node(name)) {
            return Some(format!(
                "within: error {at} was recorded in `{other}`, no node kind"
            ));
        }
    }
    if let Some(tree) = &read.tree {
        let first = format!("{root}@0..{}", text.len());
        if tree.lines().next() != Some(first.as_str()) {
            return Some(format!(
                "tree: the printed tree does not start with `{first}`: `{}`",
                tree.lines().next().unwrap_or_default().escape_debug()
            ));
        }
    }
    None
}

/// The checks of the module's header on `text`.
pub fn exercise(language: LanguageId, text: &str) {
    if let Some(read) = read(language, text)
        && let Some(fault) = fault(text, &read)
    {
        known::fail(
            "gate",
            &format!("gate: {language:?}: {fault}: `{}`", text.escape_debug()),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LANGUAGES: [(LanguageId, &str, &str); 5] = [
        (LanguageId::Kuery, "a: b and c: d", "a: (b"),
        (
            LanguageId::Eql,
            "process where a == 1",
            "process where (a ==",
        ),
        (
            LanguageId::Spl,
            "index=a | stats count by b",
            "index=a | eval x=(",
        ),
        (LanguageId::Exabeam, "a:b AND c:d", "a:(b"),
        (LanguageId::Esql, "FROM a | WHERE b > 1", "FROM a | WHERE ("),
    ];

    /// The gate's reading of queries, of broken ones and of no text passes.
    #[test]
    fn the_reading_of_every_language_holds() {
        for (language, good, broken) in LANGUAGES {
            for text in [good, broken, "", "é 😀 \"x ( [\r\n"] {
                let read = read(language, text).expect("held");
                assert_eq!(fault(text, &read), None, "{language:?} {text:?}: {read:?}");
            }
            let read = read(language, broken).expect("held");
            assert!(read.kinds.0, "{language:?}: {broken:?} has an error");
            assert!(!read.within.is_empty(), "{language:?}");
        }
        assert_eq!(read(LanguageId::Kql, "T"), None);
        // ES|QL's cover counts the commands of the query: a root and a query alone is two.
        let esql = read(LanguageId::Esql, "FROM a | WHERE b > 1 // c").expect("held");
        assert!(esql.at_least >= 4, "{esql:?}");
        assert!(esql.kinds.1.len() >= esql.at_least, "{esql:?}");
    }

    /// Each check fails on a reading that breaks it, one case each.
    #[test]
    fn each_check_fails_on_a_reading_that_breaks_it() {
        for (language, good, broken) in LANGUAGES {
            let base = read(language, broken).expect("held");
            let says = |change: &dyn Fn(&mut Read), text: &str| {
                let mut read = base.clone();
                change(&mut read);
                fault(text, &read).unwrap_or_default()
            };
            assert!(
                says(&|r| r.kinds.1.clear(), broken).starts_with("root:"),
                "{language:?}"
            );
            assert!(says(&|r| r.nodes.clear(), broken).starts_with("root:"));
            assert!(
                says(
                    &|r| {
                        r.nodes.insert(r.error.to_owned());
                    },
                    broken
                )
                .starts_with("nodes:")
            );
            assert!(
                says(&|r| r.at_least = r.kinds.1.len() + 1, broken).starts_with("cover:"),
                "{language:?}"
            );
            assert!(says(&|r| r.kinds.0 = false, broken).starts_with("errors:"));
            assert!(says(&|r| r.within.clear(), broken).starts_with("errors:"));
            assert!(
                says(&|r| r.within[0] = vec![String::new()], broken).starts_with("within:"),
                "{language:?}"
            );
            assert!(says(&|r| r.within[0].clear(), broken).starts_with("within:"));
            assert!(says(&|r| r.within[0].push("xyzzy".to_owned()), broken).starts_with("within:"));
            // A text that parses, said to have an error it does not list.
            let fine = read(language, good).expect("held");
            let mut wrong = fine.clone();
            wrong.kinds.0 = true;
            assert!(fault(good, &wrong).is_some_and(|f| f.starts_with("errors:")));
            assert_eq!(base.parses.is_some(), language == LanguageId::Esql);
            if base.parses.is_some() {
                assert!(says(&|r| r.parses = Some(true), broken).starts_with("parses:"));
                wrong = fine.clone();
                wrong.parses = Some(false);
                assert!(fault(good, &wrong).is_some_and(|f| f.starts_with("parses:")));
            }
            if base.tree.is_some() {
                assert!(says(&|r| r.tree = Some("xyzzy".to_owned()), broken).starts_with("tree:"));
                // The tree of another text does not span this one.
                let other = read(language, good).and_then(|r| r.tree);
                assert!(says(&|r| r.tree.clone_from(&other), broken).starts_with("tree:"));
            }
        }
    }
}
