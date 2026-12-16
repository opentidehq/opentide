//! The parse as the corpus gate of `opentide-analysis` reads it (#3604): each
//! grammar's `debug_kinds`, `debug_error_kinds` and node kinds, held to each
//! other on every input.
//!
//! The gate (`crates/opentide-analysis/tests/corpus_gate.rs`) decides from these
//! whether a corpus fixture parses and in which production an invalid one fails;
//! nothing else reads them, so the target's other checks would pass an answer of
//! nothing. What the replay holds, for SPL, ES|QL, EQL and Kibana KQL:
//!
//! - `root`: the kinds of a parse are not empty, and the first is the root, a kind
//!   the grammar declares as a node (`debug_node_kinds`, `production_names`).
//! - `errors`: the parse says it has an error exactly when it lists one.
//! - `within`: each error was recorded in nodes, root first, each a node kind the
//!   grammar declares or its error node.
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
    /// Kibana KQL's tree as text (`debug_parse`), for the languages that print one.
    pub tree: Option<String>,
}

fn owned<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    names.into_iter().map(str::to_owned).collect()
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
            tree: Some(opentide_kuery::debug_parse(text)),
        },
        LanguageId::Eql => Read {
            nodes: opentide_eql::debug_node_kinds().into_iter().collect(),
            error: "ERROR",
            kinds: opentide_eql::debug_kinds(text),
            within: opentide_eql::debug_error_kinds(text),
            tree: None,
        },
        LanguageId::Spl => Read {
            nodes: opentide_spl::debug_node_kinds().into_iter().collect(),
            error: "ERROR",
            kinds: opentide_spl::debug_kinds(text),
            within: opentide_spl::debug_error_kinds(text),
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
                tree: None,
            }
        }
        _ => return None,
    })
}

/// What the reading of `text` says wrong, if it does (the module's header).
#[must_use]
pub fn fault(text: &str, read: &Read) -> Option<String> {
    let (has_error, kinds) = &read.kinds;
    let Some(root) = kinds.first() else {
        return Some("root: the parse has no kinds".to_owned());
    };
    if !read.nodes.contains(root) {
        return Some(format!(
            "root: the root `{root}` is no node kind the grammar declares"
        ));
    }
    if *has_error == read.within.is_empty() {
        return Some(format!(
            "errors: the parse says {} error and lists {}",
            if *has_error { "it has an" } else { "it has no" },
            read.within.len()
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

    const LANGUAGES: [(LanguageId, &str, &str); 4] = [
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
            if base.tree.is_some() {
                assert!(says(&|r| r.tree = Some("xyzzy".to_owned()), broken).starts_with("tree:"));
                // The tree of another text does not span this one.
                let other = read(language, good).and_then(|r| r.tree);
                assert!(says(&|r| r.tree.clone_from(&other), broken).starts_with("tree:"));
            }
        }
    }
}
