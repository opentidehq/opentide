//! Datadog's search syntax: its source filter (issue 11i). Datadog has no classification or
//! rebasing here: the language has no function of the clock, and a rule's query is replayed as
//! written (`QueryShape::Unknown`, `NotRebasable::Unsupported` through the dispatch).
//!
//! # Source filter
//!
//! Read off the tree of the query (`opentide_datadog::debug_syntax`, the crate's one tree accessor),
//! never the text: the clauses `index:` and `source:` that stand alone in the query's top-level
//! conjunction, as written, summed (a clause of a group of `OR`s is a filter of sources only when
//! every branch is one). The rest is the rule's detection logic, which the spec leaves out of the
//! count: a rule that is correctly quiet is not `no_data`. A query that does not parse, or names no
//! source (`service:web` is a tag, `@source` an attribute), has none: `None`, "cannot say", never a
//! count over every log.

use opentide_datadog::{SyntaxKind as K, SyntaxNode, debug_syntax};

use super::SourceFilter;

/// The tree of `text`, when it parses without an error.
fn tree(text: &str) -> Option<SyntaxNode> {
    let (root, errors) = debug_syntax(text);
    (errors == 0).then_some(root)
}

/// The sources a clause or an expression of only `index:` and `source:`
/// terms names, or `None` when it is anything else. A negated clause is a
/// source filter that names none.
fn source_names(node: &SyntaxNode) -> Option<Vec<String>> {
    match node.kind() {
        K::FIELD_CLAUSE => {
            let mut parts = node.children();
            let field = parts.next()?;
            let name = field.text().to_string();
            if field.kind() != K::TAG_KEY || !matches!(name.trim(), "index" | "source") {
                return None;
            }
            let value = parts.next()?;
            let mut names = Vec::new();
            let leaves = std::iter::once(value.clone()).chain(value.descendants());
            for leaf in leaves {
                // A value that is negated (`source:(okta -aws)`) is excluded, not read.
                if leaf.ancestors().any(|a| a.kind() == K::VALUE_NOT_EXPR) {
                    continue;
                }
                match leaf.kind() {
                    K::TERM => names.push(leaf.text().to_string()),
                    K::PHRASE => names.push(leaf.text().to_string().trim_matches('"').to_owned()),
                    K::COMPARISON | K::RANGE => return None,
                    _ => {}
                }
            }
            names.retain(|name| !name.is_empty());
            (!names.is_empty()).then_some(names)
        }
        K::OR_EXPR | K::AND_EXPR => {
            let mut names = Vec::new();
            for child in node.children() {
                names.extend(source_names(&child)?);
            }
            Some(names)
        }
        K::GROUP => source_names(&node.children().next()?),
        K::NOT_EXPR => {
            // `+x` is not a negation: only `-`, `!` and `NOT` are.
            let first = node.first_token()?;
            if first.text() == "+" {
                return None;
            }
            source_names(&node.children().next()?).map(|_| Vec::new())
        }
        _ => None,
    }
}

/// The top-level expression of a parsed query.
fn expression(root: &SyntaxNode) -> Option<SyntaxNode> {
    root.children().next()
}

/// The sources of `text`, and a query that counts their events with the
/// rule's source filter alone: the `index:` and `source:` clauses of its
/// top-level conjunction, as written, cut out of the Datadog search syntax
/// tree. `None` when `text` does not parse or names none (the source cannot be
/// told: the data presence is "cannot say", never `0`).
#[must_use]
pub(super) fn source_filter(text: &str) -> Option<SourceFilter> {
    let root = tree(text)?;
    let top = expression(&root)?;
    let clauses: Vec<SyntaxNode> = if top.kind() == K::AND_EXPR {
        top.children().collect()
    } else {
        vec![top]
    };
    let mut sources: Vec<String> = Vec::new();
    let mut kept: Vec<String> = Vec::new();
    for clause in &clauses {
        if let Some(names) = source_names(clause) {
            for name in names {
                if !sources.contains(&name) {
                    sources.push(name);
                }
            }
            kept.push(clause.text().to_string().trim().to_owned());
        }
    }
    (!sources.is_empty()).then(|| SourceFilter::new(sources, kept.join(" ")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_sources_are_cut_out_of_the_tree_as_written() {
        let cases: [(&str, &[&str], &str); 11] = [
            ("source:okta", &["okta"], "source:okta"),
            (
                "source:okta @evt.name:\"user.login\" status:error",
                &["okta"],
                "source:okta",
            ),
            (
                "index:main source:(okta OR aws) status:error",
                &["main", "okta", "aws"],
                "index:main source:(okta OR aws)",
            ),
            (
                "(index:a OR index:b) status:error",
                &["a", "b"],
                "(index:a OR index:b)",
            ),
            (
                "index:main OR index:audit",
                &["main", "audit"],
                "index:main OR index:audit",
            ),
            (
                "source:\"my app\" status:error",
                &["my app"],
                "source:\"my app\"",
            ),
            ("index:a -source:b status:x", &["a"], "index:a -source:b"),
            ("source:a index:a", &["a"], "source:a index:a"),
            ("source:web* status:error", &["web*"], "source:web*"),
            // A negated value is not a source it reads.
            ("source:(okta -aws)", &["okta"], "source:(okta -aws)"),
            (
                "source:(okta AND NOT aws)",
                &["okta"],
                "source:(okta AND NOT aws)",
            ),
        ];
        for (text, sources, count_query) in cases {
            assert_eq!(
                source_filter(text),
                Some(SourceFilter::new(sources.iter().copied(), count_query)),
                "{text}"
            );
        }
    }

    #[test]
    fn a_query_whose_source_cannot_be_told_has_no_source_filter() {
        for text in [
            "",
            "status:error",
            "service:web @evt.name:login",
            // The attribute is `@source`, not `source`.
            "@source:okta",
            // An `OR` with a term that is not a source.
            "source:okta OR status:error",
            // A negation alone.
            "-source:okta status:error",
            // A range.
            "source:>5",
            // Every value negated: no source is named.
            "source:(-aws)",
            // Does not parse: never guessed at.
            "source:(okta",
            "source:okta AND (",
        ] {
            assert_eq!(source_filter(text), None, "{text:?}");
        }
    }
}
