//! `name_unused`: a `let` that nothing reads (specifications,
//! `lints/pages/name_unused.toml`).
//!
//! A name is read by any later mention of it in its own scope that does not
//! define something: a column of the same name counts as a read, so the lint
//! is silent where it cannot tell the two apart. A comment and a string are
//! no mention.
//!
//! Proved: the search among the reads (`within`). It claims nothing about rows
//! (RFC 0048, section 6.2, "Not proved").

use foldhash::HashMap;
use opentide_core::{ByteSpan, Diagnostic, LineIndex, codes};
use opentide_parse::ast::AstNode;
use rowan::NodeOrToken;
use vstd::prelude::*;

use crate::ast;
use crate::shape::defines;
use crate::syntax::{Lang, SyntaxKind as K, SyntaxNode, SyntaxToken, name_of, name_text};
use crate::syntax_util::{span, token_span};

/// Adds a note for each `let` of a clean tree whose name no later statement
/// of its scope reads; `nodes` are the tree's, in order.
// unproved(pending #5382)
pub(crate) fn check(nodes: &[SyntaxNode], lines: &LineIndex<'_>, out: &mut Vec<Diagnostic>) {
    let lets: Vec<(ast::LetStatement, SyntaxToken)> = nodes
        .iter()
        .filter(|node| node.kind() == K::LET_STATEMENT)
        .filter_map(|node| {
            let statement = ast::LetStatement::cast(node.clone())?;
            let name = statement.name()?;
            Some((statement, name))
        })
        .collect();
    if lets.is_empty() {
        return;
    }
    let reads = Reads::of(nodes, &lets);
    for (statement, name) in &lets {
        let node = statement.syntax();
        let Some(scope) = node.parent() else {
            continue;
        };
        let after = ByteSpan::new(span(node).end, span(&scope).end);
        // Definitions with no query after them are a library, not a rule.
        let is_top = scope.kind() == K::SOURCE_FILE;
        if is_top && !reads.queries.iter().any(|start| *start >= after.start) {
            continue;
        }
        // `union *`, `union Up*` and `search` read every view in scope.
        if is_view(statement) && within(&reads.patterns, after) {
            continue;
        }
        let shown = name_text(name);
        if reads
            .names
            .get(shown)
            .is_some_and(|places| within(places, after))
        {
            continue;
        }
        let at = token_span(name);
        out.push(Diagnostic::information(
            codes::NAME_UNUSED,
            format!("`{shown}` is defined, and nothing reads it: is a line missing that used it?"),
            lines.range(at),
        ));
    }
}

/// Where a query names things: byte offsets, in order.
#[derive(Default)]
struct Reads {
    /// Each name a `let` defines, and where it is read.
    names: HashMap<String, Vec<usize>>,
    /// Each source that may read a view without naming it.
    patterns: Vec<usize>,
    /// Each query statement.
    queries: Vec<usize>,
}

impl Reads {
    // unproved(pending #5382)
    fn of(nodes: &[SyntaxNode], lets: &[(ast::LetStatement, SyntaxToken)]) -> Self {
        let mut reads = Self::default();
        for (_, name) in lets {
            reads.names.insert(name_text(name).to_owned(), Vec::new());
        }
        for node in nodes {
            match node.kind() {
                // Their own names define; what they hold is in nodes of its own.
                K::LET_STATEMENT | K::PARAMETER | K::NAMED_ARGUMENT => continue,
                K::NAME_REF if defines(node) => continue,
                K::QUERY => reads.queries.push(span(node).start),
                K::TABLE_PATTERN | K::SEARCH_SOURCE | K::FIND_OPERATOR => {
                    reads.patterns.push(span(node).start);
                }
                _ => {}
            }
            // The green tree's children, with no cursor for each (ADR 0014).
            let mut at = usize::from(node.text_range().start());
            for child in node.green().children() {
                if let NodeOrToken::Token(token) = child {
                    let kind = <Lang as rowan::Language>::kind_from_raw(token.kind());
                    let names = matches!(kind, K::IDENT | K::QUOTED_IDENT)
                        || kind == K::STRING && node.kind() == K::TABLE_REF;
                    if names && let Some(places) = reads.names.get_mut(name_of(kind, token.text()))
                    {
                        places.push(at);
                    }
                }
                at += usize::from(child.text_len());
            }
        }
        // A node's own tokens come before its children's here, and after some
        // of them in the text.
        for places in reads.names.values_mut() {
            places.sort_unstable();
        }
        reads
    }
}

/// Whether one of `places`, in order, is in `range`.
fn within(places: &[usize], range: ByteSpan) -> bool {
    any_between(places, range.start, range.end)
}

/// Whether one of `places`, in order, is at or after `start` and before `end`.
#[verus_spec(found =>
    requires
        forall|i: int, j: int| 0 <= i <= j < places@.len() ==> places@[i] <= places@[j],
    ensures
        found == exists|i: int| 0 <= i < places@.len() && start <= #[trigger] places@[i] < end,
)]
fn any_between(places: &[usize], start: usize, end: usize) -> bool {
    let (mut lo, mut hi) = (0, places.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= hi <= places@.len(),
            forall|i: int, j: int| 0 <= i <= j < places@.len() ==> places@[i] <= places@[j],
            forall|i: int| 0 <= i < lo ==> #[trigger] places@[i] < start,
            forall|i: int| hi <= i < places@.len() ==> start <= #[trigger] places@[i],
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if places[mid] < start {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo < places.len() && places[lo] < end
}

/// Whether `statement` defines a view (`let V = view () { ... }`), which a
/// wildcard reads.
// unproved(no-decision): the tree says whether the word `view` is there
fn is_view(statement: &ast::LetStatement) -> bool {
    statement
        .syntax()
        .children()
        .find_map(ast::FunctionDefinition::cast)
        .is_some_and(|function| function.view().is_some())
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, analyze};
    use opentide_core::{Severity, codes};

    /// The names reported in `source`, each as the text its range covers.
    fn unused(source: &str) -> Vec<String> {
        analyze(source, Dialect::Sentinel)
            .diagnostics
            .into_iter()
            .filter(|found| found.code == codes::NAME_UNUSED)
            .map(|found| {
                assert_eq!(found.severity, Severity::Information);
                let range = found.range;
                assert_eq!(range.start.line, range.end.line);
                let line = source.lines().nth(range.start.line as usize).unwrap();
                line.chars()
                    .skip(range.start.character as usize)
                    .take((range.end.character - range.start.character) as usize)
                    .collect()
            })
            .collect()
    }

    #[test]
    fn the_pages_examples_find_and_accept() {
        assert_eq!(
            unused(
                "let threshold = 2;\nUploads\n| summarize Seen = count() by File\n// | where Seen > threshold\n"
            ),
            ["threshold"]
        );
        assert!(
            unused(
                "let threshold = 2;\nUploads\n| summarize Seen = count() by File\n| where Seen > threshold\n"
            )
            .is_empty()
        );
    }

    #[test]
    fn the_message_asks_about_the_name() {
        let found = analyze("let ['a b'] = 2;\nT | take 1", Dialect::Sentinel);
        let found: Vec<_> = found
            .diagnostics
            .iter()
            .filter(|found| found.code == codes::NAME_UNUSED)
            .collect();
        assert_eq!(found.len(), 1);
        assert_eq!(
            found[0].message,
            "`a b` is defined, and nothing reads it: is a line missing that used it?"
        );
        assert_eq!(found[0].range.start.character, 4);
        assert_eq!(found[0].range.end.character, 11);
    }

    #[test]
    fn every_way_to_read_a_name_counts() {
        for source in [
            // A scalar, a list, a table, a function.
            "let x = 1; T | where a > x",
            "let x = dynamic([1]); T | where a in (x)",
            "let x = T | take 1; x | take 1",
            "let x = (n: int) { n }; T | extend b = x(1)",
            "let x = (n: int) { T | take n }; x(1) | take 1",
            // One side of a join, a leg of a union, a subquery, a scope's table.
            "let x = T | take 1; T | join kind=inner x on a",
            "let x = T | take 1; union x, T",
            "let x = T | take 1; T | where a in ((x | project a))",
            "let x = T | take 1; T | where a == toscalar(x | take 1)",
            // The other spelling of the name, both ways.
            "let x = 1; T | where a > ['x']",
            "let x = T | take 1; ['x'] | take 1",
            "let x = T | take 1; [\"x\"] | take 1",
            "let ['x'] = 1; T | where a > x",
            "let x = T | take 1; ['x'] | take 1",
            // By another definition, a function's body and a parameter's default.
            "let x = 1; let y = x; T | where a > y",
            "let x = 1; let f = () { x }; T | where a > f()",
            // A named argument's value.
            "let x = 1; T | extend b = iff(a > x, 1, 0)",
            // What an operator defines from it.
            "let x = 1; T | extend x = x",
        ] {
            assert!(unused(source).is_empty(), "{source}");
        }
    }

    #[test]
    fn a_definition_a_string_and_a_comment_are_no_read() {
        for source in [
            "let x = 1; T | extend x = 2",
            "let x = 1; T | summarize x = count()",
            "let x = 1; T | project-rename x = a",
            "let x = 1; T | extend (x, y) = f(a)",
            "let x = 1; T | where a == 'x'",
            "let x = 1; T | where a == 1 // x",
            // Another letter case is another name.
            "let x = 1; T | where a == X",
            // A parameter of the same name, and a named argument.
            "let x = 1; let f = (x: int) { 2 }; T | extend a = f(2)",
            "let x = 1; T | extend a = f(x=2)",
        ] {
            assert_eq!(unused(source), ["x"], "{source}");
        }
    }

    #[test]
    fn only_a_later_statement_reads() {
        // Its own value, and the statement before it.
        assert_eq!(unused("let x = x + 1; T | take 1"), ["x"]);
        assert_eq!(
            unused("let y = x; let x = 1; T | where a > y"),
            ["x"],
            "the read comes first"
        );
        assert_eq!(unused("let x = 1; let y = 2; T | take 1"), ["x", "y"]);
    }

    #[test]
    fn a_name_of_a_functions_body_is_read_in_that_body() {
        let used = "let f = () { let n = 1; T | take n }; f() | take 1";
        assert!(unused(used).is_empty());
        // `n` after the body is another name.
        let outside = "let f = () { let n = 1; T | take 1 }; f() | where a > n";
        assert_eq!(unused(outside), ["n"]);
        // A body needs no query statement of its own.
        assert_eq!(
            unused("let f = () { let n = 1; 2 }; T | where a > f()"),
            ["n"]
        );
    }

    #[test]
    fn a_wildcard_reads_a_view_and_no_other_name() {
        assert!(unused("let Up1 = view () { T }; union Up*").is_empty());
        assert!(unused("let Up1 = view () { T }; search 'x'").is_empty());
        assert!(unused("let Up1 = view () { T }; T | where a > 1 | find 'x'").is_empty());
        assert_eq!(unused("let Up1 = view () { T }; T | take 1"), ["Up1"]);
        assert_eq!(unused("let Up1 = () { T }; union Up*"), ["Up1"]);
        // The wildcard comes before the view.
        assert_eq!(
            unused("let a = union Up*; let Up1 = view () { T }; a | take 1"),
            ["Up1"]
        );
    }

    #[test]
    fn a_query_that_cannot_be_judged_has_no_finding() {
        // A syntax error: the line that reads the name may be the broken one.
        assert!(unused("let x = 1; T | where a >").is_empty());
        // Definitions alone.
        assert!(unused("let x = 1; let y = 2;").is_empty());
        assert!(unused("T | take 1").is_empty());
        // A query before the definition does not make it a rule's.
        assert!(unused("T | take 1; let x = 1;").is_empty());
    }

    #[test]
    fn a_place_is_within_a_range_from_its_start_to_before_its_end() {
        use super::within;
        use opentide_core::ByteSpan;
        let places = [3, 8];
        assert!(within(&places, ByteSpan::new(3, 4)));
        assert!(within(&places, ByteSpan::new(4, 9)));
        assert!(!within(&places, ByteSpan::new(4, 8)));
        assert!(!within(&places, ByteSpan::new(9, 20)));
        assert!(!within(&[], ByteSpan::new(0, 20)));
    }
}
