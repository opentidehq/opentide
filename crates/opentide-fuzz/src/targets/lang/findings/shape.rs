//! A tree with no syntax error has the shape its `.ungram` gives, node by node, and the
//! typed AST reads it: every accessor returns what the grammar declares for it, a child of
//! its node, in order, and together they account for every child. The language's own tests
//! hold this of the corpus; here it is held of any text.

use opentide_parse::Grammar;
use opentide_parse::conformance::{NodeRule, Visits, check};
use opentide_parse::rowan::{Language, SyntaxNode};

/// The longest text it is held on: each node is offered to each typed node of the grammar.
pub const MAX_INPUT: usize = 16 * 1024;

/// What `root`, a tree with no syntax error, has that its grammar does not, if anything.
pub fn fault<L: Language>(
    root: &SyntaxNode<L>,
    rules: &[NodeRule],
    grammar: Grammar,
    exercise: fn(&SyntaxNode<L>, Grammar) -> Visits,
) -> Option<String> {
    if let Some(mismatch) = check(root, rules, grammar).first() {
        return Some(format!(
            "a tree with no syntax error does not conform: {mismatch}"
        ));
    }
    let problems = exercise(root, grammar).problems;
    problems
        .first()
        .map(|problem| format!("an accessor disagrees with the grammar: {problem}"))
}

/// [`fault`] of a Sigma file.
pub fn sigma(text: &str) -> Option<String> {
    let (root, errors) = opentide_sigma::debug_syntax(text);
    if errors > 0 {
        return None;
    }
    use opentide_sigma::ast;
    fault(
        &root,
        ast::RULES,
        opentide_sigma::debug_grammar(),
        ast::exercise,
    )
}

/// [`fault`] of an S1QL text, as a rule body and as a hunt.
pub fn s1ql(text: &str) -> Option<String> {
    use opentide_s1ql::ast;
    [false, true].into_iter().find_map(|hunt| {
        let (root, errors) = opentide_s1ql::debug_syntax_as(text, hunt);
        if errors > 0 {
            return None;
        }
        fault(
            &root,
            ast::RULES,
            opentide_s1ql::debug_grammar(),
            ast::exercise,
        )
        .map(|why| format!("{why} (hunt: {hunt})"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tree with no error passes, and one with an error is not held.
    #[test]
    fn a_tree_with_no_error_conforms() {
        assert_eq!(s1ql("a = 1 and b in ('x', -2)"), None);
        assert_eq!(s1ql("a = 1 | group n = count() by b | sort -n"), None);
        assert_eq!(s1ql("a = (1"), None);
        // The parsers took these with no error when the grammars did not have them.
        assert_eq!(s1ql("| compare a, b"), None);
        assert_eq!(sigma("a: &x 1\nb: !!str *x\n"), None);
        assert_eq!(sigma("detection:\n  s:\n    a: b\n  condition: s\n"), None);
        assert_eq!(sigma("a: [b\n"), None);
    }

    /// Both halves fail: the tree of a broken text, and an accessor that finds a problem.
    #[test]
    fn each_half_fails_on_a_tree_that_breaks_it() {
        use opentide_s1ql::ast;
        let grammar = opentide_s1ql::debug_grammar();
        let (broken, errors) = opentide_s1ql::debug_syntax("a = (1");
        assert!(errors > 0);
        let why = fault(&broken, ast::RULES, grammar, ast::exercise).expect("a mismatch");
        assert!(why.contains("does not conform"), "{why}");
        let (whole, _) = opentide_s1ql::debug_syntax("a = 1");
        let why = fault(&whole, ast::RULES, grammar, |_, _| Visits {
            problems: vec!["wrong".to_owned()],
            ..Visits::default()
        })
        .expect("a problem");
        assert!(why.ends_with("disagrees with the grammar: wrong"), "{why}");
    }

    /// The saved seeds hold a node of every kind of S1QL's grammar and of Sigma's, so
    /// the replay reads every accessor.
    #[test]
    fn the_seeds_have_every_node_kind() {
        let mut s1ql = Visits::default();
        let mut sigma = Visits::default();
        for (target, visits) in [("s1ql", &mut s1ql), ("sigma", &mut sigma)] {
            for input in crate::saved::inputs(target, None, &[]) {
                let bytes = input.bytes.get(super::super::super::SETTING_BYTES..);
                let Ok(text) = std::str::from_utf8(bytes.unwrap_or_default()) else {
                    continue;
                };
                if text.len() > MAX_INPUT {
                    continue;
                }
                if target == "sigma" {
                    let (root, errors) = opentide_sigma::debug_syntax(text);
                    if errors == 0 {
                        let grammar = opentide_sigma::debug_grammar();
                        visits.merge(opentide_sigma::ast::exercise(&root, grammar));
                    }
                    continue;
                }
                for hunt in [false, true] {
                    let (root, errors) = opentide_s1ql::debug_syntax_as(text, hunt);
                    if errors == 0 {
                        let grammar = opentide_s1ql::debug_grammar();
                        visits.merge(opentide_s1ql::ast::exercise(&root, grammar));
                    }
                }
            }
        }
        opentide_parse::conformance::assert_accessors(&s1ql, opentide_s1ql::ast::RULES, &[]);
        opentide_parse::conformance::assert_accessors(&sigma, opentide_sigma::ast::RULES, &[]);
    }
}
