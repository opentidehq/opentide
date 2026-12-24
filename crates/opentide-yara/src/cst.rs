//! What the editor reads from `yara-x-parser`'s CST: its tokens, which the
//! highlight colours (`highlight.rs`), folding and parenthesis pairs (#1225).
//!
//! The CST is lossless (whitespace and comments are tokens) and recovers from
//! errors, so every function here accepts any text. Verdicts do not come from
//! here: they are the AST's (`lib.rs`).
//!
//! An editor asks for highlighting, folding and diagnostics (which read the
//! parenthesis pairs) of one buffer in a row, so the last parse is kept per
//! thread ([`parsed`]): the same text is parsed once.

use std::cell::RefCell;
use std::rc::Rc;

use yara_x_parser::cst::{CST, Immutable, NodeOrToken, SyntaxKind, Token};

/// The last text parsed on this thread and its tree.
struct Memo {
    source: Box<str>,
    cst: Rc<CST>,
    /// The tree's tokens ([`leaves`]), collected on first use: the
    /// parentheses, the highlighting and the end of the signature read them,
    /// and each collected them again (ADR 0014, rule 5).
    leaves: Rc<std::cell::OnceCell<Rc<[Tok]>>>,
}

thread_local! {
    static LAST: RefCell<Option<Memo>> = const { RefCell::new(None) };
    #[cfg(test)]
    static PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    #[cfg(test)]
    static LEAF_WALKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The tokens of `source`'s tree, in source order, trivia included: the
/// memo's ([`parsed`]).
pub(crate) fn parsed_leaves(source: &str) -> Rc<[Tok]> {
    let cst = parsed(source);
    let cell = LAST.with_borrow(|last| {
        last.as_ref()
            .filter(|m| &*m.source == source)
            .map(|m| Rc::clone(&m.leaves))
    });
    match cell {
        Some(cell) => Rc::clone(cell.get_or_init(|| leaves(&cst).into())),
        None => leaves(&cst).into(),
    }
}

/// The CST of `source`: the last one parsed on this thread when the text is
/// the same, else a new parse, which replaces it. One text is kept: its
/// tree, and once read its tokens ([`parsed_leaves`]) with the nodes above
/// them, a few times the size of the last buffer, freed when the next text
/// replaces it.
pub(crate) fn parsed(source: &str) -> Rc<CST> {
    if let Some(cst) = LAST.with_borrow(|last| {
        last.as_ref()
            .filter(|m| &*m.source == source)
            .map(|m| Rc::clone(&m.cst))
    }) {
        return cst;
    }
    #[cfg(test)]
    PARSES.set(PARSES.get() + 1);
    let cst = Rc::new(CST::from(source));
    LAST.set(Some(Memo {
        source: source.into(),
        cst: Rc::clone(&cst),
        leaves: Rc::default(),
    }));
    cst
}

pub(crate) type Tok = Token<Immutable>;
pub(crate) type Elem = NodeOrToken<Immutable>;

/// Every token of the tree, in source order, trivia included.
pub(crate) fn leaves(cst: &CST) -> Vec<Tok> {
    #[cfg(test)]
    LEAF_WALKS.set(LEAF_WALKS.get() + 1);
    let mut out = Vec::new();
    let mut stack = vec![cst.root().children_with_tokens()];
    while let Some(top) = stack.last_mut() {
        match top.next() {
            Some(Elem::Token(t)) => out.push(t),
            Some(Elem::Node(n)) => stack.push(n.children_with_tokens()),
            None => {
                stack.pop();
            }
        }
    }
    out
}

/// The end of the last token of `source` that is not a blank or a comment:
/// where a signature that stops too early stops.
pub(crate) fn significant_end(source: &str) -> usize {
    parsed_leaves(source)
        .iter()
        .rev()
        .find(|t| !is_trivia(t.kind()))
        .map_or(0, |t| t.span().end())
}

pub(crate) fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::WHITESPACE | SyntaxKind::NEWLINE | SyntaxKind::COMMENT
    )
}

/// The sibling after `elem`, past trivia.
pub(crate) fn next_significant(elem: &Elem) -> Option<Elem> {
    let mut next = elem.next_sibling_or_token();
    while let Some(e) = next {
        if !is_trivia(e.kind()) {
            return Some(e);
        }
        next = e.next_sibling_or_token();
    }
    None
}

/// The sibling before `elem`, past trivia.
pub(crate) fn prev_significant(elem: &Elem) -> Option<Elem> {
    let mut prev = elem.prev_sibling_or_token();
    while let Some(e) = prev {
        if !is_trivia(e.kind()) {
            return Some(e);
        }
        prev = e.prev_sibling_or_token();
    }
    None
}

/// Every `(`..`)` pair of the CST, as the byte offsets of the two
/// parentheses. They are its tokens, so a parenthesis inside a string, a
/// regexp or a comment is none; pairs are matched in order.
pub(crate) fn paren_pairs(source: &str) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    let mut open = Vec::new();
    for t in parsed_leaves(source).iter() {
        match t.kind() {
            SyntaxKind::L_PAREN => open.push(t.span().start()),
            SyntaxKind::R_PAREN => {
                if let Some(o) = open.pop() {
                    pairs.push((o, t.span().start()));
                }
            }
            _ => {}
        }
    }
    pairs
}

/// The innermost `(` still open at `offset`, and the commas of its own list
/// before it. Both are tokens, so those inside a string, a regexp or a comment
/// are none (#4635). A keyword that starts a rule or a section closes the
/// parentheses left open above it.
pub(crate) fn open_paren(source: &str, offset: usize) -> Option<(usize, u32)> {
    let mut open: Vec<(usize, u32)> = Vec::new();
    for t in parsed_leaves(source).iter() {
        let start = t.span().start();
        if start >= offset {
            break;
        }
        match t.kind() {
            SyntaxKind::L_PAREN => open.push((start, 0)),
            SyntaxKind::R_PAREN => {
                open.pop();
            }
            SyntaxKind::COMMA => {
                if let Some((_, commas)) = open.last_mut() {
                    *commas += 1;
                }
            }
            SyntaxKind::RULE_KW
            | SyntaxKind::META_KW
            | SyntaxKind::STRINGS_KW
            | SyntaxKind::CONDITION_KW => open.clear(),
            _ => {}
        }
    }
    open.pop()
}

/// The span of each `rule` keyword, in source order: a rule that does not
/// parse has its own, and a `rule` in a name, a comment or a string is none.
pub(crate) fn rule_keywords(source: &str) -> Vec<(usize, usize)> {
    parsed_leaves(source)
        .iter()
        .filter(|t| t.kind() == SyntaxKind::RULE_KW)
        .map(|t| (t.span().start(), t.span().end()))
        .collect()
}

/// The string of each import, quotes included, in source order. They are
/// tokens, so an `import` in a comment is none, and one is found wherever it
/// is on its line.
pub(crate) fn imports(source: &str) -> Vec<Tok> {
    let leaves = parsed_leaves(source);
    let mut out = Vec::new();
    let mut after_keyword = false;
    for t in leaves.iter().filter(|t| !is_trivia(t.kind())) {
        if after_keyword && t.kind() == SyntaxKind::STRING_LIT {
            out.push(t.clone());
        }
        after_keyword = t.kind() == SyntaxKind::IMPORT_KW;
    }
    out
}

/// The span of the last `import` keyword that ends at or before `offset`.
pub(crate) fn last_import(source: &str, offset: usize) -> Option<(usize, usize)> {
    parsed_leaves(source)
        .iter()
        .filter(|t| t.kind() == SyntaxKind::IMPORT_KW)
        .map(|t| (t.span().start(), t.span().end()))
        .take_while(|(_, end)| *end <= offset)
        .last()
}

/// Fold ranges as byte spans: each rule, each section, and each multi-line
/// hex string or comment.
pub(crate) fn folding(source: &str) -> Vec<(usize, usize)> {
    let cst = parsed(source);
    let mut out = Vec::new();
    let mut stack = vec![cst.root().children_with_tokens()];
    while let Some(top) = stack.last_mut() {
        match top.next() {
            Some(Elem::Token(t)) => {
                if t.kind() == SyntaxKind::COMMENT && t.text().contains('\n') {
                    out.push((t.span().start(), t.span().end()));
                }
            }
            Some(Elem::Node(n)) => {
                if matches!(
                    n.kind(),
                    SyntaxKind::RULE_DECL
                        | SyntaxKind::META_BLK
                        | SyntaxKind::PATTERNS_BLK
                        | SyntaxKind::CONDITION_BLK
                        | SyntaxKind::HEX_PATTERN
                ) && source
                    .get(n.span().range())
                    .is_some_and(|text| text.contains('\n'))
                {
                    out.push((n.span().start(), n.span().end()));
                }
                stack.push(n.children_with_tokens());
            }
            None => {
                stack.pop();
            }
        }
    }
    out.sort_unstable();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::highlight::highlight_spans;
    use opentide_core::CompletionKind;

    /// An analysis collects the tree's tokens once for the parentheses, the
    /// highlighting and a broken signature's end, which collected them each
    /// (ADR 0014, rule 7).
    #[test]
    fn an_analysis_walks_the_tokens_once() {
        for source in [
            "rule a { strings: $s = \"x\" condition: ($s and (1 == 1)) }",
            "rule broken { condition: ( } // trailing\n",
        ] {
            let walks = LEAF_WALKS.get();
            let _ = crate::analyze_document(source);
            assert_eq!(LEAF_WALKS.get() - walks, 1, "{source}");
            let shape = |tokens: &[Tok]| -> Vec<(SyntaxKind, usize, usize)> {
                tokens
                    .iter()
                    .map(|t| (t.kind(), t.span().start(), t.span().end()))
                    .collect()
            };
            assert_eq!(
                shape(&parsed_leaves(source)),
                shape(&leaves(&CST::from(source)))
            );
        }
    }

    /// Highlighting, parenthesis pairs and folding of one text share a
    /// parse; another text parses again, and replaces the memo.
    #[test]
    fn one_text_is_parsed_once() {
        let a = "rule a {\n  condition: (true)\n}";
        let b = "rule b { condition: false }";
        let before = PARSES.get();
        let spans = highlight_spans(a);
        assert_eq!(paren_pairs(a), [(22, 27)]);
        assert_eq!(folding(a), [(0, a.len())]);
        assert_eq!(PARSES.get() - before, 1);
        assert_ne!(highlight_spans(b), spans);
        assert_eq!(PARSES.get() - before, 2);
        assert_eq!(highlight_spans(a), spans, "a after b: the same result");
        assert_eq!(PARSES.get() - before, 3);
    }

    /// Completion reads the memo's tree, for the rules and for the strings: a
    /// keystroke's text is parsed once, whoever asks first.
    #[test]
    fn completion_shares_the_parse() {
        let source = "rule a { condition: true } rule b { condition: a and $ }";
        let before = PARSES.get();
        #[cfg(debug_assertions)]
        let asts = crate::asts_built();
        let _ = highlight_spans(source);
        let names = crate::assist::completions(source, source.len() - 2);
        assert!(
            !names.iter().any(|c| c.kind == CompletionKind::Keyword),
            "{names:?}"
        );
        #[cfg(debug_assertions)]
        assert_eq!(crate::asts_built() - asts, 0, "the strings read no AST");
        let rules = crate::assist::completions(source, source.len() - 3);
        assert!(rules.iter().any(|c| c.label == "a"), "{rules:?}");
        #[cfg(debug_assertions)]
        assert_eq!(crate::asts_built() - asts, 1);
        assert_eq!(PARSES.get() - before, 1);
    }

    #[test]
    fn a_broken_text_still_gets_spans_in_order() {
        for source in [
            "rule",
            "rule a { condition: (",
            "$a = \"unterminated",
            "/* open",
            "{ ~",
            "1..",
            "$",
        ] {
            let all = highlight_spans(source);
            assert!(
                all.windows(2).all(|w| w[0].0.end <= w[1].0.start),
                "{source}: {all:?}"
            );
            assert!(all.iter().all(|(s, _)| s.end <= source.len()), "{source}");
            let _ = (paren_pairs(source), folding(source));
        }
    }
}
