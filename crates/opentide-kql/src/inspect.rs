//! The parser's tokens and tree as plain data, for the crate's corpus and
//! differential tests and `opentide-analysis`'s corpus gate, which read
//! files (a library source never touches the filesystem). Not an API: hidden
//! from the docs, like `opentide_kuery::debug_parse`.

use crate::lexer::lex_kql;
use crate::parser::parse;
use crate::syntax::{ALL, SyntaxKind as K, SyntaxNode};
use rowan::NodeOrToken;
use std::collections::BTreeSet;

thread_local! {
    static COLUMNS_MEASURED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TYPED_LITERAL_SCANNED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many bytes the lexer read on this thread looking for a typed
/// literal's `)` (`datetime(…)`): a test bounds it by the input's length, so
/// a scan per `datetime(` to the end of its line cannot come back unnoticed
/// (a work count, not a wall clock).
#[must_use]
pub fn typed_literal_bytes_scanned() -> usize {
    TYPED_LITERAL_SCANNED.with(std::cell::Cell::get)
}

pub(crate) fn count_typed_literal_scan(bytes: usize) {
    TYPED_LITERAL_SCANNED.with(|n| n.set(n.get() + bytes));
}

/// How many columns an unknown column's name was measured against
/// (Levenshtein) on this thread: a test bounds it, so measuring a long name
/// against every column cannot come back unnoticed (a work count, not a wall
/// clock).
#[must_use]
pub fn columns_measured() -> usize {
    COLUMNS_MEASURED.with(std::cell::Cell::get)
}

pub(crate) fn count_column_measured() {
    COLUMNS_MEASURED.with(|n| n.set(n.get() + 1));
}

/// A node whose two ranges differ ([`ranges_disagree`]): its kind, and the
/// inward and the walked byte range.
pub type RangeDisagreement = (String, (u32, u32), (u32, u32));

/// The nodes of `source`'s tree, and those whose range without trivia found
/// from their ends inward differs from walking every token, as `(kind,
/// inward, walked)` byte ranges: a corpus test holds the second list empty.
#[must_use]
pub fn ranges_disagree(source: &str) -> (usize, Vec<RangeDisagreement>) {
    let root = SyntaxNode::new_root(parse(source).green);
    let mut nodes = 0;
    let mut differ = Vec::new();
    for node in root.descendants() {
        nodes += 1;
        let inward = crate::syntax_util::range(&node);
        let walked = crate::syntax_util::range_by_walking(&node);
        if inward != walked {
            let pair = |r: rowan::TextRange| (u32::from(r.start()), u32::from(r.end()));
            differ.push((format!("{:?}", node.kind()), pair(inward), pair(walked)));
        }
    }
    (nodes, differ)
}

/// The lexemes of `source` as `(start, end, is_trivia)`: whitespace and
/// comments are trivia.
#[must_use]
pub fn lex_spans(source: &str) -> Vec<(usize, usize, bool)> {
    lex_kql(source)
        .iter()
        .map(|l| {
            let trivia = matches!(K::from_raw(l.kind), K::WHITESPACE | K::COMMENT);
            (
                usize::from(l.range.start()),
                usize::from(l.range.end()),
                trivia,
            )
        })
        .collect()
}

/// The value of `source` when the lexer reads all of it as exactly one
/// string token (its quotes and prefixes removed, its escapes read, as the
/// analysis reads a literal); `None` for any other text. opentide-compile's
/// test of `kql_string` (#2658) cross-checks its writer against it.
#[must_use]
pub fn string_value(source: &str) -> Option<String> {
    let lexemes = lex_kql(source);
    let [only] = lexemes.as_slice() else {
        return None;
    };
    (K::from_raw(only.kind) == K::STRING && usize::from(only.range.len()) == source.len())
        .then(|| crate::syntax_util::string_token_value(source))
}

/// Whether the tree of `source` prints back as `source`.
#[must_use]
pub fn parse_is_lossless(source: &str) -> bool {
    SyntaxNode::new_root(parse(source).green).to_string() == source
}

/// The parser's nesting limit: deeper is one `TooDeep` error
/// (`tests/parser_depth.rs`).
pub const MAX_DEPTH: u32 = crate::parser::MAX_DEPTH;

/// The kind of each syntax error of `source` (`tests/parser_depth.rs`).
#[must_use]
pub fn parse_error_kinds(source: &str) -> Vec<opentide_parse::ErrorKind> {
    parse(source).errors.iter().map(|e| e.kind).collect()
}

/// The tree of `source` and its errors as indented text, for the tree
/// snapshots (`tests/trees.rs`).
#[must_use]
pub fn debug_parse(source: &str) -> String {
    let parsed = parse(source);
    let root = SyntaxNode::new_root(parsed.green);
    let mut out = opentide_parse::debug_tree(&root, |k| format!("{k:?}"));
    out.push_str(&opentide_parse::debug_errors(&parsed.errors, |k| {
        format!("{:?}", K::from_raw(k))
    }));
    out
}

/// How many syntax errors `source` has.
#[must_use]
pub fn parse_error_count(source: &str) -> usize {
    parse(source).errors.len()
}

/// The kinds of the significant tokens of `source`, by name.
#[must_use]
pub fn token_kinds(source: &str) -> Vec<String> {
    lex_kql(source)
        .iter()
        .map(|l| K::from_raw(l.kind))
        .filter(|k| !matches!(k, K::WHITESPACE | K::COMMENT))
        .map(|k| format!("{k:?}"))
        .collect()
}

/// How many times this thread has parsed a text with the new parser.
#[must_use]
pub fn parse_count() -> u64 {
    crate::parser::parse_count()
}

/// The places the tree of `source` does not conform to `kql.ungram`, one line
/// each (`opentide_parse::conformance`); empty when it conforms.
#[must_use]
pub fn conformance(source: &str) -> Vec<String> {
    let root = SyntaxNode::new_root(parse(source).green);
    opentide_parse::conformance::check(&root, crate::ast::RULES, crate::parser::GRAMMAR)
        .iter()
        .map(ToString::to_string)
        .collect()
}

/// What reading every accessor of the typed AST over the tree of `source`
/// found (the generated `exercise`, `opentide_parse::conformance::Visits`).
#[must_use]
pub fn accessor_visits(source: &str) -> opentide_parse::conformance::Visits {
    let root = SyntaxNode::new_root(parse(source).green);
    crate::ast::exercise(&root, crate::parser::GRAMMAR)
}

/// The pipelines of `source` as text: each one's source and its operators,
/// for the differential's generated queries.
#[must_use]
pub fn pipeline_parts(source: &str) -> Vec<(String, Vec<String>)> {
    use crate::syntax_util::text;
    use opentide_parse::ast::AstNode;
    let root = SyntaxNode::new_root(parse(source).green);
    root.descendants()
        .filter_map(crate::ast::TabularExpression::cast)
        .filter_map(|expr| {
            let head = expr.tabular_source()?;
            let ops = expr
                .tabular_operators()
                .map(|op| text(source, op.syntax()).to_owned())
                .collect();
            Some((text(source, head.syntax()).to_owned(), ops))
        })
        .collect()
}

/// The names of the tree's node kinds, lower-case (`where_operator`,
/// `let_statement`): the productions of `opentide-analysis`'s corpus gate.
#[must_use]
pub fn node_kinds() -> Vec<String> {
    ALL.iter()
        .filter(|k| !k.is_token())
        .map(|k| format!("{k:?}").to_ascii_lowercase())
        .collect()
}

/// What the corpus gate reads of the tree of `source`: whether the parser
/// reported a syntax error, the lower-case names of the kinds of its nodes
/// and tokens, and the tree as indented text (for a failure message).
#[must_use]
pub fn tree_kinds(source: &str) -> (bool, BTreeSet<String>, String) {
    let parsed = parse(source);
    let root = SyntaxNode::new_root(parsed.green);
    let kinds = root
        .preorder_with_tokens()
        .filter_map(|event| match event {
            rowan::WalkEvent::Enter(NodeOrToken::Node(n)) => Some(n.kind()),
            rowan::WalkEvent::Enter(NodeOrToken::Token(t)) => Some(t.kind()),
            rowan::WalkEvent::Leave(_) => None,
        })
        .map(|k| format!("{k:?}").to_ascii_lowercase())
        .collect();
    (!parsed.errors.is_empty(), kinds, format!("{root:#?}"))
}

/// For each syntax error of `source`, the lower-case names of the nodes it was recorded in: what
/// the corpus gate reads to check that an invalid fixture fails in the production it names.
#[must_use]
pub fn error_kinds(source: &str) -> Vec<Vec<String>> {
    parse(source)
        .errors
        .iter()
        .map(|e| {
            e.within
                .iter()
                .map(|&k| format!("{:?}", K::from_raw(k)).to_ascii_lowercase())
                .collect()
        })
        .collect()
}

/// The tree of `source`, for the tests of the typed AST (`tests/ast_accessors.rs`).
#[must_use]
pub fn tree(source: &str) -> SyntaxNode {
    SyntaxNode::new_root(parse(source).green)
}
