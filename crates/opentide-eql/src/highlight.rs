//! Highlighting from the rowan tree: each token's capture from its kind and the node it stands
//! in, by the patterns of the old `highlights.scm` in their order (the first that matches
//! wins), and the expression-depth pre-scan Elasticsearch runs over the same tokens.

use crate::catalog::Catalog;
use crate::lexical::MAX_EXPRESSION_DEPTH;
#[cfg(test)]
use crate::syntax;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use opentide_highlight::{HighlightSpec, HighlightToken, tokens_from_spans};
#[cfg(verus_keep_ghost)]
use opentide_spec::sorted_disjoint;
use rowan::NodeOrToken;
use std::collections::HashMap;
use std::sync::OnceLock;
use vstd::prelude::*;

/// A node that stands for one token (`identifier`, `string`, `any`, ...): it is captured as a
/// whole, by its kind and its place in its parent. (`boolean` is not one: its `true` or `false`
/// is captured as a token.)
pub(crate) fn is_leaf(kind: K) -> bool {
    matches!(
        kind,
        K::ANY
            | K::MISSING_EVENT_OPEN
            | K::CASE_INSENSITIVE_NAME
            | K::OPTIONAL_MARKER
            | K::INDEX
            | K::IDENTIFIER
            | K::QUOTED_IDENTIFIER
            | K::NULL
            | K::NUMBER
            | K::STRING
    )
}

/// The name of a token outside a leaf node: its text for a keyword or punctuation, or what it
/// is when it stands in an error region (a name or a literal with no node of its own).
pub(crate) fn token_name(kind: K, text: &str) -> &'static str {
    match kind {
        K::IN_TILDE => "in~",
        K::LIKE_TILDE => "like~",
        K::REGEX_TILDE => "regex~",
        K::PIPE => "|",
        K::EQ => "=",
        K::EQ_EQ => "==",
        K::NOT_EQ => "!=",
        K::LT => "<",
        K::LT_EQ => "<=",
        K::GT => ">",
        K::GT_EQ => ">=",
        K::PLUS => "+",
        K::MINUS => "-",
        K::STAR => "*",
        K::SLASH => "/",
        K::PERCENT => "%",
        K::L_PAREN => "(",
        K::R_PAREN => ")",
        K::L_BRACK => "[",
        K::R_BRACK => "]",
        K::COMMA => ",",
        K::DOT => ".",
        K::COLON => ":",
        K::QUESTION => "?",
        K::BANG_L_BRACK => "![",
        // A keyword is lower case: its text is its name.
        _ if let Some(keyword) = crate::KEYWORD_WORDS.iter().find(|k| **k == text) => keyword,
        K::WORD => ERROR_WORD,
        K::TILDE_WORD => ERROR_TILDE_WORD,
        K::QUOTED_IDENT_TOKEN => ERROR_QUOTED,
        K::STRING_TOKEN => ERROR_STRING,
        K::NUMBER_TOKEN => ERROR_NUMBER,
        _ => "ERROR",
    }
}

/// Tokens in an error region, by what the lexer cut.
pub(crate) const ERROR_WORD: &str = "ERROR word";
pub(crate) const ERROR_TILDE_WORD: &str = "ERROR tilde_word";
pub(crate) const ERROR_QUOTED: &str = "ERROR quoted_identifier";
pub(crate) const ERROR_STRING: &str = "ERROR string";
pub(crate) const ERROR_NUMBER: &str = "ERROR number";

/// Each captured token of the tree, in document order, with its span and capture.
#[cfg(test)]
pub(crate) fn captures(root: &SyntaxNode) -> Vec<(ByteSpan, &'static str)> {
    visible_tokens(root)
        .filter_map(|t| capture_of(&t))
        .collect()
}

/// The span and capture of `token`, if it is visible and captured: what
/// `captures` gathers, for a walk that meets the tokens itself (ADR 0014
/// §5a).
pub(crate) fn capture_of(token: &SyntaxToken) -> Option<(ByteSpan, &'static str)> {
    if token.kind() == K::WHITESPACE || token.text().is_empty() {
        return None;
    }
    let parent = token.parent()?;
    let capture = if matches!(token.kind(), K::LINE_COMMENT | K::BLOCK_COMMENT) {
        Some("comment")
    } else if is_leaf(parent.kind()) {
        leaf_capture(&parent)
    } else {
        token_capture(token, parent.kind())
    };
    Some((span_of(token), capture?))
}

/// The tokens a reader sees: everything but whitespace, with a length.
fn visible_tokens(root: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    root.descendants_with_tokens()
        .inspect(|_| crate::count_visit())
        .filter_map(NodeOrToken::into_token)
        .filter(|t| t.kind() != K::WHITESPACE && !t.text().is_empty())
}

fn span_of(token: &SyntaxToken) -> ByteSpan {
    let r = token.text_range();
    ByteSpan::new(usize::from(r.start()), usize::from(r.end()))
}

/// A token outside a leaf node: a keyword or punctuation by the keyword table, a boolean, or a
/// name or a literal in an error region as it would read in a query that parses.
fn token_capture(token: &SyntaxToken, parent: K) -> Option<&'static str> {
    match token_name(token.kind(), token.text()) {
        ERROR_WORD | ERROR_QUOTED => Some("variable"),
        ERROR_TILDE_WORD => Some("function"),
        ERROR_STRING => Some("string"),
        ERROR_NUMBER => Some("number"),
        _ if parent == K::BOOLEAN => Some("boolean"),
        name => keyword_captures().get(name).copied(),
    }
}

/// The capture of each keyword and symbol of the highlight table, by text, built once: a
/// scan of the table per token was most of the highlight pass (ADR 0014 §2). The table's
/// first row for a text wins, as the scan's did.
fn keyword_captures() -> &'static HashMap<&'static str, &'static str> {
    static CAPTURES: OnceLock<HashMap<&'static str, &'static str>> = OnceLock::new();
    CAPTURES.get_or_init(|| {
        let mut captures = HashMap::new();
        for (token, capture) in
            opentide_highlight::keywords(opentide_core::LanguageId::Eql).unwrap_or_default()
        {
            captures.entry(*token).or_insert(capture.name());
        }
        captures
    })
}

/// A leaf node, by its kind and its place in its parent.
fn leaf_capture(leaf: &SyntaxNode) -> Option<&'static str> {
    let kind = leaf.kind();
    let parent = leaf.parent().map(|p| p.kind());
    let first_named = leaf
        .parent()
        .and_then(|p| p.first_child())
        .is_some_and(|first| &first == leaf);
    // The grammar's fields that change a leaf's capture, by its place in its parent.
    let relation = parent == Some(K::RELATIONSHIP) && kind != K::SUBQUERY;
    let pipe_name = parent == Some(K::PIPE_STAGE) && first_named;
    let option_key = parent == Some(K::TERM_OPTION) && kind != K::NUMBER;
    let time_unit = parent == Some(K::TIME_UNIT) && kind != K::NUMBER;
    let call_name = parent == Some(K::FUNCTION_CALL) && first_named;
    Some(match kind {
        K::IDENTIFIER if relation => "error",
        K::IDENTIFIER if pipe_name || option_key => "keyword",
        K::IDENTIFIER if time_unit => "constant",
        K::IDENTIFIER | K::STRING if parent == Some(K::EVENT_CATEGORY) => "type",
        K::ANY => "type",
        K::IDENTIFIER | K::CASE_INSENSITIVE_NAME if call_name => "function",
        K::IDENTIFIER | K::QUOTED_IDENTIFIER if parent == Some(K::FIELD) => "property",
        K::INDEX | K::NUMBER => "number",
        K::OPTIONAL_MARKER | K::MISSING_EVENT_OPEN => "operator",
        K::IDENTIFIER | K::QUOTED_IDENTIFIER => "variable",
        K::STRING => "string",
        K::NULL => "constant",
        _ => return None,
    })
}

verus! {

/// What `EqlParser`'s pre-scan makes of a visible token.
#[derive(Clone, Copy)]
enum DepthToken {
    /// `(` outside a leaf: one level deeper.
    Open,
    /// `)` outside a leaf: one level up.
    Close,
    /// A prefix-capable `not`, `-` or `+` outside a leaf: the run grows.
    Prefix,
    /// A comment: neither moves.
    Comment,
    /// Any other token: the run ends.
    Other,
}

/// `(depth, run)` after the tokens `ts`, from `(0, 0)`: the scan, as a left fold.
spec fn scanned(ts: Seq<DepthToken>) -> (int, int)
    decreases ts.len(),
{
    if ts.len() == 0 {
        (0, 0)
    } else {
        let (d, c) = scanned(ts.drop_last());
        match ts.last() {
            DepthToken::Open => (d + 1, c),
            DepthToken::Close => (d - 1, c),
            DepthToken::Prefix => (d, c + 1),
            DepthToken::Comment => (d, c),
            DepthToken::Other => (d, 0),
        }
    }
}

/// Whether depth plus run passes the limit once token `i` is read.
spec fn exceeds(ts: Seq<DepthToken>, i: int) -> bool {
    scanned(ts.take(i + 1)).0 + scanned(ts.take(i + 1)).1 > MAX_EXPRESSION_DEPTH
}

/// The tokens that add to depth plus run: `(` and the prefixes.
spec fn weight(ts: Seq<DepthToken>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        weight(ts.drop_last()) + match ts.last() {
            DepthToken::Open | DepthToken::Prefix => 1nat,
            _ => 0nat,
        }
    }
}

/// The bytes a token that adds to depth plus run holds one of: `(`, the `n`
/// of `not` (a keyword only in lower case, as `parser::keywords` reads it),
/// `-` and `+`.
spec fn candidate(b: u8) -> bool {
    b == 40u8 || b == 110u8 || b == 45u8 || b == 43u8
}

/// How many bytes of `s` are [`candidate`]s.
spec fn candidates(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        candidates(s.drop_last()) + if candidate(s.last()) {
            1nat
        } else {
            0nat
        }
    }
}

/// At every point, depth plus run is at most the weight read so far, and the
/// run is never negative.
proof fn lemma_scan_bounded(ts: Seq<DepthToken>)
    ensures
        scanned(ts).0 + scanned(ts).1 <= weight(ts),
        scanned(ts).1 >= 0,
        scanned(ts).1 <= weight(ts),
    decreases ts.len(),
{
    if ts.len() > 0 {
        lemma_scan_bounded(ts.drop_last());
    }
}

/// Candidates of a prefix and the rest add up.
proof fn lemma_candidates_split(s: Seq<u8>, a: int)
    requires
        0 <= a <= s.len(),
    ensures
        candidates(s) == candidates(s.take(a)) + candidates(s.skip(a)),
    decreases s.len(),
{
    if a == s.len() {
        assert(s.take(a) =~= s);
        assert(s.skip(a) =~= Seq::<u8>::empty());
    } else {
        lemma_candidates_split(s.drop_last(), a);
        assert(s.drop_last().take(a) =~= s.take(a));
        assert(s.drop_last().skip(a) =~= s.skip(a).drop_last());
    }
}

/// A slice holding a candidate counts at least one.
proof fn lemma_candidate_counts(s: Seq<u8>, j: int)
    requires
        0 <= j < s.len(),
        candidate(s[j]),
    ensures
        candidates(s) >= 1,
    decreases s.len(),
{
    if j < s.len() - 1 {
        lemma_candidate_counts(s.drop_last(), j);
    }
}

/// The counting lemma: tokens in order, apart, inside `source`, each `(` and
/// prefix holding a candidate byte, weigh no more than the source's
/// candidates.
proof fn lemma_weight_within(source: Seq<u8>, ts: Seq<DepthToken>, spans: Seq<(nat, nat)>)
    requires
        ts.len() == spans.len(),
        sorted_disjoint(spans),
        forall|i: int| 0 <= i < spans.len() ==> #[trigger] spans[i].1 <= source.len(),
        forall|i: int|
            0 <= i < ts.len() && (ts[i] is Open || ts[i] is Prefix) ==> exists|j: int|
                spans[i].0 <= j < spans[i].1 && #[trigger] candidate(source[j]),
    ensures
        weight(ts) <= candidates(source),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let n = ts.len() - 1;
        let (s, e) = spans[n];
        let front = source.take(s as int);
        let init = spans.drop_last();
        assert forall|i: int| 0 <= i < init.len() implies #[trigger] init[i].1 <= front.len() by {
            assert(init[i] == spans[i]);
        }
        assert forall|i: int| 0 <= i < init.len() implies #[trigger] init[i].0 <= init[i].1 by {
            assert(init[i] == spans[i]);
        }
        assert forall|i: int, k: int| 0 <= i < k < init.len() implies #[trigger] init[i].1
            <= #[trigger] init[k].0 by {
            assert(init[i] == spans[i] && init[k] == spans[k]);
        }
        assert forall|i: int|
            0 <= i < ts.drop_last().len() && (ts.drop_last()[i] is Open
                || ts.drop_last()[i] is Prefix) implies exists|j: int|
            init[i].0 <= j < init[i].1 && #[trigger] candidate(front[j]) by {
            assert(ts.drop_last()[i] == ts[i] && init[i] == spans[i]);
            let j = choose|j: int| spans[i].0 <= j < spans[i].1 && #[trigger] candidate(source[j]);
            assert(front[j] == source[j]);
        }
        lemma_weight_within(front, ts.drop_last(), init);
        lemma_candidates_split(source, s as int);
        if ts[n] is Open || ts[n] is Prefix {
            let j = choose|j: int| s <= j < e && #[trigger] candidate(source[j]);
            assert(source.skip(s as int)[j - s] == source[j]);
            lemma_candidate_counts(source.skip(s as int), j - s);
        }
    }
}

/// So the cheap count never hides a real overflow: when the source has no
/// more candidate bytes than the limit, no token passes it.
proof fn lemma_bound_cuts_nothing(source: Seq<u8>, ts: Seq<DepthToken>, spans: Seq<(nat, nat)>)
    requires
        ts.len() == spans.len(),
        sorted_disjoint(spans),
        forall|i: int| 0 <= i < spans.len() ==> #[trigger] spans[i].1 <= source.len(),
        forall|i: int|
            0 <= i < ts.len() && (ts[i] is Open || ts[i] is Prefix) ==> exists|j: int|
                spans[i].0 <= j < spans[i].1 && #[trigger] candidate(source[j]),
        candidates(source) <= MAX_EXPRESSION_DEPTH,
    ensures
        forall|i: int| 0 <= i < ts.len() ==> !#[trigger] exceeds(ts, i),
{
    assert forall|i: int| 0 <= i < ts.len() implies !#[trigger] exceeds(ts, i) by {
        let tk = ts.take(i + 1);
        let sk = spans.take(i + 1);
        assert forall|m: int| 0 <= m < sk.len() implies #[trigger] sk[m].0 <= sk[m].1 by {
            assert(sk[m] == spans[m]);
        }
        assert forall|m: int, k: int| 0 <= m < k < sk.len() implies #[trigger] sk[m].1
            <= #[trigger] sk[k].0 by {
            assert(sk[m] == spans[m] && sk[k] == spans[k]);
        }
        assert forall|m: int| 0 <= m < sk.len() implies #[trigger] sk[m].1 <= source.len() by {
            assert(sk[m] == spans[m]);
        }
        assert forall|m: int|
            0 <= m < tk.len() && (tk[m] is Open || tk[m] is Prefix) implies exists|j: int|
            sk[m].0 <= j < sk[m].1 && #[trigger] candidate(source[j]) by {
            assert(tk[m] == ts[m] && sk[m] == spans[m]);
        }
        lemma_weight_within(source, tk, sk);
        lemma_scan_bounded(tk);
    }
}

/// The cheap bound (ADR 0014 §4): whether `source` has no more candidate
/// bytes than the limit.
fn within_bound(source: &[u8]) -> (r: bool)
    ensures
        r == (candidates(source@) <= MAX_EXPRESSION_DEPTH),
{
    let mut n: usize = 0;
    let mut i = 0;
    while i < source.len()
        invariant
            0 <= i <= source@.len(),
            n == candidates(source@.take(i as int)),
            n <= i,
        decreases source@.len() - i,
    {
        proof {
            assert(source@.take(i + 1).drop_last() =~= source@.take(i as int));
        }
        let b = source[i];
        if b == b'(' || b == b'n' || b == b'-' || b == b'+' {
            n += 1;
        }
        i += 1;
    }
    proof {
        assert(source@.take(source@.len() as int) =~= source@);
    }
    n <= 250
}

/// The scan itself: the first token where depth plus run passes the limit.
fn depth_scan(ts: &[DepthToken]) -> (r: Option<usize>)
    requires
        ts@.len() <= i64::MAX,
    ensures
        match r {
            Some(i) => i < ts@.len() && exceeds(ts@, i as int) && forall|j: int|
                0 <= j < i ==> !#[trigger] exceeds(ts@, j),
            None => forall|j: int| 0 <= j < ts@.len() ==> !#[trigger] exceeds(ts@, j),
        },
{
    let mut depth: i64 = 0;
    let mut chain: i64 = 0;
    let mut i = 0;
    while i < ts.len()
        invariant
            0 <= i <= ts@.len() <= i64::MAX,
            (depth as int, chain as int) == scanned(ts@.take(i as int)),
            depth + chain <= MAX_EXPRESSION_DEPTH,
            0 <= chain <= i,
            depth >= -(i as int),
            forall|j: int| 0 <= j < i ==> !#[trigger] exceeds(ts@, j),
        decreases ts@.len() - i,
    {
        proof {
            assert(ts@.take(i + 1).drop_last() =~= ts@.take(i as int));
        }
        match ts[i] {
            DepthToken::Open => depth += 1,
            DepthToken::Close => depth -= 1,
            DepthToken::Prefix => chain += 1,
            DepthToken::Comment => {},
            DepthToken::Other => chain = 0,
        }
        if depth + chain > MAX_EXPRESSION_DEPTH {
            return Some(i);
        }
        i += 1;
    }
    None
}

} // verus!

/// `EqlParser` scans the tokens before parsing: `(` and `)` move a depth counter, and a run of
/// prefix-capable `not`, `-`, `+` tokens adds to it; any other visible token ends the run.
/// Whitespace and comments do not. Returns the token where `depth + run` first exceeds the
/// limit.
///
/// `root` is the tree of `source`. A cheap bound comes first (ADR 0014 §4): `depth + run`
/// counts `(`, `not`, `-` and `+` tokens (`not` is a keyword only in lower case, as
/// `parser::keywords` reads it), and each holds one of the bytes `(`, `n`, `-` or `+`, so a
/// source with no more of those bytes than the limit cannot exceed it. Proved (#2669,
/// `lemma_bound_cuts_nothing`): for tokens in order inside the source, each `(` and prefix
/// holding one of those bytes (the lexer's tokens do), the bound cuts nothing the walk finds.
pub(crate) fn expression_depth_exceeded(root: &SyntaxNode, source: &str) -> Option<ByteSpan> {
    if within_bound(source.as_bytes()) {
        return None;
    }
    depth_walk(root)
}

thread_local! {
    /// The depth walks on this thread: [`depth_walks`].
    #[cfg(test)]
    static DEPTH_WALKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times this thread walked a tree's tokens for the depth check (ADR 0014 §7).
#[cfg(test)]
pub(crate) fn depth_walks() -> usize {
    DEPTH_WALKS.get()
}

/// The token scan itself, over every visible token: each token's class, then
/// [`depth_scan`].
fn depth_walk(root: &SyntaxNode) -> Option<ByteSpan> {
    #[cfg(test)]
    DEPTH_WALKS.set(DEPTH_WALKS.get() + 1);
    let (classes, spans): (Vec<DepthToken>, Vec<ByteSpan>) = visible_tokens(root)
        .map(|token| {
            // A leaf node is one token to the scan, whatever its kind.
            let in_leaf = token.parent().is_some_and(|p| is_leaf(p.kind()));
            let class = match token.kind() {
                K::L_PAREN if !in_leaf => DepthToken::Open,
                K::R_PAREN if !in_leaf => DepthToken::Close,
                K::NOT_KW | K::MINUS | K::PLUS if !in_leaf => DepthToken::Prefix,
                K::LINE_COMMENT | K::BLOCK_COMMENT => DepthToken::Comment,
                _ => DepthToken::Other,
            };
            (class, span_of(&token))
        })
        .unzip();
    depth_scan(&classes).and_then(|i| spans.get(i).copied())
}

/// Each token's capture (`highlight::captures`), a known function's as `function.builtin`.
#[cfg(test)]
pub(crate) fn highlight(
    spec: &HighlightSpec,
    source: &str,
    root: &syntax::SyntaxNode,
) -> Vec<HighlightToken> {
    highlight_spans(spec, source, captures(root))
}

/// The semantic tokens of `spans`, with a catalog function's call marked a builtin.
pub(crate) fn highlight_spans(
    spec: &HighlightSpec,
    source: &str,
    mut spans: Vec<(ByteSpan, &'static str)>,
) -> Vec<HighlightToken> {
    let catalog = Catalog::cached();
    for (span, capture) in &mut spans {
        let name = source.get(span.start..span.end).unwrap_or("");
        if *capture == "function" && catalog.function(name.trim_end_matches('~')).is_some() {
            *capture = "function.builtin";
        }
    }
    tokens_from_spans(spec, source, &spans).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Texts with every mix of nesting and prefix runs around the limit, and queries like the
    /// corpus's.
    fn texts() -> Vec<String> {
        let limit = usize::try_from(MAX_EXPRESSION_DEPTH).unwrap_or(250);
        let mut out = Vec::new();
        for n in [limit - 1, limit, limit + 1] {
            out.push(format!(
                "process where {}a == 1{}",
                "(".repeat(n),
                ")".repeat(n)
            ));
            out.push(format!("process where {}a", "not ".repeat(n)));
            out.push(format!("process where {}1 == 1", "-".repeat(n)));
            out.push(format!("process where {}+1 == 1", "+-".repeat(n / 2)));
            out.push(format!(
                "process where {}(a){}",
                "not (".repeat(n / 2),
                ")".repeat(n / 2)
            ));
            out.push(format!("process where a == \"{}\"", "(".repeat(n + 5)));
            out.push(format!("process where /* {} */ a", "(".repeat(n + 5)));
            out.push(format!("process where {}a", "NOT ".repeat(n)));
        }
        // Queries like the corpus's, written here: an engine crate reads no
        // file, its tests in `src/` included (`check-io-free.sh`).
        out.extend(
            [
            r#"sequence with maxspan=5w [a where true] [b where true]"#,
            r#"process where process.name in ()"#,
            r#"process where process.pid =="#,
            r#"process where ?process.parent.name == null and `odd field` != "x""#,
            r#"process where /* unterminated true"#,
            r#"sample by host.id [process where true] [file where true]"#,
            r#"sequence [process where true] ![file where true] [network where true] | head 1"#,
            r#"process where a == 0x10"#,
            r#"process where file.path == 'C:\Windows'"#,
            r#"process where not (a == 1 or -b == +2) and not c"#,
            r#"process where length(process.args) > -(3 + -4)"#,
            r#"network where destination.port in (22, 3389) and not cidrMatch(destination.ip, "10.0.0.0/8")"#,
            r#"process where process.name : "cmd*" // a comment ( ( ("#,
            r#"any where true | tail 5 | filter not x"#,
            ]
            .map(str::to_owned),
        );
        out
    }

    /// The bound cuts nothing the walk finds (ADR 0014 §4, §7).
    #[test]
    fn the_bound_cuts_nothing_the_walk_finds() {
        let (mut found, mut cut) = (0, 0);
        for source in texts() {
            let root = SyntaxNode::new_root(crate::parser::parse(&source).green);
            let walked = depth_walk(&root);
            assert_eq!(
                expression_depth_exceeded(&root, &source),
                walked,
                "{source:?}"
            );
            found += usize::from(walked.is_some());
            let before = depth_walks();
            expression_depth_exceeded(&root, &source);
            cut += usize::from(depth_walks() == before);
        }
        assert!(found >= 6 && cut >= 10, "{found} found, {cut} cut");
    }

    /// A short query is not walked: the walk ran on every analysis.
    #[test]
    fn a_short_query_is_not_walked() {
        let before = depth_walks();
        crate::analyze("process where not (a == 1 or b == -2)");
        assert_eq!(depth_walks() - before, 0);
    }

    /// The keyword index finds what a scan of the table finds, for each row's text.
    #[test]
    fn the_keyword_index_finds_what_a_scan_finds() {
        let table =
            opentide_highlight::keywords(opentide_core::LanguageId::Eql).unwrap_or_default();
        assert!(!table.is_empty());
        for (text, _) in table {
            let scanned = table.iter().find(|(t, _)| t == text).map(|(_, c)| c.name());
            assert_eq!(keyword_captures().get(text).copied(), scanned, "{text}");
        }
        assert_eq!(keyword_captures().get("no such keyword"), None);
    }
}
