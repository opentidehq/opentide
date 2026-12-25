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
#[cfg(test)]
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
#[cfg(test)]
fn visible_tokens(root: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    root.descendants_with_tokens()
        .inspect(|_| crate::count_visit())
        .filter_map(NodeOrToken::into_token)
        .filter(is_visible)
}

/// A token's span in the source.
pub(crate) fn span_of(token: &SyntaxToken) -> ByteSpan {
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
        // Every other name is a part of a field: the parser puts a name nowhere else.
        K::IDENTIFIER | K::QUOTED_IDENTIFIER => "property",
        K::INDEX | K::NUMBER => "number",
        K::OPTIONAL_MARKER | K::MISSING_EVENT_OPEN => "operator",
        K::STRING => "string",
        K::NULL => "constant",
        _ => return None,
    })
}

/// What `EqlParser`'s pre-scan makes of a visible token.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum DepthToken {
    /// `(`: one level deeper.
    Open,
    /// `)`: one level up.
    Close,
    /// A prefix-capable `not`, `-` or `+`: the run grows.
    Prefix,
    /// A comment: neither moves.
    Comment,
    /// Any other token: the run ends.
    Other,
}

/// Whether `source` has no more `(`, `n`, `-` and `+` bytes than the limit: one pass over the
/// bytes, no tree.
#[verus_spec(r => ensures r == (candidates(source@) <= MAX_EXPRESSION_DEPTH))]
fn within_bound(source: &[u8]) -> bool {
    let mut n: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= source@.len(),
            n == candidates(source@.take(i as int)),
            n <= i,
        decreases source@.len() - i,
    ))]
    while i < source.len() {
        proof! {
            assert(source@.take(i + 1).drop_last() =~= source@.take(i as int));
        }
        let b = source[i];
        if b == b'(' || b == b'n' || b == b'-' || b == b'+' {
            n += 1;
        }
        i += 1;
    }
    proof! {
        assert(source@.take(source@.len() as int) =~= source@);
    }
    n <= 250
}

#[verus_verify]
impl DepthScan {
    /// Whether the scan still reads tokens: a caller skips building a settled scan's input.
    #[verus_spec(r => ensures r == !(self.settled() || self.stopped()))]
    pub(crate) fn reading(&self) -> bool {
        !(self.idle || self.broken)
    }

    /// Whether a token failed the scan's checks (out of order, empty, past the source, or an
    /// opener or prefix that does not start with one): the scan then stops, and
    /// [`DepthScan::finish`] reports nothing.
    #[verus_spec(r => ensures r == self.stopped())]
    pub(crate) fn is_stopped(&self) -> bool {
        self.broken
    }

    /// The span of the first token where depth plus run passes the limit, or `None` when none
    /// does (or a token failed the checks).
    ///
    /// Proved (#2669): the first token of those read whose prefix's fold passes the limit; and
    /// when `source` has no more `(`, `n`, `-` and `+` bytes than the limit, `None`, for the
    /// tokens read are in order, apart and inside it, each `(` and prefix holding one of those
    /// bytes (`lemma_bound_cuts_nothing`): the conditions are the scan's own checks.
    #[verus_spec(r =>
        requires
            self.holds(source@),
        ensures
            self.settled() || self.stopped() ==> r is None,
            !self.stopped() ==> match r {
                Some((s, e)) => exists|k: int|
                    0 <= k < self.tokens().len() && self.token_spans()[k] == (s as nat, e as nat) && exceeds(
                        self.tokens(),
                        k,
                    ) && forall|j: int| 0 <= j < k ==> !#[trigger] exceeds(self.tokens(), j),
                None => forall|j: int| 0 <= j < self.tokens().len() ==> !#[trigger] exceeds(
                    self.tokens(),
                    j,
                ),
            },
            !self.stopped() && candidates(source@) <= MAX_EXPRESSION_DEPTH ==> r is None,
    )]
    pub(crate) fn finish(&self, source: &[u8]) -> Option<(usize, usize)> {
        // `holds` keeps the tokens inside the source: the second test never cuts.
        if self.idle || self.broken || self.end > source.len() {
            return None;
        }
        proof! {
            let (seen, spans) = (self.seen@, self.spans@);
            if candidates(source@) <= MAX_EXPRESSION_DEPTH {
                assert forall|i: int|
                    0 <= i < seen.len() && (seen[i] is Open || seen[i] is Prefix) implies exists|
                    j: int,
                | spans[i].0 <= j < spans[i].1 && #[trigger] candidate(source@[j]) by {
                    assert(spans[i].0 < spans[i].1);
                    assert(candidate(source@[spans[i].0 as int]));
                }
                assert forall|i: int| 0 <= i < spans.len() implies #[trigger] spans[i].1
                    <= source@.len() by {}
                lemma_bound_cuts_nothing(source@, seen, spans);
            }
            if let Some((s, e)) = self.found {
                let k = choose|k: int|
                    0 <= k < seen.len() && spans[k] == (s as nat, e as nat) && exceeds(seen, k)
                        && forall|j: int| 0 <= j < k ==> !#[trigger] exceeds(seen, j);
                assert(self.tokens() == seen && self.token_spans() == spans);
                assert(0 <= k < self.tokens().len() && self.token_spans()[k] == (s as nat, e as nat)
                    && exceeds(self.tokens(), k));
            }
        }
        self.found
    }
}

/// The pre-scan, fed one visible token at a time by the analysis's one walk (ADR 0014 §5a): no
/// walk of its own, and nothing allocated.
///
/// Each token is checked as it comes: after the one before it, not empty, inside the source, and
/// a `(` or prefix starting with `(`, `n`, `-` or `+`. Those are the conditions of
/// [`lemma_bound_cuts_nothing`], so they are proved of every token the scan reads, not assumed
/// of the lexer and rowan. A token that fails them stops the scan, and it reports nothing; the
/// tree's tokens never do (`the_scan_reads_every_token`).
#[verus_verify]
pub(crate) struct DepthScan {
    /// The depth after the tokens read.
    depth: i64,
    /// The run of prefixes after the tokens read.
    chain: i64,
    /// The tokens read.
    read: usize,
    /// Where the last token read ends.
    end: usize,
    /// The first token past the limit, once found: the scan reads no more.
    found: Option<(usize, usize)>,
    /// A token failed the checks: the scan reads no more and reports nothing.
    broken: bool,
    /// The source has no more `(`, `n`, `-` and `+` bytes than the limit: no token can pass it,
    /// so the scan reads nothing (the cheap bound, ADR 0014 §4).
    idle: bool,
    /// The classes of the tokens read.
    #[cfg(verus_keep_ghost_body)]
    seen: Ghost<Seq<DepthToken>>,
    /// The spans of the tokens read.
    #[cfg(verus_keep_ghost_body)]
    spans: Ghost<Seq<(nat, nat)>>,
}

#[verus_verify]
impl DepthScan {
    /// No token read yet, over `source`: settled when `source` has no more `(`, `n`, `-` and
    /// `+` bytes than the limit.
    #[verus_spec(r =>
        ensures
            r.holds(source@),
            r.settled() == (candidates(source@) <= MAX_EXPRESSION_DEPTH),
    )]
    pub(crate) fn new(source: &[u8]) -> Self {
        let idle = within_bound(source);
        proof_with! { seen: Ghost(Seq::empty()), spans: Ghost(Seq::empty()) }
        let r = DepthScan {
            depth: 0,
            chain: 0,
            read: 0,
            end: 0,
            found: None,
            broken: false,
            idle,
        };
        proof! {
            assert(scanned(Seq::<DepthToken>::empty()) == (0int, 0int));
        }
        r
    }

    /// Reads the next visible token: its class, and its span `[start, end)` in `source`.
    #[verus_spec(requires old(self).holds(source@), ensures final(self).holds(source@))]
    pub(crate) fn feed(&mut self, source: &[u8], class: DepthToken, start: usize, end: usize) {
        if self.idle || self.broken || self.found.is_some() {
            return;
        }
        let candidate_ok = match class {
            DepthToken::Open | DepthToken::Prefix => {
                start < source.len() && {
                    let b = source[start];
                    b == b'(' || b == b'n' || b == b'-' || b == b'+'
                }
            }
            _ => true,
        };
        if !(self.end <= start
            && start < end
            && end <= source.len()
            && candidate_ok
            && (source.len() as u64) < (i64::MAX as u64))
        {
            self.broken = true;
            return;
        }
        proof_decl! { let ghost seen0 = self.seen@; }
        proof_decl! { let ghost spans0 = self.spans@; }
        match class {
            DepthToken::Open => self.depth += 1,
            DepthToken::Close => self.depth -= 1,
            DepthToken::Prefix => self.chain += 1,
            DepthToken::Comment => {}
            DepthToken::Other => self.chain = 0,
        }
        proof! { self.seen = Ghost(seen0.push(class)); }
        proof! { self.spans = Ghost(spans0.push((start as nat, end as nat))); }
        self.read += 1;
        self.end = end;
        proof! {
            let seen = self.seen@;
            let spans = self.spans@;
            assert(seen.drop_last() =~= seen0);
            assert(seen.take(seen.len() as int) =~= seen);
            assert forall|j: int| 0 <= j < seen0.len() implies #[trigger] exceeds(seen, j)
                == exceeds(seen0, j) by {
                assert(seen.take(j + 1) =~= seen0.take(j + 1));
            }
            assert forall|i: int, k: int| 0 <= i < k < spans.len() implies #[trigger] spans[i].1
                <= #[trigger] spans[k].0 by {
                if k < spans0.len() {
                    assert(spans[i] == spans0[i] && spans[k] == spans0[k]);
                } else {
                    assert(spans[i] == spans0[i]);
                    if i < spans0.len() - 1 {
                        assert(spans0[i].1 <= spans0[spans0.len() - 1].0);
                    }
                }
            }
            assert forall|i: int| 0 <= i < spans.len() implies #[trigger] spans[i].0
                <= spans[i].1 by {
                if i < spans0.len() {
                    assert(spans[i] == spans0[i]);
                }
            }
            assert forall|i: int|
                0 <= i < seen.len() && (seen[i] is Open || seen[i] is Prefix) implies candidate(
                source@[(#[trigger] spans[i]).0 as int],
            ) by {
                if i < seen0.len() {
                    assert(seen[i] == seen0[i] && spans[i] == spans0[i]);
                }
            }
            if exceeds(seen, seen0.len() as int) {
            } else {
                assert(!exceeds(seen, seen0.len() as int));
            }
        }
        if self.depth + self.chain > MAX_EXPRESSION_DEPTH {
            self.found = Some((start, end));
            proof! {
                let k = self.read - 1;
                assert(self.spans@[k as int] == (start as nat, end as nat));
                assert(exceeds(self.seen@, k as int));
            };
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `(depth, run)` after the tokens `ts`, from `(0, 0)`: the scan, as a left fold.
pub(crate) open spec fn scanned(ts: Seq<DepthToken>) -> (int, int)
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
pub(crate) open spec fn exceeds(ts: Seq<DepthToken>, i: int) -> bool {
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
pub(crate) open spec fn candidate(b: u8) -> bool {
    b == 40u8 || b == 110u8 || b == 45u8 || b == 43u8
}

/// How many bytes of `s` are [`candidate`]s.
pub(crate) open spec fn candidates(s: Seq<u8>) -> nat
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

impl DepthScan {
    /// The tokens read meet [`lemma_bound_cuts_nothing`]'s conditions inside `source`, and the
    /// scan's state is the fold of their classes, with the first one past the limit.
    pub(crate) closed spec fn holds(self, source: Seq<u8>) -> bool {
        let (seen, spans) = (self.seen@, self.spans@);
        &&& self.idle ==> candidates(source) <= MAX_EXPRESSION_DEPTH && self.found is None
        &&& !self.broken ==> {
            &&& seen.len() == spans.len() == self.read
            &&& sorted_disjoint(spans)
            &&& forall|i: int|
                0 <= i < spans.len() ==> (#[trigger] spans[i]).0 < spans[i].1 && spans[i].1
                    <= source.len()
            &&& forall|i: int|
                0 <= i < seen.len() && (seen[i] is Open || seen[i] is Prefix) ==> candidate(
                    source[(#[trigger] spans[i]).0 as int],
                )
            &&& self.read <= self.end <= source.len()
            &&& self.read > 0 ==> self.end == spans[self.read - 1].1
            &&& match self.found {
                None => {
                    &&& (self.depth as int, self.chain as int) == scanned(seen)
                    &&& self.depth + self.chain <= MAX_EXPRESSION_DEPTH
                    &&& 0 <= self.chain <= self.read
                    &&& self.depth >= -(self.read as int)
                    &&& forall|j: int| 0 <= j < seen.len() ==> !#[trigger] exceeds(seen, j)
                },
                Some((s, e)) => exists|k: int|
                    0 <= k < seen.len() && spans[k] == (s as nat, e as nat) && exceeds(seen, k)
                        && forall|j: int| 0 <= j < k ==> !#[trigger] exceeds(seen, j),
            }
        }
    }

    /// The classes of the tokens read.
    pub(crate) closed spec fn tokens(self) -> Seq<DepthToken> {
        self.seen@
    }

    /// The spans of the tokens read.
    pub(crate) closed spec fn token_spans(self) -> Seq<(nat, nat)> {
        self.spans@
    }

    /// Whether a token failed the checks.
    pub(crate) closed spec fn stopped(self) -> bool {
        self.broken
    }

    /// Whether the cheap bound settled the scan before any token.
    pub(crate) closed spec fn settled(self) -> bool {
        self.idle
    }
}

} // verus!

/// What the pre-scan makes of a visible token (not whitespace, not empty): `(` and `)` move the
/// depth and a prefix-capable `not`, `-` or `+` the run; a comment does neither; any other token
/// ends the run. (A leaf node holds one word, string, number or marker, never one of these.)
pub(crate) fn depth_class(token: &SyntaxToken) -> DepthToken {
    match token.kind() {
        K::L_PAREN => DepthToken::Open,
        K::R_PAREN => DepthToken::Close,
        K::NOT_KW | K::MINUS | K::PLUS => DepthToken::Prefix,
        K::LINE_COMMENT | K::BLOCK_COMMENT => DepthToken::Comment,
        _ => DepthToken::Other,
    }
}

/// Whether the walk's `token` is one the pre-scan reads: a visible one.
pub(crate) fn is_visible(token: &SyntaxToken) -> bool {
    token.kind() != K::WHITESPACE && !token.text().is_empty()
}

/// `EqlParser` scans the tokens before parsing: `(` and `)` move a depth counter, and a run of
/// prefix-capable `not`, `-`, `+` tokens adds to it; any other visible token ends the run.
/// Whitespace and comments do not. The token where `depth + run` first exceeds the limit, read
/// over `root`'s tokens, without the cheap bound: the tests' reading; the analysis feeds
/// [`DepthScan`] from its one walk, past the bound.
#[cfg(test)]
pub(crate) fn expression_depth_exceeded(root: &SyntaxNode, source: &str) -> Option<ByteSpan> {
    let mut scan = DepthScan::new(source.as_bytes());
    scan.idle = false;
    for token in visible_tokens(root) {
        let at = span_of(&token);
        scan.feed(source.as_bytes(), depth_class(&token), at.start, at.end);
    }
    scan.finish(source.as_bytes())
        .map(|(s, e)| ByteSpan::new(s, e))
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

    /// Each kind of leaf has its capture by what it is and where it stands.
    #[test]
    fn a_leaf_is_captured_by_its_kind_and_place() {
        let source = "sequence by ?user.name [process where length(`a b`) > 1 and c == \"x\"] \
                      ![file where true]";
        let root = SyntaxNode::new_root(crate::parser::parse(source).green);
        let found: Vec<(&str, &str)> = captures(&root)
            .into_iter()
            .filter_map(|(span, capture)| Some((source.get(span.start..span.end)?, capture)))
            .filter(|(text, _)| ["?", "user", "length", "`a b`", "c", "\"x\"", "!["].contains(text))
            .collect();
        assert_eq!(
            found,
            [
                ("?", "operator"),
                ("user", "property"),
                ("length", "function"),
                ("`a b`", "property"),
                ("c", "property"),
                ("\"x\"", "string"),
                ("![", "operator"),
            ]
        );
    }

    /// What the pre-scan makes of each kind of token: `(`, `)`, `not`, `-` and `+` count, a
    /// comment moves nothing, and any other token is only another token.
    #[test]
    fn a_depth_token_is_read_by_its_kind() {
        let kinds = [K::L_PAREN, K::R_PAREN, K::NOT_KW, K::MINUS, K::PLUS];
        let mut builder = rowan::GreenNodeBuilder::new();
        builder.start_node(K::EVENT_QUERY.raw());
        for kind in kinds {
            builder.token(kind.raw(), "x");
        }
        builder.token(K::LINE_COMMENT.raw(), "// c");
        builder.token(K::BLOCK_COMMENT.raw(), "/* c */");
        builder.token(K::WORD.raw(), "w");
        builder.finish_node();
        let root = SyntaxNode::new_root(builder.finish());
        let classes: Vec<DepthToken> = visible_tokens(&root)
            .map(|token| depth_class(&token))
            .collect();
        assert_eq!(classes.len(), 8);
        assert!(matches!(classes[0], DepthToken::Open));
        assert!(matches!(classes[1], DepthToken::Close));
        for class in &classes[2..5] {
            assert!(matches!(class, DepthToken::Prefix));
        }
        assert!(matches!(classes[5], DepthToken::Comment));
        assert!(matches!(classes[6], DepthToken::Comment));
        assert!(matches!(classes[7], DepthToken::Other));
    }

    /// The tree's tokens pass the scan's checks, so it reads them all; and a source with no
    /// more `(`, `n`, `-` and `+` bytes than the limit has no token past it (the bound
    /// `finish` proves, held here to the scan).
    #[test]
    fn the_scan_reads_every_token() {
        let (mut found, mut bounded) = (0, 0);
        for source in texts() {
            let root = SyntaxNode::new_root(crate::parser::parse(&source).green);
            let mut scan = DepthScan::new(source.as_bytes());
            scan.idle = false;
            let mut count = 0;
            for token in visible_tokens(&root) {
                let at = span_of(&token);
                scan.feed(source.as_bytes(), depth_class(&token), at.start, at.end);
                count += 1;
                assert!(
                    !scan.broken && (scan.found.is_some() || scan.read == count),
                    "{source:?}"
                );
            }
            let exceeded = expression_depth_exceeded(&root, &source);
            found += usize::from(exceeded.is_some());
            let candidates = source
                .bytes()
                .filter(|b| matches!(b, b'(' | b'n' | b'-' | b'+'))
                .count();
            if candidates <= 250 {
                assert_eq!(exceeded, None, "{source:?}");
                bounded += 1;
            }
        }
        assert!(
            found >= 6 && bounded >= 10,
            "{found} found, {bounded} bounded"
        );
    }

    /// The analysis reports what the scan finds, from its one walk, the cheap bound first.
    #[test]
    fn the_analysis_reports_the_scan_s_token() {
        for source in texts() {
            let root = SyntaxNode::new_root(crate::parser::parse(&source).green);
            let expected = expression_depth_exceeded(&root, &source)
                .map(|span| crate::check::range(&source, span));
            let reported = crate::analyze(&source)
                .diagnostics
                .into_iter()
                .find(|d| d.code == opentide_core::codes::EQL_EXPRESSION_DEPTH)
                .map(|d| d.range);
            assert_eq!(reported, expected, "{source:?}");
        }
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
