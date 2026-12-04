//! The CQL lexer: logos for the punctuation, hand scanners for the words, and the modes the
//! tree-sitter grammar's context-aware lexing and its C scanner gave it.
//!
//! tree-sitter lexed what the parser could accept next (`valid_symbols`): the same bytes are a
//! pattern in a filter, a field reference in an expression and a division where an operator is
//! due. A pre-lexed token stream has no parser to ask, so `Driver` follows the grammar at the
//! level of tokens: a `Mode` says what is valid next and a stack of `Frame`s says where the
//! brackets return to. Only what changes a token's extent or kind is tracked; everything else is
//! the parser's business. Words are not keywords here: `and`, `or`, `not`, `case`, `match`,
//! `like`, `true` and `false` are [`K::WORD`] and the parser re-kinds them.
//!
//! The scanner (`scanner.c`) is `scan`: function names, unquoted patterns, and the field of an
//! assignment, ported rule for rule. The slash that closes a regex is part of `Driver::regex`.
//! The lexer tiles the source, whitespace and comments included, and never skips.

use crate::syntax::SyntaxKind as K;
use logos::Logos;
use opentide_parse::Lexeme;
#[cfg(verus_keep_ghost)]
use opentide_spec::{lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within};
use rowan::{TextRange, TextSize};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq};

/// The tokens that are fixed text. logos takes the longest, so `<=>` beats `<=`.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Punct {
    #[token("|")]
    Pipe,
    #[token("=")]
    Eq,
    #[token("!=")]
    NotEq,
    #[token("==")]
    EqEq,
    #[token("<")]
    Lt,
    #[token("<=")]
    LtEq,
    #[token(">")]
    Gt,
    #[token(">=")]
    GtEq,
    #[token("<=>")]
    LtEqGt,
    #[token(":=")]
    ColonEq,
    #[token("=~")]
    EqTilde,
    #[token("=>")]
    FatArrow,
    #[token("!")]
    Bang,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("%")]
    Percent,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBrack,
    #[token("]")]
    RBrack,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token(",")]
    Comma,
    #[token(";")]
    Semi,
    #[token(":")]
    Colon,
    #[token("$")]
    Dollar,
    #[token("?")]
    Question,
    #[token("?{")]
    QuestionLBrace,
}

impl Punct {
    fn kind(self) -> K {
        match self {
            Self::Pipe => K::PIPE,
            Self::Eq => K::EQ,
            Self::NotEq => K::NOT_EQ,
            Self::EqEq => K::EQ_EQ,
            Self::Lt => K::LT,
            Self::LtEq => K::LT_EQ,
            Self::Gt => K::GT,
            Self::GtEq => K::GT_EQ,
            Self::LtEqGt => K::LT_EQ_GT,
            Self::ColonEq => K::COLON_EQ,
            Self::EqTilde => K::EQ_TILDE,
            Self::FatArrow => K::FAT_ARROW,
            Self::Bang => K::BANG,
            Self::Plus => K::PLUS,
            Self::Minus => K::MINUS,
            Self::Star => K::STAR,
            Self::Slash => K::SLASH,
            Self::Percent => K::PERCENT,
            Self::LParen => K::L_PAREN,
            Self::RParen => K::R_PAREN,
            Self::LBrack => K::L_BRACK,
            Self::RBrack => K::R_BRACK,
            Self::LBrace => K::L_BRACE,
            Self::RBrace => K::R_BRACE,
            Self::Comma => K::COMMA,
            Self::Semi => K::SEMI,
            Self::Colon => K::COLON,
            Self::Dollar => K::DOLLAR,
            Self::Question => K::QUESTION,
            Self::QuestionLBrace => K::QUESTION_L_BRACE,
        }
    }
}

verus! {

// The memo and the scans it saves are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the source's bytes: each scan the
// memo guards returns exactly what the scan without the memo returns (the
// reference scans below: `string_ref`, `comment_ref`, `class_ref`,
// `regex_ref`), for every memo `memo_ok` holds of, and leaves a memo it holds
// of; `Memo::NONE` is one. The driver holds one memo, starts it at `NONE`
// and writes it through these scans alone, so it lexes as it would without
// the memo. Every end a scan returns is after its start, inside the source and
// on a char boundary. The scans read bytes: the characters they stop at are
// ASCII, which never occurs inside a longer character, so a byte at a time
// reads what a character at a time did.

/// Where a scan for a closing delimiter already failed: every later start of the same kind
/// fails too (the scan from there walks the same characters), so it is not repeated, which
/// would make a source of unterminated openers quadratic.
#[derive(Clone, Copy, Debug)]
struct Memo {
    /// No `*/` follows a `/*` from here on.
    block: usize,
    /// No closing quote follows a `"` from here on.
    string: usize,
    /// No `]` follows a `[` from here to the end of the line (`.1`).
    class: (usize, usize),
}

impl Memo {
    const NONE: Self = Self { block: usize::MAX, string: usize::MAX, class: (usize::MAX, 0) };
}

/// The end of a string's body from `j`, after its opening quote: the index
/// after the closing `"`, a `\` escaping the byte after it; `None` when the
/// source ends first.
pub open spec fn string_body(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        None
    } else if b[j] == 0x22u8 {
        Some(j + 1)
    } else if b[j] == 0x5Cu8 {
        if j + 1 >= b.len() {
            None
        } else {
            string_body(b, j + 2)
        }
    } else {
        string_body(b, j + 1)
    }
}

/// The reference string scan, without a memo: `"([^"\\]|\\.)*"` at `i`.
pub open spec fn string_ref(b: Seq<u8>, i: int) -> Option<int> {
    if 0 <= i < b.len() && b[i] == 0x22u8 {
        string_body(b, i + 1)
    } else {
        None
    }
}

/// The index after the first `*/` at or after `j`.
pub open spec fn star_slash(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j + 1 >= b.len() {
        None
    } else if b[j] == 0x2Au8 && b[j + 1] == 0x2Fu8 {
        Some(j + 2)
    } else {
        star_slash(b, j + 1)
    }
}

/// Whether `b[j]` breaks a line.
pub open spec fn line_break(c: u8) -> bool {
    c == 0x0Du8 || c == 0x0Au8
}

/// The first line break at or after `j`, or the end.
pub open spec fn line_end(b: Seq<u8>, j: int) -> int
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() || line_break(b[j]) {
        j
    } else {
        line_end(b, j + 1)
    }
}

/// The reference comment scan, without a memo: a line comment (`true`) to
/// the end of its line, or a block comment (`false`) to its `*/`.
pub open spec fn comment_ref(b: Seq<u8>, i: int) -> Option<(bool, int)> {
    if 0 <= i && i + 1 < b.len() && b[i] == 0x2Fu8 && b[i + 1] == 0x2Fu8 {
        Some((true, line_end(b, i)))
    } else if 0 <= i && i + 1 < b.len() && b[i] == 0x2Fu8 && b[i + 1] == 0x2Au8 {
        match star_slash(b, i + 2) {
            Some(e) => Some((false, e)),
            None => None,
        }
    } else {
        None
    }
}

/// The end of a class's members from `j`: the index after the `]`, a `\`
/// escaping the byte after it but a line break; `None` at a line break or the
/// end.
pub open spec fn class_body(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() || line_break(b[j]) {
        None
    } else if b[j] == 0x5Du8 {
        Some(j + 1)
    } else if b[j] == 0x5Cu8 {
        if j + 1 < b.len() && !line_break(b[j + 1]) {
            class_body(b, j + 2)
        } else {
            None
        }
    } else {
        class_body(b, j + 1)
    }
}

/// Where a class's members start, after `[` and an optional `^`.
pub open spec fn class_start(b: Seq<u8>, i: int) -> int {
    if i + 1 < b.len() && b[i + 1] == 0x5Eu8 {
        i + 2
    } else {
        i + 1
    }
}

/// The reference class scan, without a memo:
/// `\[\^?\]?([^\]\\\r\n]|\\[^\r\n])*\]` at the `[` at `i`, a `]` first being
/// a member unless no other `]` closes the class.
pub open spec fn class_ref(b: Seq<u8>, i: int) -> Option<int> {
    let start = class_start(b, i);
    if 0 <= start < b.len() && b[start] == 0x5Du8 {
        match class_body(b, start + 1) {
            Some(e) => Some(e),
            None => class_body(b, start),
        }
    } else {
        class_body(b, start)
    }
}

/// Where the reference regex scan from `j` stops: at `/`, a line break, the
/// end, a `\` before a line break or the end, or a `[` no class closes.
pub open spec fn regex_scan(b: Seq<u8>, j: int) -> int
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() || b[j] == 0x2Fu8 || line_break(b[j]) {
        j
    } else if b[j] == 0x5Cu8 {
        if j + 1 < b.len() && !line_break(b[j + 1]) {
            regex_scan(b, j + 2)
        } else {
            j
        }
    } else if b[j] == 0x5Bu8 {
        match class_ref(b, j) {
            Some(e) => if j < e <= b.len() {
                regex_scan(b, e)
            } else {
                j
            },
            None => j,
        }
    } else {
        regex_scan(b, j + 1)
    }
}

/// The reference regex body scan, without a memo: where it stops, if past `i`.
pub open spec fn regex_ref(b: Seq<u8>, i: int) -> Option<int> {
    if regex_scan(b, i) > i {
        Some(regex_scan(b, i))
    } else {
        None
    }
}

/// An index the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// What a memo says of the source is true: no `*/` after `block + 2`, no
/// string from a `"` at or after `string` closes, and no class from a `[` in
/// `class` closes.
spec fn memo_ok(m: Memo, b: Seq<u8>) -> bool {
    &&& star_slash(b, m.block + 2) is None
    &&& strings_fail(b, m.string as int)
    &&& classes_fail(b, m.class.0 as int, m.class.1 as int)
}

/// No string from a `"` at or after `from` closes.
#[verifier::opaque]
pub open spec fn strings_fail(b: Seq<u8>, from: int) -> bool {
    forall|k: int| from <= k < b.len() && #[trigger] b[k] == 0x22u8 ==> string_body(b, k + 1) is None
}

/// No class from a `[` from `from` to before `to` closes.
#[verifier::opaque]
pub open spec fn classes_fail(b: Seq<u8>, from: int, to: int) -> bool {
    forall|k: int| from <= k < to && k < b.len() && #[trigger] b[k] == 0x5Bu8 ==> class_ref(b, k) is None
}

/// `Memo::NONE` says nothing, so it is true of every source.
proof fn lemma_none_ok(b: Seq<u8>)
    requires
        b.len() <= usize::MAX,
    ensures
        memo_ok(Memo::NONE, b),
{
    reveal(strings_fail);
    reveal(classes_fail);
}

/// A string body that never closes from `j` never closes from after any
/// later quote either: the scan from `j` reads that quote, or escapes it, and
/// goes on from the byte after it.
proof fn lemma_string_fails_on(b: Seq<u8>, j: int)
    requires
        0 <= j,
        string_body(b, j) is None,
    ensures
        forall|k: int| j <= k < b.len() && #[trigger] b[k] == 0x22u8 ==> string_body(b, k + 1) is None,
    decreases b.len() - j,
{
    if j < b.len() {
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() {
                lemma_string_fails_on(b, j + 2);
            }
        } else {
            lemma_string_fails_on(b, j + 1);
        }
    }
}

/// No `*/` from `j` is none from any later `k`.
proof fn lemma_no_star_slash(b: Seq<u8>, j: int, k: int)
    requires
        0 <= j <= k,
        star_slash(b, j) is None,
    ensures
        star_slash(b, k) is None,
    decreases k - j,
{
    if j < k && j + 1 < b.len() {
        lemma_no_star_slash(b, j + 1, k);
    }
}

/// `line_end` is at or after `j`, inside the source, at a line break or the
/// end.
proof fn lemma_line_end(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        j <= line_end(b, j) <= b.len(),
        line_end(b, j) == b.len() || line_break(b[line_end(b, j)]),
    decreases b.len() - j,
{
    if j < b.len() && !line_break(b[j]) {
        lemma_line_end(b, j + 1);
    }
}

/// The class body scan ends after its start, inside the source, after a `]`.
proof fn lemma_class_body(b: Seq<u8>, j: int)
    requires
        0 <= j,
    ensures
        class_body(b, j) matches Some(e) ==> j < e <= b.len() && b[e - 1] == 0x5Du8,
    decreases b.len() - j,
{
    if 0 <= j < b.len() && !line_break(b[j]) && b[j] != 0x5Du8 {
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() && !line_break(b[j + 1]) {
                lemma_class_body(b, j + 2);
            }
        } else {
            lemma_class_body(b, j + 1);
        }
    }
}

/// A class body that never closes from `j` never closes from after any `[`
/// before the line ends: the scan from `j` reads that `[`, or escapes it, and
/// goes on from the byte after it.
proof fn lemma_class_fails_on(b: Seq<u8>, j: int)
    requires
        0 <= j,
        class_body(b, j) is None,
    ensures
        forall|k: int|
            j <= k < line_end(b, j) && #[trigger] b[k] == 0x5Bu8 ==> class_body(b, k + 1) is None,
    decreases b.len() - j,
{
    if j < b.len() && !line_break(b[j]) {
        assert(line_end(b, j) == line_end(b, j + 1));
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() && !line_break(b[j + 1]) {
                lemma_class_fails_on(b, j + 2);
                assert(line_end(b, j + 1) == line_end(b, j + 2));
            } else if j + 1 < b.len() {
                assert(line_end(b, j + 1) == j + 1);
            }
        } else {
            lemma_class_fails_on(b, j + 1);
            assert(b[j] == 0x5Bu8 ==> class_body(b, j + 1) is None);
        }
    }
}

/// A `[` whose members never close from the byte after it opens no class.
proof fn lemma_class_ref_fails(b: Seq<u8>, k: int)
    requires
        0 <= k < b.len(),
        b[k] == 0x5Bu8,
        class_body(b, k + 1) is None,
    ensures
        class_ref(b, k) is None,
{
    if k + 1 < b.len() && b[k + 1] == 0x5Eu8 {
        assert(class_body(b, k + 1) == class_body(b, k + 2));
    }
}

/// A class that never closes from its `[` at `i` means none does from a `[`
/// from `i` to the end of its line.
proof fn lemma_class_memo(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
        b[i] == 0x5Bu8,
        class_ref(b, i) is None,
    ensures
        forall|k: int| i <= k < line_end(b, i) && #[trigger] b[k] == 0x5Bu8 ==> class_ref(b, k) is None,
{
    let start = class_start(b, i);
    lemma_class_fails_on(b, start);
    lemma_line_end(b, i);
    assert(line_end(b, i) == line_end(b, i + 1));
    if start == i + 2 {
        assert(line_end(b, i + 1) == line_end(b, i + 2));
    }
    assert forall|k: int| i <= k < line_end(b, i) && #[trigger] b[k] == 0x5Bu8 implies class_ref(
        b,
        k,
    ) is None by {
        if k > i {
            assert(k >= start);
            assert(class_body(b, k + 1) is None);
            lemma_class_ref_fails(b, k);
        }
    }
}

/// The end of a string's body from `from`: `string_body`.
fn string_body_end(b: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= b@.len(),
    ensures
        opt(r) == string_body(b@, from as int),
        r matches Some(e) ==> from < e <= b@.len() && b@[e - 1] == 0x22u8,
{
    let len = b.len();
    let mut j = from;
    while j < len
        invariant
            len == b@.len(),
            from <= j <= len,
            string_body(b@, j as int) == string_body(b@, from as int),
        decreases len - j,
    {
        if b[j] == b'"' {
            return Some(j + 1);
        }
        if b[j] == b'\\' {
            if j + 1 >= len {
                return None;
            }
            j += 2;
        } else {
            j += 1;
        }
    }
    None
}

/// The end of a string at `i`: `"([^"\\]|\\.)*"`; unterminated is no token.
fn string_end(s: &str, i: usize, memo: &mut Memo) -> (r: Option<usize>)
    requires
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r) == string_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
{
    let b = s.as_bytes();
    if i >= b.len() || b[i] != b'"' {
        return None;
    }
    if i >= memo.string {
        proof {
            reveal(strings_fail);
        }
        return None;
    }
    let end = string_body_end(b, i + 1);
    if end.is_none() {
        proof {
            lemma_string_fails_on(b@, i + 1);
            reveal(strings_fail);
        }
        memo.string = i;
    } else {
        proof {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(b@, end->Some_0 - 1);
        };
    }
    end
}

/// The first line break at or after `from`, or the end: `line_end`.
fn line_end_of(b: &[u8], from: usize) -> (r: usize)
    requires
        from <= b@.len(),
    ensures
        r == line_end(b@, from as int),
{
    let len = b.len();
    let mut j = from;
    while j < len && b[j] != b'\r' && b[j] != b'\n'
        invariant
            len == b@.len(),
            from <= j <= len,
            line_end(b@, j as int) == line_end(b@, from as int),
        decreases len - j,
    {
        j += 1;
    }
    j
}

/// The index after the first `*/` at or after `from`: `star_slash`.
fn star_slash_at(b: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= b@.len(),
    ensures
        opt(r) == star_slash(b@, from as int),
        r matches Some(e) ==> from + 2 <= e <= b@.len() && b@[e - 1] == 0x2Fu8,
{
    let len = b.len();
    let mut j = from;
    while len - j > 1
        invariant
            len == b@.len(),
            from <= j <= len,
            star_slash(b@, j as int) == star_slash(b@, from as int),
        decreases len - j,
    {
        if b[j] == b'*' && b[j + 1] == b'/' {
            return Some(j + 2);
        }
        j += 1;
    }
    None
}

/// A comment scan's answer, its end as an `int`.
pub open spec fn opt_comment(r: Option<(bool, usize)>) -> Option<(bool, int)> {
    match r {
        Some(c) => Some((c.0, c.1 as int)),
        None => None,
    }
}

/// The end of the block comment whose body starts at `body`, after its `/*`,
/// through the memo.
fn block_comment_end(b: &[u8], body: usize, memo: &mut Memo) -> (r: Option<usize>)
    requires
        2 <= body <= b@.len(),
        memo_ok(*old(memo), b@),
    ensures
        memo_ok(*final(memo), b@),
        opt(r) == star_slash(b@, body as int),
        r matches Some(e) ==> body + 2 <= e <= b@.len() && b@[e - 1] == 0x2Fu8,
{
    let open = body - 2;
    if open >= memo.block {
        proof {
            lemma_no_star_slash(b@, memo.block + 2, body as int);
        }
        return None;
    }
    let close = star_slash_at(b, body);
    if close.is_none() {
        memo.block = open;
    }
    close
}

/// The end of a line comment at `i` (`true`), or of a terminated block comment (`false`; they
/// do not nest).
fn comment_at(s: &str, i: usize, memo: &mut Memo) -> (r: Option<(bool, usize)>)
    requires
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt_comment(r) == comment_ref(s.spec_bytes(), i as int),
        r matches Some(c) ==> i < c.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            c.1 as int,
        ),
{
    let b = s.as_bytes();
    let len = b.len();
    if i >= len || len - i < 2 || b[i] != b'/' {
        return None;
    }
    proof {
        encode_utf8_valid_utf8(s@);
    }
    if b[i + 1] == b'/' {
        let end = line_end_of(b, i);
        proof {
            assert(line_end(b@, i as int) == line_end(b@, i + 1));
            assert(line_end(b@, i + 1) == line_end(b@, i + 2));
            lemma_line_end(b@, i + 2);
            if end < len {
                lemma_ascii_char(b@, end as int);
            } else {
                is_char_boundary_start_end_of_seq(b@);
            }
        }
        return Some((true, end));
    }
    if b[i + 1] != b'*' {
        return None;
    }
    let end = block_comment_end(b, i + 2, memo);
    match end {
        Some(e) => {
            proof {
                lemma_ascii_char(b@, e - 1);
            }
            Some((false, e))
        },
        None => None,
    }
}

/// The end of the class that starts at the `[` at `i`: `class_ref`.
#[expect(clippy::collapsible_if, reason = "Verus takes no let-chains")]
fn class_close(b: &[u8], i: usize) -> (r: Option<usize>)
    requires
        i < b@.len(),
    ensures
        opt(r) == class_ref(b@, i as int),
        r matches Some(e) ==> i < e <= b@.len() && b@[e - 1] == 0x5Du8,
{
    let len = b.len();
    let mut start = i + 1;
    if start < len && b[start] == b'^' {
        start += 1;
    }
    proof {
        lemma_class_body(b@, start as int);
        lemma_class_body(b@, start + 1);
    }
    // A `]` right after `[` or `[^` is a member; if no `]` closes the class, it closes it.
    if start < len && b[start] == b']' {
        if let Some(end) = class_body_end(b, start + 1) {
            return Some(end);
        }
    }
    class_body_end(b, start)
}

/// The end of a class's members from `from`: `class_body`.
fn class_body_end(b: &[u8], from: usize) -> (r: Option<usize>)
    requires
        from <= b@.len(),
    ensures
        opt(r) == class_body(b@, from as int),
{
    let len = b.len();
    let mut j = from;
    while j < len
        invariant
            len == b@.len(),
            from <= j <= len,
            class_body(b@, j as int) == class_body(b@, from as int),
        decreases len - j,
    {
        let c = b[j];
        if c == b']' {
            return Some(j + 1);
        }
        if c == b'\r' || c == b'\n' {
            return None;
        }
        if c == b'\\' {
            if j + 1 >= len || b[j + 1] == b'\r' || b[j + 1] == b'\n' {
                return None;
            }
            j += 2;
        } else {
            j += 1;
        }
    }
    None
}

/// The end of the class that starts at the `[` at `i`, through the memo.
fn class_end(b: &[u8], i: usize, memo: &mut Memo) -> (r: Option<usize>)
    requires
        i < b@.len(),
        b@[i as int] == 0x5Bu8,
        memo_ok(*old(memo), b@),
    ensures
        memo_ok(*final(memo), b@),
        opt(r) == class_ref(b@, i as int),
        r matches Some(e) ==> i < e <= b@.len() && b@[e - 1] == 0x5Du8,
{
    if i >= memo.class.0 && i < memo.class.1 {
        proof {
            reveal(classes_fail);
        }
        return None;
    }
    let end = class_close(b, i);
    if end.is_none() {
        proof {
            lemma_class_memo(b@, i as int);
            reveal(classes_fail);
        }
        memo.class = (i, line_end_of(b, i));
    }
    end
}

/// The end of a regex body at `i`: one or more of a character but `/ \ [` and a line break, an
/// escape, a class. `None` for an empty body.
fn regex_body_end(s: &str, i: usize, memo: &mut Memo) -> (r: Option<usize>)
    requires
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r) == regex_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
{
    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut j = i;
    // The scan stopped at `j`, before the end.
    let mut stopped = false;
    while !stopped && j < len
        invariant
            len == bytes@.len(),
            i <= j,
            j <= len || j == i,
            memo_ok(*memo, bytes@),
            regex_scan(bytes@, j as int) == regex_scan(bytes@, i as int),
            stopped ==> j < len && regex_scan(bytes@, j as int) == j && bytes@[j as int] < 0x80u8,
        decreases (len - j) as int + if stopped { 0int } else { 1int },
    {
        let c = bytes[j];
        if c == b'/' || c == b'\r' || c == b'\n' {
            stopped = true;
        } else if c == b'\\' {
            if j + 1 < len && bytes[j + 1] != b'\r' && bytes[j + 1] != b'\n' {
                j += 2;
            } else {
                stopped = true;
            }
        } else if c == b'[' {
            match class_end(bytes, j, memo) {
                Some(end) => j = end,
                None => stopped = true,
            }
        } else {
            j += 1;
        }
    }
    if j > i {
        proof {
            encode_utf8_valid_utf8(s@);
            is_char_boundary_start_end_of_seq(bytes@);
            if j < len {
                lemma_ascii_char(bytes@, j as int);
            }
        }
        Some(j)
    } else {
        None
    }
}

} // verus!

verus! {

// The driver is proved with Verus too (#2639): every position it moves to is
// a char boundary of the source, every lexeme it emits starts where the last
// one ended and ends after it starts, and the last ends at the source's end,
// so the lexemes tile the source (`lex`). The scanners read bytes; a
// multi-byte character is read through its lead byte (`lead_width`), and the
// one character class that looks past it, the field characters' "beyond
// Latin-1", reads the second byte of a two-byte character.

// rowan's lexeme, opaque: the driver reads only the span `emit` gave it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLexeme(Lexeme);

// The kinds, as they are: the driver matches on them.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExSyntaxKind(K);

/// The bytes lexeme `l` covers, as `emit` made it. Trusted, with `emit`
/// (docs/internal/proofs.md).
pub uninterp spec fn lexeme_span(l: Lexeme) -> (int, int);

/// Pushes a lexeme of `kind` over `start..end` of the source. Trusted: rowan's
/// `TextRange` is outside the proof (docs/internal/proofs.md).
#[verifier::external_body]
fn emit(out: &mut Vec<Lexeme>, kind: K, start: usize, end: usize)
    ensures
        final(out)@.len() == old(out)@.len() + 1,
        final(out)@.drop_last() == old(out)@,
        lexeme_span(final(out)@.last()) == (start as int, end as int),
{
    out.push(Lexeme { kind: kind.raw(), range: range(start, end) });
}

/// The fixed token at `start`: logos's longest match of the punctuation, its
/// kind and end. Trusted: logos's lexer is outside the proof; every token it
/// matches is non-empty ASCII text, so it ends on a char boundary inside the
/// source (docs/internal/proofs.md).
#[verifier::external_body]
fn punct_at(s: &str, start: usize) -> (r: Option<(K, usize)>)
    ensures
        r matches Some(t) ==> start < t.1 <= s.spec_bytes().len() && forall|j: int|
            start <= j < t.1 ==> #[trigger] s.spec_bytes()[j] < 0x80u8,
{
    let mut punct = Punct::lexer(s.get(start..).unwrap_or(""));
    match punct.next() {
        Some(Ok(p)) => Some((p.kind(), start + punct.span().end)),
        _ => None,
    }
}

/// The lexemes tile the source `b`: in order, each non-empty, each starting
/// where the last ended, the first at 0, each ending on a char boundary, and
/// the last at `pos`.
pub open spec fn tiles(spans: Seq<(int, int)>, b: Seq<u8>, pos: int) -> bool {
    &&& spans.len() == 0 ==> pos == 0
    &&& spans.len() > 0 ==> spans[0].0 == 0 && spans.last().1 == pos
    &&& forall|k: int|
        0 <= k < spans.len() ==> #[trigger] spans[k].0 < spans[k].1 && is_char_boundary(
            b,
            spans[k].1,
        )
    &&& forall|k: int| 0 <= k < spans.len() - 1 ==> #[trigger] spans[k].1 == spans[k + 1].0
}

/// `lexemes` tile the source `b` (`tiles`).
pub open spec fn tiled(lexemes: Seq<Lexeme>, b: Seq<u8>) -> bool {
    tiles(lexemes.map_values(|l: Lexeme| lexeme_span(l)), b, b.len() as int)
}

proof fn lemma_tiles_push(spans: Seq<(int, int)>, b: Seq<u8>, pos: int, end: int)
    requires
        tiles(spans, b, pos),
        pos < end,
        is_char_boundary(b, end),
    ensures
        tiles(spans.push((pos, end)), b, end),
{
    let t = spans.push((pos, end));
    assert forall|k: int| 0 <= k < t.len() - 1 implies #[trigger] t[k].1 == t[k + 1].0 by {
        if k == spans.len() - 1 {
            assert(t[k] == spans.last());
        }
    }
    assert forall|k: int| 0 <= k < t.len() implies #[trigger] t[k].0 < t[k].1 && is_char_boundary(
        b,
        t[k].1,
    ) by {
        if k < spans.len() {
            assert(t[k] == spans[k]);
        }
    }
}

// ---- Characters ----------------------------------------------------------------------------

/// The characters `skip_while` keeps: the scanners' classes.
#[derive(Clone, Copy)]
enum Keep {
    /// Whitespace.
    Space,
    /// ASCII digits.
    Digit,
    /// ASCII letters.
    Alpha,
    /// Field characters (`is_field_char`).
    Field,
    /// A parameter's name: field characters and `-`.
    FieldDash,
    /// A saved query's name and an expression pattern's body: field
    /// characters, `* + - /` and `:`.
    FieldPattern,
}

// ---- The scanners' reads (#1231) ------------------------------------------------------------
//
// What a scanner reads is bounded by where runs of characters end: `run_end`,
// the end of the run of field characters from a position, and `prun`, of the
// characters a pattern takes (field characters, `* + - /`, and `:` but before
// `=`). The driver's bound on the reads (`Driver::paid`) is stated over them.

/// `is_space`.
pub open spec fn space(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8 || c == 0x0Au8 || c == 0x0Du8 || c == 0x0Cu8
}

/// `is_alpha`.
pub open spec fn alpha(c: u8) -> bool {
    (0x61u8 <= c && c <= 0x7Au8) || (0x41u8 <= c && c <= 0x5Au8)
}

/// `is_ident`.
pub open spec fn ident(c: u8) -> bool {
    alpha(c) || (0x30u8 <= c && c <= 0x39u8) || c == 0x5Fu8
}

/// `is_pattern_only`.
pub open spec fn pattern_only(c: u8) -> bool {
    c == 0x2Au8 || c == 0x2Bu8 || c == 0x2Du8 || c == 0x2Fu8
}

/// `is_ascii_scan`.
pub open spec fn ascii_scan(c: u8) -> bool {
    c == 0x23u8 || c == 0x25u8 || c == 0x26u8 || c == 0x2Eu8 || c == 0x40u8 || c == 0x5Eu8 || c
        == 0x7Eu8 || c == 0x5Cu8 || ident(c)
}

/// The byte at `i`, or 0 outside `b` (`byte_at`).
pub open spec fn byte(b: Seq<u8>, i: int) -> u8 {
    if 0 <= i < b.len() {
        b[i]
    } else {
        0
    }
}

/// `field_width`: the width of the field character at `i`, else 0.
pub open spec fn field_w(b: Seq<u8>, i: int) -> int {
    if 0 <= i < b.len() {
        let lead = b[i];
        if lead < 0x80u8 {
            if ascii_scan(lead) {
                1
            } else {
                0
            }
        } else if i + lead_width(lead) > b.len() {
            0
        } else if lead == 0xC2u8 {
            let next = b[i + 1];
            if next >= 0xA1u8 && next != 0xABu8 && next != 0xADu8 && next != 0xBBu8 {
                2
            } else {
                0
            }
        } else {
            lead_width(lead)
        }
    } else {
        0
    }
}

/// The end of the run of field characters from `i`.
pub open spec fn run_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && field_w(b, i) > 0 {
        run_end(b, i + field_w(b, i))
    } else {
        i
    }
}

/// A `:` at `i` that a pattern takes: no `=` follows it.
pub open spec fn colon_run(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && b[i] == 0x3Au8 && byte(b, i + 1) != 0x3Du8
}

/// The end of the run of a pattern's characters from `i`.
pub open spec fn prun(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() {
        if field_w(b, i) > 0 {
            prun(b, i + field_w(b, i))
        } else if pattern_only(b[i]) || colon_run(b, i) {
            prun(b, i + 1)
        } else {
            i
        }
    } else {
        i
    }
}

proof fn lemma_runs(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= run_end(b, i) <= prun(b, i) <= b.len(),
    decreases b.len() - i,
{
    if i < b.len() {
        if field_w(b, i) > 0 {
            lemma_runs(b, i + field_w(b, i));
        } else if pattern_only(b[i]) || colon_run(b, i) {
            lemma_runs(b, i + 1);
        }
    }
}

/// A char boundary inside a run of field characters ends where the run does:
/// no boundary falls inside a character.
proof fn lemma_run_within(b: Seq<u8>, p: int, q: int)
    requires
        vstd::utf8::valid_utf8(b),
        0 <= p <= q <= run_end(b, p),
        q <= b.len(),
        is_char_boundary(b, p),
        is_char_boundary(b, q),
    ensures
        run_end(b, q) == run_end(b, p),
    decreases q - p,
{
    if p < q {
        let w = field_w(b, p);
        assert(w > 0);
        assert(w == lead_width(b[p]));
        lemma_char_within(b, p, q);
        lemma_char_end(b, p);
        lemma_run_within(b, p + w, q);
    }
}

/// Where the reads end, `f`, stays within the run of field characters from
/// `a` past any later boundary `p`: within the run from `p`, or one past `p`.
proof fn lemma_forward(b: Seq<u8>, a: int, p: int, f: int)
    requires
        vstd::utf8::valid_utf8(b),
        0 <= a <= p <= b.len(),
        is_char_boundary(b, a),
        is_char_boundary(b, p),
        f <= run_end(b, a) + 1,
    ensures
        f <= p + 1 || f <= run_end(b, p) + 1,
{
    if p <= run_end(b, a) {
        lemma_run_within(b, a, p);
    }
}

/// The length of `s` in bytes.
#[expect(clippy::needless_as_bytes, reason = "Verus bounds a slice's length, not a str's")]
fn text_len(s: &str) -> (r: usize)
    ensures
        r == s.spec_bytes().len(),
{
    s.as_bytes().len()
}

/// `c` is whitespace.
fn is_space(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == space(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0Cu8
}

#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not ranges")]
fn is_digit(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == (0x30u8 <= c && c <= 0x39u8),
{
    b'0' <= c && c <= b'9'
}

#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not ranges")]
fn is_alpha(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == alpha(c),
{
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
}

fn is_ident(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == ident(c),
{
    is_alpha(c) || is_digit(c) || c == b'_'
}

/// The characters a pattern adds to the field characters (`:` is handled apart).
fn is_pattern_only(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == pattern_only(c),
{
    c == b'*' || c == b'+' || c == b'-' || c == b'/'
}

/// An ASCII field character (`is_scan_char` below U+0080).
fn is_ascii_scan(c: u8) -> (r: bool)
    ensures
        r ==> c < 0x80u8,
        r == ascii_scan(c),
{
    c == b'#' || c == b'%' || c == b'&' || c == b'.' || c == b'@' || c == b'^' || c == b'~' || c
        == b'\\' || is_ident(c)
}

/// The width of the character at `i` when it is a field character, else 0.
///
/// Appendix C `FieldChar`: "other Unicode up to U+FFFF", read in UTF-16 code
/// units as LogScale's JVM lexer reads it, so a character above U+FFFF (two
/// surrogates, each below it) is a field character too. It is the scanner's
/// `is_scan_char`: a word and the scanner must agree on where a run of field
/// characters ends, or the scanner re-reads the whole run at each character
/// the word refuses (quadratic, #1231). Beyond ASCII that is any character
/// from U+00A1 but U+00AB, U+00AD and U+00BB: a two-byte character led by
/// `0xC2` is U+0080 to U+00BF, its second byte the code point; every later
/// lead byte is past U+00BF.
fn field_width(s: &str, i: usize) -> (r: usize)
    requires
        i < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r > 0 ==> i + r <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            i + r,
        ),
        r > 0 && s.spec_bytes()[i as int] < 0x80u8 ==> r == 1,
        r == field_w(s.spec_bytes(), i as int),
{
    let bytes = s.as_bytes();
    let lead = bytes[i];
    proof {
        encode_utf8_valid_utf8(s@);
        lemma_char_end(bytes@, i as int);
    }
    if lead < 0x80 {
        if is_ascii_scan(lead) {
            proof {
                lemma_ascii_char(bytes@, i as int);
            }
            1
        } else {
            0
        }
    } else {
        let width: usize = if lead < 0xE0 {
            2
        } else if lead < 0xF0 {
            3
        } else {
            4
        };
        if lead == 0xC2 {
            let next = bytes[i + 1];
            if next >= 0xA1 && next != 0xAB && next != 0xAD && next != 0xBB {
                width
            } else {
                0
            }
        } else {
            width
        }
    }
}

/// The width of the character at `i` when `keep` keeps it, else 0.
fn kept(s: &str, i: usize, keep: Keep) -> (r: usize)
    requires
        i < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r > 0 ==> i + r <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            i + r,
        ),
        keep is Field ==> r == field_w(s.spec_bytes(), i as int),
        keep is Alpha && r > 0 ==> alpha(s.spec_bytes()[i as int]),
{
    let c = s.as_bytes()[i];
    let ascii = match keep {
        Keep::Space => is_space(c),
        Keep::Digit => is_digit(c),
        Keep::Alpha => is_alpha(c),
        Keep::Field => false,
        Keep::FieldDash => c == b'-',
        Keep::FieldPattern => is_pattern_only(c) || c == b':',
    };
    if ascii {
        proof {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(s.spec_bytes(), i as int);
        }
        return 1;
    }
    match keep {
        Keep::Field | Keep::FieldDash | Keep::FieldPattern => field_width(s, i),
        _ => 0,
    }
}

/// `from` advanced over the characters `keep` keeps.
fn skip_while(s: &str, from: usize, keep: Keep) -> (r: usize)
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        from <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
        keep is Field ==> r == run_end(s.spec_bytes(), from as int),
        keep is Alpha && r > from ==> alpha(s.spec_bytes()[from as int]),
{
    let len = text_len(s);
    let mut i = from;
    while i < len
        invariant
            len == s.spec_bytes().len(),
            from <= i <= len,
            is_char_boundary(s.spec_bytes(), i as int),
            keep is Field ==> run_end(s.spec_bytes(), i as int) == run_end(
                s.spec_bytes(),
                from as int,
            ),
            keep is Alpha && i > from ==> alpha(s.spec_bytes()[from as int]),
        ensures
            keep is Field ==> run_end(s.spec_bytes(), i as int) == i,
        decreases len - i,
    {
        let w = kept(s, i, keep);
        if w == 0 {
            break;
        }
        i += w;
    }
    i
}

/// The byte at `i`, or 0 past the end (no scanner stops at a NUL).
fn byte_at(s: &str, i: usize) -> (r: u8)
    ensures
        s.spec_bytes().len() <= usize::MAX,
        i < s.spec_bytes().len() ==> r == s.spec_bytes()[i as int],
        i >= s.spec_bytes().len() ==> r == 0,
{
    let b = s.as_bytes();
    if i < b.len() {
        b[i]
    } else {
        0
    }
}

/// An ASCII byte at `i` is a character: boundaries before and after it.
proof fn lemma_ascii_at(s: &str, i: int)
    requires
        0 <= i < s.spec_bytes().len(),
        s.spec_bytes()[i] < 0x80u8,
    ensures
        is_char_boundary(s.spec_bytes(), i),
        is_char_boundary(s.spec_bytes(), i + 1),
{
    encode_utf8_valid_utf8(s@);
    lemma_ascii_char(s.spec_bytes(), i);
}

/// `(\[[0-9]*\][FIELD_CHAR]*)*` after a word or a tag: `a[0].b[]`.
fn index_tail(s: &str, from: usize) -> (r: usize)
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        from <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
{
    let len = text_len(s);
    let mut i = from;
    while i < len && byte_at(s, i) == b'['
        invariant
            len == s.spec_bytes().len(),
            from <= i <= len,
            is_char_boundary(s.spec_bytes(), i as int),
        decreases len - i,
    {
        proof {
            lemma_ascii_at(s, i as int);
        }
        let j = skip_while(s, i + 1, Keep::Digit);
        if byte_at(s, j) != b']' {
            break;
        }
        proof {
            lemma_ascii_at(s, j as int);
        }
        i = skip_while(s, j + 1, Keep::Field);
    }
    i
}

/// The end of a `_word` at `i`: a field character but `#`, field characters, array indexes.
fn word_end(s: &str, i: usize) -> (r: Option<usize>)
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        r matches Some(e) ==> e >= run_end(s.spec_bytes(), i as int),
        field_w(s.spec_bytes(), i as int) > 0 && s.spec_bytes()[i as int] != 0x23u8 ==> r is Some,
{
    if i >= text_len(s) || byte_at(s, i) == b'#' {
        return None;
    }
    let w = field_width(s, i);
    if w == 0 {
        return None;
    }
    let j = skip_while(s, i + w, Keep::Field);
    Some(index_tail(s, j))
}

/// The end of a `tag` at `i`: `#`, field characters, array indexes.
fn tag_end(s: &str, i: usize) -> (r: Option<usize>)
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        r matches Some(e) ==> e >= run_end(s.spec_bytes(), i as int),
        i < s.spec_bytes().len() && s.spec_bytes()[i as int] == 0x23u8 ==> r is Some,
{
    if i >= text_len(s) || byte_at(s, i) != b'#' {
        return None;
    }
    proof {
        lemma_ascii_at(s, i as int);
    }
    Some(index_tail(s, skip_while(s, i + 1, Keep::Field)))
}

/// Digits from `from`, when there is one.
fn digits(s: &str, from: usize) -> (r: Option<usize>)
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        r matches Some(e) ==> from < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
{
    let end = skip_while(s, from, Keep::Digit);
    if end > from {
        Some(end)
    } else {
        None
    }
}

/// The end of a `number` at `i`: `-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?`.
fn number_end(s: &str, i: usize) -> (r: Option<usize>)
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
{
    let start = if byte_at(s, i) == b'-' {
        proof {
            lemma_ascii_at(s, i as int);
        }
        i + 1
    } else {
        i
    };
    let mut end = digits(s, start)?;
    if byte_at(s, end) == b'.' {
        proof {
            lemma_ascii_at(s, end as int);
        }
        if let Some(frac) = digits(s, end + 1) {
            end = frac;
        }
    }
    let e = byte_at(s, end);
    if e == b'e' || e == b'E' {
        proof {
            lemma_ascii_at(s, end as int);
        }
        let signed = byte_at(s, end + 1);
        let sign = if signed == b'+' || signed == b'-' {
            proof {
                lemma_ascii_at(s, end + 1);
            }
            end + 2
        } else {
            end + 1
        };
        if let Some(exp) = digits(s, sign) {
            end = exp;
        }
    }
    Some(end)
}

/// The end of an `_expression_pattern` at `i`: `*` or a sign, then field characters and
/// `* + - : /`.
fn expr_pattern_end(s: &str, i: usize) -> (r: Option<usize>)
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
{
    let c = byte_at(s, i);
    if c == b'*' {
        proof {
            lemma_ascii_at(s, i as int);
        }
        Some(skip_while(s, i + 1, Keep::FieldPattern))
    } else if c == b'+' || c == b'-' {
        proof {
            lemma_ascii_at(s, i as int);
        }
        let end = skip_while(s, i + 1, Keep::FieldPattern);
        if end > i + 1 {
            Some(end)
        } else {
            None
        }
    } else {
        None
    }
}

/// Whether `start..end` of `s` is `word`, in ASCII case when `fold`.
fn text_is(s: &str, start: usize, end: usize, word: &str, fold: bool) -> bool {
    let bytes = s.as_bytes();
    let want = word.as_bytes();
    if end < start || end > bytes.len() || end - start != want.len() {
        return false;
    }
    let mut at = 0;
    while at < want.len()
        invariant
            end <= bytes@.len(),
            end - start == want@.len(),
            at <= want@.len(),
        decreases want@.len() - at,
    {
        let got = bytes[start + at];
        let got = if fold {
            lower(got)
        } else {
            got
        };
        if got != want[at] {
            return false;
        }
        at += 1;
    }
    true
}



// ---- The scanner ---------------------------------------------------------------------------

/// What the grammar accepts next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// A step or a filter starts, or one follows another: free text, a call and an assignment
    /// are all valid.
    Step,
    /// After an assignment with no pipe: only a call or another assignment may follow (a filter
    /// there would make `x := a - 1` read `x := a` and the free text `- 1`).
    AfterAssign,
    /// A `match` guard: a pattern, a regex, a parameter or a call.
    Guard,
    /// After `=`, `!=` or `like`, and in saved-query arguments: a value.
    Value,
    /// After `<`, `<=`, `>` or `>=`: a number, a string or a parameter.
    Cmp,
    /// After `<=>` of a link constraint: a field.
    Link,
    /// The name of a parameter in `?{name=default}`.
    PName,
    /// An operand of an expression; `elem` when an assignment may start too (an array element).
    Operand { elem: bool },
    /// An operator, a separator or a closing bracket.
    After,
    /// The name of a saved-query argument.
    ArgName,
}

/// What an open bracket is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Frame {
    /// A group of filters.
    ParenFilter,
    /// A group in an expression.
    ParenExpr,
    /// The arguments of a function call.
    Func,
    /// The arguments of a saved query.
    Saved,
    /// `case { ... }`.
    Case,
    /// `field match { ... }`.
    Match,
    /// `{ pipeline }` in an expression.
    Subquery,
    /// `?{name=default}`.
    Param,
    /// `[ ... ]`.
    Brack,
    /// The value of an assignment, which ends where no operator follows.
    Rhs,
}

/// A bracket and the mode that follows its close.
#[derive(Clone, Copy, Debug)]
struct Open {
    frame: Frame,
    ret: Mode,
}

/// The last token, for the few places that look back.
#[derive(Clone, Copy, Debug)]
struct Prev {
    kind: K,
    end: usize,
    is_match: bool,
    saved_name: bool,
}

/// What the scanner may return where it is called.
#[derive(Clone, Copy, Debug)]
#[expect(clippy::struct_excessive_bools, reason = "the scanner's four valid symbols")]
struct Flags {
    free: bool,
    value: bool,
    function: bool,
    assign: bool,
}

/// The shape of the word `scan` reads: an identifier, `ident:ident`, or anything else.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Ident1,
    Colon,
    Ident2,
    Other,
}

/// What `scan_word` read: the run of scan characters and what it looked like.
struct ScanRun {
    shape: Shape,
    has_pattern_char: bool,
    before_assign: bool,
    length: usize,
    /// The first three characters, lowercased (for the keyword check; 0 for
    /// one beyond ASCII, which no keyword has).
    word: (u8, u8, u8),
    /// The last two characters' first bytes.
    last: u8,
    before_last: u8,
    /// Where the scan stopped.
    i: usize,
    /// The end of the word.
    end: usize,
    /// The characters read.
    read: usize,
}

/// `c` in ASCII lower case.
#[expect(clippy::manual_range_contains, reason = "Verus reads comparisons, not ranges")]
fn lower(c: u8) -> u8 {
    if b'A' <= c && c <= b'Z' {
        c + 32
    } else {
        c
    }
}

/// Reads the run of scan characters `scan` classifies, from `start`.
#[expect(clippy::too_many_lines, reason = "one loop, with the invariants its proof needs")]
fn scan_word(s: &str, start: usize, flags: Flags) -> (r: ScanRun)
    requires
        start < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        start <= r.end <= r.i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.end as int),
        is_char_boundary(s.spec_bytes(), r.i as int),
        r.length > 0 ==> start < r.end,
        r.read <= r.i - start + 1,
        start + r.read <= r.end + 1,
        r.read >= 1,
        flags.free || flags.value ==> r.end == prun(s.spec_bytes(), start as int),
        (flags.free || flags.value) && !r.has_pattern_char ==> r.end == run_end(
            s.spec_bytes(),
            start as int,
        ),
        (flags.free || flags.value) && r.length == 0 ==> !r.has_pattern_char,
        !(flags.free || flags.value) ==> r.end >= run_end(s.spec_bytes(), start as int) || (
        r.shape is Other && !flags.assign),
        !(flags.free || flags.value) ==> r.end <= run_end(s.spec_bytes(), start as int) || (
        colon_run(s.spec_bytes(), run_end(s.spec_bytes(), start as int)) && r.end <= run_end(
            s.spec_bytes(),
            run_end(s.spec_bytes(), start as int) + 1,
        )),
{
    let want_pattern = flags.free || flags.value;
    let want_assign = flags.assign;
    let b = s.as_bytes();
    let len = b.len();
    let mut shape = if is_alpha(b[start]) {
        Shape::Ident1
    } else {
        Shape::Other
    };
    let mut has_pattern_char = false;
    let mut before_assign = false;
    let mut length = 0usize;
    let mut word = (0u8, 0u8, 0u8);
    let (mut last, mut before_last) = (0u8, 0u8);
    let (mut i, mut end) = (start, start);
    let mut read = 0usize;
    // Without a pattern, the segment after the one `:` the word may pass.
    let ghost mut seg: int = start as int;
    while i < len
        invariant_except_break
            read <= i - start,
            end == i,
            want_pattern ==> prun(b@, i as int) == prun(b@, start as int),
            want_pattern && !has_pattern_char ==> run_end(b@, i as int) == run_end(
                b@,
                start as int,
            ),
            !want_pattern ==> run_end(b@, i as int) == run_end(b@, seg),
        invariant
            len == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            want_pattern == (flags.free || flags.value),
            want_assign == flags.assign,
            start < len,
            start <= end <= i <= len,
            is_char_boundary(s.spec_bytes(), end as int),
            is_char_boundary(s.spec_bytes(), i as int),
            length > 0 ==> start < end,
            length <= i - start,
            i > start ==> read >= 1,
            want_pattern && length == 0 ==> !has_pattern_char,
            !want_pattern ==> start <= seg <= i,
            !want_pattern && seg != start ==> seg == run_end(b@, start as int) + 1 && colon_run(
                b@,
                seg - 1,
            ) && !(shape is Ident1),
        ensures
            read <= i - start + 1,
            start + read <= end + 1,
            read >= 1,
            want_pattern ==> end == prun(b@, start as int),
            want_pattern && !has_pattern_char ==> end == run_end(b@, start as int),
            want_pattern && length == 0 ==> !has_pattern_char,
            !want_pattern ==> seg <= end <= run_end(b@, seg) && (end == run_end(b@, seg) || (
            shape is Other && !want_assign)),
            !want_pattern && seg != start ==> seg == run_end(b@, start as int) + 1 && colon_run(
                b@,
                seg - 1,
            ),
        decreases len - i,
    {
        let c = b[i];
        read += 1;
        if c == b':' {
            proof {
                lemma_ascii_at(s, i as int);
            }
            i += 1;
            if byte_at(s, i) == b'=' {
                before_assign = true;
                break;
            }
            shape = if matches!(shape, Shape::Ident1) {
                Shape::Colon
            } else {
                Shape::Other
            };
            has_pattern_char = true;
            // Without a pattern to read, only an assignment's field (no
            // pattern character) or a call's name (`a` or `a:b`) is a token:
            // past a second colon neither can be, so reading on to the end of
            // the run would find nothing, and the word stops at this colon:
            // the run's next segment would re-read the rest (quadratic).
            if !want_pattern && matches!(shape, Shape::Other) {
                break;
            }
            proof {
                if !want_pattern {
                    seg = i as int;
                }
            };
        } else {
            let field = field_width(s, i);
            let pattern = want_pattern && is_pattern_only(c);
            if field == 0 && !pattern {
                break;
            }
            if !is_ident(c) {
                shape = Shape::Other;
                if !want_pattern && !want_assign {
                    proof {
                        lemma_runs(b@, i as int);
                    }
                    break;
                }
            } else if matches!(shape, Shape::Colon) {
                shape = if is_alpha(c) {
                    Shape::Ident2
                } else {
                    Shape::Other
                };
            }
            if is_pattern_only(c) {
                has_pattern_char = true;
            }
            let folded = if c < 0x80 {
                lower(c)
            } else {
                0
            };
            if length == 0 {
                word.0 = folded;
            } else if length == 1 {
                word.1 = folded;
            } else if length == 2 {
                word.2 = folded;
            }
            if field > 0 {
                i += field;
            } else {
                proof {
                    lemma_ascii_at(s, i as int);
                }
                i += 1;
            }
        }
        length += 1;
        before_last = last;
        last = c;
        end = i;
    }
    proof {
        lemma_runs(b@, start as int);
        if !want_pattern && seg != start {
            lemma_runs(b@, seg);
        }
    }
    ScanRun { shape, has_pattern_char, before_assign, length, word, last, before_last, i, end, read }
}

/// `scanner.c`: the tokens a regular expression cannot read because they depend on what
/// follows. Returns the token (`WORD` is the field of an assignment), its end, and the
/// characters the scan read.
fn scan(s: &str, start: usize, flags: Flags) -> (r: (Option<(K, usize)>, usize))
    requires
        start <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        r.0 matches Some(t) ==> start < t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            t.1 as int,
        ),
        r.1 > 0 ==> start < s.spec_bytes().len() && (flags.free || flags.value || flags.function
            || flags.assign),
        (flags.free || flags.value) && r.1 > 0 ==> s.spec_bytes()[start as int] != 0x2Fu8 && start
            + r.1 <= prun(s.spec_bytes(), start as int) + 1,
        r.0 matches Some(t) ==> ((flags.free || flags.value) ==> t.1 == prun(
            s.spec_bytes(),
            start as int,
        ) && start + r.1 <= t.1 + 1),
        (flags.free || flags.value) && r.0 is None && r.1 > 0 ==> prun(s.spec_bytes(), start as int)
            == run_end(s.spec_bytes(), start as int) && start + r.1 <= run_end(
            s.spec_bytes(),
            start as int,
        ) + 1,
        (flags.free || flags.value) && start < s.spec_bytes().len() && s.spec_bytes()[start as int]
            != 0x2Fu8 && prun(s.spec_bytes(), start as int) > start ==> r.1 > 0,
        !(flags.free || flags.value) && r.1 > 0 ==> field_w(s.spec_bytes(), start as int) > 0,
        r.0 matches Some(t) ==> (!(flags.free || flags.value) ==> t.1 >= run_end(
            s.spec_bytes(),
            start as int,
        ) && start + r.1 <= t.1 + 1),
        !(flags.free || flags.value) && r.0 is None ==> start + r.1 <= run_end(
            s.spec_bytes(),
            start as int,
        ) + 1 || (colon_run(s.spec_bytes(), run_end(s.spec_bytes(), start as int)) && start + r.1
            <= run_end(s.spec_bytes(), run_end(s.spec_bytes(), start as int) + 1) + 1),
{
    proof {
        lemma_runs(s.spec_bytes(), start as int);
    }
    let want_pattern = flags.free || flags.value;
    let want_function = flags.function || flags.free;
    let want_assign = flags.assign;
    if !want_function && !want_pattern && !want_assign || start >= text_len(s) {
        return (None, 0);
    }
    let first = byte_at(s, start);
    let field = field_width(s, start) > 0;
    if want_pattern {
        if first == b'/' || !(field || is_pattern_only(first) || first == b':') {
            return (None, 0);
        }
    } else if !(is_alpha(first) || want_assign && first != b'#' && field) {
        return (None, 0);
    }
    let run = scan_word(s, start, flags);
    let read = run.read;
    if run.length == 0 {
        return (None, read);
    }
    let i = run.i;
    let end = run.end;
    let mut before_assign = run.before_assign;
    // What directly follows the word, before any look past blanks below.
    let after_word = byte_at(s, i);
    if want_assign && !run.has_pattern_char {
        // `name :=`: blanks may stand between the name and `:=`.
        if !before_assign {
            let j = skip_while(s, i, Keep::Space);
            if byte_at(s, j) == b':' {
                before_assign = byte_at(s, j + 1) == b'=';
            }
        }
        if before_assign {
            return (Some((K::ASSIGN_FIELD_TOKEN, end)), read);
        }
    }
    if want_function && !before_assign && matches!(run.shape, Shape::Ident1 | Shape::Ident2)
        && after_word == b'(' {
        let (w0, w1, w2) = run.word;
        let keyword = (run.length == 3 && (w0 == b'a' && w1 == b'n' && w2 == b'd' || w0 == b'n'
            && w1 == b'o' && w2 == b't')) || (run.length == 2 && w0 == b'o' && w1 == b'r');
        if !keyword {
            return (Some((K::FUNCTION_NAME_TOKEN, end)), read);
        }
    }
    if !want_pattern {
        return (None, read);
    }
    if run.last == b'/' && run.before_last == b'/' {
        return (Some((K::PATTERN_ERROR, end)), read);
    }
    if run.has_pattern_char {
        (Some((K::PATTERN, end)), read)
    } else {
        (None, read)
    }
}



// ---- The driver ----------------------------------------------------------------------------

/// Lexes `source`: every byte is in exactly one lexeme (`tiled`).
pub fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    lex_driver(source).out
}

/// The driver once it has lexed `source`: its lexemes tile the source, and
/// the characters the scanner read (`scanned`) are at most three per byte of
/// the source, and one (#1231).
fn lex_driver(source: &str) -> (d: Driver)
    ensures
        tiled(d.out@, source.spec_bytes()),
        d.scanned@ <= 3 * source.spec_bytes().len() + 1,
{
    let mut driver = Driver {
        pos: 0,
        out: Vec::new(),
        spans: Ghost(Seq::empty()),
        stack: Vec::new(),
        mode: Mode::Step,
        prev: Prev { kind: K::EOF, end: 0, is_match: false, saved_name: false },
        was_field: false,
        calls_ok: true,
        field_calls: false,
        call_ret: Mode::Step,
        memo: Memo::NONE,
        scanned: Ghost(0),
        #[cfg(test)]
        reads: 0,
        front: Ghost(0),
    };
    let _ = byte_at(source, 0);
    proof {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
        lemma_none_ok(source.spec_bytes());
    }
    driver.run(source);
    proof {
        assert(driver.front@ <= source.spec_bytes().len() + 1);
        let spans = driver.spans@;
        let mapped = driver.out@.map_values(|l: Lexeme| lexeme_span(l));
        assert(mapped =~= spans);
    }
    driver
}

struct Driver {
    pos: usize,
    out: Vec<Lexeme>,
    /// The spans of `out` (ghost).
    spans: Ghost<Seq<(int, int)>>,
    stack: Vec<Open>,
    mode: Mode,
    prev: Prev,
    /// The last token was a word, tag or string read as a step's possible field.
    was_field: bool,
    /// A call step (`=~`, `<=>`) may start here: after a pipe, a call or an assignment, not
    /// after a filter. tree-sitter reads `a b =~ f()` as `a`, `b = ~`, then a call.
    calls_ok: bool,
    /// `calls_ok` when the possible field was read.
    field_calls: bool,
    /// The mode after the call whose name was just read.
    call_ret: Mode,
    memo: Memo,
    /// The characters the scanner read (ghost): the proof's count.
    scanned: Ghost<int>,
    /// The characters the scanner read, counted at run time in test builds
    /// only, where `lex_counting` returns them: added to with `scanned`, from
    /// the same `read`.
    #[cfg(test)]
    reads: usize,
    /// Where the scanner's reads end: one past the last byte any scan read
    /// (ghost).
    front: Ghost<int>,
}

/// The modes where the scanner reads a pattern (`Flags::free` or `value`).
spec fn pattern_mode(m: Mode) -> bool {
    m is Step || m is Guard || m is Value || m is PName
}

impl Driver {
    /// The lexemes so far tile the source up to `pos`, a char boundary.
    spec fn wf(&self, s: &str) -> bool {
        let b = s.spec_bytes();
        &&& b.len() <= usize::MAX
        &&& self.pos <= b.len()
        &&& is_char_boundary(b, self.pos as int)
        &&& memo_ok(self.memo, b)
        &&& tiles(self.spans@, b, self.pos as int)
        &&& self.out@.len() == self.spans@.len()
        &&& forall|k: int|
            0 <= k < self.out@.len() ==> lexeme_span(#[trigger] self.out@[k]) == self.spans@[k]
    }

    /// The lexing state is as in `old`: only the modes changed.
    spec fn kept(&self, old: &Self) -> bool {
        &&& self.pos == old.pos
        &&& self.out@ == old.out@
        &&& self.spans@ == old.spans@
        &&& self.memo == old.memo
        &&& self.same_reads(old)
    }

    /// The reads are as in `old`.
    spec fn same_reads(&self, old: &Self) -> bool {
        &&& self.scanned@ == old.scanned@
        &&& self.front@ == old.front@
    }

    /// The scanner's reads are paid for (#1231): two for each byte before
    /// `pos`, and one for each byte up to `front`.
    spec fn paid(&self, s: &str) -> bool {
        let f = self.front@;
        let p = self.pos as int;
        &&& 0 <= f <= s.spec_bytes().len() + 1
        &&& self.scanned@ <= 2 * p + if f > p {
            f
        } else {
            p
        }
    }

    /// The reads end near `pos`, or within the run the next scan reads in any
    /// case: within the run of field characters from `pos` (a word reads them
    /// all), or from just past the `:` at `pos`, or, in a pattern mode, within
    /// the pattern from `pos` (the scan there reads it all).
    spec fn shape(&self, s: &str) -> bool {
        let b = s.spec_bytes();
        let p = self.pos as int;
        let f = self.front@;
        ||| f <= p + 1
        ||| f <= run_end(b, p) + 1
        ||| colon_run(b, p) && f <= run_end(b, p + 1) + 1
        ||| pattern_mode(self.mode) && p < b.len() && b[p] != 0x2Fu8 && f <= prun(b, p) + 1
    }

    fn run(&mut self, s: &str)
        requires
            old(self).wf(s),
            old(self).paid(s),
            old(self).shape(s),
        ensures
            final(self).wf(s),
            final(self).pos == s.spec_bytes().len(),
            final(self).paid(s),
    {
        let len = text_len(s);
        while self.pos < len
            invariant
                len == s.spec_bytes().len(),
                self.wf(s),
                self.paid(s),
                self.shape(s),
            decreases len - self.pos,
        {
            let ghost before = *self;
            if self.trivia(s) {
                proof {
                    // Trivia starts on no field or pattern character: the
                    // reads end at `pos` or one past it.
                    let b = s.spec_bytes();
                    let p = before.pos as int;
                    assert(field_w(b, p) == 0);
                    assert(run_end(b, p) == p);
                    assert(!colon_run(b, p));
                    assert(b[p] != 0x2Fu8 ==> prun(b, p) == p);
                }
                continue;
            }
            if matches!(self.mode, Mode::After) {
                self.settle(s);
            }
            self.token(s);
        }
    }

    /// Whitespace and comments, valid everywhere.
    fn trivia(&mut self, s: &str) -> (r: bool)
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
        ensures
            final(self).wf(s),
            r ==> final(self).pos > old(self).pos,
            !r ==> final(self).pos == old(self).pos,
            final(self).same_reads(old(self)),
            final(self).mode == old(self).mode,
            r ==> space(s.spec_bytes()[old(self).pos as int]) || s.spec_bytes()[old(self).pos as int]
                == 0x2Fu8,
    {
        let start = self.pos;
        let (kind, end) = if is_space(byte_at(s, start)) {
            proof {
                lemma_ascii_at(s, start as int);
            }
            (K::WHITESPACE, skip_while(s, start + 1, Keep::Space))
        } else {
            match comment_at(s, start, &mut self.memo) {
                Some((true, end)) => (K::LINE_COMMENT, end),
                Some((false, end)) => (K::BLOCK_COMMENT, end),
                None => return false,
            }
        };
        self.emit_to(s, kind, end);
        true
    }

    /// Emits a lexeme from `self.pos` to `end`.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "ghost: the proof reads `s`, a build erases it")
    )]
    fn emit_to(&mut self, s: &str, kind: K, end: usize)
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos == end,
            final(self).mode == old(self).mode,
            final(self).stack@ == old(self).stack@,
            final(self).prev == old(self).prev,
            final(self).same_reads(old(self)),
    {
        let ghost spans = self.spans@;
        emit(&mut self.out, kind, self.pos, end);
        proof {
            lemma_tiles_push(spans, s.spec_bytes(), self.pos as int, end as int);
            assert forall|k: int| 0 <= k < self.out@.len() implies lexeme_span(
                #[trigger] self.out@[k],
            ) == spans.push((self.pos as int, end as int))[k] by {
                if k < spans.len() {
                    assert(self.out@[k] == self.out@.drop_last()[k]);
                }
            }
        }
        self.spans = Ghost(spans.push((self.pos as int, end as int)));
        self.pos = end;
    }

    /// Emits a token from `self.pos` to `end`.
    fn push(&mut self, s: &str, kind: K, end: usize)
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos == end,
            final(self).same_reads(old(self)),
            final(self).mode == old(self).mode,
    {
        let is_match = matches!(kind, K::WORD) && text_is(s, self.pos, end, "match", false);
        self.prev = Prev { kind, end, is_match, saved_name: false };
        self.emit_to(s, kind, end);
        self.was_field = false;
    }

    fn top(&self) -> Option<Frame> {
        let n = self.stack.len();
        if n == 0 {
            None
        } else {
            Some(self.stack[n - 1].frame)
        }
    }

    fn flags(&self) -> (r: Flags)
        ensures
            r.free || r.value <==> pattern_mode(self.mode),
            r.free || r.value || r.function || r.assign ==> !(self.mode is Cmp) && !(
            self.mode is After),
    {
        let none = Flags { free: false, value: false, function: false, assign: false };
        match self.mode {
            Mode::Step => Flags { free: true, value: false, function: true, assign: true },
            Mode::Guard => Flags { free: true, value: false, function: true, assign: false },
            Mode::AfterAssign => Flags { free: false, value: false, function: true, assign: true },
            Mode::Value | Mode::PName => Flags { value: true, ..none },
            Mode::Operand { elem } => Flags { function: true, assign: elem, ..none },
            Mode::Cmp | Mode::Link | Mode::After | Mode::ArgName => none,
        }
    }

    /// The mode after a value in the current mode.
    fn after_atom(&mut self)
        ensures
            final(self).kept(old(self)),
            (old(self).mode is Step || old(self).mode is Guard || old(self).mode is Value) ==> (
            final(self).mode is Step || final(self).mode is After),
    {
        self.mode = self.after_atom_mode();
    }

    fn after_atom_mode(&self) -> (r: Mode)
        ensures
            (self.mode is Step || self.mode is Guard || self.mode is Value) ==> (r is Step
                || r is After),
    {
        match self.mode {
            Mode::Step | Mode::Guard | Mode::Cmp | Mode::Link => Mode::Step,
            Mode::AfterAssign => Mode::AfterAssign,
            Mode::Value => match self.top() {
                Some(Frame::Saved | Frame::Param) => Mode::After,
                _ => Mode::Step,
            },
            Mode::PName | Mode::Operand { .. } | Mode::ArgName | Mode::After => Mode::After,
        }
    }

    /// Whether the next token continues an expression: a binary operator.
    fn continues(&self, s: &str) -> bool {
        let c = byte_at(s, self.pos);
        let d = if self.pos < text_len(s) {
            byte_at(s, self.pos + 1)
        } else {
            0
        };
        (c == b'=' || c == b'!') && d == b'=' || c == b'<' || c == b'>' || c == b'+' || c == b'-'
            || c == b'*' || c == b'/' || c == b'%'
    }

    /// An assignment's value ends where no operator follows it.
    fn settle(&mut self, s: &str)
        ensures
            final(self).kept(old(self)),
    {
        while matches!(self.mode, Mode::After) && matches!(self.top(), Some(Frame::Rhs))
            && !self.continues(s)
            invariant
                self.kept(old(self)),
            decreases self.stack@.len(),
        {
            match self.stack.pop() {
                Some(open) => {
                    self.mode = open.ret;
                    // An assignment is a step: a call step may follow.
                    self.calls_ok = true;
                },
                None => break,
            }
        }
    }

    fn token(&mut self, s: &str)
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
            old(self).paid(s),
            old(self).shape(s),
        ensures
            final(self).wf(s),
            final(self).pos > old(self).pos,
            final(self).paid(s),
            final(self).shape(s),
    {
        let start = self.pos;
        let was_field = self.was_field;
        let ghost f0 = self.front@;
        let ghost scanned0 = self.scanned@;
        let flags = self.flags();
        let (scanned, read) = scan(s, start, flags);
        self.scanned = Ghost(self.scanned@ + read);
        #[cfg(test)]
        {
            self.reads = self.reads.saturating_add(read);
        }
        if read > 0 {
            let ghost reach = start + read;
            let ghost f1 = if reach > f0 {
                reach
            } else {
                f0
            };
            self.front = Ghost(f1);
        }
        let ghost f1 = self.front@;
        let ghost scanned1 = self.scanned@;
        self.lexeme(s, scanned, was_field);
        proof {
            self.lemma_token_paid(s, start, flags, scanned, read, f0, f1, scanned0, scanned1);
        };
    }

    /// The reads of one token are paid for, and end where `shape` says.
    proof fn lemma_token_paid(
        &self,
        s: &str,
        start: usize,
        flags: Flags,
        scanned: Option<(K, usize)>,
        read: usize,
        f0: int,
        f1: int,
        scanned0: int,
        scanned1: int,
    )
        requires
            ({
                let b = s.spec_bytes();
                let p = start as int;
                let mode0_pattern = flags.free || flags.value;
                &&& self.wf(s)
                &&& p < self.pos
                &&& is_char_boundary(b, p)
                &&& 0 <= f0 <= b.len() + 1
                &&& scanned0 <= 2 * p + if f0 > p {
                    f0
                } else {
                    p
                }
                &&& (f0 <= p + 1 || f0 <= run_end(b, p) + 1 || (colon_run(b, p) && f0 <= run_end(
                    b,
                    p + 1,
                ) + 1) || (mode0_pattern && p < b.len() && b[p] != 0x2Fu8 && f0 <= prun(b, p)
                    + 1))
                // `scan`'s contract.
                &&& read > 0 ==> p < b.len() && (flags.free || flags.value || flags.function
                    || flags.assign)
                &&& mode0_pattern && read > 0 ==> b[p] != 0x2Fu8 && p + read <= prun(b, p) + 1
                &&& scanned matches Some(t) ==> (mode0_pattern ==> t.1 == prun(b, p) && p + read
                    <= t.1 + 1)
                &&& mode0_pattern && scanned is None && read > 0 ==> prun(b, p) == run_end(b, p)
                    && p + read <= run_end(b, p) + 1
                &&& mode0_pattern && p < b.len() && b[p] != 0x2Fu8 && prun(b, p) > p ==> read > 0
                &&& !mode0_pattern && read > 0 ==> field_w(b, p) > 0
                &&& scanned matches Some(t) ==> (!mode0_pattern ==> t.1 >= run_end(b, p) && p
                    + read <= t.1 + 1)
                &&& !mode0_pattern && scanned is None ==> p + read <= run_end(b, p) + 1 || (
                colon_run(b, run_end(b, p)) && p + read <= run_end(b, run_end(b, p) + 1) + 1)
                // The reads.
                &&& scanned1 <= scanned0 + read
                &&& read == 0 ==> scanned1 == scanned0 && f1 == f0
                &&& read > 0 ==> f1 == if p + read > f0 {
                    p + read
                } else {
                    f0
                }
                // `lexeme`'s contract.
                &&& scanned matches Some(t) ==> self.pos == t.1
                &&& scanned is None && field_w(b, p) > 0 && (flags.free || flags.value
                    || flags.function || flags.assign) ==> self.pos >= run_end(b, p)
                &&& b[p] != 0x2Fu8 ==> self.scanned@ == scanned1 && self.front@ == f1
                &&& b[p] == 0x2Fu8 && f0 <= p + 1 && read == 0 ==> self.paid(s) && self.shape(s)
            }),
        ensures
            self.paid(s),
            self.shape(s),
    {
        let b = s.spec_bytes();
        let p = start as int;
        let q = self.pos as int;
        encode_utf8_valid_utf8(s@);
        lemma_runs(b, p);
        lemma_runs(b, q);
        let pat = flags.free || flags.value;
        if b[p] == 0x2Fu8 {
            assert(field_w(b, p) == 0);
            assert(read == 0);
            assert(run_end(b, p) == p);
        } else if read == 0 {
            if f0 <= p + 1 {
            } else if f0 <= run_end(b, p) + 1 {
                lemma_forward(b, p, q, f0);
            } else if colon_run(b, p) && f0 <= run_end(b, p + 1) + 1 {
                lemma_ascii_at(s, p);
                lemma_forward(b, p + 1, q, f0);
            } else {
                assert(prun(b, p) <= p);
            }
        } else {
            // What the reads before reached: no further than the run this
            // token reads.
            if pat {
                if colon_run(b, p) {
                    assert(field_w(b, p) == 0);
                    assert(prun(b, p) == prun(b, p + 1));
                    lemma_runs(b, p + 1);
                }
                match scanned {
                    Some(t) => {
                        assert(f0 <= q + 1);
                    },
                    None => {
                        if field_w(b, p) == 0 {
                            assert(run_end(b, p) == p);
                        }
                        assert(f0 <= q + 1);
                    },
                }
            } else {
                assert(field_w(b, p) > 0);
                assert(!colon_run(b, p));
                assert(f0 <= q + 1);
                match scanned {
                    Some(t) => {},
                    None => {
                        let c = run_end(b, p);
                        if !(p + read <= c + 1) {
                            lemma_runs(b, c + 1);
                            if q > c {
                                lemma_ascii_at(s, c);
                                lemma_forward(b, c + 1, q, f1);
                            }
                        }
                    },
                }
            }
        }
    }

    /// The token at `self.pos`, after the scanner's answer, `scanned`.
    fn lexeme(&mut self, s: &str, scanned: Option<(K, usize)>, was_field: bool)
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
            scanned matches Some(t) ==> old(self).pos < t.1 <= s.spec_bytes().len()
                && is_char_boundary(s.spec_bytes(), t.1 as int),
        ensures
            final(self).wf(s),
            final(self).pos > old(self).pos,
            scanned matches Some(t) ==> final(self).pos == t.1,
            scanned is None && field_w(s.spec_bytes(), old(self).pos as int) > 0 && !(old(
                self,
            ).mode is Cmp) && !(old(self).mode is After) ==> final(self).pos >= run_end(
                s.spec_bytes(),
                old(self).pos as int,
            ),
            s.spec_bytes()[old(self).pos as int] != 0x2Fu8 ==> final(self).same_reads(old(self)),
            s.spec_bytes()[old(self).pos as int] == 0x2Fu8 && old(self).paid(s) && old(
                self,
            ).front@ <= old(self).pos + 1 ==> final(self).paid(s) && final(self).shape(s),
    {
        let start = self.pos;
        if let Some((kind, end)) = scanned {
            match kind {
                K::FUNCTION_NAME_TOKEN => {
                    self.call_ret = if matches!(self.mode, Mode::Step | Mode::Guard | Mode::AfterAssign) {
                        Mode::Step
                    } else {
                        Mode::After
                    };
                    self.push(s, kind, end);
                },
                // The field of an assignment: `:=` follows.
                K::ASSIGN_FIELD_TOKEN => {
                    self.push(s, kind, end);
                    if matches!(self.mode, Mode::Operand { .. }) {
                        self.mode = Mode::After;
                    }
                },
                K::PATTERN => {
                    self.push(s, kind, end);
                    self.after_atom();
                    self.calls_ok = false;
                },
                _ => self.push(s, kind, end),
            }
            return;
        }
        if self.atom(s, was_field) {
            return;
        }
        match punct_at(s, start) {
            Some((kind, end)) => {
                proof {
                    assert(s.spec_bytes()[end - 1] < 0x80u8);
                    lemma_ascii_at(s, end - 1);
                    assert(s.spec_bytes()[start as int] < 0x80u8);
                    lemma_ascii_at(s, start as int);
                }
                // tree-sitter lexes what the grammar accepts there: `=~`, `<=>` and `=>` are
                // shorter where they are not valid (`a b =~ f()` is `a`, `b = ~`, a call).
                let stepwise = matches!(self.mode, Mode::Step | Mode::AfterAssign);
                let call_ok = was_field && self.field_calls;
                let after = matches!(self.mode, Mode::After);
                let (kind, end) = match kind {
                    K::EQ_TILDE if !(stepwise && call_ok) => (K::EQ, start + 1),
                    K::LT_EQ_GT if !(after || (stepwise && call_ok)) && end - start >= 2 => {
                        proof {
                            assert(s.spec_bytes()[start + 1] < 0x80u8);
                            lemma_ascii_at(s, start + 1);
                        }
                        (K::LT_EQ, start + 2)
                    },
                    K::FAT_ARROW if !stepwise => (K::EQ, start + 1),
                    K::EQ_EQ if !after => (K::EQ, start + 1),
                    _ => (kind, end),
                };
                self.punct(s, kind, end);
            },
            None => {
                // One character no token takes.
                let c = byte_at(s, start);
                let width: usize = if c < 0x80 {
                    1
                } else if c < 0xE0 {
                    2
                } else if c < 0xF0 {
                    3
                } else {
                    4
                };
                proof {
                    encode_utf8_valid_utf8(s@);
                    lemma_char_end(s.spec_bytes(), start as int);
                }
                self.push(s, K::ERROR_TOKEN, start + width);
            },
        }
    }

    /// A string, tag, number, word, regex or pattern; whether one started at `self.pos`.
    fn atom(&mut self, s: &str, was_field: bool) -> (r: bool)
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
        ensures
            final(self).wf(s),
            r ==> final(self).pos > old(self).pos,
            !r ==> final(self).pos == old(self).pos,
            !r || s.spec_bytes()[old(self).pos as int] != 0x2Fu8 ==> final(self).same_reads(
                old(self),
            ),
            field_w(s.spec_bytes(), old(self).pos as int) > 0 && !(old(self).mode is Cmp) && !(old(
                self,
            ).mode is After) ==> r && final(self).pos >= run_end(
                s.spec_bytes(),
                old(self).pos as int,
            ),
            s.spec_bytes()[old(self).pos as int] == 0x2Fu8 && old(self).paid(s) && old(
                self,
            ).front@ <= old(self).pos + 1 ==> final(self).paid(s) && final(self).shape(s),
    {
        let start = self.pos;
        let c = byte_at(s, start);
        // Where an operator is due, `%` is the operator, not a field character (a word there
        // is an attribute name: `{ ... } include: [a]`).
        if matches!(self.mode, Mode::After) && c == b'%' {
            return false;
        }
        let step_like = matches!(self.mode, Mode::Step | Mode::Guard | Mode::Value);
        let (kind, end) = if let Some(end) = string_end(s, start, &mut self.memo) {
            (K::STRING_TOKEN, end)
        } else if c == b'/' && step_like {
            return self.regex(s);
        } else if matches!(self.mode, Mode::Cmp) {
            match number_end(s, start) {
                Some(end) => (K::NUMBER_TOKEN, end),
                None => return false,
            }
        } else if matches!(self.mode, Mode::Operand { .. }) {
            // The longest of number, tag, pattern, word; a tie goes to the first listed.
            let mut found: Option<(K, usize)> = None;
            if let Some(end) = number_end(s, start) {
                found = Some((K::NUMBER_TOKEN, end));
            }
            if let Some(end) = tag_end(s, start) {
                found = longer(found, K::TAG_TOKEN, end);
            }
            if let Some(end) = expr_pattern_end(s, start) {
                found = longer(found, K::PATTERN, end);
            }
            if let Some(end) = word_end(s, start) {
                found = longer(found, K::WORD, end);
            }
            match found {
                Some(found) => found,
                None => return false,
            }
        } else if let Some(end) = tag_end(s, start) {
            (K::TAG_TOKEN, end)
        } else if let Some(end) = word_end(s, start) {
            (K::WORD, end)
        } else {
            return false;
        };
        let stepwise = matches!(self.mode, Mode::Step | Mode::AfterAssign);
        let calls_ok = self.calls_ok;
        let link = matches!(self.mode, Mode::Link);
        self.push(s, kind, end);
        self.calls_ok = link;
        if matches!(kind, K::WORD) && stepwise {
            self.word_in_step(s, start, end, was_field);
            self.field_calls = calls_ok;
        } else {
            let field = matches!(kind, K::TAG_TOKEN | K::STRING_TOKEN) && stepwise;
            self.after_atom();
            self.was_field = field;
            self.field_calls = calls_ok;
        }
        true
    }

    /// A word in a step: a possible field, and `like` after one.
    fn word_in_step(&mut self, s: &str, start: usize, end: usize, was_field: bool)
        ensures
            final(self).kept(old(self)),
    {
        if was_field && text_is(s, start, end, "like", false) {
            self.mode = Mode::Value;
        } else {
            self.was_field = !(text_is(s, start, end, "and", true) || text_is(
                s,
                start,
                end,
                "or",
                true,
            ) || text_is(s, start, end, "not", true));
        }
    }

    /// `/regex/flags` where a regex may start; the slash that closes it comes from the scanner
    /// in the grammar, here it is the next character.
    fn regex(&mut self, s: &str) -> (r: bool)
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
            s.spec_bytes()[old(self).pos as int] == 0x2Fu8,
            old(self).mode is Step || old(self).mode is Guard || old(self).mode is Value,
        ensures
            final(self).wf(s),
            final(self).pos > old(self).pos,
            r,
            old(self).paid(s) && old(self).front@ <= old(self).pos + 1 ==> final(self).paid(s)
                && final(self).shape(s),
    {
        let open = self.pos;
        proof {
            lemma_ascii_at(s, open as int);
        }
        self.push(s, K::SLASH, open + 1);
        if let Some(body) = regex_body_end(s, open + 1, &mut self.memo) {
            self.push(s, K::REGEX_PATTERN_TOKEN, body);
            if byte_at(s, body) == b'/' {
                proof {
                    lemma_ascii_at(s, body as int);
                }
                self.push(s, K::SLASH, body + 1);
                self.after_atom();
                // The flags are immediate and compete with what may follow: the scanner and
                // a longer word win (`/x/ia:b`, `/x/i7`).
                let from = body + 1;
                let flags = skip_while(s, from, Keep::Alpha);
                let ghost f0 = self.front@;
                let ghost scanned0 = self.scanned@;
                let mode_flags = self.flags();
                let (scanned, read) = scan(s, from, mode_flags);
                self.scanned = Ghost(self.scanned@ + read);
                #[cfg(test)]
                {
                    self.reads = self.reads.saturating_add(read);
                }
                if read > 0 {
                    let ghost reach = from + read;
                    let ghost f1 = if reach > f0 {
                        reach
                    } else {
                        f0
                    };
                    self.front = Ghost(f1);
                }
                let word = word_end(s, from);
                let beaten = scanned.is_some() || match word {
                    Some(word) => word > flags,
                    None => false,
                };
                if flags > from && !beaten {
                    self.push(s, K::REGEX_FLAGS_TOKEN, flags);
                }
                self.calls_ok = false;
                proof {
                    // The flags' scan reads in a step, or not at all; what it
                    // read is the pattern from `from`, which the next scan
                    // reads again when the flags are not taken.
                    let b = s.spec_bytes();
                    let p = from as int;
                    lemma_runs(b, p);
                    lemma_runs(b, self.pos as int);
                    if read > 0 {
                        assert(mode_flags.free || mode_flags.value);
                        if self.pos > from {
                            assert(alpha(b[p]));
                            assert(field_w(b, p) > 0);
                        }
                    }
                }
                return true;
            }
        }
        self.after_atom();
        self.calls_ok = false;
        true
    }

    /// A fixed token, and what it does to the mode and the brackets.
    fn punct(&mut self, s: &str, kind: K, end: usize)
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos >= end,
            final(self).same_reads(old(self)),
    {
        let start = self.pos;
        let prev = self.prev;
        let mode = if matches!(self.mode, Mode::AfterAssign) {
            Mode::Step
        } else {
            self.mode
        };
        let value_ret = self.after_atom_mode();
        self.push(s, kind, end);
        match kind {
            K::L_PAREN | K::L_BRACK | K::L_BRACE | K::QUESTION_L_BRACE => {
                self.punct_open(kind, prev, start == prev.end, mode, value_ret);
            },
            _ => self.punct_other(s, kind, mode),
        }
    }

    /// An opening bracket: which frame it opens, and the mode inside and after it.
    fn punct_open(&mut self, kind: K, prev: Prev, adjacent: bool, mode: Mode, value_ret: Mode)
        ensures
            final(self).kept(old(self)),
    {
        match kind {
            K::L_PAREN => {
                if prev.saved_name && adjacent {
                    self.open(Frame::Saved, Mode::Step, Mode::ArgName);
                } else if matches!(prev.kind, K::FUNCTION_NAME_TOKEN) && adjacent {
                    let ret = self.call_ret;
                    self.open(Frame::Func, ret, Mode::Operand { elem: false });
                } else if matches!(mode, Mode::Operand { .. }) {
                    self.open(Frame::ParenExpr, Mode::After, Mode::Operand { elem: false });
                } else {
                    self.open(Frame::ParenFilter, Mode::Step, Mode::Step);
                }
            },
            K::L_BRACK => {
                let ret = match mode {
                    Mode::Step | Mode::Guard => Mode::Step,
                    Mode::Value => value_ret,
                    _ => Mode::After,
                };
                self.open(Frame::Brack, ret, Mode::Operand { elem: true });
            },
            K::L_BRACE => match mode {
                Mode::Operand { .. } | Mode::After => {
                    self.open(Frame::Subquery, Mode::After, Mode::Step);
                },
                _ => {
                    if prev.is_match {
                        self.open(Frame::Match, Mode::Step, Mode::Guard);
                    } else {
                        self.open(Frame::Case, Mode::Step, Mode::Step);
                    }
                },
            },
            _ => self.open(Frame::Param, value_ret, Mode::PName),
        }
    }

    /// Every other fixed token: separators, closers and operators.
    fn punct_other(&mut self, s: &str, kind: K, mode: Mode)
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
    {
        match kind {
            K::QUESTION => self.parameter(s),
            K::DOLLAR => {
                if matches!(mode, Mode::Step) {
                    self.saved_query(s);
                }
            },
            K::R_PAREN | K::R_BRACK | K::R_BRACE => self.close(kind),
            K::PIPE => {
                self.pop_rhs();
                self.mode = Mode::Step;
                self.calls_ok = true;
            },
            K::BANG => self.calls_ok = false,
            K::SEMI => {
                self.pop_rhs();
                self.calls_ok = true;
                self.mode = if matches!(self.top(), Some(Frame::Match)) {
                    Mode::Guard
                } else {
                    Mode::Step
                };
            },
            K::COMMA => {
                self.pop_rhs();
                self.mode = match self.top() {
                    Some(Frame::Func) => Mode::Operand { elem: false },
                    Some(Frame::Brack) => Mode::Operand { elem: true },
                    Some(Frame::Saved) => Mode::ArgName,
                    _ => Mode::Step,
                };
            },
            K::EQ | K::NOT_EQ => {
                let saved = matches!(self.top(), Some(Frame::Saved | Frame::Param));
                self.mode = match mode {
                    Mode::Step => Mode::Value,
                    Mode::After => {
                        if saved && matches!(kind, K::EQ) {
                            Mode::Value
                        } else {
                            Mode::Operand { elem: false }
                        }
                    },
                    _ => mode,
                };
            },
            K::COLON_EQ => match mode {
                Mode::Step => {
                    self.open(Frame::Rhs, Mode::AfterAssign, Mode::Operand { elem: false });
                },
                Mode::After => self.open(Frame::Rhs, Mode::After, Mode::Operand { elem: false }),
                _ => {},
            },
            K::LT | K::LT_EQ | K::GT | K::GT_EQ => {
                self.mode = match mode {
                    Mode::Step => Mode::Cmp,
                    Mode::After => Mode::Operand { elem: false },
                    _ => mode,
                };
            },
            K::EQ_EQ | K::LT_EQ_GT | K::PLUS | K::MINUS | K::STAR | K::SLASH | K::PERCENT
            | K::COLON => {
                if matches!(kind, K::LT_EQ_GT) && matches!(mode, Mode::Step) {
                    self.mode = Mode::Link;
                } else if matches!(mode, Mode::After) {
                    self.mode = Mode::Operand { elem: false };
                }
            },
            K::EQ_TILDE => self.mode = Mode::Step,
            K::FAT_ARROW => {
                self.mode = Mode::Step;
                self.calls_ok = true;
            },
            _ => {},
        }
    }

    fn open(&mut self, frame: Frame, ret: Mode, mode: Mode)
        ensures
            final(self).kept(old(self)),
    {
        self.stack.push(Open { frame, ret });
        self.mode = mode;
        // A group of filters holds filters; a body holds steps.
        self.calls_ok = !matches!(frame, Frame::ParenFilter);
    }

    fn pop_rhs(&mut self)
        ensures
            final(self).kept(old(self)),
    {
        while matches!(self.top(), Some(Frame::Rhs))
            invariant
                self.kept(old(self)),
            decreases self.stack@.len(),
        {
            if self.stack.pop().is_none() {
                break;
            }
        }
    }

    fn close(&mut self, kind: K)
        ensures
            final(self).kept(old(self)),
    {
        self.pop_rhs();
        let closes = match self.top() {
            Some(frame) => closes(kind, frame),
            None => false,
        };
        if closes {
            if let Some(open) = self.stack.pop() {
                self.mode = open.ret;
                // A call, a saved query, a stats shorthand or a body is a step; a group is a
                // filter.
                self.calls_ok = !matches!(open.frame, Frame::ParenFilter | Frame::Param);
            }
        } else if self.stack.is_empty() {
            self.mode = Mode::Step;
        }
    }

    /// `?name` or `?"quoted name"`, after the `?` (`[FIELD_CHAR\-]+`).
    fn parameter(&mut self, s: &str)
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
    {
        let start = self.pos;
        let found = match string_end(s, start, &mut self.memo) {
            Some(end) => Some((K::STRING_TOKEN, end)),
            None => {
                let end = skip_while(s, start, Keep::FieldDash);
                if end > start {
                    Some((K::PARAMETER_NAME_TOKEN, end))
                } else {
                    None
                }
            },
        };
        if let Some((kind, end)) = found {
            self.push(s, kind, end);
        }
        self.after_atom();
        self.calls_ok = false;
    }

    /// `$name` or `$"quoted name"`, after the `$` (`[FIELD_CHAR*+\-:/]+`); `(` follows.
    fn saved_query(&mut self, s: &str)
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
    {
        let start = self.pos;
        let (kind, end) = match string_end(s, start, &mut self.memo) {
            Some(end) => (K::STRING_TOKEN, end),
            None => (K::SAVED_QUERY_NAME_TOKEN, skip_while(s, start, Keep::FieldPattern)),
        };
        // A comment that starts here and is longer than the name wins (`$/*x ... */`): the
        // longest token does, in tree-sitter.
        let comment = match comment_at(s, start, &mut self.memo) {
            Some((_, c)) => c > end,
            None => false,
        };
        if end > start && !comment {
            self.push(s, kind, end);
            self.prev.saved_name = true;
        }
    }
}

/// `found`, or `kind` to `end` when it is longer.
fn longer(found: Option<(K, usize)>, kind: K, end: usize) -> (r: Option<(K, usize)>)
    ensures
        r is Some,
        r->Some_0.1 == end || (found is Some && r->Some_0.1 == found->Some_0.1),
        r->Some_0.1 >= end,
        found matches Some(f) ==> r->Some_0.1 >= f.1,
{
    match found {
        Some(best) => {
            if best.1 >= end {
                Some(best)
            } else {
                Some((kind, end))
            }
        },
        None => Some((kind, end)),
    }
}

/// Whether a closing `kind` closes `frame`.
fn closes(kind: K, frame: Frame) -> bool {
    match kind {
        K::R_PAREN => matches!(frame, Frame::ParenFilter | Frame::ParenExpr | Frame::Func | Frame::Saved),
        K::R_BRACK => matches!(frame, Frame::Brack),
        _ => matches!(frame, Frame::Case | Frame::Match | Frame::Subquery | Frame::Param),
    }
}

} // verus!

/// `start..end` as a rowan range: rowan's sizes are `u32`, and a source past
/// 4 GiB is clamped rather than wrapped.
fn range(start: usize, end: usize) -> TextRange {
    let offset = |n: usize| TextSize::from(u32::try_from(n).unwrap_or(u32::MAX));
    TextRange::new(offset(start), offset(end.max(start)))
}

/// [`lex`], and how many characters the scanner read (#1231): the count is
/// the driver's test-only `reads`, kept with the ghost `scanned` that
/// `lex_driver` proves at most three per byte of the source, and one.
#[cfg(test)]
pub(crate) fn lex_counting(source: &str) -> (Vec<Lexeme>, usize) {
    let driver = lex_driver(source);
    (driver.out, driver.reads)
}

/// The lexer as it was before its proof (#2639), over characters: what the
/// proved driver is checked against.
#[cfg(test)]
#[path = "lexer_as_before.rs"]
mod as_before;

#[cfg(test)]
mod tests {
    use super::as_before::{char_at, comment_end, skip_while};
    use super::*;

    // The scans the memo guards as they were before their proof (#2639): over
    // characters, kept to check the byte kernels against.
    /// Where a scan for a closing delimiter already failed: every later start of the same kind
    /// fails too (the scan from there walks the same characters), so it is not repeated, which
    /// would make a source of unterminated openers quadratic.
    #[derive(Clone, Copy, Debug)]
    struct OldMemo {
        /// No `*/` follows a `/*` from here on.
        block: usize,
        /// No closing quote follows a `"` from here on.
        string: usize,
        /// No `]` follows a `[` from here to the end of the line (`.1`).
        class: (usize, usize),
    }

    impl OldMemo {
        const NONE: Self = Self {
            block: usize::MAX,
            string: usize::MAX,
            class: (usize::MAX, 0),
        };
    }

    /// The end of a string at `i`: `"([^"\\]|\\.)*"`; unterminated is no token.
    fn string_end_as_before(s: &str, i: usize, memo: &mut OldMemo) -> Option<usize> {
        if char_at(s, i) != Some('"') || i >= memo.string {
            return None;
        }
        let mut j = i + 1;
        let end = loop {
            match char_at(s, j) {
                None => break None,
                Some('"') => break Some(j + 1),
                Some('\\') => match char_at(s, j + 1) {
                    Some(c) => j += 1 + c.len_utf8(),
                    None => break None,
                },
                Some(c) => j += c.len_utf8(),
            }
        };
        if end.is_none() {
            memo.string = i;
        }
        end
    }

    /// The end of a line comment at `i`, or of a terminated block comment (they do not nest).
    fn comment_end_as_before(s: &str, i: usize, memo: &mut OldMemo) -> Option<(K, usize)> {
        let rest = s.get(i..)?;
        if rest.starts_with("//") {
            let end = skip_while(s, i, |c| c != '\r' && c != '\n');
            Some((K::LINE_COMMENT, end))
        } else if rest.starts_with("/*") && i < memo.block {
            let Some(close) = rest.get(2..).and_then(|body| body.find("*/")) else {
                memo.block = i;
                return None;
            };
            Some((K::BLOCK_COMMENT, i + 2 + close + 2))
        } else {
            None
        }
    }

    /// The end of the class that starts at the `[` at `i`: `\[\^?\]?([^\]\\\r\n]|\\[^\r\n])*\]`.
    fn class_end_as_before(s: &str, i: usize, memo: &mut OldMemo) -> Option<usize> {
        if i >= memo.class.0 && i < memo.class.1 {
            return None;
        }
        let end = class_close_as_before(s, i);
        if end.is_none() {
            memo.class = (i, skip_while(s, i, |c| c != '\r' && c != '\n'));
        }
        end
    }

    fn class_close_as_before(s: &str, i: usize) -> Option<usize> {
        let mut start = i + 1;
        if char_at(s, start) == Some('^') {
            start += 1;
        }
        // A `]` right after `[` or `[^` is a member; if no `]` closes the class, it closes it.
        let from_member = (char_at(s, start) == Some(']')).then_some(start + 1);
        let close = |mut j: usize| loop {
            match char_at(s, j)? {
                ']' => return Some(j + 1),
                '\\' => {
                    let c = char_at(s, j + 1).filter(|&c| c != '\r' && c != '\n')?;
                    j += 1 + c.len_utf8();
                }
                '\r' | '\n' => return None,
                c => j += c.len_utf8(),
            }
        };
        from_member.and_then(close).or_else(|| close(start))
    }

    /// The end of a regex body at `i`: one or more of a character but `/ \ [` and a line break, an
    /// escape, a class. `None` for an empty body.
    fn regex_body_end_as_before(s: &str, i: usize, memo: &mut OldMemo) -> Option<usize> {
        let mut j = i;
        loop {
            match char_at(s, j) {
                None | Some('/' | '\r' | '\n') => break,
                Some('\\') => match char_at(s, j + 1) {
                    Some(c) if c != '\r' && c != '\n' => j += 1 + c.len_utf8(),
                    _ => break,
                },
                Some('[') => match class_end_as_before(s, j, memo) {
                    Some(end) => j = end,
                    None => break,
                },
                Some(c) => j += c.len_utf8(),
            }
        }
        (j > i).then_some(j)
    }

    /// The byte kernels scan as the character scans did, the memo carried
    /// from call to call in the same order, on random sources.
    #[test]
    fn the_memo_kernels_scan_as_before() {
        let alphabet = [
            "\"",
            "\\",
            "/",
            "*",
            "[",
            "]",
            "^",
            "\n",
            "\r",
            "a",
            " ",
            "//",
            "/*",
            "*/",
            "\u{e9}",
            "\u{1F600}",
            "\\\"",
            "[^]",
            "[]",
        ];
        let mut seed: u32 = 5;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        for _ in 0..5_000 {
            let n = next() % 16;
            let source: String = (0..n).map(|_| alphabet[next() % alphabet.len()]).collect();
            let (mut memo, mut old) = (Memo::NONE, OldMemo::NONE);
            for _ in 0..12 {
                let i = next() % (source.len() + 2);
                if !source.is_char_boundary(i.min(source.len())) {
                    continue;
                }
                match next() % 4 {
                    0 => assert_eq!(
                        string_end(&source, i, &mut memo),
                        string_end_as_before(&source, i, &mut old),
                        "{source:?} {i}"
                    ),
                    1 => assert_eq!(
                        comment_end(&source, i, &mut memo),
                        comment_end_as_before(&source, i, &mut old),
                        "{source:?} {i}"
                    ),
                    2 if source.as_bytes().get(i) == Some(&b'[') => assert_eq!(
                        class_end(source.as_bytes(), i, &mut memo),
                        class_end_as_before(&source, i, &mut old),
                        "{source:?} {i}"
                    ),
                    _ => assert_eq!(
                        regex_body_end(&source, i, &mut memo),
                        regex_body_end_as_before(&source, i, &mut old),
                        "{source:?} {i}"
                    ),
                }
                // Without the memo, the same answers.
                let (mut fresh, mut fresh_old) = (Memo::NONE, OldMemo::NONE);
                assert_eq!(
                    string_end(&source, i, &mut fresh),
                    string_end_as_before(&source, i, &mut fresh_old)
                );
                let (mut fresh, mut fresh_old) = (Memo::NONE, OldMemo::NONE);
                assert_eq!(
                    regex_body_end(&source, i, &mut fresh),
                    regex_body_end_as_before(&source, i, &mut fresh_old)
                );
            }
        }
    }

    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .iter()
            .map(|l| {
                let r = std::ops::Range::<usize>::from(l.range);
                (K::from_raw(l.kind), source.get(r).unwrap())
            })
            .filter(|(k, _)| *k != K::WHITESPACE)
            .collect()
    }

    /// The scanner reads each character of a source a bounded number of
    /// times. A word that stopped at U+FFFF while the scanner read on made it
    /// re-read a whole run of characters above U+FFFF at each of them
    /// (`"\u{1F600}"` x 10,000 took seconds). Counted, not timed.
    #[test]
    fn the_scanner_reads_each_character_a_bounded_number_of_times() {
        let n = 5_000;
        for unit in [
            "\u{1F600}",
            "\u{e9}\u{1F600}",
            "a\u{1F600}",
            "\u{1F600} ",
            "x=\u{1F600} | ",
            "a ",
            "a=b | ",
            "#t=a* ",
            "f(x) ",
        ] {
            let source = unit.repeat(n);
            assert_bounded_reads(&source);
        }
        // After `:=` the scanner reads for an assignment or a call, not a
        // pattern: a run of colon segments was re-read at each colon.
        for unit in ["a:", "\u{1F600}:", "\u{e9}:", "a:b:"] {
            assert_bounded_reads(&format!("x := {}", unit.repeat(n)));
            assert_bounded_reads(&format!("x := f({})", unit.repeat(n)));
        }
    }

    /// The proved driver lexes as the driver before its proof: the same
    /// lexemes, and the scanner reads as many characters.
    #[test]
    fn the_driver_lexes_as_before() {
        let alphabet = [
            "a",
            "b1",
            "_x",
            ":",
            ":=",
            "(",
            ")",
            "[",
            "]",
            "{",
            "}",
            "|",
            "=",
            "!=",
            "==",
            "<",
            "<=",
            "<=>",
            ">",
            ">=",
            "=~",
            "=>",
            "!",
            "+",
            "-",
            "*",
            "/",
            "%",
            ",",
            ";",
            "$",
            "?",
            "?{",
            "\"x\"",
            "\"",
            "\\",
            "#t",
            "12",
            "1.5e3",
            "-4",
            "/re/i",
            "//c\n",
            "/*c*/",
            "/*",
            " ",
            "\n",
            "\t",
            "\u{e9}",
            "\u{1F600}",
            "\u{a0}",
            "\u{ab}",
            "\u{a1}",
            "\u{bb}",
            "\u{c0}",
            "\u{800}",
            "match",
            "case",
            "like",
            "and",
            "or",
            "not",
            "AND",
            "f(",
            "a:b(",
            ".",
            "@",
            "^",
            "~",
            "&",
            "'",
            "`",
            "[0]",
            "x[]",
            "a:b:c",
            "//",
            "e",
            "E",
        ];
        let mut seed: u32 = 11;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        for _ in 0..40_000 {
            let n = next() % 24;
            let source: String = (0..n).map(|_| alphabet[next() % alphabet.len()]).collect();
            let (lexemes, read) = lex_counting(&source);
            let (before, read_before) = as_before::lex_counting(&source);
            assert_eq!(lexemes, before, "{source:?}");
            assert_eq!(read, read_before, "{source:?}");
        }
    }

    /// Lexing `source` reads at most three characters per character.
    fn assert_bounded_reads(source: &str) {
        let (lexemes, read) = lex_counting(source);
        let chars = source.chars().count();
        let head: String = source.chars().take(12).collect();
        assert!(
            read <= 3 * chars,
            "`{head}…`: the scanner read {read} characters of {chars}"
        );
        assert!(!lexemes.is_empty());
    }

    /// A character above U+FFFF is a field character, as the scanner and
    /// LogScale's UTF-16 lexer read it: a word runs through it.
    #[test]
    fn a_character_above_u_ffff_is_part_of_a_word() {
        assert_eq!(kinds("a\u{1F600}b"), [(K::WORD, "a\u{1F600}b")]);
        assert_eq!(kinds("\u{e9}\u{1F600}"), [(K::WORD, "\u{e9}\u{1F600}")]);
        let tag = kinds("#tag=\u{1F600}");
        assert_eq!(tag.last(), Some(&(K::WORD, "\u{1F600}")), "{tag:?}");
    }

    #[test]
    fn a_filter_and_a_call() {
        let tokens = kinds("a=b | count(x)");
        let texts: Vec<_> = tokens.iter().map(|(_, t)| *t).collect();
        assert_eq!(texts, ["a", "=", "b", "|", "count", "(", "x", ")"]);
        assert_eq!(tokens[4].0, K::FUNCTION_NAME_TOKEN);
    }
}
