//! The YARA-L lexer: logos for the tokens, and hand-written scanners for the
//! ones that repeat (strings, regular expressions, comments).
//!
//! The tree-sitter grammar lexed by what the parser could accept next; the
//! pre-lexed token stream has no parser to ask, so three things are decided
//! here:
//!
//! - every reserved word is read as its keyword in any case (`aNd`), and
//!   `every`, `first`, `cross`, `join` and `graph_*`, which are keywords only
//!   where the grammar takes them, as names ([`K::IDENT`]);
//! - a `/` starts a regular expression whenever one is there to read (longest
//!   match, as tree-sitter's lexer chose between `/` and a regex), else it is
//!   the division operator;
//! - a path's dot and bracket have no blank before them ([`K::ACCESS_DOT`],
//!   [`K::INDEX_L_BRACK`]) and follow a variable, a name or `]`; the word
//!   right after an access dot is a [`K::FIELD_NAME`], whatever it is spelled
//!   like (`network.dhcp.options`).
//!
//! The scanners are loops, not logos regexes: a regex with a repeated group
//! over alternatives makes logos' generated code recurse once per repetition,
//! and a string of a million escapes would overflow the stack.

use crate::syntax::SyntaxKind as K;
use logos::Logos;
use opentide_parse::Lexeme;
#[cfg(verus_keep_ghost)]
use opentide_spec::lemma_ascii_char;
use std::cell::Cell;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

/// The tokens of YARA-L; a word that is not reserved is [`Tok::Word`].
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Context)]
enum Tok {
    // One blank, and the scanner takes the rest: a repeated class of
    // multi-byte characters recurses in logos once per repetition.
    #[regex(
        r"[ \t\n\x0B\x0C\r\u{85}\u{a0}\u{1680}\u{2000}-\u{200a}\u{2028}\u{2029}\u{202f}\u{205f}\u{3000}]",
        whitespace
    )]
    Whitespace,
    #[token("//", line_comment)]
    LineComment,
    #[token("/*", block_comment)]
    BlockComment,
    #[token("/", slash)]
    Slash(Slash),
    #[token("\"", string)]
    String,
    #[token("`", raw_string)]
    RawString,
    #[regex(r"[A-Za-z_][A-Za-z0-9_]*")]
    Word,
    #[token("rule", |_| K::RULE_KW, ignore(case))]
    #[token("meta", |_| K::META_KW, ignore(case))]
    #[token("setup", |_| K::SETUP_KW, ignore(case))]
    #[token("events", |_| K::EVENTS_KW, ignore(case))]
    #[token("match", |_| K::MATCH_KW, ignore(case))]
    #[token("outcome", |_| K::OUTCOME_KW, ignore(case))]
    #[token("condition", |_| K::CONDITION_KW, ignore(case))]
    #[token("options", |_| K::OPTIONS_KW, ignore(case))]
    #[token("export", |_| K::EXPORT_KW, ignore(case))]
    #[token("dedup", |_| K::DEDUP_KW, ignore(case))]
    #[token("order", |_| K::ORDER_KW, ignore(case))]
    #[token("limit", |_| K::LIMIT_KW, ignore(case))]
    #[token("select", |_| K::SELECT_KW, ignore(case))]
    #[token("unselect", |_| K::UNSELECT_KW, ignore(case))]
    #[token("stage", |_| K::STAGE_KW, ignore(case))]
    #[token("and", |_| K::AND_KW, ignore(case))]
    #[token("or", |_| K::OR_KW, ignore(case))]
    #[token("not", |_| K::NOT_KW, ignore(case))]
    #[token("nocase", |_| K::NOCASE_KW, ignore(case))]
    #[token("in", |_| K::IN_KW, ignore(case))]
    #[token("regex", |_| K::REGEX_KW, ignore(case))]
    #[token("cidr", |_| K::CIDR_KW, ignore(case))]
    #[token("any", |_| K::ANY_KW, ignore(case))]
    #[token("all", |_| K::ALL_KW, ignore(case))]
    #[token("over", |_| K::OVER_KW, ignore(case))]
    #[token("by", |_| K::BY_KW, ignore(case))]
    #[token("before", |_| K::BEFORE_KW, ignore(case))]
    #[token("after", |_| K::AFTER_KW, ignore(case))]
    #[token("if", |_| K::IF_KW, ignore(case))]
    #[token("of", |_| K::OF_KW, ignore(case))]
    #[token("true", |_| K::TRUE_KW, ignore(case))]
    #[token("false", |_| K::FALSE_KW, ignore(case))]
    #[token("asc", |_| K::ASC_KW, ignore(case))]
    #[token("desc", |_| K::DESC_KW, ignore(case))]
    #[token("window_start", |_| K::WINDOW_START_KW, ignore(case))]
    #[token("window_end", |_| K::WINDOW_END_KW, ignore(case))]
    Keyword(K),
    #[regex(r"\$[A-Za-z_][A-Za-z0-9_]*")]
    Variable,
    #[regex(r"#[A-Za-z_][A-Za-z0-9_]*")]
    Count,
    #[regex(r"[0-9]+")]
    Integer,
    #[regex(r"[0-9]+\.[0-9]+")]
    Float,
    #[regex(r"[0-9]+[A-Za-z]+")]
    Duration,
    #[token("{")]
    LBrace,
    #[token("}")]
    RBrace,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBrack,
    #[token("]")]
    RBrack,
    #[token(",")]
    Comma,
    #[token(":")]
    Colon,
    #[token(".")]
    Dot,
    #[token("=")]
    Eq,
    #[token("!=")]
    NotEq,
    #[token("<")]
    Lt,
    #[token("<=")]
    LtEq,
    #[token(">")]
    Gt,
    #[token(">=")]
    GtEq,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("*")]
    Star,
    #[token("%", percent)]
    Percent(bool),
    #[token("!")]
    Bang,
}

/// What the lexer knows of the text before: tree-sitter lexed what the parser
/// could take next, and inside a group (parentheses, brackets) a new statement
/// cannot start, so after an operand a `/` is a division and `%name` is a
/// modulo and a name. At the top of a section both start a statement (a
/// regex, a reference list), the longer match.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Context {
    /// Open parentheses and brackets.
    depth: u32,
    /// Whether the last significant token ends an operand.
    operand: bool,
    /// In a `dedup`, `order`, `select` or `unselect` section: a list of
    /// expressions, not of statements.
    listing: bool,
}

impl Context {
    /// Whether the next token can only continue the expression.
    fn continues(self) -> bool {
        (self.depth > 0 || self.listing) && self.operand
    }

    /// The context after a token of `kind`.
    fn after(mut self, kind: K) -> Self {
        match kind {
            K::WHITESPACE | K::COMMENT => {}
            K::L_PAREN | K::L_BRACK => {
                self.depth += 1;
                self.operand = false;
            }
            K::R_PAREN | K::R_BRACK => {
                self.depth = self.depth.saturating_sub(1);
                self.operand = true;
            }
            K::L_BRACE | K::R_BRACE => self = Self::default(),
            K::DEDUP_KW | K::ORDER_KW | K::SELECT_KW | K::UNSELECT_KW => {
                self.listing = true;
                self.operand = false;
            }
            K::META_KW
            | K::SETUP_KW
            | K::EVENTS_KW
            | K::MATCH_KW
            | K::OUTCOME_KW
            | K::CONDITION_KW
            | K::OPTIONS_KW
            | K::EXPORT_KW
            | K::LIMIT_KW => {
                self.listing = false;
                self.operand = false;
            }
            K::IDENT
            | K::VAR_TOKEN
            | K::COUNT_TOKEN
            | K::REF_LIST_TOKEN
            | K::STRING
            | K::RAW_STRING
            | K::REGEX_LIT
            | K::INTEGER
            | K::FLOAT
            | K::DURATION
            | K::TRUE_KW
            | K::FALSE_KW
            | K::WINDOW_START_KW
            | K::WINDOW_END_KW => self.operand = true,
            _ => self.operand = false,
        }
        self
    }
}

/// What a `/` starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Slash {
    Divide,
    Regex,
}

impl Tok {
    fn kind(self) -> K {
        match self {
            Self::Whitespace => K::WHITESPACE,
            Self::LineComment | Self::BlockComment => K::COMMENT,
            Self::Slash(Slash::Divide) => K::SLASH,
            Self::Slash(Slash::Regex) => K::REGEX_LIT,
            Self::String => K::STRING,
            Self::RawString => K::RAW_STRING,
            Self::Word => K::IDENT,
            Self::Keyword(kind) => kind,
            Self::Variable => K::VAR_TOKEN,
            Self::Count => K::COUNT_TOKEN,
            Self::Integer => K::INTEGER,
            Self::Float => K::FLOAT,
            Self::Duration => K::DURATION,
            Self::LBrace => K::L_BRACE,
            Self::RBrace => K::R_BRACE,
            Self::LParen => K::L_PAREN,
            Self::RParen => K::R_PAREN,
            Self::LBrack => K::L_BRACK,
            Self::RBrack => K::R_BRACK,
            Self::Comma => K::COMMA,
            Self::Colon => K::COLON,
            Self::Dot => K::DOT,
            Self::Eq => K::EQ,
            Self::NotEq => K::NOT_EQ,
            Self::Lt => K::LT,
            Self::LtEq => K::LT_EQ,
            Self::Gt => K::GT,
            Self::GtEq => K::GT_EQ,
            Self::Plus => K::PLUS,
            Self::Minus => K::MINUS,
            Self::Star => K::STAR,
            Self::Percent(true) => K::REF_LIST_TOKEN,
            Self::Percent(false) => K::PERCENT,
            Self::Bang => K::BANG,
        }
    }
}

/// The blanks the tree-sitter grammar skipped (`\s`, as its lexer read it).
fn is_blank(c: char) -> bool {
    matches!(
        c,
        ' ' | '\t' | '\n' | '\x0B' | '\x0C' | '\r' | '\u{85}' | '\u{a0}' | '\u{1680}' | '\u{2000}'
            ..='\u{200a}' | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}'
    )
}

/// Past the first blank: the run of blanks after it.
fn whitespace(lex: &mut logos::Lexer<'_, Tok>) {
    let rest = lex.remainder();
    let n = rest.find(|c: char| !is_blank(c)).unwrap_or(rest.len());
    lex.bump(n);
}

verus! {

// The scanners for a closing delimiter and their memo are proved with Verus
// (#2639, `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes:
// each answers as the scan without the memo (`str_ref`, `rx_ref`, `blk_ref`),
// for every memo its `memo_ok` holds of, and leaves a memo it holds of.
// logos is modelled at the edge: the callbacks hand a kernel the text, the
// offset after the opener and the memo, and bump by what it returns. The
// delimiters, the backslash and the line feed are ASCII, which never occurs
// inside a longer character, so a byte at a time reads what a character at a
// time did (a backslash takes the whole next character: the bytes of a longer
// one are never a delimiter, a line feed or a backslash).

/// The scan of a string or a regular expression's body from `i`, with `d`
/// the closing delimiter: `(true, the delimiter's index)`; a line feed or the
/// end of the text stops it (`(false, where)`); a backslash takes the next
/// character, but a line feed, which stops it there.
pub open spec fn lp(b: Seq<u8>, d: u8, i: int) -> (bool, int)
    decreases if 0 <= i < b.len() { b.len() - i + 1 } else { 0 },
{
    if i < 0 || i >= b.len() {
        (false, b.len() as int)
    } else if b[i] == d {
        (true, i)
    } else if b[i] == 0x0Au8 {
        (false, i)
    } else if b[i] == 0x5Cu8 {
        if i + 1 >= b.len() {
            (false, b.len() as int)
        } else if b[i + 1] == 0x0Au8 {
            (false, i + 1)
        } else {
            lp(b, d, i + 2)
        }
    } else {
        lp(b, d, i + 1)
    }
}

/// The string scan, with no memo, after an opening `"` at `m - 1`: where the
/// string ends (after its closing quote), or where it stopped.
pub open spec fn str_ref(b: Seq<u8>, m: int) -> (bool, int) {
    let r = lp(b, 0x22u8, m);
    if r.0 { (true, r.1 + 1) } else { r }
}

/// The regular expression scan, with no memo, after an opening `/` at
/// `m - 1`: it does not start with `*`, `/` or a line feed.
pub open spec fn rx_ref(b: Seq<u8>, m: int) -> (bool, int) {
    if 0 <= m < b.len() && (b[m] == 0x2Au8 || b[m] == 0x2Fu8 || b[m] == 0x0Au8) {
        (false, m)
    } else {
        let r = lp(b, 0x2Fu8, m);
        if r.0 { (true, r.1 + 1) } else { r }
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

/// The block comment scan, with no memo, after `/*`: where it ends (after
/// its `*/`), or the end of the text.
pub open spec fn blk_ref(b: Seq<u8>, m: int) -> (bool, int) {
    match star_slash(b, m) {
        Some(e) => (true, e),
        None => (false, b.len() as int),
    }
}

/// Whether the memo `(from, stop)` covers a scan from `m`: `from` and `stop`
/// are counts of bytes left to the end, and the scan starts within the last
/// `from` bytes and before the stop (`stop` bytes from the end).
pub open spec fn covered(len: int, m: int, from: usize, stop: usize) -> bool {
    len - m <= from && len - m > stop
}

/// What the memo says of the text `b` for strings: every scan it covers, from
/// after a `"`, finds no close. A quote byte the failed scan passed was an
/// escaped one, after which it was in the state a fresh scan starts in.
/// Lengths to the end: they mean the same whichever text a lexer was started
/// on.
pub open spec fn memo_str(b: Seq<u8>, from: usize, stop: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && covered(b.len() as int, k, from, stop) && #[trigger] b[k - 1]
            == 0x22u8 ==> str_ref(b, k).0 == false
}

/// The same for regular expressions, from after a `/`.
pub open spec fn memo_rx(b: Seq<u8>, from: usize, stop: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && covered(b.len() as int, k, from, stop) && #[trigger] b[k - 1]
            == 0x2Fu8 ==> rx_ref(b, k).0 == false
}

/// The same for block comments, from after any `/*`.
pub open spec fn memo_blk(b: Seq<u8>, from: usize, stop: usize) -> bool {
    forall|k: int|
        0 <= k <= b.len() && #[trigger] covered(b.len() as int, k, from, stop) ==> blk_ref(
            b,
            k,
        ).0 == false
}

/// A scan that stops at `s` from `m` and passes a `d` byte before `s` stops
/// there from the byte after it: the byte was skipped by an escape (a visited
/// one would have closed the scan), which lands on the next.
proof fn lemma_stop_from(b: Seq<u8>, d: u8, m: int, k: int)
    requires
        0 <= m <= k,
        1 <= k,
        k <= b.len(),
        b[k - 1] == d,
        lp(b, d, m).0 == false,
        k < lp(b, d, m).1,
        d != 0x0Au8,
        d != 0x5Cu8,
    ensures
        lp(b, d, k) == lp(b, d, m),
    decreases k - m,
{
    if m < k {
        assert(m < b.len());
        if b[m] == 0x5Cu8 {
            if m + 1 == k {
                // `b[k - 1]` is this backslash, not the delimiter.
                assert(false);
            }
            lemma_stop_from(b, d, m + 2, k);
        } else {
            lemma_stop_from(b, d, m + 1, k);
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

/// A failed string scan from `m`, stopped at `at`, leaves a true memo.
proof fn lemma_memo_str(b: Seq<u8>, m: int, at: int)
    requires
        b.len() <= usize::MAX,
        m <= at <= b.len(),
        0 <= m <= b.len(),
        str_ref(b, m) == (false, at),
    ensures
        memo_str(b, (b.len() - m) as usize, (b.len() - at) as usize),
{
    assert(lp(b, 0x22u8, m) == (false, at));
    assert forall|k: int|
        1 <= k <= b.len() && covered(
            b.len() as int,
            k,
            (b.len() - m) as usize,
            (b.len() - at) as usize,
        ) && #[trigger] b[k - 1] == 0x22u8 implies str_ref(b, k).0 == false by {
        lemma_stop_from(b, 0x22u8, m, k);
    }
}

/// A failed regular expression scan from `m`, stopped at `at`, leaves a true
/// memo.
proof fn lemma_memo_rx(b: Seq<u8>, m: int, at: int)
    requires
        b.len() <= usize::MAX,
        m <= at <= b.len(),
        0 <= m <= b.len(),
        rx_ref(b, m) == (false, at),
    ensures
        memo_rx(b, (b.len() - m) as usize, (b.len() - at) as usize),
{
    assert forall|k: int|
        1 <= k <= b.len() && covered(
            b.len() as int,
            k,
            (b.len() - m) as usize,
            (b.len() - at) as usize,
        ) && #[trigger] b[k - 1] == 0x2Fu8 implies rx_ref(b, k).0 == false by {
        if 0 <= m < b.len() && (b[m] == 0x2Au8 || b[m] == 0x2Fu8 || b[m] == 0x0Au8) {
            // It stopped where it started: no scan starts before the stop.
        } else {
            assert(lp(b, 0x2Fu8, m) == (false, at));
            lemma_stop_from(b, 0x2Fu8, m, k);
        }
    }
}

/// A failed block comment scan from `m` leaves a true memo.
proof fn lemma_memo_blk(b: Seq<u8>, m: int)
    requires
        b.len() <= usize::MAX,
        0 <= m <= b.len(),
        star_slash(b, m) is None,
    ensures
        memo_blk(b, (b.len() - m) as usize, 0),
{
    assert forall|k: int|
        0 <= k <= b.len() && #[trigger] covered(b.len() as int, k, (b.len() - m) as usize, 0)
            implies blk_ref(b, k).0 == false by {
        lemma_no_star_slash(b, m, k);
    }
}

/// What a scan answers: where the token ends (after its closing delimiter),
/// how many bytes it read, and the memo after it.
pub struct Scanned {
    /// The index after the close, or none.
    pub end: Option<usize>,
    /// The bytes the scan read.
    pub read: usize,
    /// The memo's `from` after the scan.
    pub from: usize,
    /// The memo's `stop` after the scan.
    pub stop: usize,
}

/// How a scan answers `r` the reference scan's `want`, through a memo
/// `(from, stop)`, from `m` in a text of `len` bytes.
pub open spec fn answers(
    len: int,
    m: int,
    from: usize,
    stop: usize,
    r: Scanned,
    want: (bool, int),
) -> bool {
    match r.end {
        Some(e) => {
            &&& want == (true, e as int)
            &&& m < e <= len
            &&& r.read == e - m
            &&& r.from == from
            &&& r.stop == stop
            &&& !covered(len, m, from, stop)
        },
        None => {
            &&& want.0 == false
            &&& if covered(len, m, from, stop) {
                r.read == 0 && r.from == from && r.stop == stop
            } else {
                m <= want.1 <= len && r.read == want.1 - m && r.from == len - m && r.stop == len
                    - want.1
            }
        },
    }
}

/// The scan that stopped at `at`, from `m`: nothing closed, and the memo is
/// now where it started and where it stopped.
fn failed(len: usize, m: usize, at: usize) -> (r: Scanned)
    requires
        m <= at <= len,
    ensures
        r.end is None,
        r.read == at - m,
        r.from == len - m,
        r.stop == len - at,
{
    Scanned { end: None, read: at - m, from: len - m, stop: len - at }
}

/// The string scan after the opening `"` that ends at `m`, through the memo.
/// Unclosed, it reads to where it stopped once and remembers where from and
/// to: a scan from a quote inside that range reaches the same stop, and
/// fails too. So `"\"\"\"…` without a closing quote, an error at each quote,
/// is read once rather than once per quote.
pub fn string_end(text: &str, m: usize, from: usize, stop: usize) -> (r: Scanned)
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == 0x22u8,
        memo_str(text.spec_bytes(), from, stop),
    ensures
        memo_str(text.spec_bytes(), r.from, r.stop),
        answers(text.spec_bytes().len() as int, m as int, from, stop, r, str_ref(text.spec_bytes(), m as int)),
        r.end matches Some(e) ==> is_char_boundary(text.spec_bytes(), e as int),
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(b@[m as int - 1] == 0x22u8);
        }
        return Scanned { end: None, read: 0, from, stop };
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            1 <= m,
            memo_str(b@, from, stop),
            !covered(len as int, m as int, from, stop),
            lp(b@, 0x22u8, i as int) == lp(b@, 0x22u8, m as int),
        decreases len - i,
    {
        let byte = b[i];
        if byte == b'"' {
            proof {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, i as int);
                assert(lp(b@, 0x22u8, i as int) == (true, i as int));
            }
            return Scanned { end: Some(i + 1), read: i + 1 - m, from, stop };
        }
        if byte == b'\n' {
            proof {
                assert(lp(b@, 0x22u8, i as int) == (false, i as int));
                lemma_memo_str(b@, m as int, i as int);
            }
            return failed(len, m, i);
        }
        if byte == b'\\' {
            if i + 1 >= len {
                proof {
                    assert(lp(b@, 0x22u8, i as int) == (false, len as int));
                    lemma_memo_str(b@, m as int, len as int);
                }
                return failed(len, m, len);
            }
            if b[i + 1] == b'\n' {
                proof {
                    assert(lp(b@, 0x22u8, i as int) == (false, i as int + 1));
                    lemma_memo_str(b@, m as int, i as int + 1);
                }
                return failed(len, m, i + 1);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    proof {
        assert(lp(b@, 0x22u8, i as int) == (false, len as int));
        lemma_memo_str(b@, m as int, len as int);
    }
    failed(len, m, len)
}

/// The regular expression scan after the opening `/` that ends at `m`,
/// through the memo: it does not start with `*`, `/` or a line feed, and runs
/// to the first `/` that no `\` takes, never over a line.
pub fn regex_end(text: &str, m: usize, from: usize, stop: usize) -> (r: Scanned)
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == 0x2Fu8,
        memo_rx(text.spec_bytes(), from, stop),
    ensures
        memo_rx(text.spec_bytes(), r.from, r.stop),
        answers(text.spec_bytes().len() as int, m as int, from, stop, r, rx_ref(text.spec_bytes(), m as int)),
        r.end matches Some(e) ==> is_char_boundary(text.spec_bytes(), e as int),
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(b@[m as int - 1] == 0x2Fu8);
        }
        return Scanned { end: None, read: 0, from, stop };
    }
    if m < len && (b[m] == b'*' || b[m] == b'/' || b[m] == b'\n') {
        proof {
            assert(rx_ref(b@, m as int) == (false, m as int));
            lemma_memo_rx(b@, m as int, m as int);
        }
        return failed(len, m, m);
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            1 <= m,
            memo_rx(b@, from, stop),
            !covered(len as int, m as int, from, stop),
            !(m < len && (b@[m as int] == 0x2Au8 || b@[m as int] == 0x2Fu8 || b@[m as int]
                == 0x0Au8)),
            lp(b@, 0x2Fu8, i as int) == lp(b@, 0x2Fu8, m as int),
        decreases len - i,
    {
        let byte = b[i];
        if byte == b'/' {
            proof {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, i as int);
                assert(lp(b@, 0x2Fu8, i as int) == (true, i as int));
            }
            return Scanned { end: Some(i + 1), read: i + 1 - m, from, stop };
        }
        if byte == b'\n' {
            proof {
                assert(lp(b@, 0x2Fu8, i as int) == (false, i as int));
                lemma_memo_rx(b@, m as int, i as int);
            }
            return failed(len, m, i);
        }
        if byte == b'\\' {
            if i + 1 >= len {
                proof {
                    assert(lp(b@, 0x2Fu8, i as int) == (false, len as int));
                    lemma_memo_rx(b@, m as int, len as int);
                }
                return failed(len, m, len);
            }
            if b[i + 1] == b'\n' {
                proof {
                    assert(lp(b@, 0x2Fu8, i as int) == (false, i as int + 1));
                    lemma_memo_rx(b@, m as int, i as int + 1);
                }
                return failed(len, m, i + 1);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    proof {
        assert(lp(b@, 0x2Fu8, i as int) == (false, len as int));
        lemma_memo_rx(b@, m as int, len as int);
    }
    failed(len, m, len)
}

/// The block comment scan after the `/*` that ends at `m`, through the memo:
/// it ends at the first `*/`. A scan that found none finds none from a later
/// opener inside the range it read.
pub fn block_end(text: &str, m: usize, from: usize, stop: usize) -> (r: Scanned)
    requires
        m <= text.spec_bytes().len(),
        memo_blk(text.spec_bytes(), from, stop),
    ensures
        memo_blk(text.spec_bytes(), r.from, r.stop),
        answers(text.spec_bytes().len() as int, m as int, from, stop, r, blk_ref(text.spec_bytes(), m as int)),
        r.end matches Some(e) ==> is_char_boundary(text.spec_bytes(), e as int),
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= from && len - m > stop {
        proof {
            assert(covered(len as int, m as int, from, stop));
        }
        return Scanned { end: None, read: 0, from, stop };
    }
    let mut i = m;
    while len - i > 1
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            memo_blk(b@, from, stop),
            !covered(len as int, m as int, from, stop),
            star_slash(b@, i as int) == star_slash(b@, m as int),
        decreases len - i,
    {
        if b[i] == b'*' && b[i + 1] == b'/' {
            proof {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, i as int + 1);
            }
            return Scanned { end: Some(i + 2), read: i + 2 - m, from, stop };
        }
        i += 1;
    }
    proof {
        lemma_memo_blk(b@, m as int);
    }
    // The memo's stop is `0` (the end), where it read to.
    Scanned { end: None, read: len - m, from: len - m, stop: 0 }
}

/// The bytes the scans read (#1231), against where the lexer is. `pos` is
/// where it is, and `top`, where the memo's last failed scan stopped (none
/// from nothing): every scan the memo does not cover starts at or after `top`
/// (the lexer moves on, and the memo covers the bytes before it), so each byte
/// is read by one failed scan, or by the scan that closes a token and the
/// lexer then moves over.
pub open spec fn wf(reads: int, from: usize, stop: usize, pos: int, len: int) -> bool {
    &&& 0 <= pos <= len
    &&& from == 0 || (len - pos <= from <= len && stop <= from)
    &&& reads <= if from == 0 || pos >= len - stop { pos } else { len - stop }
}

/// A scan keeps `wf` (the lexer moves on to the end of the token it took, or
/// past the opener it did not), as `answers` says: over a whole lex the scans
/// read at most as many bytes as the text has.
proof fn lemma_reads_step(
    reads: int,
    from: usize,
    stop: usize,
    pos: int,
    len: int,
    r: Scanned,
    want: (bool, int),
    pos_after: int,
)
    requires
        wf(reads, from, stop, pos, len),
        0 <= pos < len,
        answers(len, pos + 1, from, stop, r, want),
        pos_after == match r.end {
            Some(e) => e as int,
            None => pos + 1,
        },
    ensures
        wf(reads + r.read, r.from, r.stop, pos_after, len),
{
}

/// The lexer moving on, past bytes no scan of this scanner starts in
/// (another token, or another scanner's), keeps `wf`: each scanner keeps its
/// own memo, so a lex reads at most three bytes per byte of its text.
proof fn lemma_reads_move(reads: int, from: usize, stop: usize, pos: int, pos_after: int, len: int)
    requires
        wf(reads, from, stop, pos, len),
        pos <= pos_after <= len,
    ensures
        wf(reads, from, stop, pos_after, len),
{
}

/// At the end of the text one scanner's reads are at most one per byte.
proof fn lemma_reads_total(reads: int, from: usize, stop: usize, len: int)
    requires
        wf(reads, from, stop, len, len),
    ensures
        reads <= len,
{
}

} // verus!

thread_local! {
    /// Per scanner ([`Kind`]), the last scan that found no close, as
    /// `(from, stop)`: the kernels' memo (`memo_str`, `memo_rx`, `memo_blk`),
    /// the bytes left after its opener, and the bytes left where it stopped
    /// (`0` at the end of the text). Lengths to the end: they mean the same
    /// whichever text a lexer was started on.
    static UNCLOSED: Cell<[(usize, usize); 3]> = const { Cell::new([(0, 0); 3]) };
    /// The bytes the scanners read on this thread (a work count for tests).
    #[cfg(test)]
    static SCANNED: Cell<usize> = const { Cell::new(0) };
    /// Whether the tests let [`UNCLOSED`] skip a scan.
    #[cfg(test)]
    static REMEMBER: Cell<bool> = const { Cell::new(true) };
}

/// The scanners that find no close.
#[derive(Clone, Copy)]
enum Kind {
    String = 0,
    Regex = 1,
    BlockComment = 2,
}

/// Runs the verified kernel `scan` of `kind` on the lexer's text, `after` its
/// opener, on the memo of this thread, and gives the length of the rest of the
/// token (its closing delimiter included), or none. logos is the edge: it
/// gives the text and where the opener ended, and moves on by what the caller
/// bumps.
///
/// A scan that found no close would find none from a later opener inside the
/// range it read: a close is decided by the escapes before it, and an opener
/// the scan passed was an escaped one, after which it was in the state a
/// fresh scan starts in; it stops where the first one did, at a line break
/// or the end. So a failure is remembered, and `"\"\"\"…` without a closing quote,
/// an error at each quote, is read once rather than once per quote.
fn remembered(
    kind: Kind,
    lex: &logos::Lexer<'_, Tok>,
    scan: fn(&str, usize, usize, usize) -> Scanned,
) -> Option<usize> {
    let text = lex.source();
    let after = text.len() - lex.remainder().len();
    let slot = kind as usize;
    let mut all = UNCLOSED.with(Cell::get);
    #[cfg(test)]
    let remember = REMEMBER.with(Cell::get);
    #[cfg(not(test))]
    let remember = true;
    let (from, stop) = if remember { all[slot] } else { (0, 0) };
    let found = scan(text, after, from, stop);
    #[cfg(test)]
    SCANNED.with(|c| c.set(c.get() + found.read));
    all[slot] = (found.from, found.stop);
    UNCLOSED.with(|u| u.set(all));
    found.end.map(|end| end - after)
}

fn string(lex: &mut logos::Lexer<'_, Tok>) -> bool {
    remembered(Kind::String, lex, string_end)
        .map(|n| lex.bump(n))
        .is_some()
}

/// A backquoted string runs to the next backquote, over lines.
fn raw_string(lex: &mut logos::Lexer<'_, Tok>) -> bool {
    lex.remainder().find('`').map(|i| lex.bump(i + 1)).is_some()
}

/// `// ...` to the end of the line.
fn line_comment(lex: &mut logos::Lexer<'_, Tok>) {
    lex.bump(lex.remainder().find('\n').unwrap_or(lex.remainder().len()));
}

/// `/* ... */`, not nested: it ends at the first `*/`.
fn block_comment(lex: &mut logos::Lexer<'_, Tok>) -> bool {
    remembered(Kind::BlockComment, lex, block_end)
        .map(|n| lex.bump(n))
        .is_some()
}

fn slash(lex: &mut logos::Lexer<'_, Tok>) -> Slash {
    if lex.extras.continues() {
        return Slash::Divide;
    }
    match remembered(Kind::Regex, lex, regex_end) {
        Some(n) => {
            lex.bump(n);
            Slash::Regex
        }
        None => Slash::Divide,
    }
}

/// `start..end` as a range; a source past 4 GiB is clamped.
#[cfg(test)]
fn text_range(start: usize, end: usize) -> rowan::TextRange {
    let size = |n: usize| rowan::TextSize::from(u32::try_from(n).unwrap_or(u32::MAX));
    rowan::TextRange::new(size(start), size(end.max(start)))
}

/// `%name` is a reference list, unless the expression goes on (a modulo).
fn percent(lex: &mut logos::Lexer<'_, Tok>) -> bool {
    let rest = lex.remainder();
    let starts = rest
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    if !starts || lex.extras.continues() {
        return false;
    }
    let n = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    lex.bump(n);
    true
}

/// The YARA-L lexer as `lex_tokens` reads it (`TokenStream`): logos's lexer
/// with the context of the text before each token, after a byte order mark
/// given as one blank token. Trusted, as the toolkit's logos adapter is
/// (docs/internal/proofs.md).
struct Tokens<'s> {
    source: &'s str,
    lexer: logos::Lexer<'s, Tok>,
    /// A byte order mark not given yet.
    bom: bool,
    /// The token `next_token` read last, for `kind`: none for the mark.
    token: Option<Result<Tok, ()>>,
    /// The context after the tokens named so far.
    context: Context,
}

/// What [`mark_paths`] remembers of the lexemes before the next: the last
/// significant token's kind and end, the kind before it (the name after a
/// plain dot is a table column, and no path continues it), and whether
/// trivia came since.
struct Paths {
    prev: Option<(K, rowan::TextSize)>,
    before: Option<K>,
    touching: bool,
}

impl Paths {
    /// The kind `lexeme` takes, when it is significant (`None` for blanks and
    /// comments, which keep theirs).
    fn kind(&mut self, lexeme: &Lexeme) -> Option<rowan::SyntaxKind> {
        let kind = K::from_raw(lexeme.kind);
        if kind == K::WHITESPACE {
            self.touching = false;
            return None;
        }
        if kind == K::COMMENT {
            // A comment is no blank: tree-sitter took `$e/*c*/.x` as a path.
            return None;
        }
        let before = self.before;
        let after_path = self.touching
            && self.prev.is_some_and(|(k, _)| {
                matches!(k, K::VAR_TOKEN | K::IDENT | K::FIELD_NAME | K::R_BRACK)
                    && !(k == K::IDENT && before == Some(K::DOT))
            });
        let kind = match kind {
            K::DOT if after_path => K::ACCESS_DOT,
            K::L_BRACK if after_path => K::INDEX_L_BRACK,
            k if k.is_word() && self.prev.is_some_and(|(p, _)| p == K::ACCESS_DOT) => K::FIELD_NAME,
            k => k,
        };
        self.before = self.prev.map(|(k, _)| k);
        self.prev = Some((kind, lexeme.range.end()));
        self.touching = true;
        Some(kind.raw())
    }
}

verus! {

// The driver's adapter and the path marks' memory, opaque to the proofs.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExTokens<'s>(Tokens<'s>);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExPaths(Paths);

/// The YARA-L lexer of `source`, at its start, on a fresh memo. Trusted, with
/// `Tokens`' `TokenStream` (docs/internal/proofs.md).
#[verifier::external_body]
fn tokens(source: &str) -> (r: Tokens<'_>)
    ensures
        opentide_parse::stream_text(r) == source.spec_bytes(),
        opentide_parse::stream_at(r) == 0,
{
    UNCLOSED.with(|u| u.set([(0, 0); 3]));
    // A byte order mark at the start is blank, as tree-sitter read it.
    let bom = source.starts_with('\u{feff}');
    let mut lexer = Tok::lexer_with_extras(source, Context::default());
    if bom {
        lexer.bump('\u{feff}'.len_utf8());
    }
    Tokens {
        source,
        lexer,
        bom,
        token: None,
        context: Context::default(),
    }
}

/// The lexemes of `source`: they tile it, trivia included (`tiled`). As the
/// toolkit's `lex` (an error is one character, and lexing resumes after it
/// over the same source, with what the callbacks remember), with the context
/// of the text before each token: the loop is `opentide_parse::lex_tokens`
/// (#2639), and the path marks change kinds alone.
pub fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        opentide_parse::tiled(r@, source.spec_bytes()),
{
    let mut tokens = tokens(source);
    let mut out = opentide_parse::lex_tokens(source, &mut tokens);
    let ghost lexed = out@;
    mark_paths(&mut out);
    proof {
        opentide_parse::lemma_tiled_rekinded(lexed, out@, source.spec_bytes());
    }
    out
}

impl opentide_parse::TokenStream for Tokens<'_> {
    #[verifier::external_body]
    fn next_token(&mut self) -> (r: Option<(bool, usize)>) {
        if self.bom {
            self.bom = false;
            self.token = None;
            return Some((false, '\u{feff}'.len_utf8()));
        }
        let token = self.lexer.next()?;
        let error = token.is_err();
        self.token = Some(token);
        Some((error, self.lexer.span().end))
    }

    #[verifier::external_body]
    fn resume(&mut self, at: usize) {
        self.lexer = Tok::lexer_with_extras(self.source, self.context);
        self.lexer.bump(at);
    }

    #[verifier::external_body]
    fn kind(&mut self, _start: usize, _end: usize) -> (r: rowan::SyntaxKind) {
        let kind = match self.token.take() {
            None => K::WHITESPACE,
            Some(Ok(token)) => token.kind(),
            Some(Err(())) => K::ERROR_TOKEN,
        };
        self.context = self.context.after(kind);
        self.lexer.extras = self.context;
        kind.raw()
    }
}

/// No mark yet.
#[verifier::external_body]
fn new_paths() -> Paths {
    Paths { prev: None, before: None, touching: false }
}

/// The kind `lexeme` takes after what `paths` remembers. Claims nothing: the
/// kind does not move a lexeme's span.
#[verifier::external_body]
fn path_kind(paths: &mut Paths, lexeme: &Lexeme) -> Option<rowan::SyntaxKind> {
    paths.kind(lexeme)
}

/// Re-kinds what only the neighbours decide: a dot or an index bracket with
/// no blank before it, after a variable, a name or `]`, belongs to a path;
/// the word after the dot is its segment, with blanks or comments between
/// them or not (tree-sitter's `token.immediate` bound the dot to what comes
/// before it, not the segment to the dot). The spans do not move.
fn mark_paths(lexemes: &mut Vec<Lexeme>)
    ensures
        final(lexemes)@.len() == old(lexemes)@.len(),
        forall|k: int|
            0 <= k < old(lexemes)@.len() ==> opentide_parse::lexeme_span(
                #[trigger] final(lexemes)@[k],
            ) == opentide_parse::lexeme_span(old(lexemes)@[k]),
{
    let ghost lexed = lexemes@;
    let n = lexemes.len();
    let mut paths = new_paths();
    let mut i = 0;
    while i < n
        invariant
            n == lexed.len(),
            lexemes@.len() == n,
            i <= n,
            forall|k: int|
                0 <= k < n ==> opentide_parse::lexeme_span(#[trigger] lexemes@[k])
                    == opentide_parse::lexeme_span(lexed[k]),
        decreases n - i,
    {
        if let Some(kind) = path_kind(&mut paths, &lexemes[i]) {
            opentide_parse::set_kind(lexemes, i, kind);
        }
        i += 1;
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The driver as it was before its proof (#2639): a fresh lexer on the
    /// rest of the text after each error.
    fn lex_as_before(source: &str) -> Vec<Lexeme> {
        UNCLOSED.with(|u| u.set([(0, 0); 3]));
        let mut out: Vec<Lexeme> = Vec::new();
        let mut context = Context::default();
        let mut base = 0;
        // A byte order mark at the start is blank, as tree-sitter read it.
        if source.starts_with('\u{feff}') {
            base = '\u{feff}'.len_utf8();
            out.push(Lexeme {
                kind: K::WHITESPACE.raw(),
                range: text_range(0, base),
            });
            context = context.after(K::WHITESPACE);
        }
        'restart: while base < source.len() {
            // `base` is 0, past the byte order mark, or an error token's end,
            // which `ceil_char_boundary` puts on a char boundary.
            let mut lexer = Tok::lexer_with_extras(crate::cut(source, base, source.len()), context);
            while let Some(token) = lexer.next() {
                let span = lexer.span();
                let start = base + span.start;
                let (kind, end) = match token {
                    Ok(token) => (token.kind(), base + span.end),
                    Err(()) => (K::ERROR_TOKEN, source.ceil_char_boundary(start + 1)),
                };
                out.push(Lexeme {
                    kind: kind.raw(),
                    range: text_range(start, end),
                });
                context = context.after(kind);
                if kind == K::ERROR_TOKEN {
                    base = end;
                    continue 'restart;
                }
                lexer.extras = context;
            }
            break;
        }
        mark_paths(&mut out);
        out
    }

    #[test]
    fn the_proved_driver_is_the_one_before_it() {
        let alphabet = [
            "\"", "/", "*", "\\", "\n", "`", "a", "(", ")", "[", "]", ".", "%", "$", "1", " ", "§",
            "\u{feff}", "é", "#",
        ];
        let mut all = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            all.extend(next.iter().cloned());
            frontier = next;
        }
        for source in &all {
            assert_eq!(lex(source), lex_as_before(source), "{source:?}");
        }
    }

    /// `(kind, text)` of the lexemes of `source` that are not whitespace.
    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .iter()
            .filter(|l| l.kind != K::WHITESPACE.raw())
            .map(|l| {
                (
                    K::from_raw(l.kind),
                    source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn keywords_are_read_in_any_case_and_only_whole() {
        for source in ["rule", "RULE", "rUlE", "Window_Start"] {
            assert!(kinds(source)[0].0.is_keyword(), "{source}");
        }
        for source in [
            "metadata",
            "rules",
            "ruler_",
            "meta1",
            "every",
            "Cross",
            "graph_append",
        ] {
            assert_eq!(kinds(source)[0].0, K::IDENT, "{source}");
        }
    }

    #[test]
    fn a_path_is_marked_by_what_touches_it() {
        let k = kinds("$e.network.dhcp.options[\"k\"].x");
        let expected = [
            K::VAR_TOKEN,
            K::ACCESS_DOT,
            K::FIELD_NAME,
            K::ACCESS_DOT,
            K::FIELD_NAME,
            K::ACCESS_DOT,
            K::FIELD_NAME,
            K::INDEX_L_BRACK,
            K::STRING,
            K::R_BRACK,
            K::ACCESS_DOT,
            K::FIELD_NAME,
        ];
        assert_eq!(k.iter().map(|k| k.0).collect::<Vec<_>>(), expected);
        // A blank before the dot or the bracket ends the path; `%table.column` has a plain dot.
        assert_eq!(kinds("$e .x")[1].0, K::DOT);
        assert_eq!(kinds("$e\n[1]")[1].0, K::L_BRACK);
        assert_eq!(kinds("%t.col")[1].0, K::DOT);
        // A table column is no path: a bracket after it opens an array.
        assert_eq!(kinds("%t .col[1]")[3].0, K::L_BRACK);
        // Inside a group an operand goes on: a modulo, a division.
        let k: Vec<K> = kinds("($a = %x %y.z)").iter().map(|k| k.0).collect();
        assert!(
            k.contains(&K::PERCENT) && k.iter().filter(|k| **k == K::REF_LIST_TOKEN).count() == 1
        );
        assert_eq!(
            kinds("($a / $b / $c)")
                .iter()
                .filter(|k| k.0 == K::SLASH)
                .count(),
            2
        );
        assert_eq!(kinds("f($a, /x/)")[4].0, K::REGEX_LIT);
        assert_eq!(kinds("any of[$a]")[2].0, K::L_BRACK);
        assert_eq!(kinds("strings.to_lower(x)")[2].0, K::FIELD_NAME);
        // The segment after a dot may follow a blank (tree-sitter accepted it).
        assert_eq!(kinds("$e. and")[2].0, K::FIELD_NAME);
        assert_eq!(kinds("a.\n b")[2].0, K::FIELD_NAME);
        // A comment is no blank.
        assert_eq!(kinds("$e/**/.x")[2].0, K::ACCESS_DOT);
        assert_eq!(kinds("$e/**/.x")[3].0, K::FIELD_NAME);
    }

    /// The bytes the scanners read to lex `source`.
    fn scanned(source: &str) -> usize {
        let before = SCANNED.with(Cell::get);
        let _ = lex(source);
        SCANNED.with(Cell::get) - before
    }

    /// A scan that finds no close is not repeated from each opener inside
    /// it: these texts have an unclosed opener at every other byte, and a scan
    /// to the end from each would read the square of their length.
    #[test]
    fn unclosed_openers_are_read_once() {
        let n = 20_000;
        for (name, source) in [
            ("escaped quotes", format!("a = \"{}", "\\\"".repeat(n))),
            ("quotes and backslashes", "\"\\".repeat(n)),
            ("escaped slashes", format!("a = /{}", "\\/".repeat(n))),
            ("block comments", "/*".repeat(n)),
            // Each line is read to its end, and no further.
            ("lines", "\"\\\"\n".repeat(n)),
            ("regexes on lines", "a = /\\/\n".repeat(n)),
        ] {
            let read = scanned(&source);
            assert!(
                read <= 2 * source.len(),
                "{name}: {read} bytes read for {} bytes of text",
                source.len()
            );
        }
    }

    /// What the memory of a failed scan may skip is only what the scan would
    /// fail: every text of up to seven bytes of quotes, backslashes, slashes,
    /// stars, a letter and a line break lexes as it does with no memory.
    #[test]
    fn remembering_a_failed_scan_changes_no_lexeme() {
        let alphabet = ['"', '\\', '/', '*', 'a', '\n'];
        let mut texts = 0;
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let remembered = lex(&source);
                REMEMBER.with(|r| r.set(false));
                let forgotten = lex(&source);
                REMEMBER.with(|r| r.set(true));
                assert_eq!(remembered, forgotten, "{source:?}");
                texts += 1;
            }
        }
        assert!(texts > 300_000, "{texts}");
    }

    #[test]
    fn a_slash_is_a_regex_when_one_reads_and_else_a_division() {
        assert_eq!(kinds(r"= /a\/b+/ nocase")[1], (K::REGEX_LIT, r"/a\/b+/"));
        assert_eq!(kinds("a / b")[1].0, K::SLASH);
        assert_eq!(kinds("a /b\n/ c")[1].0, K::SLASH, "a regex stays on a line");
        assert_eq!(kinds("// a\nx")[0], (K::COMMENT, "// a"));
        assert_eq!(kinds("/* a */ x")[0], (K::COMMENT, "/* a */"));
        assert_eq!(kinds("/* a")[0].0, K::ERROR_TOKEN, "never closed");
        assert_eq!(kinds("/*/ x */")[0], (K::COMMENT, "/*/ x */"));
    }

    /// B1 of the review of #1375: tree-sitter lexed `/`, `%name` and the
    /// segment after a dot by what the parser took next.
    #[test]
    fn what_the_parser_takes_next_decides_a_slash_a_percent_and_a_segment() {
        let kinds_of = |s: &str| kinds(s).iter().map(|k| k.0).collect::<Vec<_>>();
        for source in [
            "$z = ($e.a/$e.b/2)",
            "($a/b/2)",
            "(f($a) /re/ 2)",
            "f($a / $b / $c)",
            "[$a / $b / 1]",
        ] {
            let k = kinds_of(source);
            assert!(!k.contains(&K::REGEX_LIT), "{source}: {k:?}");
            assert_eq!(k.iter().filter(|k| **k == K::SLASH).count(), 2, "{source}");
        }
        for source in [
            "$z = if($a %b, 1, 2)",
            "($a %b)",
            "f($a %b)",
            "[$a %b]",
            "($g.graph.entity.ip  %hosts.ip)",
        ] {
            let k = kinds_of(source);
            assert!(!k.contains(&K::REF_LIST_TOKEN), "{source}: {k:?}");
            assert!(k.contains(&K::PERCENT), "{source}");
        }
        // At the top of a section both start a statement.
        assert!(kinds_of("$a %b").contains(&K::REF_LIST_TOKEN));
        assert!(kinds_of("$a / $b / $c").contains(&K::REGEX_LIT));
        // Operands start a regex or a list again after an operator or a comma.
        assert!(kinds_of("f($a, %l)").contains(&K::REF_LIST_TOKEN));
        assert!(kinds_of("($a = /x/)").contains(&K::REGEX_LIT));
        // The segment after a dot may follow blanks and newlines.
        for source in [
            "$e.principal. hostname = 1",
            "$e.principal.\n hostname",
            "a.\n/*c*/b",
        ] {
            assert!(kinds_of(source).contains(&K::FIELD_NAME), "{source}");
            assert!(!kinds_of(source).contains(&K::ERROR_TOKEN), "{source}");
        }
    }

    #[test]
    fn strings_and_numbers() {
        assert_eq!(kinds(r#""a\"b\\""#)[0], (K::STRING, r#""a\"b\\""#));
        assert_eq!(kinds("\"abc\n")[0].0, K::ERROR_TOKEN);
        assert_eq!(kinds("`a\nb`")[0], (K::RAW_STRING, "`a\nb`"));
        assert_eq!(kinds("`a")[0].0, K::ERROR_TOKEN);
        let k = kinds("1 1.5 10m 2d $x #e %l");
        let expected = [
            K::INTEGER,
            K::FLOAT,
            K::DURATION,
            K::DURATION,
            K::VAR_TOKEN,
            K::COUNT_TOKEN,
            K::REF_LIST_TOKEN,
        ];
        assert_eq!(k.iter().map(|k| k.0).collect::<Vec<_>>(), expected);
    }

    /// A token of a million repeats must not overflow a small stack: the
    /// scanners are loops (the logos stack trap, found in the kuery review).
    #[test]
    fn a_huge_token_does_not_overflow_the_stack() {
        let n = 1_000_000;
        let sources = [
            format!("\"{}\"", "\\a".repeat(n)),
            format!("/{}/", "\\a".repeat(n)),
            format!("`{}`", "a".repeat(n)),
            format!("/*{}*/", "a".repeat(n)),
            format!("// {}", "a".repeat(n)),
            "a".repeat(n),
            "$a".repeat(n),
            " ".repeat(n),
            // Multi-byte blanks: a repeated class of them recursed in logos.
            "\u{a0}".repeat(n),
            "\u{3000}\u{2028}\r\n".repeat(n / 4),
            "1".repeat(n),
            format!("1.{}", "1".repeat(n)),
            format!("1{}", "a".repeat(n)),
            format!("${}", "a".repeat(n)),
            format!("#{}", "a".repeat(n)),
            format!("%{}", "a".repeat(n)),
            format!("\"{}\"", "é".repeat(n)),
            format!("/{}/", "é".repeat(n)),
            "é".repeat(n),
        ];
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || {
                for source in &sources {
                    let lexemes = lex(source);
                    assert_eq!(
                        lexemes.last().map(|l| usize::from(l.range.end())),
                        Some(source.len())
                    );
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
