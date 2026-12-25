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
#[cfg(verus_keep_ghost)]
use opentide_parse::_VERUS_VERIFIED_quoted_body;
use opentide_parse::{ByteSet, Escape, Lexeme, QuoteRule, push_lexeme, quoted_body};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    closed, lemma_quoted, lemma_tiles_push, lexeme_span, quoted_ref, tiled, tiles,
};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    Work, ascii_lower, lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within,
};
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
#[verus_verify]
#[derive(Clone, Copy, Debug)]
struct Memo {
    /// No `*/` follows a `/*` from here on.
    block: usize,
    /// No closing quote follows a `"` from here on.
    string: usize,
    /// No `]` follows a `[` from here to the end of the line (`.1`).
    class: (usize, usize),
}

#[verus_verify]
impl Memo {
    const NONE: Self = Self {
        block: usize::MAX,
        string: usize::MAX,
        class: (usize::MAX, 0),
    };
}

/// Counts a character the scanner read, in a test build (`SCANNED`): it
/// runs where `scan_word` adds one to its ghost count, so the test count is
/// the driver's `scanned`. Claims nothing.
#[verus_verify(external_body)]
#[inline]
fn count_scanned() {
    #[cfg(test)]
    SCANNED.with(|n| n.set(n.get() + 1));
}

/// Counts `n` bytes read, in a test build (`READS`). Claims nothing.
#[verus_verify(external_body)]
#[inline]
fn count_reads(n: usize) {
    #[cfg(test)]
    READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// CQL's string for the toolkit's quote scanner (#2917): `"`, a backslash
/// taking the byte after it whatever it is, and no byte that stops it.
#[verus_verify]
pub(crate) const RULE: QuoteRule = QuoteRule {
    delim: 0x22,
    escape: Escape::Backslash,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// The raw rowan kind of `kind`. Claims nothing: the tiling holds whatever
/// kind a lexeme has.
#[verus_verify(external_body)]
fn raw(kind: K) -> rowan::SyntaxKind {
    kind.raw()
}

/// Pushes a lexeme of `kind` over `start..end` of the source
/// (`opentide_parse::push_lexeme`, the trusted edge of every proved lexer).
#[verus_spec(
    ensures
        final(out)@.len() == old(out)@.len() + 1,
        final(out)@.drop_last() == old(out)@,
        lexeme_span(final(out)@.last()) == (start as int, end as int),
)]
fn emit(out: &mut Vec<Lexeme>, kind: K, start: usize, end: usize) {
    push_lexeme(out, raw(kind), start, end);
}

/// The fixed token at `start`: logos's longest match of the punctuation, its
/// kind and end. Trusted: logos's lexer is outside the proof; every token it
/// matches is non-empty ASCII text, so it ends on a char boundary inside the
/// source (docs/internal/proofs.md).
///
/// Trusted too, for the work bound (#2711): `Punct` is fixed text, no regex,
/// and its longest token is `<=>`, three bytes, so logos's DFA reads at most
/// three bytes from `start`, matched or not, and never looks past them; the
/// caller charges three to `reads` for each call. It is the CQL lexer's only
/// logos scan, and it is not resumed: where it matches nothing, the driver
/// reads the one character itself and moves past it (an `ERROR_TOKEN`), so a
/// failed match costs its three bytes once, paid by that character.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(t) ==> start < t.1 <= s.spec_bytes().len() && forall|j: int|
            start <= j < t.1 ==> #[trigger] s.spec_bytes()[j] < 0x80u8,
)]
fn punct_at(s: &str, start: usize) -> Option<(K, usize)> {
    let mut punct = Punct::lexer(s.get(start..).unwrap_or(""));
    match punct.next() {
        Some(Ok(p)) => Some((p.kind(), start + punct.span().end)),
        _ => None,
    }
}

// ---- Characters ----------------------------------------------------------------------------

/// The characters `skip_while` keeps: the scanners' classes.
#[verus_verify]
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
    /// A parameter's name in an expression: field characters and `-`.
    FieldDash,
    /// A saved query's name, a parameter's in a filter and an expression
    /// pattern's body: field characters, `* + - /` and `:`.
    FieldPattern,
}

/// The length of `s` in bytes.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r => ensures r == s.spec_bytes().len())]
fn text_len(s: &str) -> usize {
    s.as_bytes().len()
}

/// `c` is whitespace.
#[verus_spec(r => ensures r ==> c < 0x80u8, r == space(c))]
fn is_space(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0Cu8
}

#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not ranges"
)]
#[verus_spec(r => ensures r ==> c < 0x80u8, r == (0x30u8 <= c && c <= 0x39u8))]
fn is_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not ranges"
)]
#[verus_spec(r => ensures r ==> c < 0x80u8, r == alpha(c))]
fn is_alpha(c: u8) -> bool {
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
}

#[verus_spec(r => ensures r ==> c < 0x80u8, r == ident(c))]
fn is_ident(c: u8) -> bool {
    is_alpha(c) || is_digit(c) || c == b'_'
}

/// The characters a pattern adds to the field characters (`:` is handled apart).
#[verus_spec(r => ensures r ==> c < 0x80u8, r == pattern_only(c))]
fn is_pattern_only(c: u8) -> bool {
    c == b'*' || c == b'+' || c == b'-' || c == b'/'
}

/// An ASCII field character (`is_scan_char` below U+0080).
#[verus_spec(r => ensures r ==> c < 0x80u8, r == ascii_scan(c))]
fn is_ascii_scan(c: u8) -> bool {
    c == b'#'
        || c == b'%'
        || c == b'&'
        || c == b'.'
        || c == b'@'
        || c == b'^'
        || c == b'~'
        || c == b'\\'
        || is_ident(c)
}

// ---- The scanner ---------------------------------------------------------------------------

/// What the grammar accepts next.
#[verus_verify]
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
#[verus_verify]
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
#[verus_verify]
#[derive(Clone, Copy, Debug)]
struct Open {
    frame: Frame,
    ret: Mode,
}

/// The last token, for the few places that look back.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
struct Prev {
    kind: K,
    end: usize,
    is_match: bool,
    saved_name: bool,
}

/// What the scanner may return where it is called.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the scanner's four valid symbols"
)]
struct Flags {
    free: bool,
    value: bool,
    function: bool,
    assign: bool,
}

/// The shape of the word `scan` reads: an identifier, `ident:ident`, or anything else.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Ident1,
    Colon,
    Ident2,
    Other,
}

/// `c` in ASCII lower case.
#[verus_spec(r => ensures r == ascii_lower(c))]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not ranges"
)]
fn lower(c: u8) -> u8 {
    if b'A' <= c && c <= b'Z' { c + 32 } else { c }
}

// ---- The driver ----------------------------------------------------------------------------

/// The bytes the scans read for each byte the driver moves past (#2711), but
/// what the fronts pay for: each step of the driver reads a few bytes, and
/// what each scan reads of its token, a few times over.
#[verus_verify]
pub const WORK_K: u64 = 68;

/// The bytes the scans read for each byte of the source, at most (#2711):
/// `WORK_K`; three bytes for each character the scanner reads, which are at
/// most three a byte and one (`Driver::paid`); and what the fronts can move,
/// weighed, at most 21 a byte and 21 (`Driver::fronts`). A source of one byte
/// or more absorbs the constants: `68 + 9 + 21 + 24 = 122`.
#[verus_verify]
pub const WORK_C: u64 = WORK_K + 54;

/// Lexes `source`: every byte is in exactly one lexeme (`tiled`).
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub fn lex(source: &str) -> Vec<Lexeme> {
    proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut reads) }
    lex_reading(source)
}

/// The lexemes of `source`, as `lex` returns them: they tile it, and the
/// bytes every scan of the run read, added to `reads`, are at most `WORK_C`
/// for each byte of the source (#2711). The whole run is here: the driver
/// has no post-pass.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        tiled(r@, source.spec_bytes()),
        final(reads)@ <= old(reads)@ + WORK_C * source.spec_bytes().len(),
)]
fn lex_reading(source: &str) -> Vec<Lexeme> {
    let driver = lex_driver(source);
    proof! {
        *reads = Ghost(reads@ + driver.work(source).reads);
    }
    driver.out
}

#[verus_verify]
impl Driver {
    #[verus_spec(
        requires
            old(self).wf(s),
            old(self).paid(s),
            old(self).shape(s),
            old(self).reads@ <= 3 * old(self).scanned@ + WORK_K * old(self).pos + old(
                self,
            ).fronts(s),
        ensures
            final(self).wf(s),
            final(self).pos == s.spec_bytes().len(),
            final(self).paid(s),
            final(self).reads@ <= 3 * final(self).scanned@ + WORK_K * final(self).pos + final(self).fronts(s),
            s.spec_bytes().len() == 0 ==> final(self).reads@ == old(self).reads@,
    )]
    fn run(&mut self, s: &str) {
        let len = text_len(s);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == s.spec_bytes().len(),
                self.wf(s),
                self.paid(s),
                self.shape(s),
                self.reads@ <= 3 * self.scanned@ + WORK_K * self.pos + self.fronts(s),
                len == 0 ==> self.reads@ == old(self).reads@,
            decreases len - self.pos,
        ))]
        while self.pos < len {
            proof_decl! { let ghost before = *self; }
            if self.trivia(s) {
                proof! {
                    // Trivia starts on no field or pattern character: the
                    // reads end at `pos` or one past it.
                    let b = s.spec_bytes();
                    let p = before.pos as int;
                    assert(field_w(b, p) == 0);
                    assert(run_end(b, p) == p);
                    assert(!colon_run(b, p));
                    assert(b[p] != 0x2Fu8 ==> prun(b, p) == p);
                    lemma_spent_step(before, *self, s, 3, 4);
                }
                continue;
            }
            proof_decl! { let ghost mid = *self; }
            if matches!(self.mode, Mode::After) {
                self.settle(s);
            }
            proof_decl! { let ghost settled = *self; }
            self.token(s);
            proof! {
                lemma_spent_chain(before, mid, settled, s, 3, 4, 0, 2, 3);
                lemma_spent_chain(before, settled, *self, s, 3, 6, 20, 41, 20);
                lemma_spent_step(before, *self, s, 20, 47);
            };
        }
    }

    fn top(&self) -> Option<Frame> {
        let n = self.stack.len();
        if n == 0 {
            None
        } else {
            Some(self.stack[n - 1].frame)
        }
    }

    #[verus_spec(r =>
        ensures
            r.free || r.value <==> pattern_mode(self.mode),
            r.free || r.value || r.function || r.assign ==> !(self.mode is Cmp) && !(
            self.mode is After),
    )]
    fn flags(&self) -> Flags {
        let none = Flags {
            free: false,
            value: false,
            function: false,
            assign: false,
        };
        match self.mode {
            Mode::Step => Flags {
                free: true,
                value: false,
                function: true,
                assign: true,
            },
            Mode::Guard => Flags {
                free: true,
                value: false,
                function: true,
                assign: false,
            },
            Mode::AfterAssign => Flags {
                free: false,
                value: false,
                function: true,
                assign: true,
            },
            Mode::Value | Mode::PName | Mode::ArgName => Flags {
                value: true,
                ..none
            },
            Mode::Operand { elem } => Flags {
                function: true,
                assign: elem,
                ..none
            },
            Mode::Cmp | Mode::Link | Mode::After => none,
        }
    }

    /// The mode after a value in the current mode.
    #[verus_spec(
        ensures
            final(self).kept(old(self)),
            (old(self).mode is Step || old(self).mode is Guard || old(self).mode is Value) ==> (
            final(self).mode is Step || final(self).mode is After),
    )]
    fn after_atom(&mut self) {
        self.mode = self.after_atom_mode();
    }

    #[verus_spec(r =>
        ensures
            (self.mode is Step || self.mode is Guard || self.mode is Value) ==> (r is Step
                || r is After),
    )]
    fn after_atom_mode(&self) -> Mode {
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

    /// The token at `self.pos`, after the scanner's answer, `scanned`.
    #[verus_spec(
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
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 20, 32),
    )]
    fn lexeme(&mut self, s: &str, scanned: Option<(K, usize)>, was_field: bool) {
        let start = self.pos;
        proof_decl! { let ghost l0 = *self; }
        if let Some((kind, end)) = scanned {
            self.scanned_token(s, kind, end);
            return;
        }
        if self.atom(s, was_field) {
            return;
        }
        proof_decl! { let ghost l1 = *self; }
        self.fixed(s, start, was_field);
        proof! {
            lemma_spent_chain(l0, l1, *self, s, 0, 14, 6, 10, 20);
        };
    }

    /// The token the scanner returned, `kind` to `end`.
    #[verus_spec(
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos == end,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 1, 0),
    )]
    fn scanned_token(&mut self, s: &str, kind: K, end: usize) {
        proof_decl! { let ghost l0 = *self; }
        match kind {
            K::FUNCTION_NAME_TOKEN => {
                self.call_ret = if matches!(self.mode, Mode::Step | Mode::Guard | Mode::AfterAssign)
                {
                    Mode::Step
                } else {
                    Mode::After
                };
                self.push(s, kind, end);
            }
            // The field of an assignment: `:=` follows.
            K::ASSIGN_FIELD_TOKEN => {
                self.push(s, kind, end);
                if matches!(self.mode, Mode::Operand { .. }) {
                    self.mode = Mode::After;
                }
            }
            K::PATTERN => {
                self.push(s, kind, end);
                self.after_atom();
                self.calls_ok = false;
            }
            _ => self.push(s, kind, end),
        }
        proof! {
            lemma_spent_of(l0, *self, s, 1, 0);
        };
    }

    /// A fixed token, and what it does to the mode and the brackets.
    #[verus_spec(
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos >= end,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 6, 7),
    )]
    fn punct(&mut self, s: &str, kind: K, end: usize) {
        proof! {
            reveal(Driver::fronts);
        }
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
            }
            _ => self.punct_other(s, kind, mode),
        }
    }

    /// An opening bracket: which frame it opens, and the mode inside and after it.
    #[verus_spec(ensures final(self).kept(old(self)))]
    fn punct_open(&mut self, kind: K, prev: Prev, adjacent: bool, mode: Mode, value_ret: Mode) {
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
            }
            K::L_BRACK => {
                let ret = match mode {
                    Mode::Step | Mode::Guard => Mode::Step,
                    Mode::Value => value_ret,
                    _ => Mode::After,
                };
                self.open(Frame::Brack, ret, Mode::Operand { elem: true });
            }
            K::L_BRACE => match mode {
                Mode::Operand { .. } | Mode::After => {
                    self.open(Frame::Subquery, Mode::After, Mode::Step);
                }
                _ => {
                    if prev.is_match {
                        self.open(Frame::Match, Mode::Step, Mode::Guard);
                    } else {
                        self.open(Frame::Case, Mode::Step, Mode::Step);
                    }
                }
            },
            _ => self.open(Frame::Param, value_ret, Mode::PName),
        }
    }

    /// Every other fixed token: separators, closers and operators.
    #[verus_spec(
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 6, 7),
    )]
    fn punct_other(&mut self, s: &str, kind: K, mode: Mode) {
        proof! {
            reveal(Driver::fronts);
        }
        match kind {
            K::QUESTION => self.parameter(s),
            K::DOLLAR => {
                if matches!(mode, Mode::Step) {
                    self.saved_query(s);
                }
            }
            K::R_PAREN | K::R_BRACK | K::R_BRACE => self.close(kind),
            K::PIPE => {
                self.pop_rhs();
                self.mode = Mode::Step;
                self.calls_ok = true;
            }
            K::BANG => self.calls_ok = false,
            K::SEMI => {
                self.pop_rhs();
                self.calls_ok = true;
                self.mode = if matches!(self.top(), Some(Frame::Match)) {
                    Mode::Guard
                } else {
                    Mode::Step
                };
            }
            K::COMMA => {
                self.pop_rhs();
                self.mode = match self.top() {
                    Some(Frame::Func) => Mode::Operand { elem: false },
                    Some(Frame::Brack) => Mode::Operand { elem: true },
                    Some(Frame::Saved) => Mode::ArgName,
                    _ => Mode::Step,
                };
            }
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
                    }
                    _ => mode,
                };
            }
            K::COLON_EQ => match mode {
                Mode::Step => {
                    self.open(Frame::Rhs, Mode::AfterAssign, Mode::Operand { elem: false });
                }
                Mode::After => self.open(Frame::Rhs, Mode::After, Mode::Operand { elem: false }),
                _ => {}
            },
            K::LT | K::LT_EQ | K::GT | K::GT_EQ => {
                self.mode = match mode {
                    Mode::Step => Mode::Cmp,
                    Mode::After => Mode::Operand { elem: false },
                    _ => mode,
                };
            }
            K::EQ_EQ
            | K::LT_EQ_GT
            | K::PLUS
            | K::MINUS
            | K::STAR
            | K::SLASH
            | K::PERCENT
            | K::COLON => {
                if matches!(kind, K::LT_EQ_GT) && matches!(mode, Mode::Step) {
                    self.mode = Mode::Link;
                } else if matches!(mode, Mode::After) {
                    self.mode = Mode::Operand { elem: false };
                }
            }
            K::EQ_TILDE => self.mode = Mode::Step,
            K::FAT_ARROW => {
                self.mode = Mode::Step;
                self.calls_ok = true;
            }
            _ => {}
        }
    }

    #[verus_spec(ensures final(self).kept(old(self)))]
    fn open(&mut self, frame: Frame, ret: Mode, mode: Mode) {
        self.stack.push(Open { frame, ret });
        self.mode = mode;
        // A group of filters holds filters; a body holds steps.
        self.calls_ok = !matches!(frame, Frame::ParenFilter);
    }

    #[verus_spec(ensures final(self).kept(old(self)))]
    fn pop_rhs(&mut self) {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.kept(old(self)),
            decreases self.stack@.len(),
        ))]
        while matches!(self.top(), Some(Frame::Rhs)) {
            if self.stack.pop().is_none() {
                break;
            }
        }
    }

    #[verus_spec(ensures final(self).kept(old(self)))]
    fn close(&mut self, kind: K) {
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
}

/// `found`, or `kind` to `end` when it is longer.
#[verus_spec(r =>
    ensures
        r is Some,
        r->Some_0.1 == end || (found is Some && r->Some_0.1 == found->Some_0.1),
        r->Some_0.1 >= end,
        found matches Some(f) ==> r->Some_0.1 >= f.1,
)]
fn longer(found: Option<(K, usize)>, kind: K, end: usize) -> Option<(K, usize)> {
    match found {
        Some(best) => {
            if best.1 >= end {
                Some(best)
            } else {
                Some((kind, end))
            }
        }
        None => Some((kind, end)),
    }
}

/// Whether a closing `kind` closes `frame`.
#[verus_verify]
fn closes(kind: K, frame: Frame) -> bool {
    match kind {
        K::R_PAREN => matches!(
            frame,
            Frame::ParenFilter | Frame::ParenExpr | Frame::Func | Frame::Saved
        ),
        K::R_BRACK => matches!(frame, Frame::Brack),
        _ => matches!(
            frame,
            Frame::Case | Frame::Match | Frame::Subquery | Frame::Param
        ),
    }
}

/// Adds `n` bytes read to the ghost count, and, in a test build, to the
/// runtime count the tests bound (`READS`): every read the proof counts goes
/// through here, so the two counts are the same.
#[inline]
#[verus_spec(
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        final(reads)@ == old(reads)@ + n,
)]
fn add_reads(n: usize) {
    count_reads(n);
    proof! { *reads = Ghost(reads@ + n as int); }
}

/// The end of a string's body from `from`: `string_body`, scanned by the
/// toolkit's quote scanner (`opentide_parse::quoted_body` under [`RULE`]),
/// which counts in its loop each byte it reads, at most each byte up to where
/// it stops once. The runtime count (`READS`) adds the same bytes.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= b@.len(),
    ensures
        opt(r) == string_body(b@, from as int),
        r matches Some(e) ==> from < e <= b@.len() && b@[e - 1] == 0x22u8,
        old(reads)@ <= final(reads)@ <= old(reads)@ + ends_or(r, b@.len() as int) - from,
)]
fn string_body_end(b: &[u8], from: usize) -> Option<usize> {
    proof! {
        lemma_rule();
        lemma_string_body_kernel(b@, from as int);
        lemma_quoted(b@, RULE, from as int);
    }
    proof_with! { Tracked(reads) }
    let call_1 = quoted_body(b, from, RULE);
    match call_1 {
        Ok(end) => {
            count_reads(end - from);
            Some(end)
        }
        Err(_) => {
            count_reads(b.len() - from);
            None
        }
    }
}

/// The end of a string at `i`: `"([^"\\]|\\.)*"`; unterminated is no token.
///
/// It reads the string, or one byte; a scan that fails reads to the end and
/// moves the memo to `i`, before which it was not (the memo's front: no later
/// string scan reads past one byte).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r) == string_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).block == old(memo).block,
        final(memo).class == old(memo).class,
        old(reads)@ <= final(reads)@,
        final(memo).string == old(memo).string ==> final(reads)@ <= old(reads)@ + if r is Some {
            r->Some_0 - i
        } else {
            1
        },
        final(memo).string != old(memo).string ==> final(memo).string == i && i < old(memo).string
            && i < s.spec_bytes().len() && final(reads)@ <= old(reads)@ + s.spec_bytes().len() - i,
)]
fn string_end(s: &str, i: usize, memo: &mut Memo) -> Option<usize> {
    let b = s.as_bytes();
    if i >= b.len() {
        return None;
    }
    proof_with! { Tracked(reads) }
    add_reads(1);
    if b[i] != b'"' {
        return None;
    }
    if i >= memo.string {
        proof! {
            reveal(strings_fail);
        }
        return None;
    }
    proof_with! { Tracked(reads) }
    let end = string_body_end(b, i + 1);
    if end.is_none() {
        proof! {
            lemma_string_fails_on(b@, i + 1);
            reveal(strings_fail);
        }
        memo.string = i;
    } else {
        proof! {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(b@, end->Some_0 - 1);
        };
    }
    end
}

/// The first line break at or after `from`, or the end: `line_end`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= b@.len(),
    ensures
        r == line_end(b@, from as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + r - from + 1,
)]
fn line_end_of(b: &[u8], from: usize) -> usize {
    let len = b.len();
    let mut j = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= j <= len,
            line_end(b@, j as int) == line_end(b@, from as int),
            old(reads)@ <= reads@ <= old(reads)@ + j - from,
        decreases len - j,
    ))]
    while j < len && b[j] != b'\r' && b[j] != b'\n' {
        proof_with! { Tracked(reads) }
        add_reads(1);
        j += 1;
    }
    // The byte the loop stopped at.
    proof_with! { Tracked(reads) }
    add_reads(1);
    j
}

/// The index after the first `*/` at or after `from`: `star_slash`. Two bytes
/// a step.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= b@.len(),
    ensures
        opt(r) == star_slash(b@, from as int),
        r matches Some(e) ==> from + 2 <= e <= b@.len() && b@[e - 1] == 0x2Fu8,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 2 * (ends_or(r, b@.len() as int) - from),
)]
fn star_slash_at(b: &[u8], from: usize) -> Option<usize> {
    let len = b.len();
    let mut j = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= j <= len,
            star_slash(b@, j as int) == star_slash(b@, from as int),
            old(reads)@ <= reads@ <= old(reads)@ + 2 * (j - from),
        decreases len - j,
    ))]
    while len - j > 1 {
        proof_with! { Tracked(reads) }
        add_reads(2);
        if b[j] == b'*' && b[j + 1] == b'/' {
            return Some(j + 2);
        }
        j += 1;
    }
    None
}

/// The end of the block comment whose body starts at `body`, after its `/*`,
/// through the memo.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        2 <= body <= b@.len(),
        memo_ok(*old(memo), b@),
    ensures
        memo_ok(*final(memo), b@),
        opt(r) == star_slash(b@, body as int),
        r matches Some(e) ==> body + 2 <= e <= b@.len() && b@[e - 1] == 0x2Fu8,
        final(memo).string == old(memo).string,
        final(memo).class == old(memo).class,
        old(reads)@ <= final(reads)@,
        final(memo).block == old(memo).block ==> final(reads)@ <= old(reads)@ + 2 * (ends_or(
            r,
            body as int,
        ) - body),
        final(memo).block != old(memo).block ==> final(memo).block == body - 2 && body - 2 < old(
            memo,
        ).block && final(reads)@ <= old(reads)@ + 2 * (b@.len() - body),
)]
fn block_comment_end(b: &[u8], body: usize, memo: &mut Memo) -> Option<usize> {
    let open = body - 2;
    if open >= memo.block {
        proof! {
            lemma_no_star_slash(b@, memo.block + 2, body as int);
        }
        return None;
    }
    proof_with! { Tracked(reads) }
    let close = star_slash_at(b, body);
    if close.is_none() {
        memo.block = open;
    }
    close
}

/// The end of a line comment at `i` (`true`), or of a terminated block comment (`false`; they
/// do not nest).
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_map,
        reason = "the arms hold proofs, which a build erases"
    )
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        memo_ok(*old(memo), s.spec_bytes()),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt_comment(r) == comment_ref(s.spec_bytes(), i as int),
        r matches Some(c) ==> i < c.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            c.1 as int,
        ),
        final(memo).string == old(memo).string,
        final(memo).class == old(memo).class,
        old(reads)@ <= final(reads)@,
        final(memo).block == old(memo).block ==> final(reads)@ <= old(reads)@ + if r is Some {
            2 * (r->Some_0.1 - i) + 3
        } else {
            2
        },
        final(memo).block != old(memo).block ==> final(memo).block == i && i < old(memo).block && i
            < s.spec_bytes().len() && final(reads)@ <= old(reads)@ + 2 * (s.spec_bytes().len() - i),
)]
fn comment_at(s: &str, i: usize, memo: &mut Memo) -> Option<(bool, usize)> {
    let b = s.as_bytes();
    let len = b.len();
    if i >= len || len - i < 2 {
        return None;
    }
    proof_with! { Tracked(reads) }
    add_reads(2);
    if b[i] != b'/' {
        return None;
    }
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    if b[i + 1] == b'/' {
        proof_with! { Tracked(reads) }
        let end = line_end_of(b, i);
        proof! {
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
    proof_with! { Tracked(reads) }
    let end = block_comment_end(b, i + 2, memo);
    match end {
        Some(e) => {
            proof! {
                lemma_ascii_char(b@, e - 1);
            }
            Some((false, e))
        }
        None => None,
    }
}

/// The end of the class that starts at the `[` at `i`: `class_ref`; and
/// whether its `]` first is a member only because its members' scan after
/// that `]` failed (`.1`). It reads at most twice the line from `i`, and the
/// class twice and two bytes when it closes the first way.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i < b@.len(),
        b@[i as int] == 0x5Bu8,
    ensures
        opt(r.0) == class_ref(b@, i as int),
        r.0 matches Some(e) ==> i < e <= line_end(b@, i as int) && e <= b@.len() && b@[e - 1]
            == 0x5Du8,
        r.1 ==> r.0 is Some && class_start(b@, i as int) < b@.len() && b@[class_start(b@, i as int)]
            == 0x5Du8 && class_body(b@, class_start(b@, i as int) + 1) is None,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 2 * (line_end(b@, i as int) - i) + 6,
        r.0 is Some && !r.1 ==> final(reads)@ <= old(reads)@ + 2 * (r.0->Some_0 - i) + 2,
)]
fn class_close(b: &[u8], i: usize) -> (Option<usize>, bool) {
    let len = b.len();
    let mut start = i + 1;
    if start < len {
        proof_with! { Tracked(reads) }
        add_reads(1);
        if b[start] == b'^' {
            start += 1;
        }
    }
    proof! {
        lemma_class_body(b@, start as int);
        lemma_class_body(b@, start + 1);
        lemma_class_line(b@, i as int);
        lemma_line_end(b@, i as int);
    }
    // A `]` right after `[` or `[^` is a member; if no `]` closes the class, it closes it.
    if start < len {
        proof_with! { Tracked(reads) }
        add_reads(1);
        if b[start] == b']' {
            proof_with! { Tracked(reads) }
            let call_1 = class_body_end(b, start + 1);
            if let Some(end) = call_1 {
                return (Some(end), false);
            }
            proof_with! { Tracked(reads) }
            let call_2 = class_body_end(b, start);
            return (call_2, true);
        }
    }
    proof_with! { Tracked(reads) }
    let call_3 = class_body_end(b, start);
    (call_3, false)
}

/// The end of a class's members from `from`: `class_body`. Two bytes a step,
/// to its line's end at most.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= b@.len(),
    ensures
        opt(r) == class_body(b@, from as int),
        r matches Some(e) ==> from < e <= line_end(b@, from as int) && final(reads)@ <= old(reads)@
            + 2 * (e - from),
        old(reads)@ <= final(reads)@ <= old(reads)@ + 2 * (line_end(b@, from as int) - from) + 2,
)]
fn class_body_end(b: &[u8], from: usize) -> Option<usize> {
    let len = b.len();
    let mut j = from;
    proof! {
        lemma_line_end(b@, from as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= j <= len,
            class_body(b@, j as int) == class_body(b@, from as int),
            j <= line_end(b@, from as int) <= len,
            line_end(b@, j as int) == line_end(b@, from as int),
            old(reads)@ <= reads@ <= old(reads)@ + 2 * (j - from),
        decreases len - j,
    ))]
    while j < len {
        proof_with! { Tracked(reads) }
        add_reads(2);
        let c = b[j];
        if c == b']' {
            proof! {
                assert(line_end(b@, j as int) == line_end(b@, j + 1));
                lemma_line_end(b@, j + 1);
            }
            return Some(j + 1);
        }
        if c == b'\r' || c == b'\n' {
            return None;
        }
        proof! {
            assert(line_end(b@, j as int) == line_end(b@, j + 1));
            lemma_line_end(b@, j + 1);
        }
        if c == b'\\' {
            if j + 1 >= len || b[j + 1] == b'\r' || b[j + 1] == b'\n' {
                return None;
            }
            proof! {
                assert(line_end(b@, j + 1) == line_end(b@, j + 2));
                lemma_line_end(b@, j + 2);
            }
            j += 2;
        } else {
            j += 1;
        }
    }
    None
}

/// The end of the class that starts at the `[` at `i`, through the memo. A
/// scan that fails, or whose `]` first is a member only because no other
/// closes it, reads at most three times the line from `i`, and moves the
/// memo's end to the line's (its front): `i` is at or after where the memo
/// ended, or the memo would have answered.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i < b@.len(),
        b@[i as int] == 0x5Bu8,
        memo_ok(*old(memo), b@),
        class_kept(*old(memo), i as int, b@.len() as int),
    ensures
        memo_ok(*final(memo), b@),
        opt(r) == class_ref(b@, i as int),
        r matches Some(e) ==> i < e <= b@.len() && b@[e - 1] == 0x5Du8,
        final(memo).string == old(memo).string,
        final(memo).block == old(memo).block,
        class_kept(*final(memo), ends_or(r, i as int), b@.len() as int),
        old(memo).class.1 <= final(memo).class.1,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 2 * (ends_or(r, i as int) - i) + 7 + 3 * (
        final(memo).class.1 - old(memo).class.1),
)]
fn class_end(b: &[u8], i: usize, memo: &mut Memo) -> Option<usize> {
    if i >= memo.class.0 && i < memo.class.1 {
        proof! {
            reveal(classes_fail);
        }
        return None;
    }
    proof_with! { Tracked(reads) }
    let (end, partial) = class_close(b, i);
    proof! {
        lemma_line_end(b@, i as int);
    }
    if end.is_none() {
        proof! {
            lemma_class_memo(b@, i as int);
            reveal(classes_fail);
        }
        proof_with! { Tracked(reads) }
        let call_1 = line_end_of(b, i);
        memo.class = (i, call_1);
    } else if partial {
        // Every class from a `[` after this one to the line's end fails.
        proof! {
            lemma_class_partial(b@, i as int);
            reveal(classes_fail);
        }
        proof_with! { Tracked(reads) }
        let call_2 = line_end_of(b, i);
        memo.class = (i + 1, call_2);
    }
    end
}

/// The end of a regex body at `i`: one or more of a character but `/ \ [` and a line break, an
/// escape, a class. `None` for an empty body.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        memo_ok(*old(memo), s.spec_bytes()),
        class_kept(*old(memo), i as int, s.spec_bytes().len() as int),
    ensures
        memo_ok(*final(memo), s.spec_bytes()),
        opt(r) == regex_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).string == old(memo).string,
        final(memo).block == old(memo).block,
        class_kept(*final(memo), ends_or(r, i as int), s.spec_bytes().len() as int),
        old(memo).class.1 <= final(memo).class.1,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 6 * (ends_or(r, i as int) - i) + 9 + 3 * (
        final(memo).class.1 - old(memo).class.1),
)]
fn regex_body_end(s: &str, i: usize, memo: &mut Memo) -> Option<usize> {
    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut j = i;
    // The scan stopped at `j`, before the end.
    let mut stopped = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            i <= j,
            j <= len || j == i,
            memo_ok(*memo, bytes@),
            regex_scan(bytes@, j as int) == regex_scan(bytes@, i as int),
            stopped ==> j < len && regex_scan(bytes@, j as int) == j && bytes@[j as int] < 0x80u8,
            memo.string == old(memo).string,
            memo.block == old(memo).block,
            class_kept(*memo, j as int, len as int),
            old(memo).class.1 <= memo.class.1,
            old(reads)@ <= reads@ <= old(reads)@ + 6 * (j - i) + 3 * (memo.class.1 - old(
                memo,
            ).class.1) + if stopped {
                9int
            } else {
                0int
            },
        decreases
                (len - j) as int + if stopped {
                    0int
                } else {
                    1int
                },
    ))]
    while !stopped && j < len {
        proof_with! { Tracked(reads) }
        add_reads(1);
        let c = bytes[j];
        if c == b'/' || c == b'\r' || c == b'\n' {
            stopped = true;
        } else if c == b'\\' {
            if j + 1 < len {
                proof_with! { Tracked(reads) }
                add_reads(1);
                if bytes[j + 1] != b'\r' && bytes[j + 1] != b'\n' {
                    j += 2;
                } else {
                    stopped = true;
                }
            } else {
                stopped = true;
            }
        } else if c == b'[' {
            proof_with! { Tracked(reads) }
            let call_1 = class_end(bytes, j, memo);
            match call_1 {
                Some(end) => j = end,
                None => stopped = true,
            }
        } else {
            j += 1;
        }
    }
    if j > i {
        proof! {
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
///
/// It reads the byte at `i`, and the one after a `0xC2`: two bytes.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::bool_to_int_with_if,
        reason = "each branch holds a proof, which a build erases"
    )
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r > 0 ==> i + r <= s.spec_bytes().len() && is_char_boundary(s.spec_bytes(), i + r),
        r > 0 && s.spec_bytes()[i as int] < 0x80u8 ==> r == 1,
        r == field_w(s.spec_bytes(), i as int),
        final(reads)@ == old(reads)@ + 2,
)]
fn field_width(s: &str, i: usize) -> usize {
    proof_with! { Tracked(reads) }
    add_reads(2);
    let bytes = s.as_bytes();
    let lead = bytes[i];
    proof! {
        encode_utf8_valid_utf8(s@);
        lemma_char_end(bytes@, i as int);
    }
    if lead < 0x80 {
        if is_ascii_scan(lead) {
            proof! {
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

/// The width of the character at `i` when `keep` keeps it, else 0. Three
/// bytes read at most: its own, and `field_width`'s.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r > 0 ==> i + r <= s.spec_bytes().len() && is_char_boundary(s.spec_bytes(), i + r),
        keep is Field ==> r == field_w(s.spec_bytes(), i as int),
        keep is FieldPattern ==> r == pattern_w(s.spec_bytes(), i as int),
        keep is Alpha && r > 0 ==> alpha(s.spec_bytes()[i as int]) && r == 1,
        keep is Digit ==> (r > 0 <==> digit(s.spec_bytes()[i as int])),
        keep is Digit && r > 0 ==> r == 1,
        keep is Space ==> (r > 0 <==> space(s.spec_bytes()[i as int])),
        keep is Space && r > 0 ==> r == 1,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 3,
)]
fn kept(s: &str, i: usize, keep: Keep) -> usize {
    proof_with! { Tracked(reads) }
    add_reads(1);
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
        proof! {
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(s.spec_bytes(), i as int);
        }
        return 1;
    }
    let mut width = 0;
    if matches!(keep, Keep::Field | Keep::FieldDash | Keep::FieldPattern) {
        proof_with! { Tracked(reads) }
        let w = field_width(s, i);
        width = w;
    }
    width
}

/// `from` advanced over the characters `keep` keeps: three bytes read a
/// character, and three for the one it stops at.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        from <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
        keep is Field ==> r == run_end(s.spec_bytes(), from as int),
        keep is FieldPattern ==> r == pattern_end(s.spec_bytes(), from as int),
        keep is Alpha && r > from ==> alpha(s.spec_bytes()[from as int]),
        keep is Alpha ==> r <= run_end(s.spec_bytes(), from as int),
        keep is Digit ==> r == dend(s.spec_bytes(), from as int),
        keep is Space ==> r == send(s.spec_bytes(), from as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + 3 * (r - from) + 3,
)]
fn skip_while(s: &str, from: usize, keep: Keep) -> usize {
    let len = text_len(s);
    let mut i = from;
    proof! {
        reveal_with_fuel(pattern_end, 2);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == s.spec_bytes().len(),
            from <= i <= len,
            pattern_end(s.spec_bytes(), len as int) == len,
            is_char_boundary(s.spec_bytes(), i as int),
            keep is Field || keep is Alpha ==> run_end(s.spec_bytes(), i as int) == run_end(
                s.spec_bytes(),
                from as int,
            ),
            keep is Alpha && i > from ==> alpha(s.spec_bytes()[from as int]),
            keep is FieldPattern ==> pattern_end(s.spec_bytes(), i as int) == pattern_end(
                s.spec_bytes(),
                from as int,
            ),
            keep is Digit ==> dend(s.spec_bytes(), i as int) == dend(s.spec_bytes(), from as int),
            keep is Space ==> send(s.spec_bytes(), i as int) == send(s.spec_bytes(), from as int),
        invariant_except_break
            old(reads)@ <= reads@ <= old(reads)@ + 3 * (i - from),
        ensures
            keep is Field ==> run_end(s.spec_bytes(), i as int) == i,
            keep is FieldPattern ==> pattern_end(s.spec_bytes(), i as int) == i,
            keep is Digit ==> dend(s.spec_bytes(), i as int) == i,
            keep is Space ==> send(s.spec_bytes(), i as int) == i,
            old(reads)@ <= reads@ <= old(reads)@ + 3 * (i - from) + 3,
        decreases len - i,
    ))]
    while i < len {
        proof_with! { Tracked(reads) }
        let w = kept(s, i, keep);
        proof! {
            reveal_with_fuel(pattern_end, 2);
        }
        if w == 0 {
            break;
        }
        proof! {
            if keep is Alpha {
                assert(field_w(s.spec_bytes(), i as int) == 1);
            }
        }
        i += w;
    }
    proof! {
        if keep is Alpha {
            lemma_runs(s.spec_bytes(), i as int);
        }
    }
    i
}

/// The byte at `i`, or 0 past the end (no scanner stops at a NUL): one byte
/// read.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        s.spec_bytes().len() <= usize::MAX,
        i < s.spec_bytes().len() ==> r == s.spec_bytes()[i as int],
        i >= s.spec_bytes().len() ==> r == 0,
        final(reads)@ == old(reads)@ + 1,
)]
fn byte_at(s: &str, i: usize) -> u8 {
    proof_with! { Tracked(reads) }
    add_reads(1);
    let b = s.as_bytes();
    if i < b.len() { b[i] } else { 0 }
}

/// `(\[[0-9]*\][FIELD_CHAR]*)*` after a word or a tag: `a[0].b[]`; `tail`.
///
/// Each `[digits]` and the run after it is read with at most four bytes a
/// byte; a `[` that no `]` closes is read with its digits (`tlook`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        from <= r <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r as int),
        r == tail(s.spec_bytes(), from as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + 4 * (r - from) + 1 + tlook(
            s.spec_bytes(),
            r as int,
        ),
)]
fn index_tail(s: &str, from: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), i as int),
            tail(s.spec_bytes(), i as int) == tail(s.spec_bytes(), from as int),
        invariant_except_break
            old(reads)@ <= reads@ <= old(reads)@ + 4 * (i - from),
        ensures
            i == tail(s.spec_bytes(), from as int),
            old(reads)@ <= reads@ <= old(reads)@ + 4 * (i - from) + 1 + tlook(
                s.spec_bytes(),
                i as int,
            ),
        decreases s.spec_bytes().len() - i,
    ))]
    loop {
        // 0 at the end of the source, which is no `[`.
        proof_with! { Tracked(reads) }
        let call_1 = byte_at(s, i);
        if call_1 != b'[' {
            break;
        }
        proof! {
            lemma_ascii_at(s, i as int);
            lemma_dend(s.spec_bytes(), i + 1);
        }
        proof_with! { Tracked(reads) }
        let j = skip_while(s, i + 1, Keep::Digit);
        proof_with! { Tracked(reads) }
        let call_2 = byte_at(s, j);
        if call_2 != b']' {
            break;
        }
        proof! {
            lemma_ascii_at(s, j as int);
            lemma_runs(s.spec_bytes(), j + 1);
        }
        proof_with! { Tracked(reads) }
        let call_3 = skip_while(s, j + 1, Keep::Field);
        i = call_3;
    }
    i
}

/// The end of a `_word` at `i`: a field character but `#`, field characters, array indexes.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        r matches Some(e) ==> e >= run_end(s.spec_bytes(), i as int),
        r matches Some(e) ==> e == tail(s.spec_bytes(), run_end(s.spec_bytes(), i as int)),
        field_w(s.spec_bytes(), i as int) > 0 && s.spec_bytes()[i as int] != 0x23u8 ==> r is Some,
        r is Some ==> i < s.spec_bytes().len() && field_w(s.spec_bytes(), i as int) > 0
            && s.spec_bytes()[i as int] != 0x23u8,
        old(reads)@ <= final(reads)@ <= old(reads)@ + if r is Some {
            4 * (r->Some_0 - i) + 7 + tlook(s.spec_bytes(), r->Some_0 as int)
        } else {
            3
        },
)]
fn word_end(s: &str, i: usize) -> Option<usize> {
    if i >= text_len(s) {
        return None;
    }
    proof_with! { Tracked(reads) }
    let first = byte_at(s, i);
    if first == b'#' {
        return None;
    }
    proof_with! { Tracked(reads) }
    let w = field_width(s, i);
    if w == 0 {
        return None;
    }
    proof_with! { Tracked(reads) }
    let j = skip_while(s, i + w, Keep::Field);
    proof! {
        lemma_runs(s.spec_bytes(), j as int);
    }
    proof_with! { Tracked(reads) }
    let call_1 = index_tail(s, j);
    Some(call_1)
}

/// The end of a `tag` at `i`: `#`, field characters, array indexes.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        r matches Some(e) ==> e >= run_end(s.spec_bytes(), i as int),
        r matches Some(e) ==> e == tail(s.spec_bytes(), run_end(s.spec_bytes(), i + 1)),
        r is Some ==> i < s.spec_bytes().len() && s.spec_bytes()[i as int] == 0x23u8,
        i < s.spec_bytes().len() && s.spec_bytes()[i as int] == 0x23u8 ==> r is Some,
        old(reads)@ <= final(reads)@ <= old(reads)@ + if r is Some {
            4 * (r->Some_0 - i) + 4 + tlook(s.spec_bytes(), r->Some_0 as int)
        } else {
            1
        },
)]
fn tag_end(s: &str, i: usize) -> Option<usize> {
    if i >= text_len(s) {
        return None;
    }
    proof_with! { Tracked(reads) }
    let first = byte_at(s, i);
    if first != b'#' {
        return None;
    }
    proof! {
        lemma_ascii_at(s, i as int);
    }
    proof_with! { Tracked(reads) }
    let j = skip_while(s, i + 1, Keep::Field);
    proof! {
        lemma_runs(s.spec_bytes(), j as int);
    }
    proof_with! { Tracked(reads) }
    let call_1 = index_tail(s, j);
    Some(call_1)
}

/// Digits from `from`, when there is one.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
    ensures
        opt(r) == digits_ref(s.spec_bytes(), from as int),
        r matches Some(e) ==> from < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        old(reads)@ <= final(reads)@ <= old(reads)@ + 3 * (ends_or(r, from as int) - from) + 3,
)]
fn digits(s: &str, from: usize) -> Option<usize> {
    proof_with! { Tracked(reads) }
    let end = skip_while(s, from, Keep::Digit);
    if end > from { Some(end) } else { None }
}

/// The end of a `number` at `i`: `-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        opt(r) == number_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        old(reads)@ <= final(reads)@ <= old(reads)@ + if r is Some {
            3 * (r->Some_0 - i) + 16
        } else {
            4
        },
)]
fn number_end(s: &str, i: usize) -> Option<usize> {
    proof_with! { Tracked(reads) }
    let call_1 = byte_at(s, i);
    let start = if call_1 == b'-' {
        proof! {
            lemma_ascii_at(s, i as int);
        }
        i + 1
    } else {
        i
    };
    proof_with! { Tracked(reads) }
    let call_2 = digits(s, start);
    let mut end = call_2?;
    proof_with! { Tracked(reads) }
    let call_3 = byte_at(s, end);
    if call_3 == b'.' {
        proof! {
            lemma_ascii_at(s, end as int);
        }
        proof_with! { Tracked(reads) }
        let call_4 = digits(s, end + 1);
        if let Some(frac) = call_4 {
            end = frac;
        }
    }
    proof_with! { Tracked(reads) }
    let e = byte_at(s, end);
    if e == b'e' || e == b'E' {
        proof! {
            lemma_ascii_at(s, end as int);
        }
        proof_with! { Tracked(reads) }
        let signed = byte_at(s, end + 1);
        let sign = if signed == b'+' || signed == b'-' {
            proof! {
                lemma_ascii_at(s, end + 1);
            }
            end + 2
        } else {
            end + 1
        };
        proof_with! { Tracked(reads) }
        let call_5 = digits(s, sign);
        if let Some(exp) = call_5 {
            end = exp;
        }
    }
    Some(end)
}

/// The end of an `_expression_pattern` at `i`: `*` or a sign, then field characters and
/// `* + - : /`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        opt(r) == expr_pattern_ref(s.spec_bytes(), i as int),
        r matches Some(e) ==> i < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        old(reads)@ <= final(reads)@ <= old(reads)@ + if r is Some {
            3 * (r->Some_0 - i) + 1
        } else {
            4
        },
)]
fn expr_pattern_end(s: &str, i: usize) -> Option<usize> {
    proof_with! { Tracked(reads) }
    let c = byte_at(s, i);
    if c == b'*' {
        proof! {
            lemma_ascii_at(s, i as int);
        }
        proof_with! { Tracked(reads) }
        let call_1 = skip_while(s, i + 1, Keep::FieldPattern);
        Some(call_1)
    } else if c == b'+' || c == b'-' {
        proof! {
            lemma_ascii_at(s, i as int);
        }
        proof_with! { Tracked(reads) }
        let end = skip_while(s, i + 1, Keep::FieldPattern);
        if end > i + 1 { Some(end) } else { None }
    } else {
        None
    }
}

/// Whether `start..end` of `s` is `word`, in ASCII case when `fold`: it reads
/// `start..end` when that is as long as `word`, and nothing otherwise.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        r == reads_word(s.spec_bytes(), start as int, end as int, word.spec_bytes(), fold),
        old(reads)@ <= final(reads)@ <= old(reads)@ + if start <= end {
            end - start
        } else {
            0
        },
)]
fn text_is(s: &str, start: usize, end: usize, word: &str, fold: bool) -> bool {
    let bytes = s.as_bytes();
    let want = word.as_bytes();
    if end < start || end > bytes.len() || end - start != want.len() {
        return false;
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= bytes@.len(),
            end - start == want@.len(),
            at <= want@.len(),
            bytes@ == s.spec_bytes(),
            want@ == word.spec_bytes(),
            forall|k: int|
                0 <= k < at ==> #[trigger] want@[k] == in_case(bytes@[start + k], fold),
            old(reads)@ <= reads@ <= old(reads)@ + at,
        decreases want@.len() - at,
    ))]
    while at < want.len() {
        proof_with! { Tracked(reads) }
        add_reads(1);
        let got = bytes[start + at];
        let got = if fold { lower(got) } else { got };
        if got != want[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// What `scan_word` read: the run of scan characters and what it looked like.
#[verus_verify]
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
    /// The characters read (ghost): each is three bytes read at most.
    #[cfg(verus_keep_ghost_body)]
    read: Ghost<int>,
}

/// Reads the run of scan characters `scan` classifies, from `start`.
#[expect(
    clippy::too_many_lines,
    reason = "one loop, with the invariants its proof needs"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        start < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        start <= r.end <= r.i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.end as int),
        is_char_boundary(s.spec_bytes(), r.i as int),
        r.length > 0 ==> start < r.end,
        r.read@ <= r.i - start + 1,
        start + r.read@ <= r.end + 1,
        r.read@ >= 1,
        old(reads)@ <= final(reads)@ <= old(reads)@ + 3 * r.read@,
        r.before_assign ==> r.end < s.spec_bytes().len() && s.spec_bytes()[r.end as int] == 0x3Au8,
        !r.before_assign && !r.has_pattern_char ==> r.i == r.end && r.end <= run_end(
            s.spec_bytes(),
            start as int,
        ),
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
)]
fn scan_word(s: &str, start: usize, flags: Flags) -> ScanRun {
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
    proof_decl! { let ghost mut read: int = 0; }
    proof_decl! { let ghost r0 = reads@; }
    // Without a pattern, the segment after the one `:` the word may pass.
    proof_decl! { let ghost mut seg: int = start as int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
            r0 == old(reads)@,
            r0 <= reads@ <= r0 + 3 * read,
            read >= 0,
            !has_pattern_char ==> seg == start,
        invariant_except_break
            read <= i - start,
            end == i,
            want_pattern ==> prun(b@, i as int) == prun(b@, start as int),
            want_pattern && !has_pattern_char ==> run_end(b@, i as int) == run_end(
                b@,
                start as int,
            ),
            !want_pattern ==> run_end(b@, i as int) == run_end(b@, seg),
            !before_assign,
        ensures
            r0 <= reads@ <= r0 + 3 * read,
            before_assign ==> end < len && b@[end as int] == 0x3Au8,
            !before_assign && !has_pattern_char ==> i == end,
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
    ))]
    while i < len {
        let c = b[i];
        proof! {
            read = read + 1;
        }
        count_scanned();
        proof_with! { Tracked(reads) }
        add_reads(1);
        if c == b':' {
            proof! {
                lemma_ascii_at(s, i as int);
            }
            i += 1;
            proof_with! { Tracked(reads) }
            let call_1 = byte_at(s, i);
            if call_1 == b'=' {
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
            proof! {
                if !want_pattern {
                    seg = i as int;
                }
            };
        } else {
            proof_with! { Tracked(reads) }
            let field = field_width(s, i);
            let pattern = want_pattern && is_pattern_only(c);
            if field == 0 && !pattern {
                break;
            }
            if !is_ident(c) {
                shape = Shape::Other;
                if !want_pattern && !want_assign {
                    proof! {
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
            let folded = if c < 0x80 { lower(c) } else { 0 };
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
                proof! {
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
    proof! {
        lemma_runs(b@, start as int);
        if !want_pattern && seg != start {
            lemma_runs(b@, seg);
        }
    }
    proof_with! { read: Ghost(read) }
    ScanRun {
        shape,
        has_pattern_char,
        before_assign,
        length,
        word,
        last,
        before_last,
        i,
        end,
    }
}

/// The token `atom` takes at `start` in `mode` when no string or regex starts
/// there: a number where a comparison's value is due, the longest of number,
/// tag, pattern and word in an expression, else a tag or a word. Also where
/// the index tail of the tag or word ends (`.1`, ghost; `-1` when none was
/// read): what it read past a `[` no `]` closes is `tlook` of it.
#[cfg_attr(
    not(verus_keep_ghost),
    allow(
        unused_braces,
        reason = "`proof_with!` needs the block round a returned value; a build erases the macro"
    )
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::manual_map,
        reason = "the arms hold proofs, which a build erases"
    )
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>,
        -> r_ghost: Ghost<int>
    requires
        start < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        r matches Some(t) ==> start < t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            t.1 as int,
        ),
        field_w(s.spec_bytes(), start as int) > 0 && !(mode is Cmp) ==> (r matches Some(t) && t.1
            >= run_end(s.spec_bytes(), start as int)),
        r_ghost@ >= 0 ==> (r matches Some(t) && gidx(s.spec_bytes(), start as int) <= r_ghost@ <= t.1),
        old(reads)@ <= final(reads)@,
        r matches Some(t) ==> final(reads)@ <= old(reads)@ + 14 * (t.1 - start) + 28 + if r_ghost@
            >= 0 {
            tlook(s.spec_bytes(), r_ghost@)
        } else {
            0
        },
        r is None ==> final(reads)@ <= old(reads)@ + 12,
)]
fn atom_scan(s: &str, start: usize, mode: Mode) -> Option<(K, usize)> {
    proof_decl! { let ghost b = s.spec_bytes(); }
    proof! {
        lemma_dend(b, start as int);
        lemma_runs(b, start as int);
    }
    if matches!(mode, Mode::Cmp) {
        proof_with! { Tracked(reads) }
        let call_1 = number_end(s, start);
        return match call_1 {
            Some(end) => {
                proof_decl! { let ghost ghost_out = -1; }
                proof_with! { |= Ghost(ghost_out) }
                Some((K::NUMBER_TOKEN, end))
            }
            None => {
                proof_decl! { let ghost ghost_out = -1; }
                proof_with! { |= Ghost(ghost_out) }
                None
            }
        };
    }
    if matches!(mode, Mode::Operand { .. }) {
        // The longest of number, tag, pattern, word; a tie goes to the first listed.
        let mut found: Option<(K, usize)> = None;
        proof_decl! { let ghost mut tl: int = -1; }
        proof_decl! { let ghost o0 = reads@; }
        proof_with! { Tracked(reads) }
        let call_2 = number_end(s, start);
        if let Some(end) = call_2 {
            found = Some((K::NUMBER_TOKEN, end));
        }
        proof_decl! { let ghost o1 = reads@; }
        proof_with! { Tracked(reads) }
        let tag = tag_end(s, start);
        if let Some(end) = tag {
            found = longer(found, K::TAG_TOKEN, end);
            proof! {
                tl = end as int;
            };
        }
        proof_decl! { let ghost o2 = reads@; }
        proof_with! { Tracked(reads) }
        let call_3 = expr_pattern_end(s, start);
        if let Some(end) = call_3 {
            found = longer(found, K::PATTERN, end);
        }
        proof_decl! { let ghost o3 = reads@; }
        proof_with! { Tracked(reads) }
        let word = word_end(s, start);
        if let Some(end) = word {
            found = longer(found, K::WORD, end);
            proof! {
                tl = end as int;
            };
        }
        proof! {
            // A tag starts with `#`, a word never does.
            if tag is Some {
                assert(word is None);
            }
        }
        return {
            proof_with! { |= Ghost(tl) }
            found
        };
    }
    proof_with! { Tracked(reads) }
    let call_4 = tag_end(s, start);
    if let Some(end) = call_4 {
        return {
            proof_decl! { let ghost ghost_out = end as int; }
            proof_with! { |= Ghost(ghost_out) }
            Some((K::TAG_TOKEN, end))
        };
    }
    proof_with! { Tracked(reads) }
    let call_5 = word_end(s, start);
    match call_5 {
        Some(end) => {
            proof_decl! { let ghost ghost_out = end as int; }
            proof_with! { |= Ghost(ghost_out) }
            Some((K::WORD, end))
        }
        None => {
            proof_decl! { let ghost ghost_out = -1; }
            proof_with! { |= Ghost(ghost_out) }
            None
        }
    }
}

/// Whether the word from `from` is longer than a regex's flags, which end at
/// `flags`: `word_end` from `from` ends past `flags`. It reads no further than
/// that needs: the run of field characters, and a `[digits]` after it.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from < flags <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), from as int),
        flags <= run_end(s.spec_bytes(), from as int),
    ensures
        r == (tail(s.spec_bytes(), run_end(s.spec_bytes(), from as int)) > flags),
        old(reads)@ <= final(reads)@ <= old(reads)@ + 3 * (greach(s.spec_bytes(), from as int)
            - from) + 8,
)]
fn word_beats(s: &str, from: usize, flags: usize) -> bool {
    proof_with! { Tracked(reads) }
    let run = skip_while(s, from, Keep::Field);
    proof! {
        encode_utf8_valid_utf8(s@);
        lemma_runs(s.spec_bytes(), from as int);
        lemma_tail(s.spec_bytes(), run as int);
        lemma_greach_mono(s.spec_bytes(), from as int, from as int);
    }
    if run > flags {
        return true;
    }
    proof_with! { Tracked(reads) }
    let call_1 = byte_at(s, run);
    if call_1 != b'[' {
        return false;
    }
    proof! {
        lemma_ascii_at(s, run as int);
        lemma_dend(s.spec_bytes(), run + 1);
    }
    proof_with! { Tracked(reads) }
    let j = skip_while(s, run + 1, Keep::Digit);
    proof_with! { Tracked(reads) }
    let call_2 = byte_at(s, j);
    let closes = call_2 == b']';
    proof! {
        if closes {
            lemma_ascii_at(s, j as int);
            lemma_runs(s.spec_bytes(), j + 1);
            lemma_tail(s.spec_bytes(), run_end(s.spec_bytes(), j + 1));
        }
    }
    closes
}

/// `scanner.c`: the tokens a regular expression cannot read because they depend on what
/// follows. Returns the token (`WORD` is the field of an assignment), its end, and the
/// characters the scan read.
#[cfg_attr(
    not(verus_keep_ghost),
    allow(
        unused_braces,
        reason = "`proof_with!` needs the block round a returned value; a build erases the macro"
    )
)]
#[expect(
    clippy::too_many_lines,
    reason = "one dispatch over the token kinds, with the proof of what each reads"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>,
        -> r_ghost: Ghost<int>
    requires
        start <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        r matches Some(t) ==> start < t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            t.1 as int,
        ),
        r_ghost@ > 0 ==> start < s.spec_bytes().len() && (flags.free || flags.value || flags.function
            || flags.assign),
        (flags.free || flags.value) && r_ghost@ > 0 ==> s.spec_bytes()[start as int] != 0x2Fu8 && start
            + r_ghost@ <= prun(s.spec_bytes(), start as int) + 1,
        r matches Some(t) ==> ((flags.free || flags.value) ==> t.1 == prun(
            s.spec_bytes(),
            start as int,
        ) && start + r_ghost@ <= t.1 + 1),
        (flags.free || flags.value) && r is None && r_ghost@ > 0 ==> prun(
            s.spec_bytes(),
            start as int,
        ) == run_end(s.spec_bytes(), start as int) && start + r_ghost@ <= run_end(
            s.spec_bytes(),
            start as int,
        ) + 1,
        (flags.free || flags.value) && start < s.spec_bytes().len() && s.spec_bytes()[start as int]
            != 0x2Fu8 && prun(s.spec_bytes(), start as int) > start ==> r_ghost@ > 0,
        !(flags.free || flags.value) && r_ghost@ > 0 ==> field_w(s.spec_bytes(), start as int) > 0,
        r matches Some(t) ==> (!(flags.free || flags.value) ==> t.1 >= run_end(
            s.spec_bytes(),
            start as int,
        ) && start + r_ghost@ <= t.1 + 1),
        !(flags.free || flags.value) && r is None ==> start + r_ghost@ <= run_end(
            s.spec_bytes(),
            start as int,
        ) + 1 || (colon_run(s.spec_bytes(), run_end(s.spec_bytes(), start as int)) && start + r_ghost@
            <= run_end(s.spec_bytes(), run_end(s.spec_bytes(), start as int) + 1) + 1),
        r_ghost@ >= 0,
        old(reads)@ <= final(reads)@,
        final(reads)@ <= old(reads)@ + 3 * r_ghost@ + 9 || (field_w(s.spec_bytes(), start as int) > 0
            && flags.assign && final(reads)@ <= old(reads)@ + 3 * r_ghost@ + 9 + 3 * (gsp(
            s.spec_bytes(),
            start as int,
        ) - run_end(s.spec_bytes(), start as int))),
)]
fn scan(s: &str, start: usize, flags: Flags) -> Option<(K, usize)> {
    proof! {
        lemma_runs(s.spec_bytes(), start as int);
    }
    let want_pattern = flags.free || flags.value;
    let want_function = flags.function || flags.free;
    let want_assign = flags.assign;
    if !want_function && !want_pattern && !want_assign || start >= text_len(s) {
        return {
            proof_with! { |= Ghost(0) }
            None
        };
    }
    proof_with! { Tracked(reads) }
    let first = byte_at(s, start);
    proof_with! { Tracked(reads) }
    let call_1 = field_width(s, start);
    let field = call_1 > 0;
    if want_pattern {
        if first == b'/' || !(field || is_pattern_only(first) || first == b':') {
            return {
                proof_with! { |= Ghost(0) }
                None
            };
        }
    } else if !(is_alpha(first) || want_assign && first != b'#' && field) {
        return {
            proof_with! { |= Ghost(0) }
            None
        };
    }
    proof_with! { Tracked(reads) }
    let run = scan_word(s, start, flags);
    proof_decl! { let ghost read = run.read@; }
    if run.length == 0 {
        return {
            proof_with! { |= Ghost(read) }
            None
        };
    }
    let i = run.i;
    let end = run.end;
    let mut before_assign = run.before_assign;
    // What directly follows the word, before any look past blanks below.
    proof_with! { Tracked(reads) }
    let after_word = byte_at(s, i);
    if want_assign && !run.has_pattern_char {
        // `name :=`: blanks may stand between the name and `:=`.
        if !before_assign {
            proof! {
                lemma_runs(s.spec_bytes(), start as int);
            }
            proof_with! { Tracked(reads) }
            let j = skip_while(s, i, Keep::Space);
            proof_with! { Tracked(reads) }
            let colon = byte_at(s, j);
            if colon == b':' {
                proof_with! { Tracked(reads) }
                let eq = byte_at(s, j + 1);
                before_assign = eq == b'=';
            }
        }
        if before_assign {
            return {
                proof_with! { |= Ghost(read) }
                Some((K::ASSIGN_FIELD_TOKEN, end))
            };
        }
    }
    if want_function
        && !before_assign
        && matches!(run.shape, Shape::Ident1 | Shape::Ident2)
        && after_word == b'('
    {
        let (w0, w1, w2) = run.word;
        let keyword = (run.length == 3
            && (w0 == b'a' && w1 == b'n' && w2 == b'd' || w0 == b'n' && w1 == b'o' && w2 == b't'))
            || (run.length == 2 && w0 == b'o' && w1 == b'r');
        if !keyword {
            return {
                proof_with! { |= Ghost(read) }
                Some((K::FUNCTION_NAME_TOKEN, end))
            };
        }
    }
    if !want_pattern {
        return {
            proof_with! { |= Ghost(read) }
            None
        };
    }
    if run.last == b'/' && run.before_last == b'/' {
        return {
            proof_with! { |= Ghost(read) }
            Some((K::PATTERN_ERROR, end))
        };
    }
    if run.has_pattern_char {
        proof_with! { |= Ghost(read) }
        Some((K::PATTERN, end))
    } else {
        proof_with! { |= Ghost(read) }
        None
    }
}

/// The driver once it has lexed `source`: its lexemes tile the source, the
/// characters the scanner read (`scanned`) are at most three per byte of the
/// source, and one (#1231), and the bytes every scan read are at most
/// `WORK_C` per byte of the source (#2711): lexing is linear, whatever the
/// source.
#[verus_spec(d =>
    ensures
        tiled(d.out@, source.spec_bytes()),
        d.scanned@ <= 3 * source.spec_bytes().len() + 1,
        d.work(source).reads <= WORK_C * source.spec_bytes().len(),
)]
fn lex_driver(source: &str) -> Driver {
    proof_with! { spans: Ghost(Seq::empty()), scanned: Ghost(0), front: Ghost(0), reads: Ghost(0), f_idx: Ghost(0), f_sp: Ghost(0), f_rx: Ghost(0), f_rsp: Ghost(0) }
    let mut driver = Driver {
        pos: 0,
        out: Vec::new(),
        stack: Vec::new(),
        mode: Mode::Step,
        prev: Prev {
            kind: K::EOF,
            end: 0,
            is_match: false,
            saved_name: false,
        },
        was_field: false,
        calls_ok: true,
        field_calls: false,
        call_ret: Mode::Step,
        memo: Memo::NONE,
    };
    let _ = text_len(source);
    proof! {
        let b = source.spec_bytes();
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(b);
        lemma_none_ok(b);
        lemma_gidx_mono(b, 0, 0);
        lemma_send(b, 0);
        lemma_greach_mono(b, 0, 0);
        lemma_gsp_mono(b, 0, 0);
    }
    proof! {
        reveal(Driver::fronts);
    }
    driver.run(source);
    proof! {
        let b = source.spec_bytes();
        let n = b.len() as int;
        assert(driver.front@ <= n + 1);
        let spans = driver.spans@;
        let mapped = driver.out@.map_values(|l: Lexeme| lexeme_span(l));
        assert(mapped =~= spans);
        // At the end, every front is within the source and two.
        lemma_gidx_mono(b, n, n);
        lemma_send(b, n);
        lemma_greach_mono(b, n, n);
        lemma_gsp_mono(b, n, n);
        reveal(Driver::fronts);
        assert(driver.fronts(source) <= 21 * n + 21);
        if n > 0 {
            assert(driver.reads@ <= 3 * (3 * n + 1) + 68 * n + 21 * n + 21);
            assert(driver.reads@ <= 122 * n);
        }
        assert(WORK_C == 122);
    }
    driver
}

#[verus_verify]
struct Driver {
    pos: usize,
    out: Vec<Lexeme>,
    /// The spans of `out` (ghost).
    #[cfg(verus_keep_ghost_body)]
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
    #[cfg(verus_keep_ghost_body)]
    scanned: Ghost<int>,
    /// Where the scanner's reads end: one past the last byte any scan read
    /// (ghost).
    #[cfg(verus_keep_ghost_body)]
    front: Ghost<int>,
    /// The bytes every scan read (ghost, #2711), the scanner's included.
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
    /// Where the index tails' looks past a `[` that no `]` closes end (ghost).
    #[cfg(verus_keep_ghost_body)]
    f_idx: Ghost<int>,
    /// Where the scanner's looks past the blanks after a word end (ghost).
    #[cfg(verus_keep_ghost_body)]
    f_sp: Ghost<int>,
    /// Where a regex's flags' looks at the word after them end (ghost).
    #[cfg(verus_keep_ghost_body)]
    f_rx: Ghost<int>,
    /// Where the scanner's looks past the blanks after a regex's flags end
    /// (ghost).
    #[cfg(verus_keep_ghost_body)]
    f_rsp: Ghost<int>,
}

#[verus_verify]
impl Driver {
    /// Whitespace and comments, valid everywhere.
    #[verus_spec(r =>
        requires
            old(self).wf(s),
            old(self).pos < s.spec_bytes().len(),
        ensures
            final(self).wf(s),
            r ==> final(self).pos > old(self).pos,
            !r ==> final(self).pos == old(self).pos,
            final(self).same_reads(old(self)),
            final(self).same_fronts(old(self)),
            final(self).mode == old(self).mode,
            final(self).stack@ == old(self).stack@,
            r ==> space(s.spec_bytes()[old(self).pos as int]) || s.spec_bytes()[old(
                self,
            ).pos as int] == 0x2Fu8,
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 3, 4),
    )]
    fn trivia(&mut self, s: &str) -> bool {
        proof! {
            reveal(Driver::fronts);
        }
        let start = self.pos;
        proof_decl! { let ghost m0 = self.memo; }
        proof_with! { Tracked(&mut self.reads) }
        let call_1 = byte_at(s, start);
        let (kind, end) = if is_space(call_1) {
            proof! {
                lemma_ascii_at(s, start as int);
            }
            proof_with! { Tracked(&mut self.reads) }
            let call_2 = skip_while(s, start + 1, Keep::Space);
            (K::WHITESPACE, call_2)
        } else {
            proof_with! { Tracked(&mut self.reads) }
            let call_3 = comment_at(s, start, &mut self.memo);
            match call_3 {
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
        expect(
            unused_variables,
            reason = "ghost: the proof reads `s`, a build erases it"
        )
    )]
    #[verus_spec(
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
            final(self).same_fronts(old(self)),
            final(self).reads@ == old(self).reads@,
            final(self).memo == old(self).memo,
    )]
    fn emit_to(&mut self, s: &str, kind: K, end: usize) {
        proof_decl! { let ghost spans = self.spans@; }
        emit(&mut self.out, kind, self.pos, end);
        proof! {
            encode_utf8_valid_utf8(s@);
            lemma_fronts_forward(s.spec_bytes(), self.pos as int, end as int);
            lemma_tiles_push(spans, s.spec_bytes(), self.pos as int, end as int);
            assert forall|k: int| 0 <= k < self.out@.len() implies lexeme_span(
                #[trigger] self.out@[k],
            ) == spans.push((self.pos as int, end as int))[k] by {
                if k < spans.len() {
                    assert(self.out@[k] == self.out@.drop_last()[k]);
                }
            }
        }
        proof! { self.spans = Ghost(spans.push((self.pos as int, end as int))); }
        self.pos = end;
    }

    /// Emits a token from `self.pos` to `end`.
    #[verus_spec(
        requires
            old(self).wf(s),
            old(self).pos < end <= s.spec_bytes().len(),
            is_char_boundary(s.spec_bytes(), end as int),
        ensures
            final(self).wf(s),
            final(self).pos == end,
            final(self).same_reads(old(self)),
            final(self).same_fronts(old(self)),
            final(self).memo == old(self).memo,
            final(self).mode == old(self).mode,
            final(self).stack@ == old(self).stack@,
            old(self).reads@ <= final(self).reads@ <= old(self).reads@ + end - old(self).pos,
    )]
    fn push(&mut self, s: &str, kind: K, end: usize) {
        let mut is_match = false;
        if matches!(kind, K::WORD) {
            proof_with! { Tracked(&mut self.reads) }
            let m = text_is(s, self.pos, end, "match", false);
            is_match = m;
        }
        self.prev = Prev {
            kind,
            end,
            is_match,
            saved_name: false,
        };
        self.emit_to(s, kind, end);
        self.was_field = false;
    }

    /// Whether the next token, at `pos`, continues an expression: a binary
    /// operator. Two bytes read.
    #[verus_spec(r =>
        with
            Tracked(reads): Tracked<&mut Ghost<int>>
        ensures
            old(reads)@ <= final(reads)@ <= old(reads)@ + 2,
    )]
    fn continues(s: &str, pos: usize) -> bool {
        proof_with! { Tracked(reads) }
        let c = byte_at(s, pos);
        let d = if pos < text_len(s) {
            proof_with! { Tracked(reads) }
            byte_at(s, pos + 1)
        } else {
            0
        };
        (c == b'=' || c == b'!') && d == b'='
            || c == b'<'
            || c == b'>'
            || c == b'+'
            || c == b'-'
            || c == b'*'
            || c == b'/'
            || c == b'%'
    }

    /// An assignment's value ends where no operator follows it; whether one
    /// does is read once, the position staying where it is.
    #[verus_spec(ensures final(self).held(old(self)), final(self).spent(old(self), s, 0, 2))]
    fn settle(&mut self, s: &str) {
        proof! {
            reveal(Driver::fronts);
        }
        proof_with! { Tracked(&mut self.reads) }
        let cont = Self::continues(s, self.pos);
        proof_decl! { let ghost read = *self; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.kept(&read),
            decreases self.stack@.len(),
        ))]
        while matches!(self.mode, Mode::After) && matches!(self.top(), Some(Frame::Rhs)) && !cont {
            match self.stack.pop() {
                Some(open) => {
                    self.mode = open.ret;
                    // An assignment is a step: a call step may follow.
                    self.calls_ok = true;
                }
                None => break,
            }
        }
    }

    #[verus_spec(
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
            final(self).spent(old(self), s, 20, 41),
    )]
    fn token(&mut self, s: &str) {
        let start = self.pos;
        let was_field = self.was_field;
        proof_decl! { let ghost f0 = self.front@; }
        proof_decl! { let ghost scanned0 = self.scanned@; }
        proof_decl! { let ghost t0 = *self; }
        let flags = self.flags();
        proof_with! { Tracked(&mut self.reads) => Ghost(read) }
        let scanned = scan(s, start, flags);
        proof! { self.scanned = Ghost(self.scanned@ + read); }
        proof! {
            self.front = Ghost(
                if read > 0 {
                    if start + read > f0 {
                        start + read
                    } else {
                        f0
                    }
                } else {
                    f0
                },
            );
        }
        proof_decl! { let ghost f1 = self.front@; }
        proof_decl! { let ghost scanned1 = self.scanned@; }
        // Whether the scan looked past the blanks after the word.
        proof_decl! { let ghost looked = self.reads@ - t0.reads@ > 3 * read + 9; }
        proof_decl! { let ghost t1 = *self; }
        self.lexeme(s, scanned, was_field);
        proof_decl! { let ghost t2 = *self; }
        proof! {
            let b = s.spec_bytes();
            let p = start as int;
            lemma_runs(b, p);
            if looked {
                // The position moved past the word, to the blanks: what the
                // scan read past it is past the front, which is where the
                // blanks end at most.
                encode_utf8_valid_utf8(s@);
                assert(field_w(b, p) > 0);
                assert(!space(b[p]));
                assert(send(b, p) == p);
                assert(self.pos >= run_end(b, p));
                lemma_send(b, run_end(b, p));
                lemma_send_mono(b, run_end(b, p), self.pos as int);
            }
        }
        proof! {
            self.f_sp = Ghost(
                if looked && self.f_sp@ < gsp(s.spec_bytes(), start as int) + 2 {
                    gsp(s.spec_bytes(), start as int) + 2
                } else {
                    self.f_sp@
                },
            );
        }
        proof! {
            self.lemma_token_paid(s, start, flags, scanned, read, f0, f1, scanned0, scanned1);
            reveal(Driver::fronts);
            assert(t2.f_sp@ == t0.f_sp@);
            assert(t1.reads@ - t0.reads@ <= 3 * read + 9 + 3 * (self.f_sp@ - t2.f_sp@));
            assert(self.fronts(s) == t2.fronts(s) + 3 * (self.f_sp@ - t2.f_sp@));
            assert(t1.fronts(s) == t0.fronts(s));
        };
    }

    /// The fixed token at `start`, the position, where no atom starts; or one
    /// character no token takes.
    #[verus_spec(
        requires
            old(self).wf(s),
            old(self).pos == start,
            start < s.spec_bytes().len(),
        ensures
            final(self).wf(s),
            final(self).pos > start,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 6, 10),
    )]
    fn fixed(&mut self, s: &str, start: usize, was_field: bool) {
        proof_decl! { let ghost l0 = *self; }
        // logos reads the punctuation's bytes: three at most, its longest
        // token's (trusted, `punct_at`).
        proof_with! { Tracked(&mut self.reads) }
        add_reads(3);
        match punct_at(s, start) {
            Some((kind, end)) => {
                proof! {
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
                        proof! {
                            assert(s.spec_bytes()[start + 1] < 0x80u8);
                            lemma_ascii_at(s, start + 1);
                        }
                        (K::LT_EQ, start + 2)
                    }
                    K::FAT_ARROW if !stepwise => (K::EQ, start + 1),
                    K::EQ_EQ if !after => (K::EQ, start + 1),
                    _ => (kind, end),
                };
                proof_decl! { let ghost l1 = *self; }
                self.punct(s, kind, end);
                proof! {
                    lemma_spent_of(l0, l1, s, 0, 3);
                    lemma_spent_chain(l0, l1, *self, s, 0, 3, 6, 7, 6);
                };
            }
            None => {
                // One character no token takes.
                proof_with! { Tracked(&mut self.reads) }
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
                proof! {
                    encode_utf8_valid_utf8(s@);
                    lemma_char_end(s.spec_bytes(), start as int);
                }
                self.push(s, K::ERROR_TOKEN, start + width);
                proof! {
                    lemma_spent_of(l0, *self, s, 1, 4);
                };
            }
        }
    }

    /// A string, tag, number, word, regex or pattern; whether one started at `self.pos`.
    // rlimit(30): one body proves `spent` for every scan it may run (string,
    // regex, number, tag, pattern, word, the longest of four in an operand),
    // each with the opaque `Driver::fronts` revealed and a memo front that may
    // move, and the solver needs that many case splits in one query.
    // Its own solver: a proof this long is near its limit in a shared one.
    #[verus_verify(spinoff_prover, rlimit(30))]
    #[expect(
        clippy::too_many_lines,
        reason = "the token's scans, and the proof of their reads"
    )]
    #[verus_spec(r =>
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
            s.spec_bytes()[old(self).pos as int] == 0x2Fu8 && old(self).paid(s) && old(self).front@
                <= old(self).pos + 1 ==> final(self).paid(s) && final(self).shape(s),
            r ==> final(self).spent(old(self), s, 20, 32),
            !r ==> final(self).spent(old(self), s, 0, 14),
            final(self).f_sp@ == old(self).f_sp@,
    )]
    fn atom(&mut self, s: &str, was_field: bool) -> bool {
        let start = self.pos;
        proof_decl! { let ghost a0 = *self; }
        proof_with! { Tracked(&mut self.reads) }
        let c = byte_at(s, start);
        // Where an operator is due, `%` is the operator, not a field character (a word there
        // is an attribute name: `{ ... } include: [a]`).
        if matches!(self.mode, Mode::After) && c == b'%' {
            proof! {
                lemma_spent_of(a0, *self, s, 0, 14);
            }
            return false;
        }
        let step_like = matches!(self.mode, Mode::Step | Mode::Guard | Mode::Value);
        proof_decl! { let ghost m0 = self.memo; }
        proof_with! { Tracked(&mut self.reads) }
        let string = string_end(s, start, &mut self.memo);
        proof_decl! { let ghost a1 = *self; }
        proof! {
            // A string scan that failed moved the memo from none: its front
            // pays for it.
            reveal(Driver::fronts);
            if self.memo.string != m0.string {
                assert(m0.string == usize::MAX);
            }
            assert(a1.spent(&a0, s, 0, 2) || string is Some);
            assert(a1.reads@ - a0.reads@ <= 2 + (if string is Some {
                string->Some_0 - start
            } else {
                0
            }) + memo_fronts(a1.memo, s.spec_bytes().len() as int) - memo_fronts(
                a0.memo,
                s.spec_bytes().len() as int,
            ));
            assert(a1.scanned@ == a0.scanned@ && a1.same_fronts(&a0) && a1.pos == a0.pos);
        }
        // Where the index tail that looked past a `[` no `]` closes ends, if
        // one did (ghost: `-1` when none did).
        proof_decl! { let ghost mut tl = -1int; }
        let (kind, end) = if let Some(end) = string {
            (K::STRING_TOKEN, end)
        } else if c == b'/' && step_like {
            let r = self.regex(s);
            proof! {
                lemma_spent_chain(a0, a1, *self, s, 0, 2, 7, 12, 20);
            }
            return r;
        } else {
            proof_with! { Tracked(&mut self.reads) => Ghost(tl1) }
            let found = atom_scan(s, start, self.mode);
            proof! {
                tl = tl1;
            }
            match found {
                Some((kind, end)) => (kind, end),
                None => {
                    proof! {
                        lemma_spent_of(a1, *self, s, 0, 12);
                        lemma_spent_chain(a0, a1, *self, s, 0, 2, 0, 12, 0);
                    }
                    return false;
                }
            }
        };
        proof_decl! { let ghost a2 = *self; }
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
        proof_decl! { let ghost a3 = *self; }
        proof! {
            let b = s.spec_bytes();
            if tl >= 0 && tlook(b, tl) > 0 {
                // The tail's look past its `[` reads past the front: the
                // token starts no later than where the front can be.
                lemma_dend(b, tl + 1);
                lemma_gidx_mono(b, tl, self.pos as int);
            }
        }
        proof! {
            self.f_idx = Ghost(
                if tl >= 0 && tlook(s.spec_bytes(), tl) > 0 && self.f_idx@ < dend(
                    s.spec_bytes(),
                    tl + 1,
                ) + 1 {
                    dend(s.spec_bytes(), tl + 1) + 1
                } else {
                    self.f_idx@
                },
            );
        }
        proof! {
            let b = s.spec_bytes();
            let d = end - start;
            reveal(Driver::fronts);
            assert(a2.reads@ - a1.reads@ <= 14 * d + 28 + if tl >= 0 {
                tlook(b, tl)
            } else {
                0
            });
            assert(a3.reads@ - a2.reads@ <= 5 * d);
            if tl >= 0 && tlook(b, tl) > 0 {
                assert(a0.f_idx@ <= tl + 1);
                assert(tlook(b, tl) <= 3 * (self.f_idx@ - a0.f_idx@) + 2);
            }
            assert(self.reads@ - a0.reads@ <= 2 + 19 * d + 28 + (if tl >= 0 {
                tlook(b, tl)
            } else {
                0
            }) + memo_fronts(self.memo, s.spec_bytes().len() as int) - memo_fronts(
                a0.memo,
                s.spec_bytes().len() as int,
            ));
            assert(self.spent(&a0, s, 20, 32));
        }
        true
    }

    /// A word in a step: a possible field, and `like` after one. It reads the
    /// word four times at most.
    #[verus_spec(
        ensures
            final(self).held(old(self)),
            final(self).reads@ <= old(self).reads@ + 4 * if start <= end {
                end - start
            } else {
                0
            },
    )]
    fn word_in_step(&mut self, s: &str, start: usize, end: usize, was_field: bool) {
        let mut like = false;
        if was_field {
            proof_with! { Tracked(&mut self.reads) }
            let l = text_is(s, start, end, "like", false);
            like = l;
        }
        if like {
            self.mode = Mode::Value;
        } else {
            proof_with! { Tracked(&mut self.reads) }
            let mut word = text_is(s, start, end, "and", true);
            if !word {
                proof_with! { Tracked(&mut self.reads) }
                let o = text_is(s, start, end, "or", true);
                word = o;
                if !word {
                    proof_with! { Tracked(&mut self.reads) }
                    let n = text_is(s, start, end, "not", true);
                    word = n;
                }
            }
            self.was_field = !word;
        }
    }

    /// `/regex/flags` where a regex may start; the slash that closes it comes from the scanner
    /// in the grammar, here it is the next character.
    #[verus_spec(r =>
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
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 7, 12),
    )]
    fn regex(&mut self, s: &str) -> bool {
        let open = self.pos;
        proof_decl! { let ghost g0 = *self; }
        proof! {
            lemma_ascii_at(s, open as int);
            // At the `/`, the flags' fronts are no further than it, and one.
            let b = s.spec_bytes();
            assert(field_w(b, open as int) == 0);
            assert(run_end(b, open as int) == open);
            assert(greach(b, open as int) == open);
            assert(send(b, open as int) == open);
            assert(gsp(b, open as int) == open);
        }
        self.push(s, K::SLASH, open + 1);
        // The body's scan works on a copy of the memo, which the driver takes
        // once the body is pushed: a class the scan memoises starts within it.
        let mut memo = self.memo;
        proof_with! { Tracked(&mut self.reads) }
        let body = regex_body_end(s, open + 1, &mut memo);
        if let Some(body) = body {
            self.push(s, K::REGEX_PATTERN_TOKEN, body);
            self.memo = memo;
            proof_decl! { let ghost g1 = *self; }
            proof_with! { Tracked(&mut self.reads) }
            let call_1 = byte_at(s, body);
            if call_1 == b'/' {
                proof! {
                    lemma_ascii_at(s, body as int);
                }
                self.push(s, K::SLASH, body + 1);
                self.after_atom();
                proof_decl! { let ghost g2 = *self; }
                proof! {
                    reveal(Driver::fronts);
                    assert(g2.spent(&g0, s, 7, 0));
                }
                proof_decl! { let ghost paid0 = g0.paid(s) && g0.front@ <= open + 1; }
                proof_decl! { let ghost open0 = open as int; }
                proof_with! { Ghost(open0), Ghost(paid0) }
                self.regex_flags(s, body + 1);
                proof! {
                    lemma_spent_chain(g0, g2, *self, s, 7, 0, 1, 12, 7);
                }
                return true;
            }
            proof! {
                reveal(Driver::fronts);
            };
        } else {
            self.memo = memo;
            proof! {
                reveal(Driver::fronts);
            };
        }
        self.after_atom();
        self.calls_ok = false;
        true
    }

    /// A regex's flags at `from`, after its closing `/`; the regex opened at
    /// `open`. The flags are immediate and compete with what may follow: the
    /// scanner and a longer word win (`/x/ia:b`, `/x/i7`).
    #[verus_spec(
        with
            Ghost(open): Ghost<int>,
            Ghost(paid): Ghost<bool>
        requires
            old(self).wf(s),
            old(self).pos == from,
            0 <= open,
            open + 3 <= from,
            old(self).mode is Step || old(self).mode is After,
            old(self).f_rx@ <= open + 1,
            old(self).f_rsp@ <= open + 2,
            paid ==> old(self).paid(s) && old(self).front@ <= open + 1,
        ensures
            final(self).wf(s),
            final(self).pos >= from,
            paid ==> final(self).paid(s) && final(self).shape(s),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 1, 12),
    )]
    fn regex_flags(&mut self, s: &str, from: usize) {
        proof_decl! { let ghost g0 = *self; }
        proof_with! { Tracked(&mut self.reads) }
        let flags = skip_while(s, from, Keep::Alpha);
        proof_decl! { let ghost f0 = self.front@; }
        proof_decl! { let ghost scanned0 = self.scanned@; }
        let mode_flags = self.flags();
        proof_decl! { let ghost r1 = self.reads@; }
        proof_with! { Tracked(&mut self.reads) => Ghost(read) }
        let scanned = scan(s, from, mode_flags);
        proof! { self.scanned = Ghost(self.scanned@ + read); }
        proof! {
            self.front = Ghost(
                if read > 0 {
                    if from + read > f0 {
                        from + read
                    } else {
                        f0
                    }
                } else {
                    f0
                },
            );
        }
        // Whether the scan looked past the blanks after the word.
        proof_decl! { let ghost looked = self.reads@ - r1 > 3 * read + 9; }
        proof_decl! { let ghost r2 = self.reads@; }
        // A longer word wins only where there are flags: it is read no
        // further than that needs (`word_beats`).
        let mut beaten = scanned.is_some();
        if !beaten && flags > from {
            proof_with! { Tracked(&mut self.reads) }
            let beats = word_beats(s, from, flags);
            beaten = beats;
        }
        proof_decl! { let ghost r3 = self.reads@; }
        proof_decl! { let ghost p3 = self.pos; }
        if flags > from && !beaten {
            self.push(s, K::REGEX_FLAGS_TOKEN, flags);
        }
        self.calls_ok = false;
        proof! {
            // The flags' scan reads in a step, or not at all; what it read is
            // the pattern from `from`, which the next scan reads again when
            // the flags are not taken.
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
            // The looks past the flags read from `from`, past the fronts,
            // which were at the `/` at most; the fronts move no further than
            // `G` of the position, which is at or after `from`.

            encode_utf8_valid_utf8(s@);
            lemma_fronts_forward(b, p, self.pos as int);
            lemma_greach_mono(b, p, p);
            lemma_gsp_mono(b, p, p);
        }
        proof! {
            self.f_rx = Ghost(
                if flags > from && self.f_rx@ < greach(s.spec_bytes(), from as int) + 1 {
                    greach(s.spec_bytes(), from as int) + 1
                } else {
                    self.f_rx@
                },
            );
        }
        proof! {
            self.f_rsp = Ghost(
                if looked && self.f_rsp@ < gsp(s.spec_bytes(), from as int) + 2 {
                    gsp(s.spec_bytes(), from as int) + 2
                } else {
                    self.f_rsp@
                },
            );
        }
        proof! {
            let b = s.spec_bytes();
            let p = from as int;
            reveal(Driver::fronts);
            assert(r2 - r1 <= 3 * read + 9 + if looked {
                3 * (gsp(b, p) - run_end(b, p))
            } else {
                0
            });
            assert(p3 == from);
            assert(self.reads@ - r3 <= self.pos - from);
            assert(r1 - g0.reads@ <= 3 * (flags - from) + 3);
            assert(flags <= run_end(b, p) <= greach(b, p));
            if flags > from {
                assert(r3 - r2 <= 3 * (greach(b, p) - p) + 8);
                assert(self.f_rx@ - g0.f_rx@ >= greach(b, p) - p + 3);
            } else {
                assert(r3 == r2);
            }
            if looked {
                assert(self.f_rsp@ - g0.f_rsp@ >= gsp(b, p) - run_end(b, p));
            }
            assert(self.memo == g0.memo);
        };
    }

    /// `?name` or `?"quoted name"`, after the `?`. A name is an unquoted pattern
    /// (`[FIELD_CHAR*+\-:/]+`, no `/` first). In an expression, where `* + /` are operators too,
    /// it is one only where it starts with what starts no field name, as CrowdStrike says of a
    /// pattern there; else it is `[FIELD_CHAR\-]+`: `x := ?a*(b)` multiplies.
    #[verus_spec(
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 4, 5),
    )]
    fn parameter(&mut self, s: &str) {
        proof! {
            reveal(Driver::fronts);
        }
        let start = self.pos;
        proof_decl! { let ghost m0 = self.memo; }
        proof_decl! { let ghost q0 = self.reads@; }
        proof_with! { Tracked(&mut self.reads) }
        let string = string_end(s, start, &mut self.memo);
        proof_decl! { let ghost q1 = self.reads@; }
        proof_decl! { let ghost n = s.spec_bytes().len() as int; }
        proof! {
            if self.memo.string != m0.string {
                assert(m0.string == usize::MAX);
            }
            assert(q1 - q0 <= (if string is Some {
                string->Some_0 - start
            } else {
                1
            }) + memo_fronts(self.memo, n) - memo_fronts(m0, n));
        }
        let found = match string {
            Some(end) => Some((K::STRING_TOKEN, end)),
            None => {
                proof_with! { Tracked(&mut self.reads) }
                let first = byte_at(s, start);
                let filter = matches!(
                    self.mode,
                    Mode::Step | Mode::Guard | Mode::Value | Mode::Cmp
                );
                let keep = if filter || first == b'*' || first == b'+' || first == b':' {
                    Keep::FieldPattern
                } else {
                    Keep::FieldDash
                };
                let mut end = start;
                if first != b'/' {
                    proof_with! { Tracked(&mut self.reads) }
                    let name_end = skip_while(s, start, keep);
                    end = name_end;
                }
                if end > start {
                    Some((K::PARAMETER_NAME_TOKEN, end))
                } else {
                    None
                }
            }
        };
        proof_decl! { let ghost q2 = self.reads@; }
        proof! {
            if found is Some {
                assert(q2 - q1 <= 3 * (found->Some_0.1 - start) + 4);
            } else {
                assert(q2 - q1 <= 4);
            }
        }
        if let Some((kind, end)) = found {
            self.push(s, kind, end);
        }
        self.after_atom();
        self.calls_ok = false;
    }

    /// `$name` or `$"quoted name"`, after the `$` (`[FIELD_CHAR*+\-:/]+`); `(` follows.
    // rlimit(60): three scans (string, word, comment), each of which may move
    // a memo front (`string`, `block`), and the reads of all three summed
    // against the revealed `Driver::fronts` across the comment-outruns-name
    // branch, which pushes two lexemes.
    #[verus_verify(rlimit(60))]
    #[expect(clippy::collapsible_if, reason = "Verus takes no let-chains")]
    #[verus_spec(
        requires
            old(self).wf(s),
        ensures
            final(self).wf(s),
            final(self).pos >= old(self).pos,
            final(self).same_reads(old(self)),
            final(self).f_sp@ == old(self).f_sp@,
            final(self).spent(old(self), s, 6, 7),
    )]
    fn saved_query(&mut self, s: &str) {
        proof! {
            reveal(Driver::fronts);
        }
        let start = self.pos;
        proof_decl! { let ghost m0 = self.memo; }
        proof_decl! { let ghost q0 = self.reads@; }
        proof_with! { Tracked(&mut self.reads) }
        let string = string_end(s, start, &mut self.memo);
        proof_decl! { let ghost q1 = self.reads@; }
        let (kind, end) = match string {
            Some(end) => (K::STRING_TOKEN, end),
            None => {
                proof_with! { Tracked(&mut self.reads) }
                let name_end = skip_while(s, start, Keep::FieldPattern);
                (K::SAVED_QUERY_NAME_TOKEN, name_end)
            }
        };
        proof_decl! { let ghost m1 = self.memo; }
        proof_decl! { let ghost q2 = self.reads@; }
        // A comment that starts here and is longer than the name wins (`$/*x ... */`): the
        // longest token does, in tree-sitter. It is the next lexeme, as the
        // driver's next step would read it (`trivia`), pushed here so that what
        // was read of it is paid for by it.
        proof_with! { Tracked(&mut self.reads) }
        let comment = comment_at(s, start, &mut self.memo);
        proof! {
            if m1.string != m0.string {
                assert(m0.string == usize::MAX);
            }
            if self.memo.block != m1.block {
                assert(m1.block == usize::MAX);
            }
            let n = s.spec_bytes().len() as int;
            let d = end - start;
            assert(q1 - q0 <= (if string is Some {
                d
            } else {
                1
            }) + memo_fronts(m1, n) - memo_fronts(m0, n));
            assert(q2 - q1 <= (if string is Some {
                0
            } else {
                3 * d + 3
            }));
            assert(self.reads@ - q2 <= (if comment is Some {
                2 * (comment->Some_0.1 - start) + 3
            } else {
                2
            }) + memo_fronts(self.memo, n) - memo_fronts(m1, n));
        }
        if let Some((line, c)) = comment {
            if c > end {
                let kind = if line {
                    K::LINE_COMMENT
                } else {
                    K::BLOCK_COMMENT
                };
                self.emit_to(s, kind, c);
                return;
            }
        }
        if end > start {
            self.push(s, kind, end);
            self.prev.saved_name = true;
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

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
    forall|k: int|
        from <= k < b.len() && #[trigger] b[k] == 0x22u8 ==> string_body(b, k + 1) is None
}

/// No class from a `[` from `from` to before `to` closes.
#[verifier::opaque]
pub open spec fn classes_fail(b: Seq<u8>, from: int, to: int) -> bool {
    forall|k: int|
        from <= k < to && k < b.len() && #[trigger] b[k] == 0x5Bu8 ==> class_ref(b, k) is None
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
        forall|k: int|
            j <= k < b.len() && #[trigger] b[k] == 0x22u8 ==> string_body(b, k + 1) is None,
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
        forall|k: int|
            i <= k < line_end(b, i) && #[trigger] b[k] == 0x5Bu8 ==> class_ref(b, k) is None,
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

// ---- The work bound (#2711) ----------------------------------------------------------------
//
// Every scan adds the bytes it reads to a ghost count, `reads` (a byte read
// twice counts twice). A scan that succeeds reads its token and a few bytes
// past it; one that fails reads to where it stops, and the memo then says so
// (`string`, `block`, `class`), so that far is never scanned again: what a
// failed scan reads is paid for by the memo's front, which only moves
// forward, and each front moves at most the source's length.
/// Where a scan stopped: the end it returns, or `stop` when it returns none.
pub open spec fn ends_or(r: Option<usize>, stop: int) -> int {
    match r {
        Some(e) => e as int,
        None => stop,
    }
}

/// [`RULE`] is one the kernel scans by, and its sets are empty.
proof fn lemma_rule()
    ensures
        RULE.wf(),
        forall|c: u8| !#[trigger] RULE.stops@.contains(c),
        forall|c: u8| !#[trigger] RULE.unescaped@.contains(c),
{
    assert forall|c: u8| !#[trigger] RULE.stops@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
    assert forall|c: u8| !#[trigger] RULE.unescaped@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
}

/// The kernel's scan under [`RULE`] is `string_body`.
proof fn lemma_string_body_kernel(b: Seq<u8>, j: int)
    requires
        0 <= j,
    ensures
        string_body(b, j) == closed(quoted_ref(b, RULE, j)),
    decreases b.len() - j,
{
    lemma_rule();
    if j < b.len() {
        assert(!RULE.stops@.contains(b[j]));
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() {
                assert(!RULE.unescaped@.contains(b[j + 1]));
                lemma_string_body_kernel(b, j + 2);
            }
        } else if b[j] != 0x22u8 {
            lemma_string_body_kernel(b, j + 1);
        }
    }
}

/// A comment scan's answer, its end as an `int`.
pub open spec fn opt_comment(r: Option<(bool, usize)>) -> Option<(bool, int)> {
    match r {
        Some(c) => Some((c.0, c.1 as int)),
        None => None,
    }
}

/// A class whose `]` first is a member only because no other `]` closes it
/// (the scan of its members after that `]` fails) means no class from a `[`
/// after it to the end of its line closes: the scan that failed read every
/// such `[`, or escaped it.
proof fn lemma_class_partial(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
        b[i] == 0x5Bu8,
        class_start(b, i) < b.len(),
        b[class_start(b, i)] == 0x5Du8,
        class_body(b, class_start(b, i) + 1) is None,
    ensures
        forall|k: int|
            i + 1 <= k < line_end(b, i) && #[trigger] b[k] == 0x5Bu8 ==> class_ref(b, k) is None,
{
    let start = class_start(b, i);
    lemma_class_fails_on(b, start + 1);
    lemma_line_end(b, i);
    assert(line_end(b, i) == line_end(b, i + 1));
    if start == i + 2 {
        assert(line_end(b, i + 1) == line_end(b, i + 2));
    }
    assert(line_end(b, start) == line_end(b, start + 1));
    assert forall|k: int|
        i + 1 <= k < line_end(b, i) && #[trigger] b[k] == 0x5Bu8 implies class_ref(
        b,
        k,
    ) is None by {
        assert(k >= start + 1);
        assert(class_body(b, k + 1) is None);
        lemma_class_ref_fails(b, k);
    }
}

/// `line_end` from the bytes of a class's opening, `[` and `^`, is the line's.
proof fn lemma_class_line(b: Seq<u8>, i: int)
    requires
        0 <= i < b.len(),
        b[i] == 0x5Bu8,
    ensures
        class_start(b, i) <= b.len(),
        line_end(b, class_start(b, i)) == line_end(b, i),
        class_start(b, i) < b.len() && b[class_start(b, i)] == 0x5Du8 ==> line_end(
            b,
            class_start(b, i) + 1,
        ) == line_end(b, i),
{
    assert(line_end(b, i) == line_end(b, i + 1));
    if i + 1 < b.len() && b[i + 1] == 0x5Eu8 {
        assert(line_end(b, i + 1) == line_end(b, i + 2));
    }
    let start = class_start(b, i);
    if start < b.len() && b[start] == 0x5Du8 {
        assert(line_end(b, start) == line_end(b, start + 1));
    }
}

/// The facts the driver keeps of the memo's class (#2711): it starts at or
/// before `pos`, or is none, and its end is in the source.
spec fn class_kept(m: Memo, pos: int, n: int) -> bool {
    &&& m.class.0 <= pos || m.class.0 == usize::MAX
    &&& m.class.0 == usize::MAX ==> m.class.1 == 0
    &&& m.class.1 <= n
}

// The driver is proved with Verus too (#2639): every position it moves to is
// a char boundary of the source, every lexeme it emits starts where the last
// one ended and ends after it starts, and the last ends at the source's end,
// so the lexemes tile the source (`lex`). The scanners read bytes; a
// multi-byte character is read through its lead byte (`lead_width`), and the
// one character class that looks past it, the field characters' "beyond
// Latin-1", reads the second byte of a two-byte character.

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

// ---- Where the scans that look ahead stop (#2711) -------------------------------------------
//
// A scan that reads past the token it returns looks ahead to where a run of
// digits or blanks ends, or to an array index. Each such look ahead has a
// front, where the looks of its kind have read to, and the front is never
// past a point `G(pos)` that only moves forward with the position: so a look
// ahead from a position where `G` is behind it reads only bytes no look of
// its kind read before.
/// Whether `c` is an ASCII digit.
pub open spec fn digit(c: u8) -> bool {
    0x30u8 <= c && c <= 0x39u8
}

/// The end of the run of ASCII digits from `i`.
pub open spec fn dend(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && digit(b[i]) {
        dend(b, i + 1)
    } else {
        i
    }
}

/// The digits from `i`, when there is one.
pub open spec fn digits_ref(b: Seq<u8>, i: int) -> Option<int> {
    if dend(b, i) > i {
        Some(dend(b, i))
    } else {
        None
    }
}

/// Where the digits after the mark at `i` end, or `i` when there is none.
pub open spec fn digits_past(b: Seq<u8>, mark: int, i: int) -> int {
    match digits_ref(b, i) {
        Some(e) => e,
        None => mark,
    }
}

/// The end of a `number` at `i`: `-?[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?`, each
/// part taken when it is whole.
pub open spec fn number_ref(b: Seq<u8>, i: int) -> Option<int> {
    let start = if byte(b, i) == 0x2Du8 {
        i + 1
    } else {
        i
    };
    match digits_ref(b, start) {
        None => None,
        Some(whole) => {
            let end = if byte(b, whole) == 0x2Eu8 {
                digits_past(b, whole, whole + 1)
            } else {
                whole
            };
            if byte(b, end) == 0x65u8 || byte(b, end) == 0x45u8 {
                let sign = byte(b, end + 1);
                Some(
                    digits_past(
                        b,
                        end,
                        if sign == 0x2Bu8 || sign == 0x2Du8 {
                            end + 2
                        } else {
                            end + 1
                        },
                    ),
                )
            } else {
                Some(end)
            }
        },
    }
}

/// The width of the character at `i` an expression pattern's body takes: a
/// field character, or one of `* + - / :`; else 0.
pub open spec fn pattern_w(b: Seq<u8>, i: int) -> int {
    if 0 <= i < b.len() && (pattern_only(b[i]) || b[i] == 0x3Au8) {
        1
    } else {
        field_w(b, i)
    }
}

/// The end of the run of an expression pattern's body from `i`.
#[verifier::opaque]
pub open spec fn pattern_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && pattern_w(b, i) > 0 {
        pattern_end(b, i + pattern_w(b, i))
    } else {
        i
    }
}

/// The end of an expression pattern at `i`: a `*` and its body, or a sign
/// and a body that is not empty.
pub open spec fn expr_pattern_ref(b: Seq<u8>, i: int) -> Option<int> {
    let c = byte(b, i);
    if c == 0x2Au8 {
        Some(pattern_end(b, i + 1))
    } else if (c == 0x2Bu8 || c == 0x2Du8) && pattern_end(b, i + 1) > i + 1 {
        Some(pattern_end(b, i + 1))
    } else {
        None
    }
}

/// `c`, in ASCII lower case when `fold`.
pub open spec fn in_case(c: u8, fold: bool) -> u8 {
    if fold {
        ascii_lower(c)
    } else {
        c
    }
}

/// Whether `start..end` of `b` is `word`, `b` in ASCII lower case when `fold`.
pub open spec fn reads_word(b: Seq<u8>, start: int, end: int, word: Seq<u8>, fold: bool) -> bool {
    &&& start <= end <= b.len()
    &&& end - start == word.len()
    &&& forall|k: int| 0 <= k < word.len() ==> #[trigger] word[k] == in_case(b[start + k], fold)
}

/// The end of the run of blanks from `i`.
pub open spec fn send(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && space(b[i]) {
        send(b, i + 1)
    } else {
        i
    }
}

proof fn lemma_dend(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= dend(b, i) <= run_end(b, i) <= b.len(),
        dend(b, i) == b.len() || !digit(b[dend(b, i)]),
    decreases b.len() - i,
{
    if i < b.len() && digit(b[i]) {
        assert(field_w(b, i) == 1);
        lemma_dend(b, i + 1);
    } else {
        lemma_runs(b, i);
    }
}

proof fn lemma_send(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= send(b, i) <= b.len(),
    decreases b.len() - i,
{
    if i < b.len() && space(b[i]) {
        lemma_send(b, i + 1);
    }
}

/// The digits from a later start inside the run end where the run does, and
/// from past it, no sooner.
proof fn lemma_dend_mono(b: Seq<u8>, p: int, q: int)
    requires
        0 <= p <= q <= b.len(),
    ensures
        dend(b, p) <= dend(b, q),
        q <= dend(b, p) ==> dend(b, q) == dend(b, p),
    decreases q - p,
{
    lemma_dend(b, q);
    if p < q && p < b.len() && digit(b[p]) {
        lemma_dend_mono(b, p + 1, q);
    }
}

/// The blanks from a later start inside the run end where the run does, and
/// from past it, no sooner.
proof fn lemma_send_mono(b: Seq<u8>, p: int, q: int)
    requires
        0 <= p <= q <= b.len(),
    ensures
        send(b, p) <= send(b, q),
        q <= send(b, p) ==> send(b, q) == send(b, p),
    decreases q - p,
{
    lemma_send(b, q);
    if p < q && p < b.len() && space(b[p]) {
        lemma_send_mono(b, p + 1, q);
    }
}

/// Where `index_tail` from `i` ends: past each `[digits]` and the field
/// characters after it.
pub open spec fn tail(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
    via tail_decreases
{
    if 0 <= i < b.len() && b[i] == 0x5Bu8 && byte(b, dend(b, i + 1)) == 0x5Du8 {
        tail(b, run_end(b, dend(b, i + 1) + 1))
    } else {
        i
    }
}

#[via_fn]
proof fn tail_decreases(b: Seq<u8>, i: int) {
    if 0 <= i < b.len() && b[i] == 0x5Bu8 && byte(b, dend(b, i + 1)) == 0x5Du8 {
        lemma_dend(b, i + 1);
        lemma_runs(b, dend(b, i + 1) + 1);
    }
}

proof fn lemma_tail(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= tail(b, i) <= b.len(),
    decreases b.len() - i,
{
    if 0 <= i < b.len() && b[i] == 0x5Bu8 && byte(b, dend(b, i + 1)) == 0x5Du8 {
        lemma_dend(b, i + 1);
        lemma_runs(b, dend(b, i + 1) + 1);
        lemma_tail(b, run_end(b, dend(b, i + 1) + 1));
    }
}

/// What a word's index tail that ends at `t` reads past it: the digits of a
/// `[` no `]` closes, three times, and two bytes.
pub open spec fn tlook(b: Seq<u8>, t: int) -> int {
    if 0 <= t < b.len() && b[t] == 0x5Bu8 {
        3 * (dend(b, t + 1) - t) + 2
    } else {
        0
    }
}

/// The front of the index tails' look ahead: the digits after a `[` at `p`,
/// or from `p`.
pub open spec fn gidx(b: Seq<u8>, p: int) -> int {
    if 0 <= p < b.len() && b[p] == 0x5Bu8 {
        dend(b, p + 1)
    } else {
        dend(b, p)
    }
}

/// The front of a regex's flags' look ahead: the run of field characters
/// from `p`, and the digits of a `[` after it.
pub open spec fn greach(b: Seq<u8>, p: int) -> int {
    let r = run_end(b, p);
    if 0 <= r < b.len() && b[r] == 0x5Bu8 {
        dend(b, r + 1)
    } else {
        r
    }
}

/// The front of the blanks the scanner looks past after the run from `p`.
pub open spec fn gsp(b: Seq<u8>, p: int) -> int {
    send(b, run_end(b, p))
}

proof fn lemma_gidx_mono(b: Seq<u8>, p: int, q: int)
    requires
        0 <= p <= q <= b.len(),
    ensures
        p <= gidx(b, p) <= gidx(b, q) <= b.len(),
{
    lemma_dend(b, p);
    if p < b.len() && b[p] == 0x5Bu8 {
        lemma_dend(b, p + 1);
        if p < q {
            lemma_dend_mono(b, p + 1, q);
        } else {
            assert(gidx(b, q) == gidx(b, p));
        }
    } else {
        lemma_dend_mono(b, p, q);
    }
    lemma_dend(b, q);
    if q < b.len() && b[q] == 0x5Bu8 {
        lemma_dend(b, q + 1);
        assert(dend(b, q) == q);
    }
}

proof fn lemma_greach_mono(b: Seq<u8>, p: int, q: int)
    requires
        vstd::utf8::valid_utf8(b),
        0 <= p <= q <= b.len(),
        is_char_boundary(b, p),
        is_char_boundary(b, q),
    ensures
        p <= greach(b, p) <= greach(b, q) <= b.len(),
        q <= greach(b, q),
        run_end(b, p) <= greach(b, p),
{
    lemma_runs(b, p);
    lemma_runs(b, q);
    let r = run_end(b, p);
    if r < b.len() && b[r] == 0x5Bu8 {
        lemma_dend(b, r + 1);
    }
    if q <= r {
        lemma_run_within(b, p, q);
    } else if r < b.len() && b[r] == 0x5Bu8 {
        lemma_dend_mono(b, r + 1, q);
        lemma_dend(b, q);
    }
    let rq = run_end(b, q);
    if rq < b.len() && b[rq] == 0x5Bu8 {
        lemma_dend(b, rq + 1);
    }
}

proof fn lemma_gsp_mono(b: Seq<u8>, p: int, q: int)
    requires
        vstd::utf8::valid_utf8(b),
        0 <= p <= q <= b.len(),
        is_char_boundary(b, p),
        is_char_boundary(b, q),
    ensures
        p <= gsp(b, p) <= gsp(b, q) <= b.len(),
        send(b, q) <= gsp(b, q),
{
    lemma_runs(b, p);
    lemma_runs(b, q);
    let r = run_end(b, p);
    lemma_send(b, r);
    lemma_send(b, run_end(b, q));
    lemma_send_mono(b, q, run_end(b, q));
    if q <= r {
        lemma_run_within(b, p, q);
    } else {
        lemma_send_mono(b, r, q);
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

/// What the memo's failed scans have read, at most: a string's to the end, a
/// block comment's twice to the end, a class's three times to its line's
/// end (where the memo's class ends).
spec fn memo_fronts(m: Memo, n: int) -> int {
    (if m.string == usize::MAX {
        0
    } else {
        n
    }) + 2 * (if m.block == usize::MAX {
        0
    } else {
        n
    }) + 3 * m.class.1
}

/// `spent` adds up, at the larger rate.
proof fn lemma_spent_chain(
    x: Driver,
    y: Driver,
    z: Driver,
    s: &str,
    a1: int,
    c1: int,
    a2: int,
    c2: int,
    a: int,
)
    requires
        y.spent(&x, s, a1, c1),
        z.spent(&y, s, a2, c2),
        0 <= a1 <= a,
        0 <= a2 <= a,
    ensures
        z.spent(&x, s, a, c1 + c2),
{
    let (p, q, r) = (x.pos as int, y.pos as int, z.pos as int);
    assert(a1 * (q - p) <= a * (q - p)) by (nonlinear_arith)
        requires
            a1 <= a,
            p <= q,
    ;
    assert(a2 * (r - q) <= a * (r - q)) by (nonlinear_arith)
        requires
            a2 <= a,
            q <= r,
    ;
    assert(a * (r - p) == a * (q - p) + a * (r - q)) by (nonlinear_arith);
}

/// A step that read and moved, but left the fronts and the scanner as they
/// were, is paid for by what it moved and its constant.
proof fn lemma_spent_of(x: Driver, y: Driver, s: &str, a: int, c: int)
    requires
        x.pos <= y.pos,
        x.scanned@ == y.scanned@,
        x.memo == y.memo,
        y.same_fronts(&x),
        x.reads@ <= y.reads@ <= x.reads@ + a * (y.pos - x.pos) + c,
    ensures
        y.spent(&x, s, a, c),
{
    reveal(Driver::fronts);
}

/// A step of the driver that moved keeps its reads within `WORK_K` a byte:
/// its constant is paid by a byte it moved past.
proof fn lemma_spent_step(x: Driver, y: Driver, s: &str, a: int, c: int)
    requires
        y.spent(&x, s, a, c),
        x.pos < y.pos,
        0 <= a,
        0 <= c,
        a + c <= WORK_K,
        x.reads@ <= 3 * x.scanned@ + WORK_K * x.pos + x.fronts(s),
    ensures
        y.reads@ <= 3 * y.scanned@ + WORK_K * y.pos + y.fronts(s),
{
    let (p, q, k) = (x.pos as int, y.pos as int, WORK_K as int);
    assert(a * (q - p) + c <= k * (q - p)) by (nonlinear_arith)
        requires
            q - p >= 1,
            0 <= a,
            0 <= c,
            a + c <= k,
    ;
    assert(k * q == k * p + k * (q - p)) by (nonlinear_arith);
}

/// The fronts allowed at `p` are allowed at any later `q`: each `G` only
/// moves forward.
proof fn lemma_fronts_forward(b: Seq<u8>, p: int, q: int)
    requires
        vstd::utf8::valid_utf8(b),
        0 <= p <= q <= b.len(),
        is_char_boundary(b, p),
        is_char_boundary(b, q),
    ensures
        gidx(b, p) <= gidx(b, q),
        send(b, p) <= send(b, q),
        greach(b, p) <= greach(b, q),
        gsp(b, p) <= gsp(b, q),
{
    lemma_gidx_mono(b, p, q);
    lemma_send_mono(b, p, q);
    lemma_greach_mono(b, p, q);
    lemma_gsp_mono(b, p, q);
}

/// The modes where the scanner reads a pattern (`Flags::free` or `value`).
spec fn pattern_mode(m: Mode) -> bool {
    m is Step || m is Guard || m is Value || m is PName || m is ArgName
}

impl Driver {
    /// The lexemes so far tile the source up to `pos`, a char boundary; the
    /// fronts are where `pos` allows them (#2711).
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
        &&& self.fronts_ok(s)
    }

    /// Each front is no further than its `G` of the position, which only
    /// moves forward with it; the memo's failed scans started at or before
    /// the position.
    spec fn fronts_ok(&self, s: &str) -> bool {
        let b = s.spec_bytes();
        let p = self.pos as int;
        &&& 0 <= self.f_idx@ <= gidx(b, p) + 1
        &&& 0 <= self.f_sp@ <= send(b, p) + 2
        &&& 0 <= self.f_rx@ <= greach(b, p) + 1
        &&& 0 <= self.f_rsp@ <= gsp(b, p) + 2
        &&& self.memo.string == usize::MAX || self.memo.string <= self.pos
        &&& self.memo.block == usize::MAX || self.memo.block <= self.pos
        &&& class_kept(self.memo, p, b.len() as int)
    }

    /// The fronts, weighed by the bytes a byte past each costs at most.
    #[verifier::opaque]
    spec fn fronts(&self, s: &str) -> int {
        3 * self.f_idx@ + 3 * self.f_sp@ + 6 * self.f_rx@ + 3 * self.f_rsp@ + memo_fronts(
            self.memo,
            s.spec_bytes().len() as int,
        )
    }

    /// The work so far (`opentide_spec::Work`): the bytes read, and the
    /// fronts that pay for those read past the position.
    spec fn work(&self, s: &str) -> Work {
        Work { reads: self.reads@, front: self.fronts(s) }
    }

    /// The reads since `old` are paid for: three for each character the
    /// scanner read, `a` for each byte the position moved, `c`, and what the
    /// fronts moved.
    spec fn spent(&self, old: &Self, s: &str, a: int, c: int) -> bool {
        &&& old.pos <= self.pos
        &&& old.reads@ <= self.reads@
        &&& old.scanned@ <= self.scanned@
        &&& self.reads@ - old.reads@ <= 3 * (self.scanned@ - old.scanned@) + a * (self.pos
            - old.pos) + c + self.fronts(s) - old.fronts(s)
    }

    /// The lexing state is as in `old`: only the modes changed.
    spec fn kept(&self, old: &Self) -> bool {
        &&& self.held(old)
        &&& self.reads@ == old.reads@
    }

    /// The lexing state is as in `old` but the bytes read.
    spec fn held(&self, old: &Self) -> bool {
        &&& self.pos == old.pos
        &&& self.out@ == old.out@
        &&& self.spans@ == old.spans@
        &&& self.memo == old.memo
        &&& self.same_reads(old)
        &&& self.same_fronts(old)
        &&& old.reads@ <= self.reads@
    }

    /// The fronts are as in `old`.
    spec fn same_fronts(&self, old: &Self) -> bool {
        &&& self.f_idx@ == old.f_idx@
        &&& self.f_sp@ == old.f_sp@
        &&& self.f_rx@ == old.f_rx@
        &&& self.f_rsp@ == old.f_rsp@
    }

    /// The scanner's reads are as in `old`.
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

    /// The reads of one token are paid for, and end where `shape` says.
    proof fn lemma_token_paid(
        &self,
        s: &str,
        start: usize,
        flags: Flags,
        scanned: Option<(K, usize)>,
        read: int,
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
                &&& read >= 0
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
                &&& scanned matches Some(t) ==> (!mode0_pattern ==> t.1 >= run_end(b, p) && p + read
                    <= t.1 + 1)
                &&& !mode0_pattern && scanned is None ==> p + read <= run_end(b, p) + 1 || (
                colon_run(b, run_end(b, p)) && p + read <= run_end(b, run_end(b, p) + 1)
                    + 1)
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
}

} // verus!

#[cfg(test)]
thread_local! {
    /// The bytes the scans read on this thread, as the ghost `reads` counts
    /// them (`add_reads`): a work count, not a wall clock.
    static READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The characters the scanner read on this thread, as the ghost
    /// `scanned` counts them (`count_scanned`).
    static SCANNED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// [`lex`], the bytes its scans read (`READS`) and the characters its
/// scanner read (`SCANNED`), counted at run time where the proof counts them.
#[cfg(test)]
pub(crate) fn lex_counting(source: &str) -> (Vec<Lexeme>, usize, usize) {
    READS.with(|n| n.set(0));
    SCANNED.with(|n| n.set(0));
    let lexemes = lex(source);
    (
        lexemes,
        READS.with(std::cell::Cell::get),
        SCANNED.with(std::cell::Cell::get),
    )
}

/// The lexer as it was before its proof (#2639), over characters: what the
/// proved driver is checked against.
#[cfg(test)]
#[path = "lexer_as_before.rs"]
mod as_before;

#[cfg(test)]
mod tests {
    use super::as_before::{
        OldMemo, class_end_as_before, comment_end_as_before, regex_body_end_as_before,
        string_end_as_before,
    };
    use super::*;

    /// The end of a line comment at `i`, or of a terminated block comment,
    /// by the proved kernel (`comment_at`).
    fn comment_end(s: &str, i: usize, memo: &mut Memo) -> Option<(K, usize)> {
        let (line, end) = comment_at(s, i, memo)?;
        Some((
            if line {
                K::LINE_COMMENT
            } else {
                K::BLOCK_COMMENT
            },
            end,
        ))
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

    /// The proved driver lexes as the driver before its proof: the same
    /// lexemes.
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
            "[1",
            "[^]",
            "[]x",
            "/x/ab",
            "/x/a[0]",
            "/x/a[1",
            "$//",
            "$/*",
            "\\]",
            "  :",
            "x := ",
        ];
        let mut seed: u32 = 11;
        let mut next = || {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) as usize
        };
        for _ in 0..40_000 {
            let n = next() % 24;
            let source: String = (0..n).map(|_| alphabet[next() % alphabet.len()]).collect();
            let (lexemes, _, scanned) = lex_counting(&source);
            let (before, scanned_before) = as_before::lex_counting(&source);
            assert_eq!(lexemes, before, "{source:?}");
            assert_eq!(scanned, scanned_before, "{source:?}");
        }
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
            assert_bounded_scans(&source);
        }
        // After `:=` the scanner reads for an assignment or a call, not a
        // pattern: a run of colon segments was re-read at each colon.
        for unit in ["a:", "\u{1F600}:", "\u{e9}:", "a:b:"] {
            assert_bounded_scans(&format!("x := {}", unit.repeat(n)));
            assert_bounded_scans(&format!("x := f({})", unit.repeat(n)));
        }
    }

    /// Lexing `source` reads at most three characters per character.
    fn assert_bounded_scans(source: &str) {
        let (lexemes, _, read) = lex_counting(source);
        let chars = source.chars().count();
        let head: String = source.chars().take(12).collect();
        assert!(
            read <= 3 * chars,
            "`{head}…`: the scanner read {read} characters of {chars}"
        );
        assert!(!lexemes.is_empty());
    }

    /// Calls `f` with every source of at most `max` pieces of `alphabet`.
    fn every_source(alphabet: &[&str], max: usize, mut f: impl FnMut(&str)) {
        let mut digits: Vec<usize> = Vec::new();
        loop {
            let source: String = digits.iter().map(|&d| alphabet[d]).collect();
            f(&source);
            // The next sequence: count in base `alphabet.len()`, one piece longer on overflow.
            let mut k = 0;
            loop {
                if k == digits.len() {
                    if k == max {
                        return;
                    }
                    digits.push(0);
                    break;
                }
                digits[k] += 1;
                if digits[k] < alphabet.len() {
                    break;
                }
                digits[k] = 0;
                k += 1;
            }
        }
    }

    /// The proved lexer and the one before #2711 give the same lexemes on
    /// every source of at most `max` pieces of `alphabet`.
    fn lexes_as_before(alphabet: &[&str], max: usize) {
        every_source(alphabet, max, |source| {
            let (lexemes, _, scanned) = lex_counting(source);
            let (before, scanned_before) = as_before::lex_counting(source);
            assert_eq!(lexemes, before, "{source:?}");
            assert_eq!(scanned, scanned_before, "{source:?}");
        });
    }

    /// #2711's class memo: a class whose `]` first is a member, because no
    /// other `]` closes it, memoises the rest of its line. The kernels answer
    /// as the old ones, the memo carried from each start to the next as the
    /// driver carries it, on every source of six pieces at most.
    #[test]
    fn the_class_memo_scans_as_before() {
        let alphabet = ["[", "]", "^", "\\", "a", "\n", "/", "\u{e9}"];
        every_source(&alphabet, 6, |source| {
            let (mut memo, mut old) = (Memo::NONE, OldMemo::NONE);
            let (mut cmemo, mut cold) = (Memo::NONE, OldMemo::NONE);
            for i in (0..=source.len()).filter(|&i| source.is_char_boundary(i)) {
                assert_eq!(
                    regex_body_end(source, i, &mut memo),
                    regex_body_end_as_before(source, i, &mut old),
                    "{source:?} {i}"
                );
                if source.as_bytes().get(i) == Some(&b'[') {
                    assert_eq!(
                        class_end(source.as_bytes(), i, &mut cmemo),
                        class_end_as_before(source, i, &mut cold),
                        "{source:?} {i}"
                    );
                }
            }
        });
    }

    /// #2711's class memo and the regex body scanned on a copy of the memo:
    /// regexes with classes lex as before.
    #[test]
    fn regexes_with_classes_lex_as_before() {
        lexes_as_before(&["/", "[", "]", "^", "a", "\n", " ", "|"], 6);
    }

    /// #2711's regex flags, which read the word after them only as far as
    /// `word_beats` needs: flags, then a word, an index or blanks.
    #[test]
    fn regex_flags_lex_as_before() {
        lexes_as_before(&["/x/", "a", "1", "[", "]", " ", ":", "|"], 6);
    }

    /// #2711's saved query whose name a comment outruns (`$//`, `$/*`), which
    /// pushes the comment itself.
    #[test]
    fn saved_queries_outrun_by_comments_lex_as_before() {
        lexes_as_before(&["$", "/", "*", "\n", "a", "\"", " ", "("], 6);
    }

    /// A parameter's name, a pattern in a filter and shorter in an expression (#5295).
    #[test]
    fn parameter_names_lex_as_before() {
        lexes_as_before(&["?", "a", "/", "*", "-", ":", "=", " ", "f("], 5);
    }

    /// #2711's `settle`, which reads the operator after an assignment's right
    /// side once rather than once per frame it pops: nested assignments.
    #[test]
    fn assignments_settle_as_before() {
        lexes_as_before(&["x", ":=", "+", " ", "|", "f(", ")", ",", "[", "]"], 5);
    }

    /// Sources made to rescan, about 20,000 bytes each: every shape of
    /// `long_runs::sources_made_to_rescan` and the memo's failed scans.
    fn hostile_sources() -> Vec<(String, String)> {
        let n = 20_000;
        [
            ("characters above U+FFFF", "\u{1F600}".repeat(n)),
            ("a word of them", "a\u{1F600}".repeat(n / 2)),
            ("filters on them", "x=\u{1F600} | ".repeat(n / 8)),
            ("words", "a ".repeat(n)),
            ("filters", "a=b | ".repeat(n / 6)),
            (
                "colons after an assignment",
                format!("x := {}", "a:".repeat(n)),
            ),
            ("blanks after a field", format!("x := a{}", " ".repeat(n))),
            ("indexes no `]` closes", "a[1".repeat(n / 3)),
            ("long indexes no `]` closes", format!("a[{}", "1".repeat(n))),
            ("regex flags and open indexes", "/x/ab[1".repeat(n / 7)),
            (
                "regex flags before a word",
                format!("/x/a{}", "1".repeat(n)),
            ),
            (
                "regex flags before blanks",
                format!("/x/a{}", " ".repeat(n)),
            ),
            ("unterminated strings", "\\\"".repeat(n / 2)),
            ("unterminated block comments", "/*".repeat(n / 2)),
            ("regexes with open classes", "/[a".repeat(n / 3)),
            (
                "classes with a `]` first",
                format!("/{}", "[]a".repeat(n / 3)),
            ),
            (
                "classes with a `]` first, then open",
                "/[]a[b".repeat(n / 6),
            ),
            ("saved queries outrun by comments", "$//x\n".repeat(n / 5)),
            (
                "saved queries outrun by block comments",
                "$/*x*/".repeat(n / 6),
            ),
            ("nested assignments", "f(x := ".repeat(n / 7)),
            ("Latin-1 then above U+FFFF", "\u{e9}\u{1F600}".repeat(n / 2)),
            ("them and blanks", "\u{1F600} ".repeat(n / 2)),
            ("tags", "#t=a* ".repeat(n / 6)),
            ("calls", "f(x) ".repeat(n / 5)),
            (
                "colons in a call",
                format!("x := f({}", "a:b:".repeat(n / 4)),
            ),
            (
                "wide colons",
                format!("x := {}", "\u{1F600}:".repeat(n / 4)),
            ),
            ("fields and blanks", "a     ".repeat(n / 6)),
            (
                "indexes after a call",
                format!("x := f({}", "a[12".repeat(n / 4)),
            ),
            ("regex flags and indexes", "/x/ab[0]".repeat(n / 8)),
        ]
        .into_iter()
        .map(|(name, source)| (name.to_owned(), source))
        .collect()
    }

    /// The proved bound: `WORK_K` and 54 more.
    #[test]
    fn work_c_is_the_proved_bound() {
        assert_eq!((WORK_K, WORK_C), (68, 122));
    }

    /// The bytes the scans read at run time (`READS`, bumped where the ghost
    /// `reads` is) are at most `WORK_C` a byte on sources made to rescan, as
    /// `lex_reading` proves: a memo that stopped memoising or a front that
    /// moved back would read quadratically and fail here at once.
    #[test]
    fn the_reads_are_at_most_work_c_a_byte() {
        for (name, source) in hostile_sources() {
            let (_, reads, _) = lex_counting(&source);
            let bound = usize::try_from(WORK_C).unwrap() * source.len();
            assert!(
                reads >= source.len(),
                "{name}: {reads} reads, the counter is not live"
            );
            assert!(reads <= bound, "{name}: {reads} reads > {bound}");
        }
    }

    /// What the driver reads a byte, as measured: at most `MEASURED_READS`,
    /// well under the proved `WORK_C` (122), on the sources made to rescan.
    /// Measured at #2711: 23.00 a byte at most (regexes with open classes;
    /// colons in a call 22.00; colons after an assignment and unterminated
    /// strings 21.00); the 160 corpus files peaked at 9.00. A scan
    /// that reads a few bytes more than it did fails here, long before the
    /// proved bound would.
    #[test]
    fn the_reads_are_at_most_the_measured_bound() {
        const MEASURED_READS: usize = 26;
        for (name, source) in hostile_sources() {
            let (_, reads, _) = lex_counting(&source);
            let bound = MEASURED_READS * source.len();
            assert!(
                reads <= bound,
                "{name}: {reads} reads > {bound} (measured bound)"
            );
        }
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

    /// Only `and`, `or` and `not` before a `(` are no function's name: a word
    /// that shares some of their letters is one.
    #[test]
    fn only_the_keywords_before_a_parenthesis_are_no_function() {
        for name in [
            "now", "nit", "cot", "cut", "ant", "add", "end", "any", "on", "ar", "nots",
        ] {
            let call = format!("{name}(x)");
            assert_eq!(kinds(&call)[0], (K::FUNCTION_NAME_TOKEN, name), "{call}");
        }
        for keyword in ["and", "or", "not"] {
            let group = format!("{keyword}(x)");
            assert_ne!(kinds(&group)[0].0, K::FUNCTION_NAME_TOKEN, "{group}");
        }
    }
}
