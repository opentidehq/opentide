//! The EQL lexer: logos for the words and the fixed tokens, hand scanners (logos callbacks) for
//! what the tree-sitter grammar spelled as a regex a pre-lexed stream cannot backtrack over:
//! numbers, the five string forms, quoted names, `[0]` indexes and comments.
//!
//! Every scanner reads what tree-sitter's lexer read, which is the longest match of its regex,
//! and where a scan fails the first character is a single token of its own (`"` of an unclosed
//! string is [`K::ERROR_TOKEN`], and lexing goes on after it). A block comment is a lexer mode:
//! [`es_comment_end`] ends it where Elasticsearch's lexer does, which nests, so the source needs
//! no masking. Nothing is skipped: the lexemes tile the source, whitespace and comments
//! included. Words are not keywords here: `and`, `where`, `in~` and the rest are
//! [`K::WORD`] and [`K::TILDE_WORD`] and the parser re-kinds them.

use crate::syntax::SyntaxKind as K;
use logos::{Lexer, Logos};
use opentide_parse::Lexeme;
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    CommentReading, Work, comment_end, comment_run, comment_step, lemma_ascii_char, paid,
    push_reading,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

pub(crate) mod scans;
pub(crate) use scans::comment_fuel;

verus! {

/// What the lexer remembers between tokens, so that a source of unterminated openers is not
/// read once per opener: where a scan already failed, every later start of the same kind
/// fails too (the scan from there walks the same characters).
#[derive(Clone, Copy)]
struct Memo {
    /// No `*/` follows a `/*` from here on.
    no_block_end: bool,
    /// What is left of the simulation's budget, once it is first needed (`None` before).
    fuel: Option<usize>,
    /// What the scans of `"` strings remember: no closing `"` follows a `"` from `lo` to `hi`.
    double: Skip,
    /// What the scans of `"""` strings remember: none from `lo` to `hi` closes on its line.
    triple: Triple,
    /// What the scans of `'` strings remember.
    single: Skip,
    /// The end of the last token cut (ghost: the work bound's proof, [`scans`]).
    last: Ghost<int>,
    /// The bytes the scans of `scans` read, besides those of the strings' memos.
    reads: Ghost<int>,
    /// Where the `?"` scans have read to: no `"` from the last token's end up to it.
    qd: Ghost<int>,
    /// Where the `?'` scans have read to: no `'` from the last token's end up to it.
    qs: Ghost<int>,
    /// No backtick at or after `tail`: a name's scan that found no close read the rest of the
    /// source once, and need not again.
    tail: Option<usize>,
    /// Where the `[` index scans have read to: no `[` from the last token's end up to it.
    bracket: Ghost<int>,
    /// The fuel the simulation of nested comments has spent, of `fuel`'s start.
    spent: Ghost<int>,
}

impl Memo {
    /// A memo that says nothing.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>| #[trigger] scans::memo_wf(r, b),
    {
        let (double, triple, single) = (Skip::new(), Triple::new(), Skip::new());
        let r = Memo {
            no_block_end: false,
            fuel: None,
            double,
            triple,
            single,
            last: Ghost(0),
            reads: Ghost(0),
            qd: Ghost(0),
            qs: Ghost(0),
            tail: None,
            bracket: Ghost(0),
            spent: Ghost(0),
        };
        proof {
            assert forall|b: Seq<u8>| #[trigger] scans::memo_wf(r, b) by {
                assert(memo_ok(double, b, 0x22u8));
                assert(memo_ok(single, b, 0x27u8));
                assert(triple_ok(triple, b, 0));
                assert(scans::fuel_spec(b.len() as int) >= 0);
            }
        }
        r
    }
}

} // verus!

impl Default for Memo {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
#[logos(extras = Memo)]
enum Token {
    #[regex(r"[ \t\n\x0b\x0c\r]+")]
    Whitespace,
    #[regex(r"[A-Za-z_@][A-Za-z0-9_]*")]
    Word,
    #[regex(r"[A-Za-z][A-Za-z0-9_]*~")]
    TildeWord,
    #[token("|")]
    Pipe,
    #[token("=")]
    Eq,
    #[token("==")]
    EqEq,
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
    #[token("%")]
    Percent,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("]")]
    RBrack,
    #[token("![")]
    BangLBrack,
    #[token(",")]
    Comma,
    #[token(":")]
    Colon,
    /// A token a scanner cut: a number, a string, a name, an index, a comment.
    #[regex(r"[0-9]", number)]
    #[token(".", dot)]
    #[token("\"", double_quote)]
    #[token("'", single_quote)]
    #[token("?", question)]
    #[token("`", quoted_name)]
    #[token("[", bracket)]
    #[token("/", slash)]
    Scanned(K),
    /// Any other character: one error token.
    #[regex(r"(?s).", priority = 1)]
    Other,
}

impl Token {
    fn kind(self) -> K {
        match self {
            Self::Whitespace => K::WHITESPACE,
            Self::Word => K::WORD,
            Self::TildeWord => K::TILDE_WORD,
            Self::Pipe => K::PIPE,
            Self::Eq => K::EQ,
            Self::EqEq => K::EQ_EQ,
            Self::NotEq => K::NOT_EQ,
            Self::Lt => K::LT,
            Self::LtEq => K::LT_EQ,
            Self::Gt => K::GT,
            Self::GtEq => K::GT_EQ,
            Self::Plus => K::PLUS,
            Self::Minus => K::MINUS,
            Self::Star => K::STAR,
            Self::Percent => K::PERCENT,
            Self::LParen => K::L_PAREN,
            Self::RParen => K::R_PAREN,
            Self::RBrack => K::R_BRACK,
            Self::BangLBrack => K::BANG_L_BRACK,
            Self::Comma => K::COMMA,
            Self::Colon => K::COLON,
            Self::Scanned(kind) => kind,
            Self::Other => K::ERROR_TOKEN,
        }
    }
}

// ---- Characters ----------------------------------------------------------------------------

/// Extends the token to `end` (an absolute offset into the lexer's source).
fn extend(lex: &mut Lexer<'_, Token>, end: usize) {
    let have = lex.span().end;
    lex.bump(end.saturating_sub(have));
}

// ---- Numbers -------------------------------------------------------------------------------
// The scans of numbers, `?` strings, names, indexes and comments are the kernels of `scans`,
// proved to read within `scans::WORK_K` bytes for each byte of their token, and what their
// memos' fronts moved (#2711). logos's callbacks below are the edge: they hand a kernel the
// source, the token's offset and the lexer's `extras`, and extend the token by what it returns.

/// `[0-9]+`, `[0-9]+\.[0-9]*(exp)?` and `[0-9]+exp`: a digit starts it.
fn number(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    let end = scans::number_end(lex.source(), start, &mut lex.extras);
    extend(lex, end);
    K::NUMBER_TOKEN
}

/// `.` is a delimiter, and `\.[0-9]+(exp)?` a number.
fn dot(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    let end = scans::dot_end(lex.source(), start, &mut lex.extras);
    if end == start + 1 {
        return K::DOT;
    }
    extend(lex, end);
    K::NUMBER_TOKEN
}

// ---- Strings and names ---------------------------------------------------------------------

/// `"""` to the first `"""` on the line, and up to two more `"`; else `"` ... `"`. The scan is
/// [`scans::double_scan`], over [`double_end`], proved (#2639); this is logos's side of it.
fn double_quote(lex: &mut Lexer<'_, Token>) -> K {
    let (source, start) = (lex.source(), lex.span().start);
    match scans::double_scan(source, start, &mut lex.extras) {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

/// `'` ... `'`. The scan is [`scans::single_scan`], over [`quote_end`], proved (#2639).
fn single_quote(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    match scans::single_scan(lex.source(), start, &mut lex.extras) {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

verus! {

// The memo of the quoted scans and the scans it saves are proved with Verus
// (#2639, `.agents/skills/verus/SKILL.md`), over the source's bytes:
// `quote_end` is the reference scan `quoted_ref` for every memo `memo_ok`
// holds of, and leaves one; `double_end` is `double_ref`, `single_end` is
// `quoted_ref`. logos's callbacks `double_quote` and `single_quote` are the
// edge: they hand the scans the source, the quote's offset and the lexer's
// `extras`, and extend the token by what the scans return.

/// An end the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// Whether `c` ends a line.
pub open spec fn line_break(c: u8) -> bool {
    c == 0x0Du8 || c == 0x0Au8
}

/// Where the scan of a `"` or `'` string from `i`, after its opening quote,
/// ends: `Ok` after the closing `quote`, a backslash taking any byte but a
/// line feed; `Err` with the offset it failed at: a line break, a backslash
/// before a line feed or the end, or the end.
pub open spec fn quoted_ref(b: Seq<u8>, quote: u8, i: int) -> Result<int, int>
    decreases b.len() - i,
{
    if i >= b.len() {
        Err(b.len() as int)
    } else if i < 0 {
        Err(i)
    } else if b[i] == 0x5Cu8 {
        if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
            quoted_ref(b, quote, i + 2)
        } else {
            Err(i)
        }
    } else if line_break(b[i]) {
        Err(i)
    } else if b[i] == quote {
        Ok(i + 1)
    } else {
        quoted_ref(b, quote, i + 1)
    }
}

/// Up to `n` quotes in a row from `i`.
pub open spec fn quote_run(b: Seq<u8>, i: int, n: nat) -> nat
    decreases n,
{
    if n == 0 || i < 0 || i >= b.len() || b[i] != 0x22u8 {
        0
    } else {
        1 + quote_run(b, i + 1, (n - 1) as nat)
    }
}

/// Where a `"""` string whose body starts at `i` ends, if it does: at the
/// first run of three quotes or more, and up to two of its quotes after the
/// closing `"""` belong to it (a run is counted to five, no further); a run
/// shorter than three is content, with the character after it; a line break
/// or the end first is none.
pub open spec fn triple_ref(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i >= b.len() || i < 0 || line_break(b[i]) {
        None
    } else if b[i] == 0x22u8 {
        let run = quote_run(b, i, 5) as int;
        if run >= 3 {
            Some(i + run)
        } else if i + run >= b.len() || line_break(b[i + run]) {
            None
        } else {
            triple_ref(b, i + run + 1)
        }
    } else {
        triple_ref(b, i + 1)
    }
}

/// Whether `"""` starts at `i`.
pub open spec fn triple_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 2 < b.len() && b[i] == 0x22u8 && b[i + 1] == 0x22u8 && b[i + 2] == 0x22u8
}

/// The reference scan of a `"` token at `i`: the `"""` string when one
/// starts and ends on the line, else the `"` string; none is an error token.
pub open spec fn double_ref(b: Seq<u8>, i: int) -> Option<int> {
    if triple_at(b, i) && triple_ref(b, i + 3) is Some {
        triple_ref(b, i + 3)
    } else {
        match quoted_ref(b, 0x22u8, i + 1) {
            Ok(e) => Some(e),
            Err(_) => None,
        }
    }
}

/// A scan's end `e`, as the `Result` the reference scan gives.
pub open spec fn res(r: Result<usize, usize>) -> Result<int, int> {
    match r {
        Ok(e) => Ok(e as int),
        Err(f) => Err(f as int),
    }
}

/// A quoted scan from `i` ends inside the source: after a `quote` it reads,
/// or where it failed, which is not a quote's offset.
proof fn lemma_quoted(b: Seq<u8>, quote: u8, i: int)
    requires
        0 <= i <= b.len(),
        quote != 0x5Cu8,
        !line_break(quote),
    ensures
        match quoted_ref(b, quote, i) {
            Ok(e) => i < e <= b.len() && b[e - 1] == quote,
            Err(f) => i <= f <= b.len() && (f == b.len() || b[f] != quote),
        },
    decreases b.len() - i,
{
    if i < b.len() {
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
                lemma_quoted(b, quote, i + 2);
            }
        } else if !line_break(b[i]) && b[i] != quote {
            lemma_quoted(b, quote, i + 1);
        }
    }
}

/// A scan that fails from `i`, at `f`, fails from after every `quote` at or
/// after `i` and before `f`: it reads that quote, or escapes it, and goes on
/// from the byte after it, as the scan from `i` did.
proof fn lemma_fails_from(b: Seq<u8>, quote: u8, i: int, f: int)
    requires
        0 <= i,
        quote != 0x5Cu8,
        !line_break(quote),
        quoted_ref(b, quote, i) == Result::<int, int>::Err(f),
    ensures
        forall|k: int|
            i <= k < f && #[trigger] b[k] == quote ==> quoted_ref(b, quote, k + 1) is Err,
    decreases b.len() - i,
{
    if i < b.len() {
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
                lemma_fails_from(b, quote, i + 2, f);
                assert forall|k: int| i <= k < f && #[trigger] b[k] == quote implies quoted_ref(
                    b,
                    quote,
                    k + 1,
                ) is Err by {
                    if k == i + 1 {
                        assert(quoted_ref(b, quote, i + 2) == quoted_ref(b, quote, k + 1));
                    }
                }
            }
        } else if !line_break(b[i]) && b[i] != quote {
            lemma_fails_from(b, quote, i + 1, f);
        }
    }
}

/// A quoted scan from `from`: `quoted_ref`.
fn quoted_body(b: &[u8], from: usize, quote: u8) -> (r: Result<usize, usize>)
    requires
        from <= b@.len(),
        quote != 0x5Cu8,
        !line_break(quote),
    ensures
        res(r) == quoted_ref(b@, quote, from as int),
{
    let len = b.len();
    let mut i = from;
    while i < len
        invariant
            len == b@.len(),
            from <= i <= len,
            quoted_ref(b@, quote, i as int) == quoted_ref(b@, quote, from as int),
        decreases len - i,
    {
        let c = b[i];
        if c == b'\\' {
            if i + 1 < len && b[i + 1] != b'\n' {
                i += 2;
            } else {
                return Err(i);
            }
        } else if c == b'\r' || c == b'\n' {
            return Err(i);
        } else if c == quote {
            return Ok(i + 1);
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// A `"""` scan from `from`: `triple_ref`, and where it stopped when it found
/// none, the end of the line (`line_stop`).
fn triple_body(b: &[u8], from: usize) -> (r: Result<usize, usize>)
    requires
        from <= b@.len(),
    ensures
        match r {
            Ok(e) => triple_ref(b@, from as int) == Some(e as int) && from < e <= b@.len()
                && b@[e - 1] == 0x22u8,
            Err(l) => triple_ref(b@, from as int) is None && l == line_stop(b@, from as int),
        },
{
    let len = b.len();
    let mut i = from;
    proof {
        lemma_line_end(b@, from as int);
    }
    while i < len
        invariant
            len == b@.len(),
            from <= i <= len,
            triple_ref(b@, i as int) == triple_ref(b@, from as int),
            line_stop(b@, i as int) == line_stop(b@, from as int),
        decreases len - i,
    {
        let c = b[i];
        if c == b'\r' || c == b'\n' {
            return Err(i);
        }
        if c == b'"' {
            // A run of five quotes is all that matters.
            let mut run = 0;
            while run < 5 && i + run < len && b[i + run] == b'"'
                invariant
                    len == b@.len(),
                    i < len,
                    0 <= run <= 5,
                    i + run <= len,
                    quote_run(b@, i as int, 5) == run + quote_run(b@, (i + run) as int, (5 - run) as nat),
                    forall|k: int| i <= k < i + run ==> #[trigger] b@[k] == 0x22u8,
                decreases 5 - run,
            {
                run += 1;
            }
            if run >= 3 {
                proof {
                    // `run` quotes from `i`: the last is at `i + run - 1`.
                    assert(b@[(i + run - 1) as int] == 0x22u8) by {
                        lemma_run_quotes(b@, i as int, run as int);
                    }
                }
                return Ok(i + run);
            }
            if i + run >= len || b[i + run] == b'\r' || b[i + run] == b'\n' {
                proof {
                    lemma_line_end_at(b@, i as int, (i + run) as int);
                }
                return Err(i + run);
            }
            proof {
                lemma_line_end_skip(b@, i as int, (i + run + 1) as int);
            }
            i += run + 1;
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// The first `n` of a run of quotes are quotes.
proof fn lemma_run_quotes(b: Seq<u8>, i: int, n: int)
    requires
        0 <= n <= quote_run(b, i, 5),
        n <= 5,
    ensures
        forall|k: int| i <= k < i + n ==> #[trigger] b[k] == 0x22u8,
    decreases n,
{
    reveal_with_fuel(quote_run, 6);
}

/// Where a line ends at or after `i`: the first line break, or the end.
pub open spec fn line_stop(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if i >= b.len() || i < 0 {
        b.len() as int
    } else if line_break(b[i]) {
        i
    } else {
        line_stop(b, i + 1)
    }
}

/// `line_stop` is at or after `i`, inside the source, and no line break comes
/// before it.
proof fn lemma_line_end(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= line_stop(b, i) <= b.len(),
        line_stop(b, i) < b.len() ==> line_break(b[line_stop(b, i)]),
        forall|k: int| i <= k < line_stop(b, i) ==> !line_break(#[trigger] b[k]),
    decreases b.len() - i,
{
    if i < b.len() && !line_break(b[i]) {
        lemma_line_end(b, i + 1);
    }
}

/// A run of `m` quotes from `x` (no quote after it) counts `min(n, m)`.
proof fn lemma_run_len(b: Seq<u8>, x: int, m: int, n: nat)
    requires
        0 <= x,
        0 <= m,
        x + m <= b.len(),
        forall|k: int| x <= k < x + m ==> #[trigger] b[k] == 0x22u8,
        x + m == b.len() || b[x + m] != 0x22u8,
    ensures
        quote_run(b, x, n) == if (n as int) < m {
            n as int
        } else {
            m
        },
    decreases n,
{
    if n > 0 && m > 0 {
        lemma_run_len(b, x + 1, m - 1, (n - 1) as nat);
    }
}

/// A run counted short of `n` stops at the end or a byte that is no quote.
proof fn lemma_run_stop(b: Seq<u8>, x: int, n: nat)
    requires
        0 <= x,
        quote_run(b, x, n) < n,
    ensures
        x + quote_run(b, x, n) >= b.len() || b[x + quote_run(b, x, n)] != 0x22u8,
    decreases n,
{
    if x < b.len() && b[x] == 0x22u8 {
        lemma_run_stop(b, x + 1, (n - 1) as nat);
    }
}

/// A run of quotes from `i` that stops at `i + run` (fewer than five) is
/// `i + run - j` quotes long from every `j` inside it.
proof fn lemma_run_from(b: Seq<u8>, i: int, run: int, j: int)
    requires
        0 <= i <= j <= i + run,
        i <= b.len(),
        0 <= run < 5,
        quote_run(b, i, 5) == run,
    ensures
        quote_run(b, j, 5) == i + run - j,
        i + run <= b.len(),
        forall|k: int| j <= k < i + run ==> #[trigger] b[k] == 0x22u8,
        i + run == b.len() || b[i + run] != 0x22u8,
{
    lemma_run_quotes(b, i, run);
    lemma_run_stop(b, i, 5);
    lemma_run_in(b, i, 5);
    lemma_run_len(b, j, i + run - j, 5);
}

/// A run counted from `i` lies inside the source.
proof fn lemma_run_in(b: Seq<u8>, i: int, n: nat)
    requires
        0 <= i,
    ensures
        quote_run(b, i, n) > 0 ==> i + quote_run(b, i, n) <= b.len(),
    decreases n,
{
    if n > 0 && i < b.len() && b[i] == 0x22u8 {
        lemma_run_in(b, i + 1, (n - 1) as nat);
    }
}

/// A `"""` scan that finds no close from `i` finds none from any `j` between
/// `i` and the end of its line: it reads every run of quotes on the line from
/// its first quote, but the one `i` is inside, and a run read from inside is
/// shorter.
proof fn lemma_triple_none_from(b: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= line_stop(b, i),
        triple_ref(b, i) is None,
    ensures
        triple_ref(b, j) is None,
    decreases b.len() - i,
{
    if i < b.len() && !line_break(b[i]) && j > i {
        if b[i] == 0x22u8 {
            let run = quote_run(b, i, 5) as int;
            reveal_with_fuel(quote_run, 6);
            assert(run < 3);
            if i + run >= b.len() || line_break(b[i + run]) {
                // The line ends right after the run.
                lemma_line_end(b, i);
                lemma_run_quotes(b, i, run);
                assert(line_stop(b, i) == i + run) by {
                    lemma_line_end_at(b, i, i + run);
                }
                if j < i + run {
                    lemma_run_from(b, i, run, j);
                }
            } else {
                assert(b[i + run] != 0x22u8);
                lemma_run_quotes(b, i, run);
                lemma_line_end_skip(b, i, i + run + 1);
                if j < i + run {
                    lemma_run_from(b, i, run, j);
                    assert(quote_run(b, j, 5) == i + run - j);
                    assert(triple_ref(b, j) == triple_ref(b, i + run + 1));
                } else if j == i + run {
                    assert(triple_ref(b, j) == triple_ref(b, j + 1));
                } else {
                    lemma_triple_none_from(b, i + run + 1, j);
                }
            }
        } else {
            lemma_line_end_skip(b, i, i + 1);
            lemma_triple_none_from(b, i + 1, j);
        }
    }
}

/// The line from `i` ends where the line from a later `k` on it ends, when no
/// line break comes between.
proof fn lemma_line_end_skip(b: Seq<u8>, i: int, k: int)
    requires
        0 <= i <= k <= b.len(),
        forall|m: int| i <= m < k ==> !line_break(#[trigger] b[m]),
    ensures
        line_stop(b, i) == line_stop(b, k),
    decreases k - i,
{
    if i < k {
        lemma_line_end_skip(b, i + 1, k);
    }
}

/// The line from `i` ends at `e` when `e` is the end or a line break and none
/// comes before it.
proof fn lemma_line_end_at(b: Seq<u8>, i: int, e: int)
    requires
        0 <= i <= e <= b.len(),
        e == b.len() || line_break(b[e]),
        forall|m: int| i <= m < e ==> !line_break(#[trigger] b[m]),
    ensures
        line_stop(b, i) == e,
    decreases e - i,
{
    if i < e {
        lemma_line_end_at(b, i + 1, e);
    }
}

/// What the memo of the `"""` scans says of the source: from each `"""` in
/// `lo..hi` the scan finds no close (`triple_fails`), `hi` being the end of the
/// line a failed scan read. The ghosts count the bytes the scans read
/// (`reads`), where the reading has got to (`front`), and `gate`, a byte that
/// is no quote just before `front`: where the last scan stopped reading.
#[derive(Clone, Copy)]
struct Triple {
    lo: usize,
    hi: usize,
    reads: Ghost<int>,
    front: Ghost<int>,
    gate: Ghost<int>,
}

/// No `"""` scan from a `"""` in `lo..hi` closes.
#[verifier::opaque]
spec fn triple_fails(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi && #[trigger] triple_at(b, k) ==> triple_ref(b, k + 3) is None
}

/// What the memo says of the source is true, and its counts are in step, with
/// `last` the `"` memo's last token end: the bytes read are at most where the
/// reading has got to, which is inside the source and either no further than
/// `last`, or one past the `gate`, which no scan not skipped starts at or before.
spec fn triple_ok(t: Triple, b: Seq<u8>, last: int) -> bool {
    &&& t.lo <= t.hi <= b.len()
    &&& triple_fails(b, t.lo as int, t.hi as int)
    &&& 0 <= t.reads@ <= t.front@ <= b.len()
    &&& t.front@ <= last || {
        &&& t.front@ <= t.gate@ + 1
        &&& 0 <= t.gate@ <= b.len()
        &&& t.gate@ == b.len() || b[t.gate@] != 0x22u8
        &&& last >= t.gate@ || (t.lo <= last && t.hi == t.gate@)
    }
}

/// A scan not skipped starts at or past what the last one read.
proof fn triple_not_skipped(t: Triple, b: Seq<u8>, start: int, last: int)
    requires
        triple_ok(t, b, last),
        last <= start < b.len(),
        b[start] == 0x22u8,
        !(t.lo <= start < t.hi),
    ensures
        t.front@ <= start,
{
}

/// The memo stays true as the last token's end moves on.
proof fn lemma_triple_ok_last(t: Triple, b: Seq<u8>, last: int, later: int)
    requires
        triple_ok(t, b, last),
        last <= later,
    ensures
        triple_ok(t, b, later),
{
}

impl Triple {
    /// The memo that says nothing.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>, last: int| 0 <= last ==> #[trigger] triple_ok(r, b, last),
    {
        let r = Triple { lo: 0, hi: 0, reads: Ghost(0), front: Ghost(0), gate: Ghost(0) };
        proof {
            assert forall|b: Seq<u8>, last: int| 0 <= last implies #[trigger] triple_ok(r, b, last) by {
                reveal(triple_fails);
            }
        }
        r
    }
}

/// The bytes the `"""` scan from the `"""` at `start` reads, from `start`:
/// to the end of its run of closing quotes and the byte after it when that is
/// no quote (the run is counted to five), or to its line break.
pub open spec fn triple_read(b: Seq<u8>, start: int) -> int {
    match triple_ref(b, start + 3) {
        Some(e) => if e < b.len() && b[e] != 0x22u8 {
            e + 1 - start
        } else {
            e - start
        },
        None => if line_stop(b, start + 3) < b.len() {
            line_stop(b, start + 3) + 1 - start
        } else {
            b.len() - start
        },
    }
}

/// What the memo of one quote's scans says of the source: from each start in
/// `lo..hi` the scan fails (`fails`), where a failed scan stopped (`hi`).
/// The ghosts count the bytes the scans read (`reads`), where the reading has
/// got to (`front`) and where the last token ended (`last`).
#[derive(Clone, Copy)]
struct Skip {
    lo: usize,
    hi: usize,
    reads: Ghost<int>,
    front: Ghost<int>,
    last: Ghost<int>,
}

/// No scan from a `quote` in `lo..hi` closes.
#[verifier::opaque]
spec fn fails(b: Seq<u8>, quote: u8, lo: int, hi: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == quote ==> quoted_ref(b, quote, k + 1) is Err
}

/// What the memo says of the source is true, and its counts are in step:
/// every scan from a start in `lo..hi` fails; the memo lies inside the
/// source, `hi` being the offset of a failed scan, which is no `quote`; the
/// bytes read are at most where the reading has got to, which is inside the
/// source and no further than the last token's end, or one past `hi`.
spec fn memo_ok(m: Skip, b: Seq<u8>, quote: u8) -> bool {
    &&& m.lo <= m.hi <= b.len()
    &&& fails(b, quote, m.lo as int, m.hi as int)
    &&& m.lo <= m.last@ <= b.len()
    &&& 0 <= m.reads@ <= m.front@ <= b.len()
    &&& m.front@ <= m.last@ || m.front@ <= m.hi + 1
    &&& m.lo < m.hi ==> m.hi == b.len() || b[m.hi as int] != quote
    &&& m.lo == m.hi ==> m.front@ <= m.last@
}

impl Skip {
    /// The memo that says nothing: true of every source.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>, q: u8| #[trigger] memo_ok(r, b, q),
            r.last@ == 0,
    {
        let r = Skip { lo: 0, hi: 0, reads: Ghost(0), front: Ghost(0), last: Ghost(0) };
        proof {
            assert forall|b: Seq<u8>, q: u8| #[trigger] memo_ok(r, b, q) by {
                reveal(fails);
            }
        }
        r
    }
}

/// The work of one memo of the string scans: the bytes its scans read and where they got to.
spec fn skip_work(m: Skip) -> Work {
    Work { reads: m.reads@, front: m.front@ }
}

/// The work of the `"` scans' memos together: the `"` memo and the `"""` memo.
spec fn pair_work(m: Skip, t: Triple) -> Work {
    Work { reads: m.reads@ + t.reads@, front: m.front@ + t.front@ }
}

/// A scan not skipped starts past what the last scan read: either that was no
/// further than the last token's end, or it stopped at `hi`, which is not the
/// quote at `start`.
proof fn lemma_not_skipped(m: Skip, b: Seq<u8>, quote: u8, start: int)
    requires
        memo_ok(m, b, quote),
        0 <= start < b.len(),
        b[start] == quote,
        m.last@ <= start,
        !(m.lo <= start < m.hi),
    ensures
        m.front@ <= start,
{
    if !(m.front@ <= m.last@) {
        assert(m.lo < m.hi);
        assert(start >= m.hi);
        assert(start != m.hi);
    }
}

/// A scan that fails from after the quote at `start`, at `f`, fails from
/// every quote in `start..f`.
proof fn lemma_fails_record(b: Seq<u8>, quote: u8, start: int, f: int)
    requires
        0 <= start,
        quote != 0x5Cu8,
        !line_break(quote),
        quoted_ref(b, quote, start + 1) == Result::<int, int>::Err(f),
    ensures
        fails(b, quote, start, f),
{
    lemma_fails_from(b, quote, start + 1, f);
    reveal(fails);
    assert forall|k: int| start <= k < f && k < b.len() && #[trigger] b[k] == quote implies quoted_ref(
        b,
        quote,
        k + 1,
    ) is Err by {
        if k != start {
            assert(start + 1 <= k);
        }
    }
}

/// The bytes the scan of the `quote` string at `start` reads, from `start`:
/// none when the memo skips it, else to its closing quote, or to where it
/// failed, that byte included.
spec fn quote_read(m: Skip, b: Seq<u8>, quote: u8, start: int) -> int {
    if m.lo <= start < m.hi {
        0
    } else {
        match quoted_ref(b, quote, start + 1) {
            Ok(e) => e - start,
            Err(f) => if f < b.len() {
                f + 1 - start
            } else {
                b.len() - start
            },
        }
    }
}

/// The scan of the `quote` string at `start` of `s` (`quote` is `"` or
/// `'`): the index after its closing quote, or none. It is `quoted_ref` from
/// after the quote whatever the memo says of the source, and the memo stays
/// true: a scan that fails records where, so a later start before it is not
/// scanned again, each byte being read once (the bytes read, `reads`, never
/// pass `front`, which stays inside the source). logos calls it at
/// increasing starts (`last`), which the callback cannot state: it is
/// trusted (docs/internal/proofs.md). The end is after a quote, which is
/// ASCII, so a char boundary.
fn quote_end(s: &str, start: usize, quote: u8, memo: &mut Skip) -> (r: Option<usize>)
    requires
        memo_ok(*old(memo), s.spec_bytes(), quote),
        quote == 0x22u8 || quote == 0x27u8,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == quote,
        old(memo).last@ <= start,
    ensures
        memo_ok(*final(memo), s.spec_bytes(), quote),
        opt(r) == match quoted_ref(s.spec_bytes(), quote, start as int + 1) {
            Ok(e) => Some(e),
            Err(_) => None,
        },
        r matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).last@ == match r {
            Some(e) => e as int,
            None => start as int + 1,
        },
        final(memo).reads@ == old(memo).reads@ + quote_read(
            *old(memo),
            s.spec_bytes(),
            quote,
            start as int,
        ),
        paid(
            0,
            skip_work(*old(memo)),
            skip_work(*final(memo)),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
{
    let b = s.as_bytes();
    let len = b.len();
    if start >= len {
        // Not reached (`start` is a quote of `s`): a scan past the end finds none.
        return None;
    }
    if memo.lo <= start && start < memo.hi {
        proof {
            reveal(fails);
        }
        memo.last = Ghost(start as int + 1);
        return None;
    }
    proof {
        lemma_not_skipped(*memo, b@, quote, start as int);
        lemma_quoted(b@, quote, start as int + 1);
    }
    match quoted_body(b, start + 1, quote) {
        Ok(end) => {
            proof {
                encode_utf8_valid_utf8(s@);
                assert(b@[end - 1] == quote);
                lemma_ascii_char(b@, end as int - 1);
            }
            scans::count_reads(end - start);
            memo.reads = Ghost(memo.reads@ + (end - start) as int);
            memo.front = Ghost(end as int);
            memo.last = Ghost(end as int);
            Some(end)
        },
        Err(failed) => {
            proof {
                lemma_fails_record(b@, quote, start as int, failed as int);
            }
            let ghost read: int = if failed < b@.len() {
                failed + 1
            } else {
                b@.len() as int
            };
            scans::count_reads((if failed < len { failed + 1 } else { len }) - start);
            memo.reads = Ghost(memo.reads@ + (read - start));
            memo.front = Ghost(read);
            memo.last = Ghost(start as int + 1);
            memo.lo = start;
            memo.hi = failed;
            None
        },
    }
}

/// The scan of a `"` token at `start` of `s`: `double_ref`; the `"""` string
/// first, then `quote_end`. A `"""` scan that finds no close records the line
/// it read, so a later `"""` on it is not scanned again (`triple_fails`), and
/// its reads (`reads`, `triple_read`) never pass `front`, which stays inside
/// the source.
fn double_end(s: &str, start: usize, memo: &mut Skip, triple: &mut Triple) -> (r: Option<usize>)
    requires
        memo_ok(*old(memo), s.spec_bytes(), 0x22u8),
        triple_ok(*old(triple), s.spec_bytes(), old(memo).last@),
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x22u8,
        old(memo).last@ <= start,
    ensures
        memo_ok(*final(memo), s.spec_bytes(), 0x22u8),
        triple_ok(*final(triple), s.spec_bytes(), final(memo).last@),
        opt(r) == double_ref(s.spec_bytes(), start as int),
        r matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(triple).reads@ == old(triple).reads@ + if triple_at(s.spec_bytes(), start as int)
            && !(old(triple).lo <= start < old(triple).hi) {
            triple_read(s.spec_bytes(), start as int)
        } else {
            0
        },
        final(memo).reads@ == old(memo).reads@ + if triple_at(s.spec_bytes(), start as int)
            && triple_ref(s.spec_bytes(), start + 3) is Some {
            0
        } else {
            quote_read(*old(memo), s.spec_bytes(), 0x22u8, start as int)
        },
        final(memo).last@ == match r {
            Some(e) => e as int,
            None => start as int + 1,
        },
        paid(
            0,
            pair_work(*old(memo), *old(triple)),
            pair_work(*final(memo), *final(triple)),
            start as int,
            match r {
                Some(e) => e as int,
                None => start as int + 1,
            },
        ),
{
    let b = s.as_bytes();
    let len = b.len();
    let ghost bs = b@;
    if len - start > 2 && b[start + 1] == b'"' && b[start + 2] == b'"' {
        proof {
            reveal(triple_fails);
        }
        if !(triple.lo <= start && start < triple.hi) {
            proof {
                triple_not_skipped(*triple, bs, start as int, memo.last@);
            }
            match triple_body(b, start + 3) {
                Ok(end) => {
                    proof {
                        encode_utf8_valid_utf8(s@);
                        lemma_ascii_char(bs, end as int - 1);
                    }
                    let ghost stop: int = if end < len && bs[end as int] != 0x22u8 {
                        end + 1
                    } else {
                        end as int
                    };
                    scans::count_reads((if end < len && b[end] != b'"' { end + 1 } else { end }) - start);
                    triple.reads = Ghost(triple.reads@ + (stop - start));
                    triple.front = Ghost(stop);
                    triple.gate = Ghost(end as int);
                    memo.last = Ghost(end as int);
                    return Some(end);
                },
                Err(line) => {
                    proof {
                        lemma_line_end(bs, start + 3);
                        reveal(triple_fails);
                        assert forall|k: int|
                            start <= k < line && #[trigger] triple_at(bs, k) implies triple_ref(
                            bs,
                            k + 3,
                        ) is None by {
                            assert(!line_break(bs[k + 1]) && !line_break(bs[k + 2]));
                            if k + 3 > line {
                                assert(line == k + 1 || line == k + 2);
                            }
                            lemma_triple_none_from(bs, start + 3, k + 3);
                        }
                    }
                    let ghost stop: int = if line < len {
                        line + 1
                    } else {
                        line as int
                    };
                    scans::count_reads((if line < len { line + 1 } else { line }) - start);
                    triple.reads = Ghost(triple.reads@ + (stop - start));
                    triple.front = Ghost(stop);
                    triple.gate = Ghost(line as int);
                    triple.lo = start;
                    triple.hi = line;
                },
            }
        }
    }
    let ghost before = *memo;
    let r = quote_end(s, start, b'"', memo);
    proof {
        if triple_ok(*triple, bs, before.last@) {
            lemma_triple_ok_last(*triple, bs, before.last@, memo.last@);
        } else {
            // A `"""` scan just failed from `start`: the token ends past it.
            assert(memo.last@ >= start + 1);
        }
    }
    r
}

} // verus!

/// `?"` and `?'` open a raw string (a backslash is a character, `\"` too); a lone `?` is the
/// optional-field marker. The string ends at the first quote not after a backslash, else at
/// the last quote of the line (a `\"` may close it too). The scan is [`scans::question_end`].
fn question(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    match scans::question_end(lex.source(), start, &mut lex.extras) {
        Some(end) => {
            extend(lex, end);
            K::STRING_TOKEN
        }
        None => K::QUESTION,
    }
}

/// A name in backticks: a doubled backtick is one inside. Of a run of backticks, an odd run
/// ends the name at its end, and an even one is all content, unless nothing closes later, when
/// the name ends one backtick before the run's end. The scan is [`scans::quoted_name_end`].
fn quoted_name(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    match scans::quoted_name_end(lex.source(), start, &mut lex.extras) {
        Some(end) => {
            extend(lex, end);
            K::QUOTED_IDENT_TOKEN
        }
        None => K::ERROR_TOKEN,
    }
}

// ---- Indexes and comments ------------------------------------------------------------------

/// `[` (`\s*[0-9]+`)+ `\s*]` is an index token; else the bracket opens an event. The scan is
/// [`scans::bracket_end`].
fn bracket(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    match scans::bracket_end(lex.source(), start, &mut lex.extras) {
        Some(end) => {
            extend(lex, end);
            K::INDEX_TOKEN
        }
        None => K::L_BRACK,
    }
}

/// `//` to the end of the line, `/* ... */` as Elasticsearch ends it, or the division. Without
/// an inner `/*` the first `*/` ends a block comment. Otherwise where Elasticsearch ends it;
/// where it reads no comment at all, the first `*/` (the grammar's reading, which the
/// analysis reports). The scan is [`scans::slash_end`].
fn slash(lex: &mut Lexer<'_, Token>) -> K {
    let start = lex.span().start;
    let (end, kind) = scans::slash_end(lex.source(), start, &mut lex.extras);
    match kind {
        scans::SLASH_LINE => {
            extend(lex, end);
            K::LINE_COMMENT
        }
        scans::SLASH_BLOCK => {
            extend(lex, end);
            K::BLOCK_COMMENT
        }
        _ => K::SLASH,
    }
}

verus! {

/// Whether `bytes` holds a `*/` at `j`.
pub open spec fn closes_at(bytes: Seq<u8>, j: int) -> bool {
    0 <= j && j + 1 < bytes.len() && bytes[j] == 42u8 && bytes[j + 1] == 47u8
}

/// The end of the first `*/` at or after `from`, counting the bytes read in `rd`: up to the
/// end of the `*/`, or up to the end of the source when there is none.
fn find_block_end(bytes: &[u8], from: usize, rd: &mut Ghost<int>) -> (r: Option<usize>)
    requires
        from <= bytes@.len(),
    ensures
        match r {
            Some(e) => from + 2 <= e <= bytes@.len() && closes_at(bytes@, e - 2) && forall|j: int|
                from <= j < e - 2 ==> !#[trigger] closes_at(bytes@, j),
            None => forall|j: int| from <= j ==> !#[trigger] closes_at(bytes@, j),
        },
        old(rd)@ <= final(rd)@,
        match r {
            Some(e) => final(rd)@ <= old(rd)@ + (e - from),
            None => final(rd)@ <= old(rd)@ + (bytes@.len() - from),
        },
{
    let len = bytes.len();
    let mut i = from;
    while i < len && len - i >= 2
        invariant
            len == bytes@.len(),
            from <= i,
            rd@ == old(rd)@,
            forall|j: int| from <= j < i ==> !#[trigger] closes_at(bytes@, j),
        decreases bytes@.len() - i,
    {
        if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            scans::count_reads(i + 2 - from);
            *rd = Ghost(rd@ + (i + 2 - from));
            return Some(i + 2);
        }
        i += 1;
    }
    scans::count_reads(len - from);
    *rd = Ghost(rd@ + (len - from));
    None
}

/// A path's phase: plain text, or half of a two-character delimiter seen.
const NORMAL: u8 = 0;

/// A `*` seen: a `/` next closes the innermost level.
const STAR: u8 = 1;

/// A `/` seen: a `*` next opens a nested level.
const SLASH: u8 = 2;

/// More open paths than this and the comment is left to the grammar.
const MAX_STATES: usize = 96;

/// Where Elasticsearch's lexer ends the block comment that opens at `start`.
///
/// The rule is `'/*' (BRACKETED_COMMENT | .)*? '*/'`: an inner `/*` may open a nested comment or
/// be plain text, and an inner `*/` closes the innermost level. ANTLR explores the
/// alternatives in order (close, nest, any character), drops lower-priority paths once one
/// path finishes the token, and keeps the longest finish. This simulates that, one character
/// at a time, over `(depth, phase)` states. `None` means no comment is lexed. A comment with
/// too many open paths, or one that runs the `fuel` of the whole source out (the work is a
/// state per character: a source of many openers would otherwise rescan the rest of itself for
/// each), is left to the grammar (the first `*/`).
///
/// The second value says whether the end is Elasticsearch's: `false` when the fuel ran out, a
/// path's depth reached `u32::MAX` or the paths passed `MAX_STATES`, and the end is then the
/// first `*/`'s.
///
/// Proved (#2667): `Some(e)` ends on a `*/` after the opener, and `None` means no `*/` follows
/// it at all (the plain reading, which closes at the first one, is never dropped); when the
/// second value is `true`, the end is `opentide_spec::comment_end`'s, ANTLR's reading with no bound on the
/// depth, the paths or the work; each character costs the fuel its states take, the fuel
/// never grows, and the work (a state stepped over a character) is at most the fuel spent
/// (`comment_scan`).
pub fn es_comment_end(bytes: &[u8], start: usize, fuel: &mut usize) -> (r: (Option<usize>, bool))
    requires
        start + 2 <= bytes@.len(),
    ensures
        match r.0 {
            Some(e) => start + 4 <= e <= bytes@.len() && closes_at(bytes@, e - 2),
            None => forall|j: int| start + 2 <= j ==> !#[trigger] closes_at(bytes@, j),
        },
        r.1 ==> comment_end(bytes@, start as int) == ends(r.0),
        *final(fuel) <= *old(fuel),
{
    let mut steps: Ghost<nat> = Ghost(0);
    let mut rd: Ghost<int> = Ghost(0);
    comment_scan(bytes, start, fuel, &mut steps, &mut rd)
}

/// What [`fallback_end`] reads: up to the end of the `*/` it finds, or the end of the source.
spec fn fb_bound(n: int, start: int, found: Option<usize>) -> int {
    match found {
        Some(e) => e - (start + 2),
        None => n - (start + 2),
    }
}

/// The grammar's reading of a comment: the first `*/`, which is not Elasticsearch's end, so
/// the second value is `false`. The bytes read are counted in `rd`.
fn fallback_end(bytes: &[u8], start: usize, rd: &mut Ghost<int>) -> (r: (Option<usize>, bool))
    requires
        start + 2 <= bytes@.len(),
    ensures
        r.1 == false,
        match r.0 {
            Some(e) => start + 4 <= e <= bytes@.len() && closes_at(bytes@, e - 2),
            None => forall|j: int| start + 2 <= j ==> !#[trigger] closes_at(bytes@, j),
        },
        old(rd)@ <= final(rd)@ <= old(rd)@ + fb_bound(bytes@.len() as int, start as int, r.0),
{
    let _len = bytes.len();
    (find_block_end(bytes, start + 2, rd), false)
}

/// [`es_comment_end`] with its work counted in `steps`: one per state stepped over one
/// character. Each step spends a unit of the fuel, so the steps taken are at most the fuel
/// spent (#2667): one call never works past the fuel it is given, and a source's calls share
/// one fuel. A character read is at least one step (a state is always left while the scan
/// goes on).
#[expect(
    clippy::too_many_lines,
    clippy::vec_init_then_push,
    reason = "the loop invariants are the proof (#2667); Verus reads `vec![x]` only as clones of `x`"
)]
fn comment_scan(
    bytes: &[u8],
    start: usize,
    fuel: &mut usize,
    steps: &mut Ghost<nat>,
    rd: &mut Ghost<int>,
) -> (r: (Option<usize>, bool))
    requires
        start + 2 <= bytes@.len(),
    ensures
        match r.0 {
            Some(e) => start + 4 <= e <= bytes@.len() && closes_at(bytes@, e - 2),
            None => forall|j: int| start + 2 <= j ==> !#[trigger] closes_at(bytes@, j),
        },
        r.1 ==> comment_end(bytes@, start as int) == ends(r.0),
        final(steps)@ + *final(fuel) <= old(steps)@ + *old(fuel),
        *final(fuel) <= *old(fuel),
        // The bytes read (`rd`): a character for each fuel spent, one more, and where the
        // simulation was given up, the search for the first `*/`.
        old(rd)@ <= final(rd)@,
        final(rd)@ <= old(rd)@ + (*old(fuel) - *final(fuel)) + 1 + (if r.1 {
            0int
        } else {
            fb_bound(bytes@.len() as int, start as int, r.0)
        }),
{
    // The fuel spent: one unit per state per character.
    let ghost mut spent: nat = 0;
    let ghost rd0 = rd@;
    let mut states: Vec<(u32, u8)> = Vec::new();
    states.push((1, NORMAL));
    let mut best: Option<usize> = None;
    let len = bytes.len();
    let mut pos = start + 2;
    proof {
        assert(states@[0] == (1u32, NORMAL));
        assert(readings(states@) =~= seq![(1int, 0u8)]);
    }
    while !states.is_empty() && pos < len
        invariant
            len == bytes@.len(),
            start + 2 <= pos <= bytes@.len(),
            states@.len() <= MAX_STATES,
            spent + *fuel == *old(fuel),
            rd0 == old(rd)@,
            rd@ == rd0 + (pos - (start + 2)),
            pos - (start + 2) <= spent,
            steps@ <= old(steps)@ + spent,
            states_hold(states@, bytes@, start, pos),
            best_holds(best, states@, bytes@, start, pos),
            comment_end(bytes@, start as int) == comment_run(
                bytes@,
                pos as int,
                readings(states@),
                ends(best),
            ),
        decreases bytes@.len() - pos,
    {
        let c = bytes[pos];
        scans::count_reads(1);
        *rd = Ghost(rd@ + 1);
        let Some(left) = fuel.checked_sub(states.len()) else {
            proof {
                spent = (spent + *fuel) as nat;
            }
            *fuel = 0;
            proof {
                assert(rd0 <= rd@);
            }
            return fallback_end(bytes, start, rd);
        };
        proof {
            spent = spent + states@.len();
        }
        *fuel = left;
        let ghost before = best;
        let mut next: Vec<(u32, u8)> = Vec::with_capacity(states.len() + 2);
        let mut closed = false;
        let mut k = 0;
        let ghost base = steps@;
        proof {
            assert(readings(next@) =~= Seq::<CommentReading>::empty());
        }
        while !closed && k < states.len()
            invariant
                0 <= k <= states@.len(),
                states@.len() <= MAX_STATES,
                spent + *fuel == *old(fuel),
                rd0 == old(rd)@,
                rd@ == rd0 + (pos - (start + 2)) + 1,
                pos - (start + 2) <= spent,
                base + states@.len() <= old(steps)@ + spent,
                // One step per state stepped over this character.
                steps@ <= base + k + if closed {
                    1int
                } else {
                    0int
                },
                closed ==> k < states@.len(),
                len == bytes@.len(),
                start + 2 <= pos < bytes@.len(),
                c == bytes@[pos as int],
                states_hold(states@, bytes@, start, pos),
                best_holds(before, states@, bytes@, start, pos),
                forall|m: int|
                    0 <= m < next@.len() ==> 1 <= (#[trigger] next@[m]).0 && (next@[m].1 == STAR
                        ==> c == 42u8),
                closed ==> best == Some((pos + 1) as usize) && closes_at(bytes@, pos - 1) && pos
                    >= start + 3,
                !closed ==> best == before,
                // The plain reading, once read, goes on in `next`, and a `*/` would close it.
                !closed && before is None && states@.take(k as int).contains((1u32, NORMAL))
                    ==> next@.contains((1u32, NORMAL)) && (c == 42u8 ==> next@.contains(
                    (1u32, STAR),
                )),
                !closed ==> !(states@.take(k as int).contains((1u32, STAR)) && c == 47u8),
                // ANTLR's reading of this character, up to path `k`.
                !closed ==> comment_step(readings(states@), c, 0, Seq::empty()) == comment_step(
                    readings(states@),
                    c,
                    k as int,
                    readings(next@),
                ),
                closed ==> comment_step(readings(states@), c, 0, Seq::empty()) == (
                    readings(next@),
                    true,
                ),
            decreases states@.len() - k + if closed {
                0int
            } else {
                1int
            },
        {
            *steps = Ghost(steps@ + 1);
            let (depth, phase) = states[k];
            let ghost taken = states@.take(k as int);
            let ghost was = next@;
            proof {
                assert(states@.take(k + 1) =~= taken.push(states@[k as int]));
                assert(readings(states@)[k as int] == reading(states@[k as int]));
            }
            if phase == NORMAL {
                if c == b'*' {
                    push((depth, STAR), &mut next);
                    proof {
                        lemma_push_reading(was, (depth, STAR));
                    };
                }
                if c == b'/' {
                    push((depth, SLASH), &mut next);
                    proof {
                        lemma_push_reading(was, (depth, SLASH));
                    };
                }
                let ghost half = next@;
                push((depth, NORMAL), &mut next);
                proof {
                    lemma_push_reading(half, (depth, NORMAL));
                }
                k += 1;
            } else if phase == STAR && c == b'/' {
                if depth == 1 {
                    best = Some(pos + 1);
                    closed = true;
                } else {
                    push((depth - 1, NORMAL), &mut next);
                    proof {
                        lemma_push_reading(was, ((depth - 1) as u32, NORMAL));
                    }
                    k += 1;
                }
            } else {
                if phase == SLASH && c == b'*' {
                    if depth == u32::MAX {
                        // Deeper than a path can count: the grammar's reading.
                        proof {
                assert(rd0 <= rd@);
            }
            return fallback_end(bytes, start, rd);
                    }
                    push((depth + 1, NORMAL), &mut next);
                    proof {
                        lemma_push_reading(was, ((depth + 1) as u32, NORMAL));
                    };
                }
                k += 1;
            }
            proof {
                if !closed {
                    assert(states@.take(k as int) =~= taken.push(states@[k - 1]));
                    lemma_contains_push(taken, states@[k - 1], (1u32, NORMAL));
                    lemma_contains_push(taken, states@[k - 1], (1u32, STAR));
                }
            };
        }
        if next.len() > MAX_STATES {
            // Pathological input: the grammar's reading.
            proof {
                assert(rd0 <= rd@);
            }
            return fallback_end(bytes, start, rd);
        }
        proof {
            if !closed && before is None {
                assert(states@.take(states@.len() as int) =~= states@);
                if pos >= start + 3 && bytes@[pos - 1] == 42u8 {
                    assert(states@.contains((1u32, STAR)));
                }
                if pos >= start + 3 {
                    assert(!closes_at(bytes@, pos - 1));
                }
            }
        }
        states = next;
        pos += 1;
    }
    (best, true)
}

/// A path as `comment_step` reads it.
spec fn reading(state: (u32, u8)) -> CommentReading {
    (state.0 as int, state.1)
}

/// The paths as `comment_step` reads them.
spec fn readings(states: Seq<(u32, u8)>) -> Seq<CommentReading> {
    states.map_values(|state: (u32, u8)| reading(state))
}

/// An end as `opentide_spec::comment_end` reads it.
pub open spec fn ends(end: Option<usize>) -> Option<int> {
    match end {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// [`push`] is `push_reading` of the paths: a path's reading is the path.
proof fn lemma_push_reading(next: Seq<(u32, u8)>, state: (u32, u8))
    ensures
        readings(if next.contains(state) {
            next
        } else {
            next.push(state)
        }) == push_reading(readings(next), reading(state)),
{
    assert(readings(next.push(state)) =~= readings(next).push(reading(state)));
    if readings(next).contains(reading(state)) {
        let w = choose|w: int| 0 <= w < readings(next).len() && readings(next)[w] == reading(state);
        assert(next[w] == state);
    }
    if next.contains(state) {
        let w = choose|w: int| 0 <= w < next.len() && next[w] == state;
        assert(readings(next)[w] == reading(state));
    }
}

/// Every path is at least one level deep, and one that saw a `*` saw it in
/// the comment, just before `pos`.
spec fn states_hold(states: Seq<(u32, u8)>, bytes: Seq<u8>, start: usize, pos: usize) -> bool {
    forall|k: int|
        0 <= k < states.len() ==> 1 <= (#[trigger] states[k]).0 && (states[k].1 == STAR ==> pos
            >= start + 3 && bytes[pos - 1] == 42u8)
}

/// A recorded end is a `*/` after the opener; with none, the plain reading
/// is still open: no `*/` yet, and it holds a `*` just seen.
spec fn best_holds(
    best: Option<usize>,
    states: Seq<(u32, u8)>,
    bytes: Seq<u8>,
    start: usize,
    pos: usize,
) -> bool {
    match best {
        Some(e) => start + 4 <= e <= bytes.len() && closes_at(bytes, e - 2),
        None => {
            &&& states.contains((1u32, NORMAL))
            &&& (pos >= start + 3 && bytes[pos - 1] == 42u8) ==> states.contains((1u32, STAR))
            &&& forall|j: int| start + 2 <= j < pos - 1 ==> !#[trigger] closes_at(bytes, j)
        },
    }
}

/// `s` and `x` hold `y` when `s` does or `x` is `y`.
proof fn lemma_contains_push<T>(s: Seq<T>, x: T, y: T)
    ensures
        s.push(x).contains(y) == (s.contains(y) || x == y),
{
    if s.push(x).contains(y) {
        let w = choose|w: int| 0 <= w < s.push(x).len() && s.push(x)[w] == y;
        if w < s.len() {
            assert(s[w] == y);
        }
    }
    if s.contains(y) {
        let w = choose|w: int| 0 <= w < s.len() && s[w] == y;
        assert(s.push(x)[w] == y);
    }
    if x == y {
        assert(s.push(x)[s.len() as int] == y);
    }
}

/// Adds a state unless an earlier (higher-priority) path already holds it.
fn push(state: (u32, u8), next: &mut Vec<(u32, u8)>)
    ensures
        final(next)@ == if old(next)@.contains(state) {
            old(next)@
        } else {
            old(next)@.push(state)
        },
        final(next)@.contains(state),
        forall|x: (u32, u8)| old(next)@.contains(x) ==> #[trigger] final(next)@.contains(x),
{
    let mut i = 0;
    while i < next.len()
        invariant
            0 <= i <= next@.len(),
            next@ == old(next)@,
            forall|m: int| 0 <= m < i ==> #[trigger] next@[m] != state,
        decreases next@.len() - i,
    {
        if next[i].0 == state.0 && next[i].1 == state.1 {
            proof {
                assert(next@[i as int] == state);
            }
            return;
        }
        i += 1;
    }
    proof {
        assert(!next@.contains(state));
        assert forall|x: (u32, u8)| next@.contains(x) implies #[trigger] next@.push(state).contains(
            x,
        ) by {
            lemma_contains_push(next@, state, x);
        }
        lemma_contains_push(next@, state, state);
    }
    next.push(state);
}

} // verus!

// ---- The lexer -----------------------------------------------------------------------------

verus! {

// The logos token, opaque to the proofs: `lex` only names it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
struct ExToken(Token);

/// The kind of a token, or of logos's error. Claims nothing: the kind does
/// not move a lexeme's span.
#[verifier::external_body]
fn token_kind(token: Result<Token, ()>) -> rowan::SyntaxKind {
    match token {
        Ok(token) => token.kind().raw(),
        Err(()) => K::ERROR_TOKEN.raw(),
    }
}

/// Lexes `source`: every byte is in exactly one lexeme (`tiled`).
pub fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        opentide_parse::tiled(r@, source.spec_bytes()),
{
    opentide_parse::lex::<Token>(source, |token, _text| token_kind(token))
}

} // verus!
