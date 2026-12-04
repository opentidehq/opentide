//! The SPL lexer: logos token types driven by a small stage tracker.
//!
//! tree-sitter lexes by the tokens its parser state allows, so the same
//! text splits differently in different places: `a-b` is one field name in
//! `table a-b` and a subtraction in `eval x=a-b`; `foo(bar)` is a call in an
//! aggregate and a word then a group in a search. A logos lexer sees no
//! parser, so this one follows the *stage* instead: which command the
//! current pipeline stage is, and which parentheses are calls. Three token
//! types cover it: [`Search`] (the broad word run, classified by its text),
//! [`Expr`] (eval and where expressions, function arguments) and a raw scan
//! for the contents of `TERM(...)`, `CASE(...)` and `PREFIX(...)`.
//!
//! Every byte is in one lexeme (whitespace and comments are trivia), and a
//! character no token takes is an [`SyntaxKind::ERROR_TOKEN`] of one
//! character. Words are classified by their text only; which words are
//! keywords is the parser's business (`bump_as`).

use crate::syntax::SyntaxKind as K;
use logos::{Lexer, Logos};
use opentide_parse::{Lexeme, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{lemma_tiles_push, lexeme_span, tiled, tiles};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within, white_space_at,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
};

/// What a backtick starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tick {
    /// A comment between runs of three or more backticks.
    Comment,
    /// A macro: `` `name` `` or `` `name(args)` ``.
    Macro,
}

/// The length of the comment or macro at the start of `s`, which begins
/// with a backtick. A comment is three or more backticks, a body with no
/// run of three, and a closing run; a macro is a name (`[A-Za-z0-9_]+`),
/// optional arguments in parentheses that may hold anything but a backtick,
/// and a closing backtick.
fn scan_tick(s: &str) -> Option<(Tick, usize)> {
    let bytes = s.as_bytes();
    let run = bytes.iter().take_while(|&&b| b == b'`').count();
    if run >= 3 {
        let mut j = 3;
        while j + 3 <= bytes.len() {
            if &bytes[j..j + 3] == b"```" {
                let end = j + bytes[j..].iter().take_while(|&&b| b == b'`').count();
                return Some((Tick::Comment, end));
            }
            j += 1;
        }
        return None;
    }
    if run != 1 {
        return None;
    }
    let name = bytes[1..]
        .iter()
        .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
        .count();
    if name == 0 {
        return None;
    }
    let after = 1 + name;
    match bytes.get(after) {
        Some(b'`') => Some((Tick::Macro, after + 1)),
        Some(b'(') => {
            let close = bytes[after..].iter().position(|b| *b == b'`')? + after;
            (close > after + 1 && bytes[close - 1] == b')').then_some((Tick::Macro, close + 1))
        }
        _ => None,
    }
}

fn backtick<'s, T: Logos<'s, Source = str>>(lex: &mut Lexer<'s, T>) -> Option<Tick> {
    let start = lex.span().start;
    let (tick, len) = scan_tick(lex.source().get(start..)?)?;
    lex.bump(len - 1);
    Some(tick)
}

/// The dotted segments of a name (`a.b.c`): a callback, because logos'
/// generated code for a repeated group recurses once per repetition and
/// aborts the process on a long token.
fn ident_tail(lex: &mut Lexer<'_, Expr>) {
    loop {
        let rest = lex.remainder().as_bytes();
        if rest.first() != Some(&b'.') {
            return;
        }
        let segment = rest[1..]
            .iter()
            .take_while(|c| c.is_ascii_alphanumeric() || **c == b'_' || **c == b':')
            .count();
        if segment == 0 {
            return;
        }
        lex.bump(1 + segment);
    }
}

/// The length of the string at the start of `source[pos..]`, quoted with `"` or `'` (a backslash
/// escapes any character but a line break), or `None` when it is not closed. In a search a `'`
/// string that a word continues (`'ab'cd`) is that word, as the longest match was in the old
/// lexer. The scan is [`string_at`], proved (#2639): a scan that finds no closing quote records
/// where it stopped (per quote kind), so a source of unclosed quotes stays linear.
fn string_len(source: &str, pos: usize, in_search: bool, memo: &mut QuoteMemo) -> Option<usize> {
    if !matches!(source.as_bytes().get(pos), Some(b'"' | b'\'')) {
        return None;
    }
    let (end, read) = string_at(source, pos, in_search, memo);
    count_string_reads(read);
    end.map(|end| end - pos)
}

verus! {

// The memo of the string scan and the scan it saves are proved with Verus
// (#2639, `.agents/skills/verus/SKILL.md`), over the source's bytes:
// `string_at` is the reference scan `string_ref` for every memo `memo_ok`
// holds of, and leaves one; every end it returns is after an ASCII quote,
// inside the source and on a char boundary. The driver holds one memo per
// quote kind, starts it at `Skip::new()` and writes it through `string_at`
// alone, so it lexes as it would without the memo.

/// An end the scans return, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// Where the scan of a string from `i`, after its opening `quote`, ends: `Ok`
/// after the closing `quote`, a backslash taking the byte after it unless
/// that is a line feed or the end; `Err` with the offset the scan stopped at:
/// the end, or a backslash before a line feed or the end.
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
    } else if b[i] == quote {
        Ok(i + 1)
    } else {
        quoted_ref(b, quote, i + 1)
    }
}

/// Whether a word continues after a `'` string that ends at `e`: the next
/// character is not a space or one of `"()[]|=<>!,` and a backtick. A
/// character class of Unicode, which `word_continues` reads and the proof
/// does not model.
pub uninterp spec fn continues(b: Seq<u8>, e: int) -> bool;

/// The reference string scan at the quote at `at`, without a memo: the end of
/// the string, or none when it never closes or, in a search, a word continues
/// a `'` string.
pub open spec fn string_ref(b: Seq<u8>, quote: u8, in_search: bool, at: int) -> Option<int> {
    match quoted_ref(b, quote, at + 1) {
        Ok(e) => if quote == 0x27u8 && in_search && continues(b, e) {
            None
        } else {
            Some(e)
        },
        Err(_) => None,
    }
}

/// Whether a word continues after the string that ends at `end` of `s`.
/// Trusted: `str::chars` and `char::is_whitespace` are outside the proof
/// (docs/internal/proofs.md).
#[verifier::external_body]
fn word_continues(s: &str, end: usize) -> (r: bool)
    ensures
        r == continues(s.spec_bytes(), end as int),
{
    s.get(end..).and_then(|rest| rest.chars().next()).is_some_and(|c| {
        !c.is_whitespace() && !"\"()[]|=<>!,`".contains(c)
    })
}

/// A scan from `i` ends inside the source: after a `quote` it reads, or where
/// it stopped, which is not a quote's offset.
proof fn lemma_quoted(b: Seq<u8>, quote: u8, i: int)
    requires
        0 <= i <= b.len(),
        quote != 0x5Cu8,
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
        } else if b[i] != quote {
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
        } else if b[i] != quote {
            lemma_fails_from(b, quote, i + 1, f);
        }
    }
}

/// A scan from `from`: `quoted_ref`.
fn quoted_body(b: &[u8], from: usize, quote: u8) -> (r: Result<usize, usize>)
    requires
        from <= b@.len(),
        quote != 0x5Cu8,
    ensures
        match r {
            Ok(e) => quoted_ref(b@, quote, from as int) == Result::<int, int>::Ok(e as int),
            Err(f) => quoted_ref(b@, quote, from as int) == Result::<int, int>::Err(f as int),
        },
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
        } else if c == quote {
            return Ok(i + 1);
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// What the memo of one quote kind's scans says of the source: from each
/// start in `lo..hi` the scan fails (`fails`), where a failed scan stopped
/// (`hi`); from each start in `clo..chi` it closes at `cend` (`closes`), the
/// string a search's word continued, whose escaped quotes a word that stops
/// at a quote starts the next token at. The ghosts count the bytes the scans
/// read (`reads`), where the reading has got to (`front`), the continued
/// strings read (`conts`, each of which may be read again at its closing
/// quote) and where the last token can end (`last`).
#[derive(Clone, Copy)]
struct Skip {
    lo: usize,
    hi: usize,
    clo: usize,
    chi: usize,
    cend: usize,
    reads: Ghost<int>,
    front: Ghost<int>,
    conts: Ghost<int>,
    last: Ghost<int>,
}

/// Every scan from a `quote` in `lo..hi` closes at `end`.
#[verifier::opaque]
spec fn closes(b: Seq<u8>, quote: u8, lo: int, hi: int, end: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == quote ==> quoted_ref(b, quote, k + 1)
            == Result::<int, int>::Ok(end)
}

/// No scan from a `quote` in `lo..hi` closes.
#[verifier::opaque]
spec fn fails(b: Seq<u8>, quote: u8, lo: int, hi: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == quote ==> quoted_ref(b, quote, k + 1) is Err
}

/// What the memo says of the source is true, and its counts are in step:
/// every scan from a start in `lo..hi` fails, and every one from a start in
/// `clo..chi` closes at `cend`; the bytes read are at most where the reading
/// has got to and the continued strings read, both inside the source, and
/// where the reading has got to is no further than the last token's end, or
/// than where a scan not skipped can start next: past `hi`, a failed scan's
/// stop, which is no `quote`, or at `chi`, a continued string's closing quote.
spec fn memo_ok(m: Skip, b: Seq<u8>, quote: u8) -> bool {
    &&& m.lo <= m.hi <= b.len()
    &&& fails(b, quote, m.lo as int, m.hi as int)
    &&& m.clo <= m.chi <= b.len()
    &&& m.cend <= b.len()
    &&& closes(b, quote, m.clo as int, m.chi as int, m.cend as int)
    &&& m.lo <= m.last@ <= b.len()
    &&& m.clo <= m.last@
    &&& 0 <= m.conts@ <= m.front@ <= b.len()
    &&& 0 <= m.reads@ <= m.front@ + m.conts@
    &&& m.front@ <= m.last@ || (m.lo < m.hi && m.front@ <= m.hi + 1 && (m.hi == b.len()
        || b[m.hi as int] != quote)) || m.front@ <= m.chi
}

impl Skip {
    /// The memo that says nothing: true of every source.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>, q: u8| #[trigger] memo_ok(r, b, q),
    {
        let r = Skip {
            lo: 0,
            hi: 0,
            clo: 0,
            chi: 0,
            cend: 0,
            reads: Ghost(0),
            front: Ghost(0),
            conts: Ghost(0),
            last: Ghost(0),
        };
        proof {
            assert forall|b: Seq<u8>, q: u8| #[trigger] memo_ok(r, b, q) by {
                reveal(fails);
                reveal(closes);
            }
        }
        r
    }
}

/// A scan not skipped starts past what the last scan read: either that was no
/// further than the last token's end, or it stopped at `hi`, which is not the
/// quote at `start`, or at `chi`, before which every start is skipped.
proof fn lemma_not_skipped(m: Skip, b: Seq<u8>, quote: u8, start: int)
    requires
        memo_ok(m, b, quote),
        0 <= start < b.len(),
        b[start] == quote,
        m.last@ <= start,
        !(m.lo <= start < m.hi),
        !(m.clo <= start < m.chi),
    ensures
        m.front@ <= start,
{
}

/// A scan that closes from `i`, at `e`, closes at `e` from after every `quote`
/// at or after `i` and before its closing quote: it escaped that quote, and
/// goes on from the byte after it, as the scan from `i` did.
proof fn lemma_closes_from(b: Seq<u8>, quote: u8, i: int, e: int)
    requires
        0 <= i,
        quote != 0x5Cu8,
        quoted_ref(b, quote, i) == Result::<int, int>::Ok(e),
    ensures
        forall|k: int|
            i <= k < e - 1 && #[trigger] b[k] == quote ==> quoted_ref(b, quote, k + 1)
                == Result::<int, int>::Ok(e),
    decreases b.len() - i,
{
    if i < b.len() {
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
                lemma_closes_from(b, quote, i + 2, e);
                assert forall|k: int| i <= k < e - 1 && #[trigger] b[k] == quote implies quoted_ref(
                    b,
                    quote,
                    k + 1,
                ) == Result::<int, int>::Ok(e) by {
                    if k == i + 1 {
                        assert(quoted_ref(b, quote, i + 2) == quoted_ref(b, quote, k + 1));
                    }
                }
            }
        } else if b[i] != quote {
            lemma_closes_from(b, quote, i + 1, e);
        }
    }
}

/// A scan that closes from after the quote at `start`, at `e`, closes at `e`
/// from every quote in `start..e - 1`.
proof fn lemma_closes_record(b: Seq<u8>, quote: u8, start: int, e: int)
    requires
        0 <= start,
        quote != 0x5Cu8,
        quoted_ref(b, quote, start + 1) == Result::<int, int>::Ok(e),
    ensures
        closes(b, quote, start, e - 1, e),
{
    lemma_closes_from(b, quote, start + 1, e);
    reveal(closes);
    assert forall|k: int| start <= k < e - 1 && k < b.len() && #[trigger] b[k] == quote implies quoted_ref(
        b,
        quote,
        k + 1,
    ) == Result::<int, int>::Ok(e) by {
        if k != start {
            assert(start + 1 <= k);
        }
    }
}

/// A scan that fails from after the quote at `start`, at `f`, fails from
/// every quote in `start..f`.
proof fn lemma_fails_record(b: Seq<u8>, quote: u8, start: int, f: int)
    requires
        0 <= start,
        quote != 0x5Cu8,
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

/// The memos of a source's two kinds of quote, `"` and `'`.
#[derive(Clone, Copy)]
struct QuoteMemo {
    double: Skip,
    single: Skip,
}

impl QuoteMemo {
    /// The memos that say nothing.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>| #[trigger] memo_ok(r.double, b, 0x22u8),
            forall|b: Seq<u8>| #[trigger] memo_ok(r.single, b, 0x27u8),
    {
        QuoteMemo { double: Skip::new(), single: Skip::new() }
    }
}

/// The bytes the scan of the `quote` string at `start` reads, from `start`:
/// none when the memo knows the answer, else to its closing quote, or to
/// where it stopped, that byte included.
spec fn quote_read(m: Skip, b: Seq<u8>, quote: u8, start: int) -> int {
    if m.lo <= start < m.hi || m.clo <= start < m.chi {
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
/// `'`): the index after its closing quote, or none, and the bytes read. It
/// is `string_ref` whatever the memo says of the source, and the memo stays
/// true: a scan that fails records where, and a `'` string a search's word
/// continues records where it closes, so a later start before either is not
/// scanned again (the bytes read, `reads`, never pass `front` and the
/// continued strings, each read again at most at its closing quote, both
/// inside the source). The driver calls it at starts at or past `last` (the
/// token's end, or the next byte when the token is not the string), which it
/// cannot state: trusted (docs/internal/proofs.md). The end is after a quote,
/// which is ASCII, so a char boundary.
fn quote_end(s: &str, start: usize, quote: u8, in_search: bool, memo: &mut Skip) -> (r: (
    Option<usize>,
    usize,
))
    requires
        memo_ok(*old(memo), s.spec_bytes(), quote),
        quote == 0x22u8 || quote == 0x27u8,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == quote,
        old(memo).last@ <= start,
    ensures
        memo_ok(*final(memo), s.spec_bytes(), quote),
        opt(r.0) == string_ref(s.spec_bytes(), quote, in_search, start as int),
        r.0 matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).reads@ == old(memo).reads@ + quote_read(
            *old(memo),
            s.spec_bytes(),
            quote,
            start as int,
        ),
        r.1 == quote_read(*old(memo), s.spec_bytes(), quote, start as int),
        final(memo).last@ == match r.0 {
            Some(e) => e as int,
            None => start as int + 1,
        },
{
    let b = s.as_bytes();
    let len = b.len();
    if start >= len {
        // Not reached (`start` is a quote of `s`): a scan past the end finds none.
        return (None, 0);
    }
    if memo.lo <= start && start < memo.hi {
        proof {
            reveal(fails);
        }
        memo.last = Ghost(start as int + 1);
        return (None, 0);
    }
    if memo.clo <= start && start < memo.chi {
        // A continued string's escaped quote: the scan closes where that
        // string's did, and only what follows it decides.
        let end = memo.cend;
        proof {
            reveal(closes);
            lemma_quoted(b@, quote, start as int + 1);
            encode_utf8_valid_utf8(s@);
            lemma_ascii_char(b@, end as int - 1);
        }
        if quote == b'\'' && in_search && word_continues(s, end) {
            memo.last = Ghost(start as int + 1);
            return (None, 0);
        }
        memo.last = Ghost(end as int);
        return (Some(end), 0);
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
            memo.reads = Ghost(memo.reads@ + (end - start) as int);
            if quote == b'\'' && in_search && word_continues(s, end) {
                // A word goes on after it: the next token may start at an
                // escaped quote inside, whose scan closes here too.
                proof {
                    lemma_closes_record(b@, quote, start as int, end as int);
                }
                memo.front = Ghost(end as int - 1);
                memo.conts = Ghost(memo.conts@ + 1);
                memo.last = Ghost(start as int + 1);
                memo.clo = start;
                memo.chi = end - 1;
                memo.cend = end;
                return (None, end - start);
            }
            memo.front = Ghost(end as int);
            memo.last = Ghost(end as int);
            (Some(end), end - start)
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
            let read_n = if failed < len {
                failed + 1 - start
            } else {
                len - start
            };
            memo.reads = Ghost(memo.reads@ + (read - start));
            memo.front = Ghost(read);
            memo.last = Ghost(start as int + 1);
            memo.lo = start;
            memo.hi = failed;
            (None, read_n)
        },
    }
}

/// The scan of the string at the quote at `start` of `s`: `quote_end` with
/// the memo of the quote's kind.
fn string_at(s: &str, start: usize, in_search: bool, memo: &mut QuoteMemo) -> (r: (
    Option<usize>,
    usize,
))
    requires
        memo_ok(old(memo).double, s.spec_bytes(), 0x22u8),
        memo_ok(old(memo).single, s.spec_bytes(), 0x27u8),
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x22u8 || s.spec_bytes()[start as int] == 0x27u8,
        s.spec_bytes()[start as int] == 0x22u8 ==> old(memo).double.last@ <= start,
        s.spec_bytes()[start as int] == 0x27u8 ==> old(memo).single.last@ <= start,
    ensures
        memo_ok(final(memo).double, s.spec_bytes(), 0x22u8),
        memo_ok(final(memo).single, s.spec_bytes(), 0x27u8),
        opt(r.0) == string_ref(s.spec_bytes(), s.spec_bytes()[start as int], in_search, start as int),
        r.0 matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        s.spec_bytes()[start as int] == 0x22u8 ==> final(memo).single == old(memo).single
            && final(memo).double.reads@ == old(memo).double.reads@ + quote_read(
            old(memo).double,
            s.spec_bytes(),
            0x22u8,
            start as int,
        ) && r.1 == quote_read(old(memo).double, s.spec_bytes(), 0x22u8, start as int),
        s.spec_bytes()[start as int] == 0x27u8 ==> final(memo).double == old(memo).double
            && final(memo).single.reads@ == old(memo).single.reads@ + quote_read(
            old(memo).single,
            s.spec_bytes(),
            0x27u8,
            start as int,
        ) && r.1 == quote_read(old(memo).single, s.spec_bytes(), 0x27u8, start as int),
{
    let b = s.as_bytes();
    if b[start] == b'\'' {
        quote_end(s, start, b'\'', in_search, &mut memo.single)
    } else {
        quote_end(s, start, b'"', in_search, &mut memo.double)
    }
}

} // verus!

#[cfg(test)]
/// The string scan as it was before it was proved (#2639), kept as the tests' reference: the
/// length of the string at the start of `s`, quoted with `"` or `'`
/// (a backslash escapes any character but a line break), or `None` when it
/// is not closed. In a search a `'` string that a word continues
/// (`'ab'cd`) is that word, as the longest match was in the old lexer.
///
/// `s` starts at `pos` of the source. A scan that finds no closing quote
/// records where it stopped (`miss`, per quote: no quote from `.0` to before
/// `.1`): the scan went past every later quote of the same kind before that
/// offset as one a backslash escaped, and from the byte after it the scan
/// is that one's, so it fails at the same offset. It is not repeated, so a
/// source of unclosed quotes stays linear.
fn string_reference(
    s: &str,
    in_search: bool,
    miss: &mut [(usize, usize); 2],
    pos: usize,
) -> Option<usize> {
    let bytes = s.as_bytes();
    let quote = *bytes.first()?;
    if quote != b'"' && quote != b'\'' {
        return None;
    }
    let kind = usize::from(quote == b'\'');
    let (from, to) = miss[kind];
    if from <= pos && pos < to {
        return None;
    }
    let mut i = 1;
    let end = loop {
        match bytes.get(i) {
            None => {
                miss[kind] = (pos, pos + bytes.len());
                return None;
            }
            Some(b'\\') => match bytes.get(i + 1) {
                Some(&c) if c != b'\n' => i += 2,
                // A backslash that ends the text, or one before a line break,
                // ends this string where it stands.
                _ => {
                    miss[kind] = (pos, pos + i);
                    return None;
                }
            },
            Some(&c) if c == quote => break i + 1,
            Some(_) => i += 1,
        }
    };
    if quote == b'\'' && in_search {
        let next = s.get(end..)?.chars().next();
        if next.is_some_and(|c| !c.is_whitespace() && !"\"()[]|=<>!,`".contains(c)) {
            return None;
        }
    }
    Some(end)
}

/// The length of a call word (`now()`) at the start of `s`.
fn callword_len(s: &str) -> Option<usize> {
    let rest = s.trim_start_matches(|c: char| c.is_ascii_alphabetic() || c == '_');
    let name = s.len() - rest.len();
    (name > 0 && rest.starts_with("()")).then_some(name + 2)
}

/// The length of the identifier at the start of `s`: a name, then dotted
/// segments (`alert.attack`), as `grammar.js` spells `identifier`.
fn ident_len(s: &str) -> Option<usize> {
    let name = |b: &u8| b.is_ascii_alphanumeric() || *b == b'_' || *b == b':';
    let bytes = s.as_bytes();
    if !bytes
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
    {
        return None;
    }
    let mut i = bytes.iter().take_while(|b| name(b)).count();
    while bytes.get(i) == Some(&b'.') {
        let segment = bytes[i + 1..].iter().take_while(|b| name(b)).count();
        if segment == 0 {
            break;
        }
        i += 1 + segment;
    }
    Some(i)
}

/// The length of the `foreach` template at the start of `s`: name
/// characters and `<<FIELD>>` markers, at least one marker.
fn template_len(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let (mut i, mut seen) = (0, false);
    loop {
        if bytes[i..].starts_with(b"<<") {
            let name = bytes[i + 2..]
                .iter()
                .take_while(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || **c == b'_')
                .count();
            if name > 0 && bytes[i + 2 + name..].starts_with(b">>") {
                i += name + 4;
                seen = true;
                continue;
            }
            break;
        }
        match bytes.get(i) {
            Some(c) if c.is_ascii_alphanumeric() || *c == b'_' || *c == b'.' => i += 1,
            _ => break,
        }
    }
    seen.then_some(i)
}

/// The rest of a run of white space (a callback: logos' generated code for a
/// repeated class recurses once per character of a multibyte run, and aborts
/// the process on a long one).
fn space_tail<'s, T: Logos<'s, Source = str>>(lex: &mut Lexer<'s, T>) {
    let n = lex
        .remainder()
        .find(|c: char| !c.is_whitespace())
        .unwrap_or(lex.remainder().len());
    lex.bump(n);
}

/// The rest of a search word: characters up to white space or an operator,
/// bracket, quote or backtick (a callback, as [`space_tail`]).
fn word_tail<'s, T: Logos<'s, Source = str>>(lex: &mut Lexer<'s, T>) {
    let n = lex
        .remainder()
        .find(|c: char| c.is_whitespace() || "\"()[]|=<>!,`".contains(c))
        .unwrap_or(lex.remainder().len());
    lex.bump(n);
}

/// Words, strings and operators of a search, a command's arguments, and a
/// call's arguments in an aggregate. A word is the broad run of characters
/// that break no term; [`classify`] tells what it is.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Search {
    #[regex(r"\s", space_tail)]
    Whitespace,
    #[token("`", backtick)]
    Backtick(Tick),
    #[regex(r#"[^\s"()\[\]|=<>!,`]"#, word_tail)]
    Word,
    #[regex(r"[A-Za-z_]+\(\)", priority = 5)]
    CallWord,
    #[token("|")]
    Pipe,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token(",")]
    Comma,
    #[token("=")]
    Eq,
    #[token("==")]
    Eq2,
    #[token("!=")]
    Ne,
    #[token("<")]
    Lt,
    #[token(">")]
    Gt,
    #[token("<=")]
    Le,
    #[token(">=")]
    Ge,
    #[token("<>")]
    LtGt,
    #[token("=>")]
    EqGt,
    #[token("=<")]
    EqLt,
    #[token("!~")]
    BangTilde,
}

/// Eval and where expressions, and the arguments of a call outside an
/// aggregate: names, numbers and operators, each its own token.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Expr {
    #[regex(r"\s", space_tail)]
    Whitespace,
    #[token("`", backtick)]
    Backtick(Tick),
    #[regex(r"[A-Za-z_][A-Za-z0-9_:]*", ident_tail)]
    Ident,
    #[regex(r"[0-9]+(\.[0-9]+)?")]
    Number,
    #[regex(r"[A-Za-z0-9_]*\{[A-Za-z_][A-Za-z0-9_.]*\}[A-Za-z0-9_]*")]
    Dynamic,
    #[regex(r"\$[A-Za-z_][A-Za-z0-9_.:]*\$")]
    TokenName,
    #[token("|")]
    Pipe,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token(",")]
    Comma,
    #[token("=")]
    Eq,
    #[token("==")]
    Eq2,
    #[token("!=")]
    Ne,
    #[token("<")]
    Lt,
    #[token(">")]
    Gt,
    #[token("<=")]
    Le,
    #[token(">=")]
    Ge,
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
    #[token(".")]
    Dot,
}

/// What a word's text is, as the grammar's tokens tell them apart: a name
/// (`identifier`), a number, a field name that is neither, a wildcard, or
/// any other search word. Where the grammar allows more than one, the
/// parser picks (it knows what is valid; tree-sitter's lexer did).
pub(crate) fn classify(word: &str) -> K {
    if word.contains('*') {
        K::GLOB_TOKEN
    } else if is_number(word) {
        K::NUMBER_TOKEN
    } else if is_ident(word) {
        K::IDENT
    } else if is_field_word(word) {
        K::FIELD_WORD
    } else {
        K::SEARCH_WORD_TOKEN
    }
}

fn is_number(word: &str) -> bool {
    let (whole, fraction) = word
        .split_once('.')
        .map_or((word, None), |(a, b)| (a, Some(b)));
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    digits(whole) && fraction.is_none_or(digits)
}

fn is_ident(word: &str) -> bool {
    let name = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b':';
    let mut segments = word.split('.');
    let first = segments.next().unwrap_or("");
    let starts = first
        .bytes()
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_');
    starts && first.bytes().all(name) && segments.all(|s| !s.is_empty() && s.bytes().all(name))
}

fn is_field_word(word: &str) -> bool {
    let mut bytes = word.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'@' | b'{'))
        && bytes.all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(b, b'_' | b'.' | b':' | b'@' | b'{' | b'}' | b'$' | b'-')
        })
}

/// The length of the raw text of a directive (`TERM(` ...) at the start of
/// `s`: non-space characters up to `)`, with quoted parts allowed to hold
/// anything and an unquoted `|` ending it.
fn term_text_len(s: &str) -> usize {
    term_text_len_up_to(s, usize::MAX)
}

/// [`term_text_len`], which stops once the length is more than `cap`: it
/// then returns some length over `cap`, not the exact one. A macro asks only
/// whether the text is no longer than itself, so a run of macros with no
/// space between them reads each one's length, not the rest of the text.
fn term_text_len_up_to(s: &str, cap: usize) -> usize {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && i <= cap {
        match bytes[i] {
            b')' | b'|' => break,
            b'"' => {
                let mut j = i + 1;
                loop {
                    match bytes.get(j) {
                        None => return i,
                        Some(b'"') => break,
                        Some(b'\\') if bytes.get(j + 1).is_some_and(|&b| b != b'\n') => j += 2,
                        Some(b'\\') => return i,
                        Some(_) => j += 1,
                    }
                }
                i = j + 1;
            }
            _ => {
                #[expect(
                    clippy::string_slice,
                    reason = "`i` moves past whole characters, or to just after an ASCII \
                              quote: a char boundary"
                )]
                let rest = &s[i..];
                match rest.chars().next() {
                    Some(c) if !c.is_whitespace() => i += c.len_utf8(),
                    _ => break,
                }
            }
        }
    }
    i
}

verus! {

// The compound scan and its memo are proved with Verus (#2639): `compound_scan`
// is `compound_ref`, a reference scan over the source's bytes, and
// `compound_at` returns what the scan from its position finds, whatever its
// memo says: a scan that finds no compound met at most one quoted part, its
// last, and a start before that part walks the same units to it
// (`lemma_compound_same`), so the memo skips only starts that find none.
// White space is read from the bytes of its UTF-8 encoding
// (`opentide_spec::white_space_at`), which a test holds to `char::is_whitespace` for every
// `char`: nothing at this edge is trusted.

/// `white_space_at`, read.
#[expect(clippy::manual_range_contains, reason = "Verus specifies no `RangeInclusive::contains`")]
fn is_white_space_at(b: &[u8], i: usize) -> (r: bool)
    ensures
        r == white_space_at(b@, i as int),
{
    let len = b.len();
    if i >= len {
        return false;
    }
    let c = b[i];
    if (0x09 <= c && c <= 0x0D) || c == 0x20 {
        return true;
    }
    if c == 0xC2 {
        return i + 1 < len && (b[i + 1] == 0x85 || b[i + 1] == 0xA0);
    }
    if len - i <= 2 {
        return false;
    }
    let (second, third) = (b[i + 1], b[i + 2]);
    match c {
        0xE1 => second == 0x9A && third == 0x80,
        0xE2 => (second == 0x80 && ((0x80 <= third && third <= 0x8A) || third == 0xA8 || third
            == 0xA9 || third == 0xAF)) || (second == 0x81 && third == 0x9F),
        0xE3 => second == 0x80 && third == 0x80,
        _ => false,
    }
}

/// Where the quoted part read from `j` (after its opening `"`) closes: the
/// offset of its closing quote; a backslash takes the byte after it unless
/// that is a line feed or the end, and none closes it then.
pub open spec fn part_close(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        None
    } else if b[j] == 0x22u8 {
        Some(j)
    } else if b[j] == 0x5Cu8 {
        if j + 1 < b.len() && b[j + 1] != 0x0Au8 {
            part_close(b, j + 2)
        } else {
            None
        }
    } else {
        part_close(b, j + 1)
    }
}

/// The unit of a compound value at `i`: its length, and whether it is a
/// quoted part or an escape; none where the value ends (a quoted part that
/// does not close, a backslash before a line feed or the end, `|`, `[`, `]`,
/// a backtick, white space, or the end).
pub open spec fn unit_at(b: Seq<u8>, i: int) -> Option<(int, bool)> {
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == 0x22u8 {
        match part_close(b, i + 1) {
            Some(j) => Some((j + 1 - i, true)),
            None => None,
        }
    } else if b[i] == 0x5Cu8 {
        if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
            Some((1 + lead_width(b[i + 1]), true))
        } else {
            None
        }
    } else if b[i] == 0x7Cu8 || b[i] == 0x5Bu8 || b[i] == 0x5Du8 || b[i] == 0x60u8 {
        None
    } else if white_space_at(b, i) {
        None
    } else {
        Some((lead_width(b[i]), false))
    }
}

/// The compound scan from `i`, after units whose last was quoted (`prev`):
/// whether a unit followed a quoted one (`found`, a compound), where the
/// value ends, and the offset of its first quoted unit.
pub open spec fn compound_run(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>) -> (
    bool,
    int,
    Option<int>,
)
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => (found, i, first),
        Some((l, q)) => if l <= 0 || i + l > b.len() {
            (found, i, first)
        } else {
            compound_run(
                b,
                i + l,
                q,
                found || prev,
                if first is None && q {
                    Some(i)
                } else {
                    first
                },
            )
        },
    }
}

/// The reference compound scan from `p`: `compound_len` of the text from `p`.
pub open spec fn compound_ref(b: Seq<u8>, p: int) -> (bool, int, Option<int>) {
    compound_run(b, p, false, false, None)
}

/// Where a start no longer walks the scan's units: its first quoted unit, or
/// where the value ends.
pub open spec fn clear_of(r: (bool, int, Option<int>)) -> int {
    match r.2 {
        Some(q) => q,
        None => r.1,
    }
}

/// A first quoted unit, once found, stays the first.
proof fn lemma_first_kept(b: Seq<u8>, i: int, prev: bool, found: bool, q: int)
    ensures
        compound_run(b, i, prev, found, Some(q)).2 == Some(q),
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => {},
        Some((l, qq)) => if l > 0 && i + l <= b.len() {
            lemma_first_kept(b, i + l, qq, found || prev, q);
        },
    }
}

/// From a char boundary `p` between `i` and the first quoted unit of the
/// scan from `i`, the scan is the one from `i`: the units before that unit
/// are characters, each walked whole.
proof fn lemma_compound_same(b: Seq<u8>, i: int, p: int)
    requires
        valid_utf8(b),
        0 <= i <= p <= b.len(),
        is_char_boundary(b, i),
        is_char_boundary(b, p),
        p <= clear_of(compound_ref(b, i)),
    ensures
        compound_ref(b, p) == compound_ref(b, i),
    decreases p - i,
{
    if i < p {
        match unit_at(b, i) {
            None => {},
            Some((l, q)) => {
                if q {
                    lemma_first_kept(b, i + l, true, false, i);
                } else {
                    assert(l == lead_width(b[i]));
                    lemma_char_end(b, i);
                    lemma_char_within(b, i, p);
                    lemma_compound_same(b, i + l, p);
                }
            },
        }
    }
}

/// The compound scan from `start`: `compound_ref`, as `(found, end, clear)`,
/// with `end` where the value ends and `clear` its first quoted unit (or the
/// end), both char boundaries inside the source.
#[expect(
    clippy::many_single_char_names,
    reason = "the names of the reference scan it is proved against"
)]
fn compound_scan(s: &str, start: usize) -> (r: (bool, usize, usize))
    requires
        start <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        r.0 == compound_ref(s.spec_bytes(), start as int).0,
        r.1 == compound_ref(s.spec_bytes(), start as int).1,
        r.2 == clear_of(compound_ref(s.spec_bytes(), start as int)),
        start <= r.2 <= r.1 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.1 as int),
{
    let b = s.as_bytes();
    let len = b.len();
    let ghost bs = b@;
    proof {
        encode_utf8_valid_utf8(s@);
    }
    let (mut i, mut prev, mut found, mut first) = (start, false, false, None::<usize>);
    loop
        invariant
            len == bs.len(),
            b@ == bs,
            bs == s.spec_bytes(),
            valid_utf8(bs),
            start <= i <= len,
            is_char_boundary(bs, i as int),
            compound_run(bs, i as int, prev, found, opt(first)) == compound_ref(bs, start as int),
            first matches Some(q) ==> start <= q <= i,
        ensures
            compound_run(bs, i as int, prev, found, opt(first)) == compound_ref(bs, start as int),
            compound_ref(bs, start as int) == (found, i as int, opt(first)),
            start <= i <= len,
            is_char_boundary(bs, i as int),
            first matches Some(q) ==> start <= q <= i,
        decreases len - i,
    {
        if i >= len {
            break;
        }
        let c = b[i];
        let (width, quoted) = if c == b'"' {
            let mut j = i + 1;
            while j < len && b[j] != b'"'
                invariant
                    len == bs.len(),
                    b@ == bs,
                    i < j <= len,
                    part_close(bs, j as int) == part_close(bs, i + 1),
                decreases len - j,
            {
                if b[j] == b'\\' {
                    if j + 1 < len && b[j + 1] != b'\n' {
                        j += 2;
                    } else {
                        j = len;
                    }
                } else {
                    j += 1;
                }
            }
            if j >= len {
                break;
            }
            proof {
                lemma_ascii_char(bs, j as int);
            }
            (j + 1 - i, true)
        } else if c == b'\\' {
            if i + 1 < len && b[i + 1] != b'\n' {
                proof {
                    lemma_ascii_char(bs, i as int);
                    lemma_char_end(bs, i + 1);
                }
                (1 + lead_width_of(b[i + 1]), true)
            } else {
                break;
            }
        } else if c == b'|' || c == b'[' || c == b']' || c == b'`' || is_white_space_at(b, i) {
            break;
        } else {
            proof {
                lemma_char_end(bs, i as int);
            }
            (lead_width_of(c), false)
        };
        if prev {
            found = true;
        }
        prev = quoted;
        if quoted && first.is_none() {
            first = Some(i);
        }
        i += width;
    }
    let clear = match first {
        Some(q) => q,
        None => i,
    };
    (found, i, clear)
}

/// How many bytes the UTF-8 character whose lead byte is `c` takes.
fn lead_width_of(c: u8) -> (r: usize)
    ensures
        r == lead_width(c),
{
    if c < 0x80 {
        1
    } else if c < 0xE0 {
        2
    } else if c < 0xF0 {
        3
    } else {
        4
    }
}

/// Where no compound value starts: from no char boundary in `lo..hi`.
#[derive(Clone, Copy)]
struct NoCompound {
    lo: usize,
    hi: usize,
}

/// No compound scan from a char boundary in `lo..hi` finds one.
#[verifier::opaque]
spec fn none_from(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|p: int|
        lo <= p < hi && is_char_boundary(b, p) ==> !(#[trigger] compound_ref(b, p)).0
}

/// What the memo says of the source is true.
spec fn compound_ok(m: NoCompound, b: Seq<u8>) -> bool {
    m.lo <= m.hi <= b.len() && none_from(b, m.lo as int, m.hi as int)
}

impl NoCompound {
    /// The memo that says nothing.
    fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>| #[trigger] compound_ok(r, b),
    {
        let r = NoCompound { lo: 0, hi: 0 };
        proof {
            assert forall|b: Seq<u8>| #[trigger] compound_ok(r, b) by {
                reveal(none_from);
            }
        }
        r
    }
}

/// The compound value at `pos` of `s`, the text of `compound_len`: its length
/// when the scan from `pos` finds one (`compound_ref`), and the bytes read. A
/// scan that finds none records the starts before its first quoted unit, and
/// a later start among them is not scanned: the memo skips only starts that
/// find none, so the answer is the scan's whatever the memo holds. A position
/// that is no char boundary is an empty text (`tail`), which holds none.
fn compound_at(s: &str, pos: usize, memo: &mut NoCompound) -> (r: (Option<usize>, usize))
    requires
        compound_ok(*old(memo), s.spec_bytes()),
    ensures
        compound_ok(*final(memo), s.spec_bytes()),
        r.0 matches Some(n) ==> pos <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            pos as int,
        ) && compound_ref(s.spec_bytes(), pos as int).0 && n == compound_ref(
            s.spec_bytes(),
            pos as int,
        ).1 - pos && is_char_boundary(s.spec_bytes(), pos + n),
        r.0 is None ==> !(pos <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            pos as int,
        ) && compound_ref(s.spec_bytes(), pos as int).0),
{
    let b = s.as_bytes();
    if pos > b.len() || !s.is_char_boundary(pos) {
        return (None, 0);
    }
    if memo.lo <= pos && pos < memo.hi {
        proof {
            reveal(none_from);
        }
        return (None, 0);
    }
    let (found, end, clear) = compound_scan(s, pos);
    if found {
        return (Some(end - pos), end - pos);
    }
    proof {
        encode_utf8_valid_utf8(s@);
        reveal(none_from);
        assert forall|p: int|
            pos <= p < clear && is_char_boundary(b@, p) implies !(#[trigger] compound_ref(b@, p)).0 by {
            lemma_compound_same(b@, pos as int, p);
        }
    }
    memo.lo = pos;
    memo.hi = clear;
    (None, end - pos)
}

} // verus!

/// The compound scan as it was before it was proved (#2639), kept as the tests' reference:
/// the length of the option value at the start of `s` that is built from
/// quoted and bare parts with no space between them, read as one argument
/// (`reset_after="("x==\"y\"")"`): any run of quoted strings, escapes and
/// characters that break no argument, with a quoted string or an escape
/// that something follows.
///
/// Returns the length (when there is a compound), how far the scan went, and
/// the offset of its first quoted part or escape (the end of the scan when it
/// met none). A scan that found no compound met at most one quoted part, and
/// that is its last: a start between the scan's start and that offset walks
/// the same characters to it, and no compound either, which lets the caller
/// skip them (a run of `a=a=a=`, with or without a quoted part at its end,
/// stays linear).
#[cfg(test)]
fn compound_len(s: &str) -> (Option<usize>, usize, usize) {
    let bytes = s.as_bytes();
    let (mut i, mut previous_quoted, mut found, mut first_quoted) = (0, false, false, None);
    while i < bytes.len() {
        #[expect(
            clippy::string_slice,
            reason = "`i` moves past whole characters, escapes of one, or quoted runs that \
                      end at an ASCII quote: a char boundary"
        )]
        let rest = &s[i..];
        let (len, quoted) = match bytes[i] {
            b'"' => {
                let mut j = i + 1;
                loop {
                    match bytes.get(j) {
                        None => break,
                        Some(b'"') => break,
                        Some(b'\\') if bytes.get(j + 1).is_some_and(|&b| b != b'\n') => j += 2,
                        Some(b'\\') => break,
                        Some(_) => j += 1,
                    }
                }
                if bytes.get(j) != Some(&b'"') {
                    break;
                }
                (j + 1 - i, true)
            }
            b'\\' => match rest.chars().nth(1) {
                Some(c) if c != '\n' => (1 + c.len_utf8(), true),
                _ => break,
            },
            b'|' | b'[' | b']' | b'`' => break,
            _ => match rest.chars().next() {
                Some(c) if !c.is_whitespace() => (c.len_utf8(), false),
                _ => break,
            },
        };
        if previous_quoted {
            found = true;
        }
        previous_quoted = quoted;
        if quoted {
            first_quoted.get_or_insert(i);
        }
        i += len;
    }
    (found.then_some(i), i, first_quoted.unwrap_or(i))
}

/// How a stage's tokens are lexed, from its command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    /// A search: base search, `search`, a subsearch that starts with a
    /// term. Parentheses are groups.
    Search,
    /// `eval` and `where`: expressions throughout.
    Expr,
    /// The stats family and `tstats`: aggregates, whose own arguments are
    /// fields, and whose nested calls take expressions.
    Agg,
    /// Any other command: parentheses after a name are calls.
    Generic,
}

/// A parenthesis that is open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Paren {
    /// A group, or the arguments of an aggregate: words lexed as in a search.
    Search,
    /// The arguments of a call: expressions.
    Expr,
    /// The list after `IN` in an expression: search values.
    List,
}

/// A pipeline (the query, or one `[ ... ]`).
#[derive(Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent flags of the lexer's stage state, each read alone"
)]
struct Frame {
    /// The next significant token starts a stage.
    at_start: bool,
    /// The stage is the base search (no leading pipe), whatever its first
    /// word.
    bare: bool,
    class: Class,
    spelling: Spelling,
    parens: Vec<Paren>,
    /// The last significant token: its kind, where it ended, and whether it
    /// was a name a call could start with.
    prev: Option<(K, usize)>,
    prev_word: &'static str,
    /// A `TERM(` was opened: the next `)` closes it, and no paren is open.
    directive: bool,
    /// The last name followed a comparison operator (`a=TERM(`): then it is
    /// a value, and its parenthesis a group, not a directive.
    name_after_operator: bool,
    /// The stage is a stats-family command: after `where`, `by` returns to
    /// aggregate lexing.
    agg: bool,
    /// The `by` clause began: a later `where` is a name.
    after_by: bool,
    /// The token just before was the keyword `where` of a tstats.
    after_where: bool,
    /// Significant tokens since the command word (`by` is an aggregate first).
    stage_tokens: u32,
}

impl Frame {
    fn new(bare: bool) -> Self {
        Self {
            at_start: true,
            bare,
            class: Class::Search,
            spelling: Spelling::default(),
            parens: Vec::new(),
            name_after_operator: false,
            agg: false,
            after_by: false,
            after_where: false,
            stage_tokens: 0,
            prev: None,
            prev_word: "",
            directive: false,
        }
    }

    /// How the next token is lexed.
    fn mode(&self) -> Paren {
        match (self.class, self.parens.last()) {
            // `x IN (a-b, c*)` in an expression lists search values.
            (_, Some(Paren::List)) => Paren::Search,
            (Class::Expr, _) => Paren::Expr,
            (_, top) => top.copied().unwrap_or(Paren::Search),
        }
    }
}

/// Words after which `(` opens a group or a list, never a call.
const NOT_CALLS: &[&str] = &[
    "IN",
    "in",
    "notin",
    "AND",
    "OR",
    "NOT",
    "as",
    "by",
    "over",
    "where",
    "from",
    "output",
    "outputnew",
    "and",
    "or",
    "not",
    "sortby",
];

/// The classes of the commands whose spelling decides how the rest of the
/// stage lexes.
fn command_class(word: &str) -> (Class, Spelling) {
    let plain = Spelling::default();
    match word {
        "eval" | "where" => (Class::Expr, plain),
        "search" => (Class::Search, plain),
        "stats" | "eventstats" | "streamstats" | "sistats" | "chart" | "timechart" | "sichart"
        | "sitimechart" | "geostats" => (Class::Agg, plain),
        "tstats" => (
            Class::Agg,
            Spelling {
                search_where: true,
                ..plain
            },
        ),
        "fields" | "sort" | "dedup" => (
            Class::Generic,
            Spelling {
                signs: true,
                narrow_words: true,
                ..plain
            },
        ),
        "rename" => (
            Class::Generic,
            Spelling {
                prefix_fields: true,
                narrow_words: true,
                ..plain
            },
        ),
        "inputlookup" => (
            Class::Generic,
            Spelling {
                narrow_words: true,
                search_where: true,
                ..plain
            },
        ),
        "table" | "rex" | "fillnull" | "mvexpand" | "makemv" | "join" | "lookup"
        | "outputlookup" | "foreach" | "spath" | "tojson" | "head" | "tail" => (
            Class::Generic,
            Spelling {
                narrow_words: true,
                ..plain
            },
        ),
        _ => (
            Class::Generic,
            Spelling {
                call_words: true,
                ..plain
            },
        ),
    }
}

/// How a command spells its words, beyond its class.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent flags of the lexer's stage state, each read alone"
)]
struct Spelling {
    /// `fields`, `sort` and `dedup` take `+` and `-` as signs.
    signs: bool,
    /// `rename` takes tstats's `dst=` as a field name.
    prefix_fields: bool,
    /// A command with no rule of its own takes `now()` as one search word.
    call_words: bool,
    /// A command that takes names only: a word stops at a quote (`a'b'`).
    narrow_words: bool,
    /// `where` starts a search (tstats, inputlookup); elsewhere it is a name.
    search_where: bool,
}

/// The length of a tstats prefix field (`dst=`, `*=`) at the start of `s`.
fn prefix_field_len(s: &str) -> Option<usize> {
    let name = s
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'*'))
        .count();
    (name > 0 && s.as_bytes().get(name) == Some(&b'=')).then_some(name + 1)
}

/// A `&'static str` for the keywords that matter to the lexer's decisions:
/// the word itself when it is one of them, else `""`.
fn remembered(text: &str) -> &'static str {
    ["TERM", "CASE", "PREFIX"]
        .iter()
        .chain(NOT_CALLS)
        .find(|w| **w == text)
        .copied()
        .unwrap_or("")
}

/// Whether the next significant character of `rest` starts an operator
/// (`=`, `<`, `>`, `!`): the word before it is a field, so the stage is a
/// search, not a command.
fn operator_follows(rest: &str) -> bool {
    rest.starts_with(['=', '<', '>', '!']) || rest.trim_start().starts_with(['=', '!'])
}

#[cfg(test)]
thread_local! {
    /// The bytes the compound scans read on this thread (a work count, not a wall clock).
    static COMPOUND_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The bytes the string scans read on this thread.
    static STRING_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts `n` bytes read by a string scan, in a test build.
fn count_string_reads(n: usize) {
    #[cfg(test)]
    STRING_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// `source[from..]`, or the empty text when `from` is not a char boundary of the source (a
/// position the driver never moves to: it steps over whole tokens, and `snap` ends each on a
/// char boundary).
fn tail(source: &str, from: usize) -> &str {
    source.get(from..).unwrap_or_default()
}

struct Driver<'s> {
    source: &'s str,
    frames: Vec<Frame>,
    /// The next significant token is the raw text of a directive.
    raw: bool,
    /// Where a `"` (`[0]`) or `'` (`[1]`) began a string that failed: no quote of the kind
    /// from `.0` to before `.1` closes one (`string_len`).
    quote_miss: QuoteMemo,
    /// Where no compound value starts (`compound_at`).
    no_compound: NoCompound,
}

impl Driver<'_> {
    fn frame(&mut self) -> &mut Frame {
        let last = self.frames.len() - 1;
        &mut self.frames[last]
    }

    /// The next token at `pos`: its kind and length.
    fn next(&mut self, pos: usize) -> (K, usize) {
        let rest = tail(self.source, pos);
        let first_char = rest.chars().next().map_or(1, char::len_utf8);
        if let Some(token) = self.directive_text(rest) {
            return token;
        }
        let command_position = {
            let f = self.frame();
            f.at_start && !f.bare && f.prev.is_some_and(|(k, _)| k == K::PIPE)
        };
        if command_position && let Some(len) = ident_len(rest) {
            // tree-sitter reads the command word as an identifier here, where
            // only a command (or a macro) can start: `fields{` is `fields`
            // then `{`, `a{}.b` is `a` then `{}.b`.
            return (K::IDENT, len);
        }
        let (mode, ctx) = {
            let f = self.frame();
            let operator = f.prev.is_some_and(|(k, _)| {
                matches!(k, K::EQ | K::EQ2 | K::NE | K::LT | K::GT | K::LE | K::GE)
            });
            let equals = f
                .prev
                .is_some_and(|(k, _)| matches!(k, K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE));
            let ctx = TokenContext {
                class: f.class,
                spelling: f.spelling,
                after_operator: operator,
                after_equals: equals,
                at_start: f.at_start,
            };
            (f.mode(), ctx)
        };
        match mode {
            Paren::Expr => self.expr_token(rest, pos, first_char),
            Paren::Search | Paren::List => self.search_token(rest, pos, first_char, ctx),
        }
    }

    /// The raw text of a directive (`TERM(`, `CASE(`), when one is due at `rest`.
    fn directive_text(&mut self, rest: &str) -> Option<(K, usize)> {
        // A comment, or a macro no longer than the text, takes the place of
        // the raw text of a directive (`TERM(`m(1)` x`).
        let tick_wins = self.raw
            && match scan_tick(rest) {
                Some((Tick::Comment, _)) => true,
                Some((Tick::Macro, len)) => len >= term_text_len_up_to(rest, len),
                None => false,
            };
        if self.raw && !rest.starts_with(char::is_whitespace) && !tick_wins {
            self.raw = false;
            let len = term_text_len(rest);
            // `CASE(Admin()`: the call word `Admin()` is longer than the text.
            let call = callword_len(rest).unwrap_or(0);
            // `CASE((x)`: a lone `(` or `[` is the token, not the text.
            let lone = len == 1
                && (matches!(rest.as_bytes()[0], b'(' | b'[')
                    || (rest.as_bytes()[0] == b']' && self.frames.len() > 1));
            if len > 0 && call <= len && !lone {
                return Some((K::TERM_TEXT_TOKEN, len));
            }
        }
        None
    }

    /// A token inside an expression's parentheses.
    fn expr_token(&mut self, rest: &str, pos: usize, first_char: usize) -> (K, usize) {
        if let Some(len) = string_len(self.source, pos, false, &mut self.quote_miss) {
            return (K::STRING_TOKEN, len);
        }
        let mut lexer = Expr::lexer(rest);
        match lexer.next() {
            Some(Ok(token)) => {
                let len = lexer.span().end;
                match template_len(rest) {
                    Some(t) if t >= len => (K::TEMPLATE_NAME, t),
                    _ => (expr_kind(token), len),
                }
            }
            _ => (K::ERROR_TOKEN, first_char),
        }
    }

    /// A token in a search or a list.
    fn search_token(
        &mut self,
        rest: &str,
        pos: usize,
        first_char: usize,
        ctx: TokenContext,
    ) -> (K, usize) {
        if ctx.spelling.prefix_fields
            && let Some(len) = prefix_field_len(rest)
        {
            return (K::PREFIX_FIELD, len);
        }
        if ctx.after_equals && ctx.class != Class::Search {
            // The scan is `compound_at`, proved (#2639), with its memo.
            let (found, scanned) = compound_at(self.source, pos, &mut self.no_compound);
            #[cfg(test)]
            COMPOUND_READS.with(|n| n.set(n.get() + scanned));
            #[cfg(not(test))]
            let _ = scanned;
            if let Some(len) = found {
                return (K::STRING_TOKEN, len);
            }
        }
        if let Some(len) = string_len(self.source, pos, true, &mut self.quote_miss) {
            return (K::STRING_TOKEN, len);
        }
        if ctx.class != Class::Search && !ctx.at_start {
            // The loose comparisons are a search's: here `==` is `=` and
            // `=`, `<>` is `<` and `>`.
            if rest.starts_with("==") || rest.starts_with("=>") || rest.starts_with("=<") {
                return (K::EQ, 1);
            }
            if rest.starts_with("<>") {
                return (K::LT, 1);
            }
        }
        let mut lexer = Search::lexer(rest);
        match lexer.next() {
            Some(Ok(token)) => search_lexed(token, lexer.slice(), lexer.span().end, ctx),
            _ => (K::ERROR_TOKEN, first_char),
        }
    }

    /// Updates the stage tracker after a significant token.
    fn observe(&mut self, kind: K, start: usize, end: usize) {
        let text = self.source.get(start..end).unwrap_or_default();
        let rest = tail(self.source, end);
        self.raw = false;
        let mut raw = false;
        let f = self.frame();
        if f.begin_stage_or_clause(kind, text, rest, end) {
            return;
        }
        match kind {
            K::PIPE => {
                f.after_by = false;
                f.at_start = true;
                f.bare = false;
                f.parens.clear();
                f.directive = false;
                f.class = Class::Search;
                f.spelling = Spelling::default();
            }
            K::L_BRACKET => {
                let mut frame = Frame::new(false);
                frame.class = Class::Generic;
                self.frames.push(frame);
                return;
            }
            K::R_BRACKET => {
                if self.frames.len() > 1 {
                    self.frames.pop();
                }
                let f = self.frame();
                f.prev = Some((K::R_BRACKET, end));
                f.prev_word = "";
                return;
            }
            K::L_PAREN => raw = f.open_paren(start),
            K::R_PAREN => {
                if f.directive {
                    f.directive = false;
                } else {
                    f.parens.pop();
                }
            }
            _ => f.directive = false,
        }
        f.after_where = false;
        // A macro stands for anything: it does not make `by` a clause.
        if kind != K::MACRO_TOKEN {
            f.stage_tokens += 1;
        }
        f.name_after_operator = kind == K::IDENT
            && f.prev
                .is_some_and(|(k, _)| matches!(k, K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE));
        f.prev = Some((kind, end));
        f.prev_word = if kind == K::IDENT {
            remembered(text)
        } else {
            ""
        };
        self.raw = raw;
    }
}

/// What the frame knows when a search token is lexed.
#[derive(Clone, Copy)]
struct TokenContext {
    class: Class,
    spelling: Spelling,
    after_operator: bool,
    after_equals: bool,
    at_start: bool,
}

/// The kind and length of a token the search lexer produced, with the
/// frame's spelling rules applied.
fn search_lexed(token: Search, slice: &str, len: usize, ctx: TokenContext) -> (K, usize) {
    let TokenContext {
        class,
        spelling,
        after_operator,
        ..
    } = ctx;
    match token {
        Search::CallWord if class != Class::Search && !after_operator && !spelling.call_words => {
            // `count()` is a name, `(`, `)`: not a search word.
            (K::IDENT, len - 2)
        }
        Search::CallWord => (K::CALL_WORD, len),
        Search::Word if spelling.narrow_words && slice.contains('\'') && !slice.contains('*') => {
            // At the `'`, or past it when it comes first.
            let (head, _) = slice.split_once('\'').unwrap_or((slice, ""));
            let head = if head.is_empty() { "'" } else { head };
            (classify(head), head.len())
        }
        Search::Word
            if spelling.signs && !starts_with_sign(slice) && after_first(slice).contains('+') =>
        {
            // After the first character, which can be any
            // character: `slice[1..]` cut inside `\u{70f}`.
            let tail = after_first(slice);
            let plus = tail.find('+').unwrap_or(0);
            let cut = slice.len() - tail.len() + plus;
            #[expect(
                clippy::string_slice,
                reason = "`cut` is the end of the first character plus the \
                          offset of a `+` after it: a char boundary"
            )]
            let head = &slice[..cut];
            (classify(head), cut)
        }
        Search::Word if spelling.signs && slice.len() > 1 && starts_with_sign(slice) => (
            if slice.starts_with('+') {
                K::PLUS
            } else {
                K::MINUS
            },
            1,
        ),
        Search::Word if spelling.signs && matches!(slice, "+" | "-") => {
            (if slice == "+" { K::PLUS } else { K::MINUS }, 1)
        }
        _ => (search_kind(token, slice), len),
    }
}

impl Frame {
    /// Starts a stage at its first token, or turns `by` or `where` into a
    /// clause. Returns true after a tstats `where`, which is the whole token.
    fn begin_stage_or_clause(&mut self, kind: K, text: &str, rest: &str, end: usize) -> bool {
        let f = self;
        if f.at_start && !matches!(kind, K::PIPE | K::R_BRACKET | K::L_BRACKET) {
            f.at_start = false;
            let named = matches!(
                kind,
                K::IDENT | K::FIELD_WORD | K::NUMBER_TOKEN | K::GLOB_TOKEN | K::SEARCH_WORD_TOKEN
            );
            // A stage starts as a search unless a plain name begins a command: a
            // directive (`TERM(`), a field word or a number can only begin terms.
            let (class, spelling) =
                if f.bare || !named || operator_follows(rest) || matches!(text, "TERM" | "CASE") {
                    (Class::Search, Spelling::default())
                } else if kind == K::IDENT {
                    command_class(text)
                } else {
                    (Class::Search, Spelling::default())
                };
            f.class = if kind == K::MACRO_TOKEN && !f.bare {
                Class::Search
            } else {
                class
            };
            f.spelling = spelling;
            f.agg = class == Class::Agg;
            f.stage_tokens = 0;
            f.after_where = false;
        } else if kind == K::IDENT
            && text.eq_ignore_ascii_case("by")
            && f.agg
            && f.parens.is_empty()
            // `by` is the clause once an aggregate precedes it, not a term after
            // `where`, `AND`, `as` or an operator, nor an aggregate after a comma.
            && f.stage_tokens >= 2
            && !f.after_where
            && !matches!(f.prev_word, "AND" | "OR" | "NOT")
            && !(f.prev_word == "as" && f.class != Class::Search)
            && !f.prev.is_some_and(|(k, _)| {
                matches!(k, K::COMMA | K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE)
            })
        {
            f.class = Class::Agg;
            f.after_by = true;
        } else if kind == K::IDENT
            && text.eq_ignore_ascii_case("where")
            && f.spelling.search_where
            && !f.after_by
            && matches!(f.class, Class::Agg | Class::Generic)
        {
            // `tstats ... where` and `inputlookup ... where` take a search.
            f.class = Class::Search;
            f.spelling = Spelling::default();
            f.after_where = true;
            f.stage_tokens += 1;
            f.prev = Some((kind, end));
            f.prev_word = "where";
            return true;
        }
        false
    }

    /// Opens a parenthesis at `start`; returns whether the next token is a
    /// directive's raw text.
    fn open_paren(&mut self, start: usize) -> bool {
        let f = self;
        let name = f.prev.is_some_and(|(k, _)| k == K::IDENT);
        // In a search `a (b)` is a term and a group; elsewhere a name and
        // its parenthesis are a call, space or not.
        let adjacent_name = f
            .prev
            .is_some_and(|(k, e)| k == K::IDENT && (e == start || f.class != Class::Search));
        let searching = f.class == Class::Search;
        let directive = match f.prev_word {
            "TERM" | "CASE" => searching,
            "PREFIX" => !searching,
            _ => false,
        };
        if name && directive && f.mode() != Paren::Expr && !f.name_after_operator {
            f.directive = true;
            return true;
        }
        let paren = if f.prev_word == "IN" && f.mode() == Paren::Expr {
            Paren::List
        } else if f.mode() == Paren::Expr {
            Paren::Expr
        } else if adjacent_name
            && !(if f.class == Class::Generic {
                // Args of a command with no rule: only these are never calls.
                matches!(f.prev_word, "AND" | "OR" | "NOT" | "IN")
            } else {
                NOT_CALLS.contains(&f.prev_word)
            })
        {
            match f.class {
                // The call of an option value (`x=if(a, b)`) takes expressions.
                Class::Agg if f.parens.is_empty() && !f.name_after_operator => Paren::Search,
                Class::Search => Paren::Search,
                _ => Paren::Expr,
            }
        } else {
            Paren::Search
        };
        f.directive = false;
        f.parens.push(paren);
        false
    }
}

/// The length in bytes of `word`'s first character (0 for an empty word).
/// `word` after its first character.
fn after_first(word: &str) -> &str {
    let mut chars = word.chars();
    chars.next();
    chars.as_str()
}

fn starts_with_sign(word: &str) -> bool {
    word.starts_with(['+', '-'])
}

fn search_kind(token: Search, text: &str) -> K {
    match token {
        Search::Whitespace => K::WHITESPACE,
        Search::Backtick(Tick::Comment) => K::COMMENT,
        Search::Backtick(Tick::Macro) => K::MACRO_TOKEN,
        Search::Word => classify(text),
        Search::CallWord => K::CALL_WORD,
        Search::Pipe => K::PIPE,
        Search::LBracket => K::L_BRACKET,
        Search::RBracket => K::R_BRACKET,
        Search::LParen => K::L_PAREN,
        Search::RParen => K::R_PAREN,
        Search::Comma => K::COMMA,
        Search::Eq => K::EQ,
        Search::Eq2 => K::EQ2,
        Search::Ne => K::NE,
        Search::Lt => K::LT,
        Search::Gt => K::GT,
        Search::Le => K::LE,
        Search::Ge => K::GE,
        Search::LtGt => K::LT_GT,
        Search::EqGt => K::EQ_GT,
        Search::EqLt => K::EQ_LT,
        Search::BangTilde => K::BANG_TILDE,
    }
}

fn expr_kind(token: Expr) -> K {
    match token {
        Expr::Whitespace => K::WHITESPACE,
        Expr::Backtick(Tick::Comment) => K::COMMENT,
        Expr::Backtick(Tick::Macro) => K::MACRO_TOKEN,
        Expr::Ident => K::IDENT,
        Expr::Number => K::NUMBER_TOKEN,
        Expr::Dynamic => K::DYNAMIC_NAME,
        Expr::TokenName => K::TOKEN_NAME,
        Expr::Pipe => K::PIPE,
        Expr::LBracket => K::L_BRACKET,
        Expr::RBracket => K::R_BRACKET,
        Expr::LParen => K::L_PAREN,
        Expr::RParen => K::R_PAREN,
        Expr::Comma => K::COMMA,
        Expr::Eq => K::EQ,
        Expr::Eq2 => K::EQ2,
        Expr::Ne => K::NE,
        Expr::Lt => K::LT,
        Expr::Gt => K::GT,
        Expr::Le => K::LE,
        Expr::Ge => K::GE,
        Expr::Bang => K::BANG,
        Expr::Plus => K::PLUS,
        Expr::Minus => K::MINUS,
        Expr::Star => K::STAR,
        Expr::Slash => K::SLASH,
        Expr::Percent => K::PERCENT,
        Expr::Dot => K::DOT,
    }
}

verus! {

// The driver's loop is proved with Verus too (#2639): every position it moves
// to is a char boundary of the source, every lexeme it pushes starts where the
// last one ended and ends after it starts, and the last ends at the source's
// end, so the lexemes tile the source (`lex`), whatever the scanners return:
// a token's length is taken as `snap` takes it (at least one byte, inside the
// source, on a char boundary), and the scanners' ends are those boundaries
// already (the tests run every scanner). `Driver::next` and `observe` take the
// text from a position through `tail`, which is total: a position inside a
// character reads as the empty text, where `&source[pos..]` panicked.

// The kinds, opaque: the loop only hands them from the scanners to `emit`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSyntaxKind(K);

// The driver, opaque: the loop reaches it through `scan` and `follow`.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDriver<'s>(Driver<'s>);

/// A driver at the start of `source`. Trusted: the driver's state is outside
/// the proof, which claims nothing of it (docs/internal/proofs.md).
#[verifier::external_body]
fn new_driver(source: &str) -> (d: Driver<'_>) {
    Driver {
        source,
        frames: vec![Frame::new(true)],
        raw: false,
        quote_miss: QuoteMemo::new(),
        no_compound: NoCompound::new(),
    }
}

/// The next token's kind and length from `pos`. Trusted, with `new_driver`:
/// nothing is claimed of the length, which `snap` makes fit.
#[verifier::external_body]
fn scan(driver: &mut Driver<'_>, pos: usize) -> (r: (K, usize)) {
    driver.next(pos)
}

/// Lets the stage tracker see the token `pos..end` of `kind`, when it is not
/// trivia. Trusted, with `new_driver`.
#[verifier::external_body]
fn follow(driver: &mut Driver<'_>, kind: K, pos: usize, end: usize) {
    if !matches!(kind, K::WHITESPACE | K::COMMENT) {
        driver.observe(kind, pos, end);
    }
}

/// The raw rowan kind of `kind`. Claims nothing: the tiling holds whatever
/// kind a lexeme has.
#[verifier::external_body]
fn raw(kind: K) -> rowan::SyntaxKind {
    kind.raw()
}

/// Pushes a lexeme of `kind` over `start..end` of the source
/// (`opentide_parse::push_lexeme`, the trusted edge of every proved lexer).
fn emit(out: &mut Vec<Lexeme>, kind: K, start: usize, end: usize)
    ensures
        final(out)@.len() == old(out)@.len() + 1,
        final(out)@.drop_last() == old(out)@,
        lexeme_span(final(out)@.last()) == (start as int, end as int),
{
    push_lexeme(out, raw(kind), start, end);
}

/// The length of `s` in bytes.
#[expect(clippy::needless_as_bytes, reason = "Verus bounds a slice's length, not a str's")]
fn text_len(s: &str) -> (r: usize)
    ensures
        r == s.spec_bytes().len(),
{
    s.as_bytes().len()
}

/// Where the token of `len` bytes from `pos` ends: at least one byte on, and
/// on a char boundary inside the source, at or after `pos + len`.
fn snap(s: &str, pos: usize, len: usize) -> (end: usize)
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        pos < end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
{
    let n = text_len(s);
    proof {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    let mut end = if len < n - pos {
        pos + if len == 0 {
            1
        } else {
            len
        }
    } else {
        n
    };
    while end < n && !s.is_char_boundary(end)
        invariant
            n == s.spec_bytes().len(),
            pos < end <= n,
            is_char_boundary(s.spec_bytes(), n as int),
        decreases n - end,
    {
        end += 1;
    }
    end
}


/// Lexes `source`: lexemes that tile it, in order, trivia included.
pub fn lex(source: &str) -> (r: Vec<Lexeme>)
    ensures
        tiled(r@, source.spec_bytes()),
{
    let n = text_len(source);
    let mut driver = new_driver(source);
    let mut out: Vec<Lexeme> = Vec::with_capacity(n / 4 + 1);
    let mut pos = 0;
    let ghost mut spans: Seq<(int, int)> = Seq::empty();
    proof {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
    }
    while pos < n
        invariant
            n == source.spec_bytes().len(),
            pos <= n,
            is_char_boundary(source.spec_bytes(), pos as int),
            out@.len() == spans.len(),
            forall|k: int| 0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
            tiles(spans, source.spec_bytes(), pos as int),
        decreases n - pos,
    {
        let (kind, len) = scan(&mut driver, pos);
        let end = snap(source, pos, len);
        follow(&mut driver, kind, pos, end);
        let ghost before = out@;
        emit(&mut out, kind, pos, end);
        proof {
            lemma_tiles_push(spans, source.spec_bytes(), pos as int, end as int);
            spans = spans.push((pos as int, end as int));
            assert forall|k: int| 0 <= k < spans.len() implies lexeme_span(#[trigger] out@[k]) == spans[k] by {
                if k < before.len() {
                    assert(out@[k] == before[k]);
                }
            }
        }
        pos = end;
    }
    proof {
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= spans);
    }
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .iter()
            .filter(|l| l.kind != K::WHITESPACE.raw())
            .map(|l| {
                let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
                (
                    kind,
                    source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn a_search_is_words_and_operators() {
        assert_eq!(
            kinds("index=main user!=bob*"),
            vec![
                (K::IDENT, "index"),
                (K::EQ, "="),
                (K::IDENT, "main"),
                (K::IDENT, "user"),
                (K::NE, "!="),
                (K::GLOB_TOKEN, "bob*"),
            ]
        );
    }

    #[test]
    fn eval_splits_names_a_command_argument_keeps() {
        assert_eq!(
            kinds("| eval x=a-b"),
            vec![
                (K::PIPE, "|"),
                (K::IDENT, "eval"),
                (K::IDENT, "x"),
                (K::EQ, "="),
                (K::IDENT, "a"),
                (K::MINUS, "-"),
                (K::IDENT, "b"),
            ]
        );
        assert_eq!(
            kinds("| table a-b")[2],
            (K::FIELD_WORD, "a-b"),
            "a field name keeps its dash outside eval"
        );
    }

    #[test]
    fn a_call_in_an_aggregate_takes_expressions_below_the_top() {
        let tokens = kinds("| stats sum(a-b) as s, count(eval(x-1))");
        assert!(tokens.contains(&(K::FIELD_WORD, "a-b")), "{tokens:?}");
        assert!(tokens.contains(&(K::MINUS, "-")), "{tokens:?}");
    }

    #[test]
    fn a_subsearch_is_a_stage_of_its_own() {
        let tokens = kinds("| eval a=1 | search x=[ search b-c ]");
        assert!(tokens.contains(&(K::FIELD_WORD, "b-c")), "{tokens:?}");
        let tokens = kinds("| where [ | inputlookup t.csv ] | table a-b");
        assert!(tokens.contains(&(K::FIELD_WORD, "a-b")), "{tokens:?}");
    }

    #[test]
    fn comments_macros_and_strings() {
        assert_eq!(
            kinds("```c ` ``` `m(1)` \"a\\\"b\" 'c' `x`"),
            vec![
                (K::COMMENT, "```c ` ```"),
                (K::MACRO_TOKEN, "`m(1)`"),
                (K::STRING_TOKEN, "\"a\\\"b\""),
                (K::STRING_TOKEN, "'c'"),
                (K::MACRO_TOKEN, "`x`"),
            ]
        );
        assert_eq!(kinds("\"open")[0].0, K::ERROR_TOKEN);
        assert_eq!(kinds("``x`")[0].0, K::ERROR_TOKEN);
    }

    #[test]
    fn a_directive_takes_raw_text() {
        let tokens = kinds("TERM(EventID=4688) x=1");
        assert_eq!(
            tokens[..4],
            [
                (K::IDENT, "TERM"),
                (K::L_PAREN, "("),
                (K::TERM_TEXT_TOKEN, "EventID=4688"),
                (K::R_PAREN, ")"),
            ]
        );
        assert_eq!(tokens[4], (K::IDENT, "x"), "the group stack is balanced");
        let open = kinds("TERM(a b");
        assert_eq!(open[2], (K::TERM_TEXT_TOKEN, "a"));
        assert_eq!(open[3], (K::IDENT, "b"));
    }

    #[test]
    fn signs_split_in_fields_and_sort() {
        let tokens = kinds("| sort -lt, +x");
        assert_eq!(tokens[2], (K::MINUS, "-"));
        assert_eq!(tokens[3], (K::IDENT, "lt"));
        assert_eq!(kinds("| fields - a")[2], (K::MINUS, "-"));
        assert_eq!(kinds("earliest=-1h@h")[2], (K::SEARCH_WORD_TOKEN, "-1h@h"));
    }

    #[test]
    fn a_signed_word_may_start_with_any_character() {
        // The nightly fuzzer (crash-fd275c9b): `slice[1..]` cut inside the
        // first character of a word in `dedup`, `fields` or `sort`.
        for source in [
            "| dedup \u{70f}+a",
            "| sort \u{e9}+x",
            "| fields \u{1f600}+",
            "| dedup \u{70f}",
        ] {
            let lexemes = lex(source);
            assert_eq!(
                lexemes.last().map(|l| usize::from(l.range.end())),
                Some(source.len()),
                "{source:?}"
            );
        }
    }

    #[test]
    fn every_byte_is_in_a_lexeme() {
        for source in [
            "",
            "|",
            "a \u{a0}\u{3000}b",
            "x=\"é\" `m` ```",
            "[[[ ((( ]]] )))",
            "| eval {f}=<<FIELD>> + $tok$",
            "TERM(\"a",
        ] {
            let lexemes = lex(source);
            let mut end = 0usize;
            for l in &lexemes {
                assert_eq!(usize::from(l.range.start()), end, "{source:?}");
                end = usize::from(l.range.end());
                assert!(source.is_char_boundary(end), "{source:?}");
            }
            assert_eq!(end, source.len(), "{source:?}");
        }
    }

    /// The capped length answers what a macro asks of it: whether the text is
    /// no longer than `cap`. Every text of up to seven characters over the
    /// ones that end it, quote it, glue it or are none of those, at every cap.
    #[test]
    fn the_capped_text_length_answers_whether_it_is_over_the_cap() {
        let alphabet = ['`', '"', '\\', ')', '|', 'a', ' ', 'é'];
        for len in 0..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let text: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let exact = term_text_len(&text);
                for cap in 0..=text.len() + 1 {
                    assert_eq!(
                        term_text_len_up_to(&text, cap) <= cap,
                        exact <= cap,
                        "{text:?} capped at {cap}"
                    );
                }
            }
        }
    }

    /// What `string_len`'s memo rests on: where a scan found no closing quote and stopped, no
    /// quote of its kind before that offset closes one either (a quote there is one a backslash
    /// escaped, and the scan from it is the same scan). Every text of up to eight bytes of
    /// quotes, backslashes, line breaks and a letter, in a search and in an expression.
    #[test]
    fn a_failed_string_leaves_no_later_quote_before_it() {
        let alphabet = ['"', '\'', '\\', 'a', '\n'];
        let mut skipped = 0;
        for len in 1..=8_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for in_search in [false, true] {
                    for (at, quote) in source.match_indices(['"', '\'']) {
                        let mut miss = [(0, 0); 2];
                        let kind = usize::from(quote == "'");
                        string_reference(source.split_at(at).1, in_search, &mut miss, at);
                        let (from, to) = miss[kind];
                        if (from, to) == (0, 0) {
                            continue;
                        }
                        assert_eq!(from, at, "{source:?}");
                        for (later, _) in source
                            .match_indices(quote)
                            .filter(|&(l, _)| at < l && l < to)
                        {
                            skipped += 1;
                            assert!(
                                string_reference(
                                    source.split_at(later).1,
                                    in_search,
                                    &mut [(0, 0); 2],
                                    later
                                )
                                .is_none(),
                                "{source:?}: {at}, {later}"
                            );
                        }
                    }
                }
            }
        }
        assert!(skipped > 1_000, "{skipped}");
    }

    /// The proved scan is the reference (the scan as it was, `string_reference`), alone and with the
    /// memos kept across every quote of the text, as the driver keeps them. Every text of up to
    /// eight bytes of quotes, backslashes, a line break and a letter, in a search and in an
    /// expression.
    #[test]
    fn the_proved_string_scan_is_the_reference_with_and_without_its_memo() {
        let alphabet = ['"', '\'', '\\', 'a', '\n'];
        for len in 1..=8_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for in_search in [false, true] {
                    let mut kept = QuoteMemo::new();
                    for (at, _) in source.match_indices(['"', '\'']) {
                        let reference = string_reference(
                            source.split_at(at).1,
                            in_search,
                            &mut [(0, 0); 2],
                            at,
                        );
                        let alone = string_len(&source, at, in_search, &mut QuoteMemo::new());
                        let with_memo = string_len(&source, at, in_search, &mut kept);
                        assert_eq!(alone, reference, "{source:?} at {at}");
                        assert_eq!(with_memo, reference, "{source:?} at {at}, with the memo");
                    }
                }
            }
        }
    }

    /// What `compound_len`'s memo rests on: where a scan found no compound, no start between its
    /// start and its first quoted part or escape finds one either. Every text of up to eight
    /// bytes of quotes, backslashes, `=`, a space and a letter.
    #[test]
    fn no_compound_before_the_first_quoted_part_of_a_scan_that_found_none() {
        let alphabet = ['"', '\\', '=', ' ', 'a', 'é'];
        let mut skipped = 0;
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let (found, _, clear) = compound_len(&source);
                if found.is_some() {
                    continue;
                }
                for start in source
                    .char_indices()
                    .map(|(i, _)| i)
                    .filter(|&i| 0 < i && i < clear)
                {
                    skipped += 1;
                    assert_eq!(
                        compound_len(source.split_at(start).1).0,
                        None,
                        "{source:?} at {start}"
                    );
                }
            }
        }
        assert!(skipped > 1_000, "{skipped}");
    }

    /// The bytes `white_space_at` reads are `char::is_whitespace`'s (Unicode's `White_Space`)
    /// for every `char`, alone and with a character after it.
    #[test]
    fn white_space_at_is_char_is_whitespace() {
        let mut buf = [0_u8; 8];
        for c in '\0'..=char::MAX {
            let n = c.encode_utf8(&mut buf).len();
            buf[n] = b'a';
            assert_eq!(is_white_space_at(&buf[..n], 0), c.is_whitespace(), "{c:?}");
            assert_eq!(is_white_space_at(&buf[..=n], 0), c.is_whitespace(), "{c:?}");
        }
    }

    /// The proved compound scan is the reference (`compound_len`, the scan as it was), alone
    /// and with one memo kept across every start of the text, as the driver keeps it. Every
    /// text of up to seven characters of quotes, backslashes, `=`, a space, a letter, `é`,
    /// U+3000 and a line feed.
    #[test]
    fn the_proved_compound_scan_is_the_reference_with_and_without_its_memo() {
        let alphabet = ['"', '\\', '=', ' ', 'a', 'é', '\u{3000}', '\n'];
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let mut kept = NoCompound::new();
                for (at, _) in source.char_indices() {
                    let (reference, scanned, clear) = compound_len(source.split_at(at).1);
                    let (found, end, first) = compound_scan(&source, at);
                    assert_eq!(
                        (found.then_some(end - at), end - at, first - at),
                        (reference, scanned, clear),
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        compound_at(&source, at, &mut NoCompound::new()).0,
                        reference,
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        compound_at(&source, at, &mut kept).0,
                        reference,
                        "{source:?} at {at}, with the memo"
                    );
                }
            }
        }
    }

    /// `\"` repeated, then a backslash and a line feed: the scan from the first quote stops
    /// at the line break, and so would the scan from each `\"` after it (a backslash before a
    /// line break did not make the scan remember where it stopped: quadratic before #2639).
    #[test]
    fn a_string_cut_by_a_line_break_is_read_once() {
        for (head, quote) in [
            ("index=main x=", '"'),
            ("| eval x=if(a=", '"'),
            ("index=main x=", '\''),
        ] {
            for pairs in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}{quote}{}\\\n", format!("\\{quote}").repeat(pairs));
                STRING_READS.with(|n| n.set(0));
                let lexemes = lex(&source);
                let reads = STRING_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 2 * source.len(),
                    "{pairs}: {reads} reads, {} bytes",
                    source.len()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// A `'` string that a word continues (`'a\'a\'a'c`) is a word, which a command that takes
    /// names stops at each quote (`narrow_words`): the next token starts at the escaped quote
    /// inside, whose scan reads to the same closing quote and is a word again. Each was read
    /// to the end (quadratic in the string) before #2639.
    #[test]
    fn a_continued_string_is_read_once() {
        for head in ["| fields ", "| table ", "index=main "] {
            for pairs in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}'{}a'c", "a\\'".repeat(pairs));
                STRING_READS.with(|n| n.set(0));
                let lexemes = lex(&source);
                let reads = STRING_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 2 * source.len(),
                    "{head}{pairs}: {reads} reads, {} bytes",
                    source.len()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// `a=` repeated, then a quoted part: no compound starts from the first `=`, and none
    /// from any `=` after it before the quoted part, so the scan is not repeated (it was from
    /// each `=`: quadratic before #2639).
    #[test]
    fn a_compound_scan_that_ends_in_a_quoted_part_is_read_once() {
        for tail in ["\"b\"", "\"b\" "] {
            for pairs in [1_000_usize, 10_000, 20_000] {
                let source = format!("| inputlookup x={}{tail}", "a=".repeat(pairs));
                COMPOUND_READS.with(|n| n.set(0));
                let lexemes = lex(&source);
                let reads = COMPOUND_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 2 * source.len(),
                    "{pairs}: {reads} reads, {} bytes",
                    source.len()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    #[test]
    fn scans_read_multi_byte_text() {
        assert_eq!(callword_len("now()😀"), Some(5));
        assert_eq!(callword_len("é()"), None);
        assert_eq!(term_text_len("é😀 x"), "é😀".len());
        assert_eq!(term_text_len("é\"😀 )\"😀) x"), "é\"😀 )\"😀".len());
        assert_eq!(term_text_len("😀|x"), "😀".len());
        assert_eq!(
            compound_len("a=\"é\"😀\\é x"),
            (Some("a=\"é\"😀\\é".len()), "a=\"é\"😀\\é".len(), 2)
        );
        assert_eq!(compound_len("é😀 x"), (None, "é😀".len(), "é😀".len()));
        // A quoted part last: no compound, and no start before it makes one.
        assert_eq!(
            compound_len("é=a\"b\" x"),
            (None, "é=a\"b\"".len(), "é=a".len())
        );
        assert_eq!(after_first("😀é"), "é");
        assert_eq!(after_first(""), "");
        // A word cut at its quote, and at a `+` after its first character.
        let source = "| rename é😀'x' as y | fields + \u{70f}+é";
        let text: String = kinds(source).iter().map(|(_, text)| *text).collect();
        assert_eq!(text, source.replace(' ', ""));
    }
}
