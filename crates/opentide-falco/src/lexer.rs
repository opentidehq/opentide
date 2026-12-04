//! Falco's lexer, on logos. It is context free: libsinsp and tree-sitter lex a
//! condition by what the grammar expects next (`<5` is an operator and a value
//! after a field, one word in a value), so the lexer cuts the source into
//! small pieces and the parser glues the ones that make a bare string or a
//! field argument.

use crate::syntax::SyntaxKind;
use SyntaxKind as K;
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

/// The transformers libsinsp lexes together with their `(`.
const TRANSFORMERS: [&str; 9] = [
    "tolower", "toupper", "b64", "basename", "len", "join", "concat", "getopt", "val",
];

/// The lexer. Whitespace is the grammar's `extras`: the blanks libsinsp
/// reads, plus the vertical tab and the form feed, POSIX spaces where
/// libsinsp's cursor stops (`cst.rs` follows it there).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Token {
    #[regex(r"[ \t\r\n\x0b\x0c\x08]+")]
    Whitespace,
    #[token("\"", |lex| quoted(lex, b'"'))]
    #[token("'", |lex| quoted(lex, b'\''))]
    QuotedString,
    /// A name, its `.name` parts, and a transformer's `(`: scanned by a loop
    /// ([`word`]), not a repeated group (see the crate's `tests/long_runs.rs`).
    #[regex(r"[A-Za-z][A-Za-z0-9_]*", word)]
    Word,
    #[regex(r"0[xX][0-9a-fA-F]+")]
    #[regex(r"[+-]?[0-9]+(\.[0-9]*)?([eE][+-][0-9]+)?")]
    Number,
    #[token("(")]
    LParen,
    #[token(")")]
    RParen,
    #[token("[")]
    LBracket,
    #[token("]")]
    RBracket,
    #[token(",")]
    Comma,
    #[token("=")]
    Eq,
    #[regex("[^ \t\r\n\x0b\x0c\x08\"'()\\[\\],=A-Za-z0-9]")]
    Other,
}

/// The rest of a name: `.part` groups, then the `(` of a transformer.
fn word(lex: &mut logos::Lexer<'_, Token>) {
    let mut taken = 0;
    loop {
        let rest = lex.remainder().as_bytes();
        let Some((&b'.', after)) = rest.get(taken..).and_then(<[u8]>::split_first) else {
            break;
        };
        if !after.first().is_some_and(u8::is_ascii_alphabetic) {
            break;
        }
        let part = after
            .iter()
            .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
            .count();
        taken += 1 + part;
    }
    lex.bump(taken);
    let name = lex.slice();
    if lex.remainder().starts_with('(') && TRANSFORMERS.contains(&name) {
        lex.bump(1);
    }
}

verus! {

// The quote scan and its memo are proved with Verus (#2639,
// `.agents/skills/verus/SKILL.md`), over the lexer's text as bytes: the scan
// with the memo returns the closing quote the scan without it finds
// (`first_close`), for every memo `memo_ok` holds of, and leaves a memo it
// holds of. logos is modelled at the edge: the callback below hands the
// kernel the text, the offset after the opening quote and the memo, and bumps
// by what it returns. The delimiters are ASCII, which never occurs inside a
// longer character, so a byte at a time reads what a character at a time did.

/// Whether the delimiter at `i` closes a string: no backslash comes right
/// before it (libsinsp's `prev`, which starts as the delimiter, so `""` is a
/// string and `"\"` is not).
pub open spec fn closes(b: Seq<u8>, d: u8, i: int) -> bool {
    b[i] == d && (i == 0 || b[i - 1] != 0x5Cu8)
}

/// The first delimiter at or after `j` that closes a string: the reference
/// scan, with no memo.
pub open spec fn first_close(b: Seq<u8>, d: u8, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        None
    } else if closes(b, d, j) {
        Some(j)
    } else {
        first_close(b, d, j + 1)
    }
}

/// A scan that finds no closing delimiter from `j` finds none from a later
/// start either: `closes` depends on the text alone.
proof fn lemma_none_from(b: Seq<u8>, d: u8, j: int, k: int)
    requires
        0 <= j <= k,
        first_close(b, d, j) is None,
    ensures
        first_close(b, d, k) is None,
    decreases k - j,
{
    if j < k && j < b.len() {
        lemma_none_from(b, d, j + 1, k);
    }
}

/// What the memo says of the text `b`: `left` is a count of bytes left to the
/// end, and every scan that starts after a `d` within the last `left` bytes
/// finds no closing delimiter. A scan starts right after a `d`, which is no
/// backslash, so it reads what the failed scan read from there. Lengths to
/// the end, because opentide-parse restarts logos on the rest of the text
/// after an error: the offset of a fresh lexer is not the source's.
pub open spec fn memo_ok(b: Seq<u8>, d: u8, left: usize) -> bool {
    forall|k: int|
        1 <= k <= b.len() && b.len() - k <= left && #[trigger] b[k - 1] == d ==> first_close(
            b,
            d,
            k,
        ) is None
}

/// A fresh lexer restarts on the text after an error: the memo's facts are
/// true of the text from `base` on as they were of the whole.
proof fn lemma_memo_restart(b: Seq<u8>, d: u8, left: usize, base: int)
    requires
        0 <= base <= b.len(),
        memo_ok(b, d, left),
    ensures
        memo_ok(b.subrange(base, b.len() as int), d, left),
{
    let t = b.subrange(base, b.len() as int);
    assert forall|k: int|
        1 <= k <= t.len() && t.len() - k <= left && #[trigger] t[k - 1] == d implies first_close(
        t,
        d,
        k,
    ) is None by {
        assert(t[k - 1] == b[base + k - 1]);
        lemma_restart_close(b, d, base, k);
    }
}

/// From `k` (at least 1) the scan reads the same bytes in the text from `base`
/// on as in the whole.
proof fn lemma_restart_close(b: Seq<u8>, d: u8, base: int, k: int)
    requires
        0 <= base <= b.len(),
        1 <= k <= b.len() - base,
    ensures
        first_close(b.subrange(base, b.len() as int), d, k) == match first_close(b, d, base + k) {
            Some(e) => Some(e - base),
            None => None,
        },
    decreases b.len() - base - k,
{
    let t = b.subrange(base, b.len() as int);
    if k < t.len() {
        assert(t[k] == b[base + k]);
        assert(t[k - 1] == b[base + k - 1]);
        if !closes(t, d, k) {
            lemma_restart_close(b, d, base, k + 1);
        }
    }
}

/// What a scan answers: where the string ends (after its closing delimiter),
/// how many bytes it read, and the memo after it.
pub struct Scan {
    /// The index after the closing delimiter, or none.
    pub end: Option<usize>,
    /// The bytes the scan read.
    pub read: usize,
    /// The memo after the scan.
    pub left: usize,
}

/// The scan of the string whose body starts at `m`, after its opening `d` (a
/// quote), in the lexer's text, through the memo `left`. Unclosed, it reads to
/// the end once and remembers where from; a scan from a delimiter inside that
/// range sees the same bytes with the same `prev`, and fails too. So
/// `"\"\"\"…` without a closing quote, an error at each quote, is read once
/// rather than once per quote.
pub fn quote_end(text: &str, m: usize, d: u8, left: usize) -> (r: Scan)
    requires
        1 <= m <= text.spec_bytes().len(),
        text.spec_bytes()[m as int - 1] == d,
        d == 0x22u8 || d == 0x27u8,
        memo_ok(text.spec_bytes(), d, left),
    ensures
        memo_ok(text.spec_bytes(), d, r.left),
        r.end matches Some(e) ==> first_close(text.spec_bytes(), d, m as int) == Some(e as int - 1)
            && m < e <= text.spec_bytes().len() && is_char_boundary(text.spec_bytes(), e as int)
            && r.read == e - m,
        r.end is None ==> first_close(text.spec_bytes(), d, m as int) is None,
        // A scan that reads is the first of its memo: from nothing it remembers
        // where it started, and one the memo covers reads nothing.
        r.end is None ==> if text.spec_bytes().len() - m <= left {
            r.read == 0 && r.left == left
        } else {
            r.read == text.spec_bytes().len() - m && r.left == text.spec_bytes().len() - m
        },
        r.end is Some ==> r.left == left,
{
    let b = text.as_bytes();
    let len = b.len();
    if len - m <= left {
        proof {
            // The memo's fact at `m`.
            assert(b@[m as int - 1] == d);
        }
        return Scan { end: None, read: 0, left };
    }
    let mut i = m;
    while i < len
        invariant
            m <= i <= len,
            len == b@.len(),
            b@ == text.spec_bytes(),
            d == 0x22u8 || d == 0x27u8,
            memo_ok(b@, d, left),
            1 <= m,
            b@[m as int - 1] == d,
            first_close(b@, d, i as int) == first_close(b@, d, m as int),
            i > m ==> !closes(b@, d, i as int - 1),
        decreases len - i,
    {
        // `b[i - 1]` is the byte before: `prev`, which is the delimiter at `m`.
        if b[i] == d && b[i - 1] != b'\\' {
            proof {
                encode_utf8_valid_utf8(text@);
                assert(b@[i as int] == d);
                assert(b@[i as int] < 0x80u8);
                lemma_ascii_char(b@, i as int);
            }
            return Scan { end: Some(i + 1), read: i + 1 - m, left };
        }
        i += 1;
    }
    proof {
        lemma_none_from(b@, d, m as int, m as int);
        assert forall|k: int|
            1 <= k <= b@.len() && b@.len() - k <= (len - m) as usize && #[trigger] b@[k - 1]
                == d implies first_close(b@, d, k) is None by {
            lemma_none_from(b@, d, m as int, k);
        }
    }
    Scan { end: None, read: len - m, left: len - m }
}

/// The memo's potential and the reads it pays for (#1231). `left0 + left1`
/// is what the two delimiters' memos hold; `pos` is where the lexer is.
/// Every memo is zero or reaches the end from `pos` on (`wf`), so a scan
/// that reads from the end of an unclosed string is the first of its
/// delimiter: every read is paid by a byte the lexer moves over or by the
/// memo it writes.
pub open spec fn wf(reads: int, left0: usize, left1: usize, pos: int, len: int) -> bool {
    &&& 0 <= pos <= len
    &&& left0 == 0 || len - pos <= left0 <= len
    &&& left1 == 0 || len - pos <= left1 <= len
    &&& reads <= pos + left0 + left1
}

/// A scan keeps `wf` (the lexer moves to the end of the string it took, or
/// past the quote it did not): all the reads of a lex are at most three
/// times the text's length, and the first count of the final state is it.
proof fn lemma_reads_step(
    reads: int,
    left0: usize,
    left1: usize,
    pos: int,
    len: int,
    slot: int,
    r_end: Option<int>,
    read: int,
    left_after: usize,
    pos_after: int,
)
    requires
        wf(reads, left0, left1, pos, len),
        0 <= pos < len,
        slot == 0 || slot == 1,
        // The scan's answer, as `quote_end` gives it, for `m == pos + 1`.
        match r_end {
            Some(e) => read == e - (pos + 1) && pos + 1 < e <= len && pos_after == e,
            None => (if len - (pos + 1) <= (if slot == 0 { left0 } else { left1 }) {
                read == 0 && left_after == (if slot == 0 { left0 } else { left1 })
            } else {
                read == len - (pos + 1) && left_after == len - (pos + 1)
            }) && pos_after == pos + 1,
        },
        r_end is Some ==> left_after == (if slot == 0 { left0 } else { left1 }),
    ensures
        wf(
            reads + read,
            if slot == 0 { left_after } else { left0 },
            if slot == 1 { left_after } else { left1 },
            pos_after,
            len,
        ),
{
}

/// The lexer moving on, past bytes where no quote opens, keeps `wf`.
proof fn lemma_reads_move(reads: int, left0: usize, left1: usize, pos: int, pos_after: int, len: int)
    requires
        wf(reads, left0, left1, pos, len),
        pos <= pos_after <= len,
    ensures
        wf(reads, left0, left1, pos_after, len),
{
}

/// At the end of the text the reads are at most three per byte.
proof fn lemma_reads_total(reads: int, left0: usize, left1: usize, len: int)
    requires
        wf(reads, left0, left1, len, len),
    ensures
        reads <= 3 * len,
{
}

} // verus!

thread_local! {
    /// Per delimiter (`"`, `'`), the bytes left after the opening quote of the
    /// last scan that found no closing quote: the kernel's memo (`quote_end`,
    /// `memo_ok`). Lengths to the end, because opentide-parse restarts logos
    /// on the rest of the text after an error: the offset of a fresh lexer is
    /// not the source's.
    static UNCLOSED: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    /// The bytes [`quoted`] read on this thread: [`quoted_bytes_scanned`].
    static SCANNED: Cell<usize> = const { Cell::new(0) };
}

/// How many bytes the lexer read on this thread looking for a quote's
/// closing delimiter: a test bounds it by the input's length, so a scan per
/// quote to the end of the text cannot come back unnoticed (a work count, not
/// a wall clock).
pub(crate) fn quoted_bytes_scanned() -> usize {
    SCANNED.with(Cell::get)
}

/// The rest of a quoted string after its opening `delimiter`: the verified
/// kernel `quote_end` over the lexer's text, on the memo of this thread. logos
/// is the edge: it gives the text and where the opening quote ended, and moves
/// on by what this bumps. Unclosed, the quote alone is an error.
fn quoted(lex: &mut logos::Lexer<'_, Token>, delimiter: u8) -> bool {
    let text = lex.source();
    let after = text.len() - lex.remainder().len();
    let slot = usize::from(delimiter == b'\'');
    let mut all = UNCLOSED.with(Cell::get);
    let scan = quote_end(text, after, delimiter, all[slot]);
    all[slot] = scan.left;
    UNCLOSED.with(|u| u.set(all));
    SCANNED.with(|n| n.set(n.get() + scan.read));
    match scan.end {
        Some(end) => {
            lex.bump(end - after);
            true
        }
        None => false,
    }
}

/// Lexes `source`.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    UNCLOSED.with(|u| u.set([0; 2]));
    split_glued_transformers(
        source,
        opentide_parse::lex::<Token>(source, |token, text| {
            match token {
                Ok(Token::Whitespace) => K::Whitespace,
                Ok(Token::QuotedString) => K::QuotedString,
                Ok(Token::Word) => {
                    if text.ends_with('(') {
                        K::TransformerName
                    } else if text.contains('.') {
                        K::FieldName
                    } else {
                        K::Identifier
                    }
                }
                Ok(Token::Number) => K::Number,
                Ok(Token::LParen) => K::LParen,
                Ok(Token::RParen) => K::RParen,
                Ok(Token::LBracket) => K::LBracket,
                Ok(Token::RBracket) => K::RBracket,
                Ok(Token::Comma) => K::Comma,
                Ok(Token::Eq) => K::Eq,
                Ok(Token::Other) => K::Other,
                Err(()) => K::ErrorToken,
            }
            .raw()
        }),
    )
}

/// The operators libsinsp lexes as a prefix of the word that starts where an
/// operator may stand (`lex_operator_list` without a trailing blank), in its
/// order: `exists`, then the list operators.
const PREFIX_OPERATORS: [&str; 4] = ["exists", "intersects", "in", "pmatch"];

/// The cuts the context-free lexer leaves to its caller, where libsinsp's
/// lexer reads on from the grammar's position:
///
/// - a transformer's name that touches a character of a bare string (`{val(`,
///   `5len(`) is the end of that string and a `(`: the grammar's bare string
///   stops at `(`, and a transformer's name starts a token. After the
///   operator `<` or `>` it is a transformer;
/// - a word right after a field or a transformer starts with the operator it
///   spells: `inv` is `in` and `v`, `existsand` is `exists` and `and`,
///   because libsinsp matches `exists` and the list operators as prefixes.
fn split_glued_transformers(source: &str, lexemes: Vec<Lexeme>) -> Vec<Lexeme> {
    let glues = |kind: rowan::SyntaxKind| {
        [K::Other, K::Number, K::LBracket, K::RBracket]
            .map(K::raw)
            .contains(&kind)
    };
    let text = |l: &Lexeme| {
        source
            .get(std::ops::Range::<usize>::from(l.range))
            .unwrap_or("")
    };
    let mut out: Vec<Lexeme> = Vec::with_capacity(lexemes.len());
    let mut lexemes = lexemes.into_iter().peekable();
    while let Some(l) = lexemes.next() {
        let touching = out
            .last()
            .is_some_and(|prev| prev.range.end() == l.range.start() && glues(prev.kind));
        if l.kind == K::TransformerName.raw() && touching && !after_number_operator(source, &out) {
            let paren = l.range.end() - rowan::TextSize::from(1);
            out.push(Lexeme {
                kind: K::Identifier.raw(),
                range: rowan::TextRange::new(l.range.start(), paren),
            });
            out.push(Lexeme {
                kind: K::LParen.raw(),
                range: rowan::TextRange::new(paren, l.range.end()),
            });
        } else if (l.kind == K::Identifier.raw() || l.kind == K::FieldName.raw())
            && out
                .iter()
                .rev()
                .find(|prev| prev.kind != K::Whitespace.raw())
                .is_some_and(|prev| {
                    [K::FieldName, K::RBracket, K::RParen]
                        .map(K::raw)
                        .contains(&prev.kind)
                })
            && let Some(op) = PREFIX_OPERATORS
                .iter()
                .find(|op| text(&l).starts_with(**op))
            && text(&l).len() > op.len()
        {
            let cut = l.range.start() + rowan::TextSize::try_from(op.len()).unwrap_or_default();
            out.push(Lexeme {
                kind: K::Identifier.raw(),
                range: rowan::TextRange::new(l.range.start(), cut),
            });
            let rest = rowan::TextRange::new(cut, l.range.end());
            // `inval(`: the operator and a transformer.
            let paren = lexemes.next_if(|next| {
                l.kind == K::Identifier.raw()
                    && next.kind == K::LParen.raw()
                    && next.range.start() == l.range.end()
            });
            match paren {
                Some(paren)
                    if TRANSFORMERS.contains(
                        &source
                            .get(std::ops::Range::<usize>::from(rest))
                            .unwrap_or(""),
                    ) =>
                {
                    out.push(Lexeme {
                        kind: K::TransformerName.raw(),
                        range: rowan::TextRange::new(cut, paren.range.end()),
                    });
                }
                paren => {
                    // The rest is lexed on its own: `x`, `x.y`, `1` and `e`,
                    // `_` and `a`.
                    let piece = source
                        .get(std::ops::Range::<usize>::from(rest))
                        .unwrap_or("");
                    out.extend(lex(piece).into_iter().map(|inner| Lexeme {
                        kind: inner.kind,
                        range: inner.range + cut,
                    }));
                    out.extend(paren);
                }
            }
        } else {
            out.push(l);
        }
    }
    out
}

/// Whether the last lexeme of `out` is a `<` or `>` that stands as an
/// operator: after blank or a field, not in the middle of a bare string.
fn after_number_operator(source: &str, out: &[Lexeme]) -> bool {
    let Some((last, before)) = out.split_last().map(|(l, rest)| (l, rest.last())) else {
        return false;
    };
    let is = |l: &Lexeme, c: &str| source.get(std::ops::Range::<usize>::from(l.range)) == Some(c);
    (is(last, "<") || is(last, ">"))
        && before.is_none_or(|before| {
            [K::Whitespace, K::FieldName, K::RBracket, K::RParen]
                .map(K::raw)
                .contains(&before.kind)
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(source: &str) -> Vec<(SyntaxKind, &str)> {
        lex(source)
            .iter()
            .map(|l| {
                (
                    SyntaxKind::from_raw(l.kind),
                    source.get(std::ops::Range::<usize>::from(l.range)).unwrap(),
                )
            })
            .collect()
    }

    #[test]
    fn names_numbers_and_transformers() {
        assert_eq!(
            kinds("proc.aname[2] tolower(x) len a.b. 0x1F -1.5e+3"),
            vec![
                (K::FieldName, "proc.aname"),
                (K::LBracket, "["),
                (K::Number, "2"),
                (K::RBracket, "]"),
                (K::Whitespace, " "),
                (K::TransformerName, "tolower("),
                (K::Identifier, "x"),
                (K::RParen, ")"),
                (K::Whitespace, " "),
                (K::Identifier, "len"),
                (K::Whitespace, " "),
                (K::FieldName, "a.b"),
                (K::Other, "."),
                (K::Whitespace, " "),
                (K::Number, "0x1F"),
                (K::Whitespace, " "),
                (K::Number, "-1.5e+3"),
            ]
        );
        // `xtolower(` is one word, not a transformer.
        assert_eq!(kinds("xtolower(")[0], (K::Identifier, "xtolower"));
    }

    #[test]
    fn a_transformer_touching_a_string_is_its_end_and_a_paren() {
        assert_eq!(
            kinds("{val(x"),
            vec![
                (K::Other, "{"),
                (K::Identifier, "val"),
                (K::LParen, "("),
                (K::Identifier, "x"),
            ]
        );
        assert_eq!(kinds(" val(")[1], (K::TransformerName, "val("));
    }

    #[test]
    fn quotes_close_unless_escaped() {
        assert_eq!(kinds(r#""a\"b" 'c'"#)[0], (K::QuotedString, r#""a\"b""#));
        assert_eq!(kinds(r#""""#), vec![(K::QuotedString, r#""""#)]);
        // libsinsp: a quote after a backslash never closes, even `"\\"`.
        assert_eq!(kinds(r#""a\\""#)[0].0, K::ErrorToken);
        assert_eq!(kinds("\"abc")[0].0, K::ErrorToken);
        assert_eq!(kinds("'it's'")[0], (K::QuotedString, "'it'"));
    }

    /// The first byte of each quote's lexeme is judged as libsinsp's scan
    /// judges it, whatever the failed scans before it remembered: every text of
    /// up to seven bytes of quotes, backslashes and blanks.
    #[test]
    fn remembered_failures_agree_with_a_scan_from_each_quote() {
        // The scan with no memory: from the quote, to the first delimiter no
        // backslash comes before (the opening quote counts as the byte before
        // the first one).
        let naive = |rest: &str, delimiter: u8| {
            let mut prev = delimiter;
            rest.bytes().enumerate().find_map(|(i, b)| {
                let closes = b == delimiter && prev != b'\\';
                prev = b;
                closes.then_some(i + 1)
            })
        };
        let alphabet = ['"', '\'', '\\', 'a', ' '];
        let mut checked = 0;
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for l in lex(&source) {
                    let start = usize::from(l.range.start());
                    let end = usize::from(l.range.end());
                    let Some(&delimiter) = source.as_bytes().get(start) else {
                        continue;
                    };
                    if !matches!(delimiter, b'"' | b'\'') {
                        continue;
                    }
                    checked += 1;
                    let rest = source.get(start + 1..).unwrap_or_default();
                    match naive(rest, delimiter) {
                        Some(n) => assert_eq!(
                            (l.kind, end),
                            (K::QuotedString.raw(), start + 1 + n),
                            "{source:?} at {start}"
                        ),
                        None => assert_eq!(
                            (l.kind, end),
                            (K::ErrorToken.raw(), start + 1),
                            "{source:?} at {start}"
                        ),
                    }
                }
            }
        }
        assert!(checked > 100_000, "{checked}");
    }
}
