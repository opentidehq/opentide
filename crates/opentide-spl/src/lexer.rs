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
use opentide_parse::{ByteSet, Escape, Lexeme, QuoteRule, Skip, push_lexeme};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    lemma_tiles_push, lexeme_span, quoted_ref as kernel_quoted_ref, tiled, tiles,
};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    backslashes_before, lead_width, lemma_ascii_char, lemma_char_end, lemma_char_within, no_work,
    paid,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
};

/// What a backtick starts.
#[cfg(test)]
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
/// optional arguments in parentheses that may hold anything but a backtick no
/// backslash escapes, and a closing backtick. The scan as it was before it was proved (#2735), kept as the
/// tests' reference for [`scan_tick_at`].
#[cfg(test)]
fn scan_tick(s: &str) -> Option<(Tick, usize)> {
    let bytes = s.as_bytes();
    let run = bytes.iter().take_while(|&&b| b == b'`').count();
    if run >= 3 {
        let mut j = 3;
        while j + 3 <= bytes.len() {
            if &bytes[j..j + 3] == b"```" {
                return Some((Tick::Comment, j + 3));
            }
            j += 1;
        }
        return None;
    }
    if run != 1 {
        return None;
    }
    let mut escaped = false;
    let close = 1 + bytes[1..].iter().position(|b| {
        let closes = *b == b'`' && !escaped;
        escaped = *b == b'\\' && !escaped;
        closes
    })?;
    let call = s.get(1..close)?.trim_matches([' ', '\t']);
    let name = call
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    let args = call.get(name..)?;
    (name > 0
        && (args.is_empty() || (args.len() > 1 && args.starts_with('(') && args.ends_with(')'))))
    .then_some((Tick::Macro, close + 1))
}

/// The dotted segments of a name (`a.b.c`): a callback, because logos'
/// generated code for a repeated group recurses once per repetition and
/// aborts the process on a long token.
fn ident_tail<'s, T: Logos<'s, Source = str>>(lex: &mut Lexer<'s, T>) {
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
/// escapes any character), or `None` when it is not closed. In a search a `'`
/// string that a word continues (`'ab'cd`) is that word, as the longest match was in the old
/// lexer. The scan is [`string_at`], proved (#2639): a scan that finds no closing quote records
/// where it stopped (per quote kind), so a source of unclosed quotes stays linear.
#[cfg(test)]
fn string_len(source: &str, pos: usize, in_search: bool, memo: &mut QuoteMemo) -> Option<usize> {
    if !matches!(source.as_bytes().get(pos), Some(b'"' | b'\'')) {
        return None;
    }
    let (end, read) = string_at(source, pos, in_search, memo);
    count_string_reads(read);
    end.map(|end| end - pos)
}

/// Whether a word continues after the string that ends at `end` of `s`: no
/// stop byte and no white space starts there (`word_stops`).
#[verus_spec(r =>
    requires
        is_char_boundary(s.spec_bytes(), end as int),
    ensures
        r == continues(s.spec_bytes(), end as int),
)]
fn word_continues(s: &str, end: usize) -> bool {
    !word_stops(s.as_bytes(), end)
}

/// SPL's `"` string for the toolkit's quote scanner (#2916): a backslash
/// takes any byte, a line feed included (#5018), and no byte stops it.
#[verus_verify]
pub(crate) const DOUBLE: QuoteRule = QuoteRule {
    delim: 0x22,
    escape: Escape::Backslash,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// SPL's `'` string: as [`DOUBLE`], under `'`.
#[verus_verify]
pub(crate) const SINGLE: QuoteRule = QuoteRule {
    delim: 0x27,
    escape: Escape::Backslash,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// The memos of a source's two kinds of quote: the toolkit's [`Skip`] under
/// [`DOUBLE`] and [`SINGLE`].
#[verus_verify]
#[derive(Clone, Copy)]
struct QuoteMemo {
    double: Skip,
    single: Skip,
}

#[verus_verify]
impl QuoteMemo {
    /// The memos that say nothing.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] r.double.wf(b, DOUBLE),
            forall|b: Seq<u8>| #[trigger] r.single.wf(b, SINGLE),
            r.double.last() == 0,
            r.single.last() == 0,
            r.double.work() == no_work(),
            r.single.work() == no_work(),
    )]
    fn new() -> Self {
        QuoteMemo {
            double: Skip::new(),
            single: Skip::new(),
        }
    }
}

/// The scan of the string at the quote at `start` of `s`: `quote_end` with
/// the memo of the quote's kind.
#[verus_spec(r =>
    requires
        old(memo).double.wf(s.spec_bytes(), DOUBLE),
        old(memo).single.wf(s.spec_bytes(), SINGLE),
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x22u8 || s.spec_bytes()[start as int] == 0x27u8,
        s.spec_bytes()[start as int] == 0x22u8 ==> old(memo).double.last() <= start,
        s.spec_bytes()[start as int] == 0x27u8 ==> old(memo).single.last() <= start,
    ensures
        final(memo).double.wf(s.spec_bytes(), DOUBLE),
        final(memo).single.wf(s.spec_bytes(), SINGLE),
        opt(r.0) == string_ref(s.spec_bytes(), s.spec_bytes()[start as int], in_search, start as int),
        r.0 matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        s.spec_bytes()[start as int] == 0x22u8 ==> final(memo).single == old(memo).single,
        s.spec_bytes()[start as int] == 0x22u8 ==> final(memo).double.last() == match r.0 {
            Some(e) => e as int,
            None => start as int + 1,
        },
        s.spec_bytes()[start as int] == 0x27u8 ==> final(memo).single.last() == match r.0 {
            Some(e) => e as int,
            None => start as int + 1,
        },
        s.spec_bytes()[start as int] == 0x27u8 ==> final(memo).double == old(memo).double,
        s.spec_bytes()[start as int] == 0x22u8 ==> paid(
            2,
            old(memo).double.work(),
            final(memo).double.work(),
            start as int,
            start as int + 1,
        ),
        s.spec_bytes()[start as int] == 0x27u8 ==> paid(
            2,
            old(memo).single.work(),
            final(memo).single.work(),
            start as int,
            start as int + 1,
        ),
)]
fn string_at(
    s: &str,
    start: usize,
    in_search: bool,
    memo: &mut QuoteMemo,
) -> (Option<usize>, usize) {
    let b = s.as_bytes();
    if b[start] == b'\'' {
        quote_end(s, start, b'\'', in_search, &mut memo.single)
    } else {
        quote_end(s, start, b'"', in_search, &mut memo.double)
    }
}

#[cfg(test)]
/// The string scan as it was before it was proved (#2639), kept as the tests' reference: the
/// length of the string at the start of `s`, quoted with `"` or `'`
/// (a backslash escapes any character), or `None` when it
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
                Some(_) => i += 2,
                // A backslash that ends the text ends this string where it stands.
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
        if next.is_some_and(|c| !is_blank(c) && !"\"()[]|=<>!,`".contains(c)) {
            return None;
        }
    }
    Some(end)
}

/// The length of a call word (`now()`) at the start of `s`.
#[cfg(test)]
fn callword_len(s: &str) -> Option<usize> {
    let rest = s.trim_start_matches(|c: char| c.is_ascii_alphabetic() || c == '_');
    let name = s.len() - rest.len();
    (name > 0 && rest.starts_with("()")).then_some(name + 2)
}

/// The length of the identifier at the start of `s`: a name, then dotted
/// segments (`alert.attack`), as `grammar.js` spells `identifier`.
#[cfg(test)]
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
#[cfg(test)]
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
        .find(|c: char| !is_blank(c))
        .unwrap_or(lex.remainder().len());
    lex.bump(n);
}

/// The rest of a search word: characters up to white space or an operator,
/// bracket, quote or backtick (a callback, as [`space_tail`]). One of these that
/// a backslash escapes belongs to the word, white space apart: the backslashes are
/// read as pairs from the word's start (`a=*\"x\"*` is one word, `a=x\\"y` a
/// word and a string, #4030; #5020 for the backtick, #5099 for the others), as
/// the proved `stops_word` has it. Three backticks open a comment whatever is
/// before them.
fn word_tail<'s, T: Logos<'s, Source = str>>(lex: &mut Lexer<'s, T>) {
    let rest = lex.remainder();
    // Whether the character before the next one is a backslash no pair took.
    let mut escaped = lex.slice().ends_with('\\');
    let mut n = rest.len();
    for (at, c) in rest.char_indices() {
        let stop = "\"()[]|=<>!,`".contains(c);
        if stop && escaped && !rest.as_bytes()[at..].starts_with(b"```") {
            escaped = false;
        } else if is_blank(c) || stop {
            n = at;
            break;
        } else {
            escaped = c == '\\' && !escaped;
        }
    }
    lex.bump(n);
}

/// Words, strings and operators of a search, a command's arguments, and a
/// call's arguments in an aggregate. A word is the broad run of characters
/// that break no term; [`classify`] tells what it is.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Search {
    #[regex(r"[ \t\n\x0B\x0C\r]", space_tail)]
    Whitespace,
    #[regex(r#"[^ \t\n\x0B\x0C\r"()\[\]|=<>!,`]"#, word_tail)]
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
/// aggregate: names and operators, each its own token. A dynamic name
/// (`a{b.c}d`), a token name (`$name$`) and a number are not read here:
/// `dynamic_end`, `token_name_end` and `number_end` read them, proved, before
/// this (#2748, #5291); logos reads the rest, and ends none of them past its
/// token and four more bytes.
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Expr {
    #[regex(r"[ \t\n\x0B\x0C\r]", space_tail)]
    Whitespace,
    #[regex(r"[A-Za-z_][A-Za-z0-9_:]*", ident_tail)]
    Ident,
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

/// `Expr` as it was before `Dynamic` and `TokenName` moved out of logos (#2748): the reference
/// that the proved scans and the reduced `Expr` are held to, token for token.
#[cfg(test)]
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum ExprAsBefore {
    #[regex(r"[ \t\n\x0B\x0C\r]", space_tail)]
    Whitespace,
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
                || matches!(
                    b,
                    b'_' | b'.' | b':' | b'@' | b'{' | b'}' | b'$' | b'-' | b'/'
                )
        })
}

/// The length of the raw text of a directive (`TERM(` ...) at the start of
/// `s`: non-space characters up to `)`, `[` or `]`, with quoted parts allowed to hold
/// anything, an unquoted `|` ending it and a backslash taking what is after it.
#[cfg(test)]
fn term_text_len(s: &str) -> usize {
    term_text_len_up_to(s, usize::MAX)
}

/// [`term_text_len`], which stops once the length is more than `cap`: it
/// then returns some length over `cap`, not the exact one. A macro asks only
/// whether the text is no longer than itself, so a run of macros with no
/// space between them reads each one's length, not the rest of the text.
#[cfg(test)]
fn term_text_len_up_to(s: &str, cap: usize) -> usize {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && i <= cap {
        match bytes[i] {
            b')' | b'|' | b'[' | b']' => break,
            b'\\'
                if bytes
                    .get(i + 1)
                    .is_some_and(|b| b.is_ascii() && !is_blank(char::from(*b))) =>
            {
                i += 2;
            }
            b'"' => {
                let mut j = i + 1;
                loop {
                    match bytes.get(j) {
                        None => return i,
                        Some(b'"') => break,
                        Some(b'\\') if j + 1 < bytes.len() => j += 2,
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
                    Some(c) if !is_blank(c) => i += c.len_utf8(),
                    _ => break,
                }
            }
        }
    }
    i
}

// The compound scan and its memo are proved with Verus (#2639): `compound_scan`
// is `compound_ref`, a reference scan over the source's bytes, and
// `compound_at` returns what the scan from its position finds, whatever its
// memo says: a scan that finds no compound met at most one quoted part, its
// last, and a start before that part walks the same units to it
// (`lemma_compound_same`), so the memo skips only starts that find none.
// White space is read from the bytes
// (`blank_at`), which a test holds to ASCII's six white space characters for every
// `char`: nothing at this edge is trusted.

/// `blank_at`, read.
#[verus_spec(r => ensures r == blank_at(b@, i as int))]
fn is_white_space_at(b: &[u8], i: usize) -> bool {
    i < b.len() && ((0x09 <= b[i] && b[i] <= 0x0D) || b[i] == 0x20)
}

/// Whether `c` is white space to Splunk: ASCII's, and none of Unicode's others (`blank_at`).
fn is_blank(c: char) -> bool {
    matches!(c, '\t'..='\r' | ' ')
}

/// How far a scan that stops at the byte `i` (which is not a `"`) has read: up to four bytes.
#[verus_spec(r =>
    requires
        i <= len,
    ensures
        r == if i + 4 < len {
            i + 4
        } else {
            len as int
        },
)]
fn read_four(len: usize, i: usize) -> usize {
    i + core::cmp::min(len - i, 4)
}

/// The compound scan from `start`: `compound_ref`, as `(found, end, clear, reach)`,
/// with `end` where the value ends and `clear` its first quoted unit (or the
/// end), both char boundaries inside the source, and `reach` how far the scan has read
/// (`unit_reach` at `end`: a part that does not close is read to where it fails).
#[expect(
    clippy::many_single_char_names,
    reason = "the names of the reference scan it is proved against"
)]
#[expect(
    clippy::too_many_lines,
    reason = "one loop whose invariants and the reads of each exit are the proof"
)]
#[verus_spec(r =>
    requires
        start <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), start as int),
    ensures
        r.0 == compound_ref(s.spec_bytes(), start as int).0,
        r.1 == compound_ref(s.spec_bytes(), start as int).1,
        r.2 == clear_of(compound_ref(s.spec_bytes(), start as int)),
        start <= r.2 <= r.1 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.1 as int),
        r.3 == unit_reach(s.spec_bytes(), r.1 as int),
)]
fn compound_scan(s: &str, start: usize) -> (bool, usize, usize, usize) {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost bs = b@; }
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    let (mut i, mut prev, mut found, mut first) = (start, false, false, None::<usize>);
    let reach: usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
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
            reach == unit_reach(bs, i as int),
        decreases len - i,
    ))]
    loop {
        if i >= len {
            reach = len;
            break;
        }
        let c = b[i];
        let (width, quoted) = if c == b'"' {
            let mut j = i + 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == bs.len(),
                    b@ == bs,
                    i < j <= len,
                    part_stop(bs, j as int) == part_stop(bs, i as int + 1),
                ensures
                    i < j <= len,
                    part_stop(bs, j as int) == part_stop(bs, i as int + 1),
                    part_stop(bs, j as int) == j as int,
                decreases len - j,
            ))]
            loop {
                if j >= len || b[j] == b'"' {
                    break;
                }
                if b[j] == b'\\' {
                    if j + 1 < len {
                        j += 2;
                    } else {
                        break;
                    }
                } else {
                    j += 1;
                }
            }
            proof! {
                // The walk stopped at `j`: where it closes or fails.
                lemma_part_stop(bs, i as int + 1);
            }
            if j >= len || b[j] != b'"' {
                // The part does not close: the scan has read it up to where it failed.
                reach = if j >= len {
                    len
                } else if len - j > 2 {
                    j + 2
                } else {
                    len
                };
                break;
            }
            proof! {
                lemma_ascii_char(bs, j as int);
            }
            (j + 1 - i, true)
        } else if c == b'\\' {
            if i + 1 < len && b[i + 1] != b'\n' {
                proof! {
                    lemma_ascii_char(bs, i as int);
                    lemma_char_end(bs, i + 1);
                }
                (1 + lead_width_of(b[i + 1]), true)
            } else {
                reach = read_four(len, i);
                break;
            }
        } else if c == b'|' || c == b'[' || c == b']' || c == b'`' || is_white_space_at(b, i) {
            reach = read_four(len, i);
            break;
        } else {
            proof! {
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
    (found, i, clear, reach)
}

/// How many bytes the UTF-8 character whose lead byte is `c` takes.
#[verus_spec(r => ensures r == lead_width(c))]
fn lead_width_of(c: u8) -> usize {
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
                        Some(b'\\') if j + 1 < bytes.len() => j += 2,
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
                Some(c) if !is_blank(c) => (c.len_utf8(), false),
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
    /// The stage is `tstats` or `mstats`.
    tstats: bool,
    /// The `by` clause began (`groupby` too, in `tstats`): a later `where` is a name.
    after_by: bool,
    /// The token just before was the keyword `where` of a tstats.
    after_where: bool,
    /// The class is that of the `where` of a `tstats` or an `inputlookup`.
    clause: bool,
    /// How far the `startswith=(` of a `transaction` was read.
    filter: Filter,
    /// How far the `reset_after=` of a stats command was read.
    reset: Reset,
    /// The next token is of a reset's condition.
    condition: bool,
    /// Significant tokens since the command word (`by` is an aggregate first).
    stage_tokens: u32,
}

/// How far the `startswith=(` or `endswith=(` of a `transaction` was read: what it holds is a search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Filter {
    /// The stage is another command.
    None,
    /// At none of the two options.
    Idle,
    /// `startswith`.
    Named,
    /// `startswith=`.
    Due,
    /// `startswith=(`, to its `)`.
    Open,
}

/// How far `reset_before=` or `reset_after=` was read. What follows is a condition in the language
/// of `eval`, as far as no blank ends it: `reset_after=a-b>1` subtracts. A value that starts with a
/// quote is read as one string (`"("action==\"success\"")"`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reset {
    None,
    /// The option's name.
    Named,
    /// `=`, after which the value is due.
    Due,
    /// The value, and what is glued on.
    Value,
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
            tstats: false,
            after_by: false,
            after_where: false,
            clause: false,
            filter: Filter::None,
            reset: Reset::None,
            condition: false,
            stage_tokens: 0,
            prev: None,
            prev_word: "",
            directive: false,
        }
    }

    /// How the next token is lexed.
    // unproved(pending #5394)
    fn mode(&self) -> Paren {
        match (self.class, self.parens.last()) {
            (Class::Expr, _) => Paren::Expr,
            (_, None) if self.condition => Paren::Expr,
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
// unproved(pending #5394)
fn command_class(word: &str) -> (Class, Spelling) {
    let plain = Spelling::default();
    // A command's name is read in any case, as the parser does (#4691).
    match crate::parser::folded(word).as_ref() {
        // `head`'s argument is an expression: `head (count > 5)`.
        "eval" | "where" | "head" => (Class::Expr, plain),
        // One assignment of `eval`.
        "fieldformat" => (Class::Expr, plain),
        "search" | "metasearch" => (Class::Search, plain),
        "stats" | "eventstats" | "streamstats" | "sistats" | "chart" | "timechart" | "sichart"
        | "sitimechart" | "geostats" => (Class::Agg, plain),
        "tstats" | "mstats" => (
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
        "table" | "fillnull" | "mvexpand" | "makemv" | "outputlookup" | "spath" | "tail" => (
            Class::Generic,
            Spelling {
                narrow_words: true,
                ..plain
            },
        ),
        "rex" => (
            Class::Generic,
            Spelling {
                narrow_words: true,
                patterns: true,
                ..plain
            },
        ),
        "tojson" | "join" | "lookup" | "foreach" => (
            Class::Generic,
            Spelling {
                narrow_words: true,
                field_calls: true,
                ..plain
            },
        ),
        "convert" | "addtotals" | "addcoltotals" | "filldown" | "fieldsummary" => (
            Class::Generic,
            Spelling {
                call_words: true,
                field_calls: true,
                ..plain
            },
        ),
        "inputcsv" => (
            Class::Generic,
            Spelling {
                call_words: true,
                search_where: true,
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
    /// What looks like a call holds fields, which may have a wildcard: `auto(user*)`, `sum(*)`.
    field_calls: bool,
    /// `rex` takes a pattern without quotes, `(?<user>\w+)`: its parentheses are no call's, and its
    /// `<` and `>` compare nothing.
    patterns: bool,
}

/// The length of a tstats prefix field (`dst=`, `*=`) at the start of `s`.
#[cfg(test)]
fn prefix_field_len(s: &str) -> Option<usize> {
    let name = s
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'*'))
        .count();
    (name > 0 && s.as_bytes().get(name) == Some(&b'=')).then_some(name + 1)
}

/// A `&'static str` for the keywords that matter to the lexer's decisions:
/// the word itself when it is one of them, its lower case when that is
/// (`And`, `As`), else `""`.
fn remembered(text: &str) -> &'static str {
    // Asked for every name: most are told by their length.
    if !matches!(text.len(), 2..=6 | 9) {
        return "";
    }
    match text {
        "TERM" => return "TERM",
        "CASE" => return "CASE",
        "PREFIX" => return "PREFIX",
        "IN" => return "IN",
        "AND" => return "AND",
        "OR" => return "OR",
        "NOT" => return "NOT",
        _ => {}
    }
    let mut lower = [0; 9];
    let Some(word) = lower.get_mut(..text.len()) else {
        return "";
    };
    word.copy_from_slice(text.as_bytes());
    word.make_ascii_lowercase();
    match &*word {
        b"prefix" => "prefix",
        b"xor" => "xor",
        b"like" => "like",
        b"eval" => "eval",
        b"in" => "in",
        b"notin" => "notin",
        b"and" => "and",
        b"or" => "or",
        b"not" => "not",
        b"as" => "as",
        b"by" => "by",
        b"over" => "over",
        b"where" => "where",
        b"from" => "from",
        b"output" => "output",
        b"outputnew" => "outputnew",
        b"sortby" => "sortby",
        _ => "",
    }
}

/// Whether the next significant character of `rest` starts an operator
/// (`=`, `<`, `>`, `!=`, `!~`): the word before it is a field, so the stage is
/// a search, not a command. Another `!` negates: `where !(a=1)`.
fn operator_follows(rest: &str) -> bool {
    let equality = |of: &str| ["=", "!=", "!~"].iter().any(|op| of.starts_with(op));
    rest.starts_with(['<', '>']) || equality(rest) || equality(rest.trim_start())
}

#[cfg(test)]
thread_local! {
    /// The bytes the compound scans read on this thread (a work count, not a wall clock).
    static COMPOUND_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The compound scans the guard in `search_token` refused.
    static COMPOUND_REFUSALS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The bytes the string scans read on this thread.
    static STRING_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The bytes the dynamic name and token name scans read on this thread.
    static NAME_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TERM_TAIL_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// `source[from..]`, or the empty text when `from` is not a char boundary of the source (a
/// position the driver never moves to: every token ends on a char boundary, `next_token`).
fn tail(source: &str, from: usize) -> &str {
    source.get(from..).unwrap_or_default()
}

/// The stage tracker: the pipelines open (`[ ... ]`) and what each knows of
/// its stage, and whether the next significant token is the raw text of a
/// directive. `observe` moves it on after every significant token; the
/// scanners read it through adapters that claim nothing.
struct Modes<'s> {
    source: &'s str,
    frames: Vec<Frame>,
    /// The next significant token is the raw text of a directive.
    raw: bool,
}

impl Modes<'_> {
    fn frame(&mut self) -> &mut Frame {
        let last = self.frames.len() - 1;
        &mut self.frames[last]
    }

    /// Whether the name at `start..end` is the `TERM` or `CASE` of a `,TERM(`: a word like another, and
    /// a group after it. Splunk reads a directive after a comma only in parentheses, and in the
    /// `where` of a command that is in no subsearch.
    // unproved(pending #5394)
    #[inline(never)]
    fn after_comma(&mut self, start: usize, end: usize) -> bool {
        if start == 0 || self.source.as_bytes().get(start - 1) != Some(&b',') {
            return false;
        }
        let nested = self.frames.len() > 1;
        let f = self.frame();
        if f.prev != Some((K::COMMA, start)) || f.class != Class::Search {
            return false;
        }
        let top = f.parens.is_empty() && (nested || !f.clause);
        top && matches!(self.source.get(start..end), Some("TERM" | "CASE"))
            && tail(self.source, end).starts_with('(')
    }

    /// Updates the stage tracker after a significant token.
    // unproved(pending #5394)
    fn observe(&mut self, kind: K, start: usize, end: usize) {
        let source = self.source;
        // Only a name, or what starts a stage, is looked at.
        let text = if kind == K::IDENT || self.frame().at_start {
            source.get(start..end).unwrap_or_default()
        } else {
            ""
        };
        self.raw = false;
        let mut raw = false;
        let f = self.frame();
        // In a `tstats`, `reset_after=a*` is a term of its `where`.
        if f.agg && !f.tstats {
            f.follow_reset(kind, text, start);
        }
        if f.begin_stage_or_clause(kind, text, source, end) {
            return;
        }
        match kind {
            K::PIPE => {
                // A pipe ends a reset's condition, glued to it or not.
                f.reset = Reset::None;
                f.after_by = false;
                f.at_start = true;
                f.bare = false;
                f.parens.clear();
                f.directive = false;
                f.class = Class::Search;
                f.spelling = Spelling::default();
                f.clause = false;
                f.filter = Filter::None;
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
                // A nested search is part of a directive's text: `TERM( [ search a ] b)`.
                self.raw = self.frame().directive;
                return;
            }
            // A directive's text goes on to its `)`, past blanks and macros, and a `(` alone is of it.
            K::TERM_TEXT_TOKEN | K::MACRO_TOKEN | K::L_PAREN if f.directive => raw = true,
            K::L_PAREN => raw = f.open_paren(start, tail(source, end)),
            K::R_PAREN => {
                if f.directive {
                    f.directive = false;
                } else {
                    f.parens.pop();
                }
            }
            _ => f.directive = false,
        }
        if f.filter != Filter::None {
            f.step_filter(kind, text);
        }
        f.after_where = false;
        // A macro stands for anything: it does not make `by` a clause.
        if kind != K::MACRO_TOKEN {
            f.stage_tokens += 1;
        }
        f.name_after_operator = kind == K::IDENT
            && f.prev
                .is_some_and(|(k, _)| matches!(k, K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE));
        let word = if kind == K::IDENT {
            remembered(text)
        } else {
            ""
        };
        f.prev = Some((kind, end));
        f.prev_word = word;
        self.raw = raw;
    }
}

/// What the frame knows when a search token is lexed.
#[cfg(test)]
#[derive(Clone, Copy)]
struct TokenContext {
    class: Class,
    spelling: Spelling,
    after_operator: bool,
}

/// The kind and length of a token the search lexer produced, with the
/// frame's spelling rules applied.
#[cfg(test)]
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
    /// Starts a stage at its first token, or turns `by`, `groupby` or `where` into a
    /// clause. Returns true after a tstats `where`, which is the whole token.
    // unproved(pending #5394)
    fn begin_stage_or_clause(&mut self, kind: K, text: &str, source: &str, end: usize) -> bool {
        let f = self;
        if f.at_start && !matches!(kind, K::PIPE | K::R_BRACKET | K::L_BRACKET) {
            f.at_start = false;
            let named = matches!(
                kind,
                K::IDENT | K::FIELD_WORD | K::NUMBER_TOKEN | K::GLOB_TOKEN | K::SEARCH_WORD_TOKEN
            );
            // A stage starts as a search unless a plain name begins a command: a
            // directive (`TERM(`), a field word or a number can only begin terms.
            let (class, spelling) = if f.bare
                || !named
                || operator_follows(tail(source, end))
                || matches!(text, "TERM" | "CASE")
            {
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
            f.tstats = f.agg && spelling.search_where;
            if f.class == Class::Generic && text.eq_ignore_ascii_case("transaction") {
                f.filter = Filter::Idle;
            }
            f.stage_tokens = 0;
            f.after_where = false;
        } else if kind == K::IDENT {
            // The length first: most names are neither word.
            match text.len() {
                2 | 7 if f.at_by_clause(text) => {
                    f.class = Class::Agg;
                    f.after_by = true;
                }
                5 if text.eq_ignore_ascii_case("where")
                    && f.spelling.search_where
                    && !f.after_by
                    && matches!(f.class, Class::Agg | Class::Generic) =>
                {
                    // `tstats ... where` and `inputlookup ... where` take a search.
                    f.class = Class::Search;
                    f.spelling = Spelling::default();
                    f.after_where = true;
                    f.clause = true;
                    f.stage_tokens += 1;
                    f.prev = Some((kind, end));
                    f.prev_word = "where";
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    /// Whether the name `text` is the `by` that starts a clause, or in a `tstats` the `groupby`:
    /// once an aggregate precedes it, not a term after `where`, `AND`, `as` or an operator, nor an
    /// aggregate after a comma.
    // unproved(pending #5394)
    #[inline(never)]
    fn at_by_clause(&self, text: &str) -> bool {
        self.agg
            && (text.eq_ignore_ascii_case("by")
                || self.tstats && text.eq_ignore_ascii_case("groupby"))
            && self.parens.is_empty()
            && self.stage_tokens >= 2
            && !self.after_where
            && !matches!(self.prev_word, "AND" | "OR" | "NOT")
            && !(self.prev_word == "as" && self.class != Class::Search)
            && !self.prev.is_some_and(|(k, _)| {
                matches!(k, K::COMMA | K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE)
            })
    }

    /// In a command of the stats family: whether the value at `pos`, right after a `=`, ends at a
    /// `,`: a quoted text whose closing quote a `,` follows at once, or a word with a
    /// `,` before any quote, backslash, `=` or blank. So `limit="5",count` and
    /// `current=f,window="5"` are not one value. The quoted text is read by `DOUBLE`'s rule: a
    /// backslash takes the next byte.
    ///
    /// Each byte is read once. No backslash stands before the `"` here, so a scan from an earlier
    /// one would have ended there at the latest, and a word's scan stops at the next `=`.
    // unproved(pending #5394)
    #[cold]
    fn ends_before_comma(&self, source: &str, pos: usize) -> bool {
        if self.class != Class::Agg || !matches!(self.prev, Some((K::EQ, _))) {
            return false;
        }
        let bytes = source.as_bytes();
        let end = if bytes.get(pos) == Some(&b'"') {
            opentide_parse::quote_end(source, pos, DOUBLE, &mut Skip::new())
        } else {
            tail(source, pos)
                .bytes()
                .position(|b| matches!(b, b',' | b'"' | b'\\' | b'=' | b'\t'..=b'\r' | b' '))
                .map(|n| pos + n)
        };
        end.is_some_and(|end| bytes.get(end) == Some(&b','))
    }

    /// Follows the `reset_after=` of a stats command past a token.
    // unproved(pending #5394)
    #[inline]
    fn follow_reset(&mut self, kind: K, text: &str, start: usize) {
        // Outside an option of these, only a name as long as theirs changes anything.
        if self.reset != Reset::None
            || (kind == K::IDENT
                && (text.len() == "reset_before".len() || text.len() == "reset_after".len()))
        {
            self.step_reset(kind, text, start);
        }
    }

    /// [`Self::follow_reset`], for a token that can move it.
    // unproved(pending #5394)
    #[cold]
    fn step_reset(&mut self, kind: K, text: &str, start: usize) {
        let glued = self.prev.is_some_and(|(_, end)| end == start);
        self.reset = match (self.reset, kind) {
            (Reset::Named, K::EQ) => Reset::Due,
            (Reset::Due, _) => Reset::Value,
            // A comma outside parentheses ends it, as a blank does.
            (Reset::Value, K::COMMA) if self.parens.is_empty() => Reset::None,
            (Reset::Value, _) if glued || !self.parens.is_empty() => Reset::Value,
            (_, K::IDENT)
                if text.eq_ignore_ascii_case("reset_before")
                    || text.eq_ignore_ascii_case("reset_after") =>
            {
                Reset::Named
            }
            _ => Reset::None,
        };
    }

    /// Follows the `startswith=(` of a `transaction` past a token.
    // unproved(pending #5394)
    #[cold]
    fn step_filter(&mut self, kind: K, text: &str) {
        self.filter = match (self.filter, kind) {
            (Filter::Open, _) if self.parens.is_empty() => {
                self.class = Class::Generic;
                Filter::Idle
            }
            (Filter::Open, _) => Filter::Open,
            (Filter::Named, K::EQ) => Filter::Due,
            (_, K::IDENT)
                if text.eq_ignore_ascii_case("startswith")
                    || text.eq_ignore_ascii_case("endswith") =>
            {
                Filter::Named
            }
            _ => Filter::Idle,
        };
    }

    /// Opens a parenthesis at `start`; returns whether the next token is a
    /// directive's raw text.
    // unproved(pending #5394)
    fn open_paren(&mut self, start: usize, rest: &str) -> bool {
        let f = self;
        if f.filter == Filter::Due {
            f.filter = Filter::Open;
            f.class = Class::Search;
            f.parens.push(Paren::Search);
            return false;
        }
        let name = f.prev.is_some_and(|(k, _)| k == K::IDENT);
        // In a search `a (b)` is a term and a group; elsewhere a name and
        // its parenthesis are a call, space or not.
        let adjacent_name = f
            .prev
            .is_some_and(|(k, e)| k == K::IDENT && (e == start || f.class != Class::Search));
        let searching = f.class == Class::Search;
        // `TERM (a)` is the word and a group, `x=TERM(a)` a directive like any other.
        let glued = f.prev.is_some_and(|(_, e)| e == start);
        let directive = match f.prev_word {
            "TERM" | "CASE" => searching && glued,
            "PREFIX" => !searching,
            // Only `tstats` reads it in another case, among its aggregates and fields.
            "prefix" => f.tstats && f.class == Class::Agg,
            _ => false,
        };
        if name && directive && f.mode() != Paren::Expr && (searching || !f.name_after_operator) {
            f.directive = true;
            return true;
        }
        let paren = if f.mode() == Paren::Expr {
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
                // And `chart eval(avg(a)/max(b)) as x` is an expression itself.
                Class::Agg
                    if f.parens.is_empty() && !f.name_after_operator && f.prev_word != "eval" =>
                {
                    Paren::Search
                }
                Class::Search => Paren::Search,
                _ if f.spelling.patterns => Paren::Search,
                _ if f.spelling.field_calls
                    && !f.name_after_operator
                    && f.prev_word != "eval"
                    && !starts_template(rest) =>
                {
                    Paren::Search
                }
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

/// Whether a call holds a `<<FIELD>>` of `foreach` in its first name: `ctime(x_<<FIELD>>)`. It reads
/// to the next parenthesis at most, so a query is read once.
// unproved(pending #5394)
fn starts_template(rest: &str) -> bool {
    let name = rest
        .split(|c: char| matches!(c, '(' | ')' | '[' | ']' | '|' | ',' | '"') || is_blank(c))
        .next();
    name.is_some_and(|name| name.contains("<<"))
}

/// The length in bytes of `word`'s first character (0 for an empty word).
/// `word` after its first character.
#[cfg(test)]
fn after_first(word: &str) -> &str {
    let mut chars = word.chars();
    chars.next();
    chars.as_str()
}

#[cfg(test)]
fn starts_with_sign(word: &str) -> bool {
    word.starts_with(['+', '-'])
}

fn search_kind(token: Search, text: &str) -> K {
    match token {
        Search::Whitespace => K::WHITESPACE,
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

// unproved(pending #5394)
fn expr_kind(token: Expr) -> K {
    match token {
        Expr::Whitespace => K::WHITESPACE,
        Expr::Ident => K::IDENT,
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

/// What the frame knows when a search token is lexed (`TokenContext`), as
/// flags.
#[verus_verify]
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the frame's flags, each read alone by the search scanner"
)]
struct Ctx {
    /// The stage is not a search (`Class::Search`).
    not_search: bool,
    after_operator: bool,
    after_equals: bool,
    at_start: bool,
    signs: bool,
    prefix_fields: bool,
    call_words: bool,
    narrow_words: bool,
}

/// The stage tracker at the start of `source`. Trusted, with the adapters
/// below: the tracker is outside the proof, which claims nothing of it
/// (docs/internal/proofs.md).
#[verus_verify(external_body)]
fn new_modes(source: &str) -> Modes<'_> {
    Modes {
        source,
        frames: vec![Frame::new(true)],
        raw: false,
    }
}

/// Whether the next significant token is the raw text of a directive.
#[verus_verify(external_body)]
fn raw_due(modes: &Modes<'_>) -> bool {
    modes.raw
}

verus! {

/// The length of the raw text of a directive (`TERM(`, `CASE(`) at `pos`, or `None` where the next
/// token is another: a call word (`x()`), a macro of `macro_len` bytes that is as long as the text,
/// no text at all, or a `(` alone (`CASE( ( x)`).
spec fn raw_ref(b: Seq<u8>, pos: int, macro_len: int) -> Option<int> {
    let len = term_ref(b, pos, pos, usize::MAX as int) - pos;
    if callword_ref(b, pos) is Some || 0 < macro_len && len <= macro_len || len <= 0 || len == 1
        && b[pos] == 0x28u8 {
        None
    } else {
        Some(len)
    }
}

} // verus!

/// The raw text is no longer due.
#[verus_verify(external_body)]
fn clear_raw(modes: &mut Modes<'_>) {
    modes.raw = false;
}

/// Whether only a command (or a macro) can start here: tree-sitter reads the
/// command word as an identifier.
#[verus_verify(external_body)]
fn command_position(modes: &mut Modes<'_>) -> bool {
    let f = modes.frame();
    f.at_start && !f.bare && f.prev.is_some_and(|(k, _)| k == K::PIPE)
}

/// Whether the next token is an expression's, and the frame's flags for a
/// search token.
// unproved(pending #5394)
#[verus_verify(external_body)]
fn context(modes: &mut Modes<'_>, pos: usize) -> (bool, Ctx) {
    let source = modes.source;
    let f = modes.frame();
    f.condition = match f.reset {
        // A value that starts with a quote is read as one string.
        Reset::Due => source.as_bytes().get(pos) != Some(&b'"'),
        Reset::Value => f.prev.is_some_and(|(_, end)| end == pos),
        Reset::None | Reset::Named => false,
    };
    // In a pattern only the `=` of an option is an operator.
    let compares = |k: K| !f.spelling.patterns || k == K::EQ && f.parens.is_empty();
    let after_operator = f.prev.is_some_and(|(k, _)| {
        matches!(k, K::EQ | K::EQ2 | K::NE | K::LT | K::GT | K::LE | K::GE) && compares(k)
    });
    // A comma may end an option's value: then it is no compound value. Nor is the condition of
    // `startswith=eval(like(a, "x%") AND b=1)`.
    let after_equals = f.prev.is_some_and(|(k, _)| {
        matches!(k, K::EQ | K::NE | K::LT | K::GT | K::LE | K::GE) && compares(k)
    }) && !(f.agg && f.ends_before_comma(source, pos))
        && !(f.filter == Filter::Due && tail(source, pos).starts_with("eval("));
    let ctx = Ctx {
        not_search: f.class != Class::Search,
        after_operator,
        after_equals,
        at_start: f.at_start,
        signs: f.spelling.signs,
        prefix_fields: f.spelling.prefix_fields,
        call_words: f.spelling.call_words,
        narrow_words: f.spelling.narrow_words,
    };
    (f.mode() == Paren::Expr, ctx)
}

/// Lets the stage tracker see the token `pos..end` of `kind`, when it is not
/// trivia, and gives the kind it has there.
#[verus_verify(external_body)]
fn follow(modes: &mut Modes<'_>, kind: K, pos: usize, end: usize) -> K {
    if matches!(kind, K::WHITESPACE | K::COMMENT) {
        return kind;
    }
    let kind = if kind == K::IDENT && end - pos == 4 && modes.after_comma(pos, end) {
        K::SEARCH_WORD_TOKEN
    } else {
        kind
    };
    modes.observe(kind, pos, end);
    kind
}

/// The kind of the search token `token`, whose text is `start..end`. Claims
/// nothing.
#[verus_verify(external_body)]
fn search_kind_at(token: Search, s: &str, start: usize, end: usize) -> K {
    search_kind(token, s.get(start..end).unwrap_or_default())
}

/// What the word `start..end` is (`classify`). Claims nothing.
#[verus_verify(external_body)]
fn classify_at(s: &str, start: usize, end: usize) -> K {
    classify(s.get(start..end).unwrap_or_default())
}

/// Counts `n` bytes read by a compound scan, in a test build.
#[verus_verify(external_body)]
fn count_compound_reads(n: usize) {
    #[cfg(test)]
    COMPOUND_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// Counts, in a test build, a compound scan the guard refused (`search_token`): the tests hold
/// that there is none, which is why the guard changes no lexing.
#[verus_verify(external_body)]
fn count_compound_refusal() {
    #[cfg(test)]
    COMPOUND_REFUSALS.with(|n| n.set(n.get() + 1));
}

/// Counts the bytes a dynamic name or token name scan read, in a test build: `n` of them and the one
/// that ended the run, which the proof adds to `Names::dynr` and `Names::tnr`. This mirrors them, so
/// that a test can hold the proved bound to a measure.
#[verus_verify(external_body)]
fn count_name_reads(n: usize) {
    #[cfg(test)]
    NAME_READS.with(|reads| reads.set(reads.get() + n + 1));
    #[cfg(not(test))]
    let _ = n;
}

/// Counts `n` bytes read by the scan of a raw-text quoted part that does not
/// close, in a test build: a runtime guard that duplicates the proved count (the
/// part memo's growth in `Scans::raw`), so that disabling the memo fails a test
/// at once, not only the proof.
#[verus_verify(external_body)]
fn count_term_tail_reads(n: usize) {
    #[cfg(test)]
    TERM_TAIL_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

/// Counts `n` bytes read by a string scan, in a test build.
#[verus_verify(external_body)]
fn count_string_reads(n: usize) {
    #[cfg(test)]
    STRING_READS.with(|reads| reads.set(reads.get() + n));
    #[cfg(not(test))]
    let _ = n;
}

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

/// The length of `s` in bytes.
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus bounds a slice's length, not a str's"
)]
#[verus_spec(r => ensures r == s.spec_bytes().len())]
fn text_len(s: &str) -> usize {
    s.as_bytes().len()
}

/// An ASCII letter.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus specifies no `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == alpha(c), r ==> c < 0x80u8)]
fn is_alpha(c: u8) -> bool {
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
}

/// An ASCII letter, digit or `_`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus specifies no `RangeInclusive::contains`"
)]
#[verus_spec(r =>
    ensures
        r == (alpha(c) || (0x30u8 <= c <= 0x39u8) || c == 0x5Fu8),
        r ==> c < 0x80u8,
)]
fn is_name(c: u8) -> bool {
    is_alpha(c) || (b'0' <= c && c <= b'9') || c == b'_'
}

/// Where a run of bytes `class` is known to end: `lo..=hi` is a run's start and
/// end (`lo > hi`: nothing known, `hi` is then `0`), so that a start anywhere in
/// it, from which the scan reads the same run to the same end, is not scanned
/// again.
#[verus_verify]
#[derive(Clone, Copy)]
struct RunMemo {
    lo: usize,
    hi: usize,
}

#[verus_verify]
impl RunMemo {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.lo > r.hi, r.hi == 0)]
    const fn new() -> Self {
        RunMemo { lo: 1, hi: 0 }
    }
}

/// What the tick scans know: where no run of three backticks starts at or after
/// (`triple`, `usize::MAX`: nothing known), and a scan of a macro that failed
/// and read `gap_lo..gap_hi`, none of whose bytes after the first is a
/// backtick that no backslash escapes (`gap_lo > gap_hi`: nothing known, `gap_hi` is then `0`).
#[verus_verify]
#[derive(Clone, Copy)]
struct TickMemo {
    triple: usize,
    gap_lo: usize,
    gap_hi: usize,
}

#[verus_verify]
impl TickMemo {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.triple == usize::MAX, r.gap_lo > r.gap_hi, r.gap_hi == 0)]
    const fn new() -> Self {
        TickMemo {
            triple: usize::MAX,
            gap_lo: 1,
            gap_hi: 0,
        }
    }
}

/// Where a quoted part of the raw text is known to fail: `lo..hi`, every `"` in it that
/// opens a part has none that closes (`lo > hi`: nothing known, `hi` is then `0`).
#[verus_verify]
#[derive(Clone, Copy)]
struct PartMemo {
    lo: usize,
    hi: usize,
}

#[verus_verify]
impl PartMemo {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.lo > r.hi, r.hi == 0)]
    const fn new() -> Self {
        PartMemo { lo: 1, hi: 0 }
    }
}

/// The part at the `"` at `i` of `s` does not close, and the scan stopped at `f`: it fails from
/// every `"` in `i..f`, each of which it took as an escaped byte or opened itself.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the source")
)]
#[verus_spec(
    requires
        i < f <= s.spec_bytes().len(),
        s.spec_bytes()[i as int] == 0x22u8,
        part_close(s.spec_bytes(), i as int + 1) is None,
        forall|k: int|
            i < k < f && s.spec_bytes()[k] == 0x22u8 ==> #[trigger] part_close(s.spec_bytes(), k + 1)
                is None,
        old(part).hi <= i,
    ensures
        part_memo_ok(s.spec_bytes(), *final(part)),
        final(part).lo == i,
        final(part).hi == f,
)]
fn record_part_failure(s: &str, i: usize, f: usize, part: &mut PartMemo) {
    part.lo = i;
    part.hi = f;
    proof! {
        assert forall|k: int|
            i <= k < f && #[trigger] s.spec_bytes()[k] == 0x22u8 implies part_close(
            s.spec_bytes(),
            k + 1,
        ) is None by {
            if k == i {
            }
        }
    };
}

/// Where no `foreach` template starts: `lo..=hi` is a run of name characters
/// to `hi`, where no marker follows (`lo > hi`: nothing known, `hi` is then
/// `0`).
#[verus_verify]
#[derive(Clone, Copy)]
struct NoTemplate {
    lo: usize,
    hi: usize,
}

#[verus_verify]
impl NoTemplate {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.lo > r.hi, r.hi == 0)]
    const fn new() -> Self {
        NoTemplate { lo: 1, hi: 0 }
    }
}

/// What the dynamic name scan knows: the starts `lo..=hi` read the same run of name characters,
/// ending at `hi`, and the scan from each of them ends at `end` (none: it does not find one),
/// so that a later start in it is answered without reading (`lo > hi`: nothing known, `hi` and
/// `fend` are then `0`); and `fend`, the end of the last run of name characters and `.` that a scan read
/// after a `{`, before which, after `hi`, there is no `{`: the next `{` that a scan reads a name
/// after is at or past it, so its name is read for the first time.
#[verus_verify]
#[derive(Clone, Copy)]
struct DynMemo {
    lo: usize,
    hi: usize,
    end: Option<usize>,
    fend: usize,
}

#[verus_verify]
impl DynMemo {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.lo > r.hi, r.hi == 0, r.fend == 0)]
    const fn new() -> Self {
        DynMemo {
            lo: 1,
            hi: 0,
            end: None,
            fend: 0,
        }
    }
}

/// What the token name scan knows: there is no `$` from `lo` up to `fend`, the end of the run
/// of name characters, `.` and `:` that the last scan read after a `$`, so that the next `$`
/// that a scan reads a name after is at or past it: its name is read for the first time.
#[verus_verify]
#[derive(Clone, Copy)]
struct NameMemo {
    lo: usize,
    fend: usize,
}

#[verus_verify]
impl NameMemo {
    /// The memo that knows nothing.
    #[verus_spec(r => ensures r.lo == 0, r.fend == 0)]
    const fn new() -> Self {
        NameMemo { lo: 0, fend: 0 }
    }
}

/// Whether byte `i` of `b`, a word's stop byte, is escaped: the run of backslashes before it
/// is odd. Counted back from `i`, once: runs of backslashes do not overlap, so
/// a text's stop bytes read no byte twice.
#[verus_spec(r => requires i <= b@.len(), ensures r == escaped_quote(b@, i as int))]
pub(crate) fn escaped_at(b: &[u8], i: usize) -> bool {
    let mut k = i;
    let mut odd = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= i <= b@.len(),
            backslashes_before(b@, i as int) == backslashes_before(b@, k as int) + (i - k),
            odd == ((i - k) % 2 == 1),
        decreases k,
    ))]
    while k > 0 && b[k - 1] == b'\\' {
        k -= 1;
        odd = !odd;
    }
    odd
}

/// `stops_word`, read.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus specifies no `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == stops_word(b@, i as int))]
fn word_stops(b: &[u8], i: usize) -> bool {
    if i >= b.len() {
        return true;
    }
    let c = b[i];
    if (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') {
        // Most of a word: no stop, no white space.
        return false;
    }
    if c >= 0x80 {
        return is_white_space_at(b, i);
    }
    if c == b' ' || (0x09 <= c && c <= 0x0D) {
        return true;
    }
    if c == b'`' && b.len() - i > 2 && b[i + 1] == b'`' && b[i + 2] == b'`' {
        return true;
    }
    let stop = c == b'"'
        || c == b'`'
        || c == b'('
        || c == b')'
        || c == b'['
        || c == b']'
        || c == b'|'
        || c == b'='
        || c == b'<'
        || c == b'>'
        || c == b'!'
        || c == b',';
    stop && !escaped_at(b, i)
}

/// `hits`, read.
#[verus_spec(r => ensures r == hits(kind, c))]
fn hits_byte(kind: u8, c: u8) -> bool {
    if kind == 0 {
        c == b'\''
    } else if kind == 1 {
        c == b'+'
    } else if kind == 2 {
        c == b'*'
    } else {
        !(is_alpha(c) || c == b'_')
    }
}

/// The kind of the search word or call word `start..end`. Claims nothing.
#[verus_verify(external_body)]
fn word_kind_at(s: &str, start: usize, end: usize, call: bool) -> K {
    let token = if call { Search::CallWord } else { Search::Word };
    search_kind(token, s.get(start..end).unwrap_or_default())
}

/// The string at `pos` when one starts there (`string_at`): its end.
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
    ensures
        opt(r) == (if s.spec_bytes()[pos as int] == 0x22u8 || s.spec_bytes()[pos as int] == 0x27u8 {
            string_ref(s.spec_bytes(), s.spec_bytes()[pos as int], in_search, pos as int)
        } else {
            None::<int>
        }),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ) && scans_ok(*final(scans), s.spec_bytes(), e as int),
        r is None ==> forall|p: int| p > pos ==> #[trigger] scans_ok(*final(scans), s.spec_bytes(), p),
        runs_same(*old(scans), *final(scans)),
        runs_ok(*final(scans), s.spec_bytes(), pos as int),
        words_ok(*final(scans), pos as int),
        ticks_same(*old(scans), *final(scans)),
        final(scans).logos@ == old(scans).logos@,
)]
fn string_end(s: &str, pos: usize, in_search: bool, scans: &mut Scans) -> Option<usize> {
    let b = s.as_bytes();
    if b[pos] != b'"' && b[pos] != b'\'' {
        return None;
    }
    let (end, read) = string_at(s, pos, in_search, &mut scans.quote_miss);
    count_string_reads(read);
    end
}

/// The token at the backtick at `pos`, whose scan `tick` is: the comment or
/// macro, or the backtick alone when none starts there (logos never reads a
/// backtick).
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the proof reads the source")
)]
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        s.spec_bytes()[pos as int] == 0x60u8,
        tick matches Some(t) ==> pos < t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            t.1 as int,
        ),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        tick matches Some(t) ==> r.1 == t.1 - pos,
)]
fn tick_token(s: &str, pos: usize, tick: Option<(bool, usize)>) -> (K, usize) {
    match tick {
        Some((true, end)) => (K::COMMENT, end - pos),
        Some((false, end)) => (K::MACRO_TOKEN, end - pos),
        None => {
            proof! {
                lemma_after_ascii(s, pos as int);
            }
            (K::ERROR_TOKEN, 1)
        }
    }
}

/// The lexemes of `source`: they tile it, trivia included. The bytes its scans read are counted
/// in `reads`, at most ninety-five for each byte of the source (`lemma_reads_total`), the
/// compound scan's included (`compound_scan`, failed parts and all, `compound_ok`), and the
/// string scans' (the quote kernel's count, `Skip::work`). The dynamic names' and token names'
/// scans are in it (`Names`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        tiled(r@, source.spec_bytes()),
        final(reads)@ <= old(reads)@ + 95 * source.spec_bytes().len(),
)]
fn lex_reading(source: &str) -> Vec<Lexeme> {
    let n = text_len(source);
    let mut modes = new_modes(source);
    let mut scans = Scans::new();
    let mut names = Names::new();
    let mut out: Vec<Lexeme> = Vec::with_capacity(n / 4 + 1);
    let mut pos = 0;
    proof_decl! { let ghost mut spans: Seq<(int, int)> = Seq::empty(); }
    proof! {
        encode_utf8_valid_utf8(source@);
        is_char_boundary_start_end_of_seq(source.spec_bytes());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == source.spec_bytes().len(),
            pos <= n,
            is_char_boundary(source.spec_bytes(), pos as int),
            scans_ok(scans, source.spec_bytes(), pos as int),
            names_ok(names, source.spec_bytes(), pos as int),
            scans.runs@ <= 8 * pos + hisum(scans),
            scans.ticks@ <= 14 * pos + tick_slack(scans, n as int),
            scans.raw@ <= 14 * pos + scans.part.hi,
            scans.logos@ <= 5 * pos,
            part_floor(scans, pos as int),
            out@.len() == spans.len(),
            forall|k: int| 0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
            tiles(spans, source.spec_bytes(), pos as int),
        decreases n - pos,
    ))]
    while pos < n {
        let (kind, len) = next_token(source, pos, &mut modes, &mut scans, &mut names);
        let end = pos + len;
        let kind = follow(&mut modes, kind, pos, end);
        proof_decl! { let ghost before = out@; }
        emit(&mut out, kind, pos, end);
        proof! {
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
    proof! {
        assert(out@.map_values(|l: Lexeme| lexeme_span(l)) =~= spans);
        lemma_reads_total(scans, names, source.spec_bytes(), n as int);
        *reads = Ghost(
            reads@ + scans.runs@ + scans.ticks@ + scans.wdone@ + run_reads(scans.words) + scans.raw@ + scans.logos@
                + names.dynr@ + names.tnr@ + scans.no_compound.reads@
                + scans.quote_miss.double.work().reads + scans.quote_miss.single.work().reads,
        );
    }
    out
}

/// The lexemes of `source`: they tile it, trivia included.
#[verus_spec(r => ensures tiled(r@, source.spec_bytes()))]
pub fn lex(source: &str) -> Vec<Lexeme> {
    proof_decl! { let tracked mut reads: Ghost<int> = Ghost(0); }
    proof_with! { Tracked(&mut reads) }
    lex_reading(source)
}

/// The scan of the `quote` string at `start` of `s` (`quote` is `"` or
/// `'`): the index after its closing quote, or none, and the bytes it spanned
/// (the tests' count). It is the toolkit's quote scanner
/// (`opentide_parse::quote_end`) under the quote's rule, and then SPL's own
/// decision: in a search, a `'` string a word continues is that word's, so
/// the scan declines it (`Skip::decline`): the token is the quote alone, and
/// the scans from the escaped quotes inside the string, which the next tokens
/// start at, answer its end without reading. So it is `string_ref` whatever
/// the memo says of the source, and the memo stays true. Its reads are the
/// kernel's: at most two bytes for the token's first byte, and what the
/// memo's front moved (`paid`; a declined string reads nothing more). The
/// driver calls it at starts at or past `last` (the token's end, or the next
/// byte when the token is not the string), which it requires and `scans_ok`
/// proves. The end is after a quote, which is ASCII, so a char boundary.
#[verus_spec(r =>
    requires
        old(memo).wf(s.spec_bytes(), rule_of(quote)),
        quote == 0x22u8 || quote == 0x27u8,
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == quote,
        old(memo).last() <= start,
    ensures
        final(memo).wf(s.spec_bytes(), rule_of(quote)),
        opt(r.0) == string_ref(s.spec_bytes(), quote, in_search, start as int),
        r.0 matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).last() == match r.0 {
            Some(e) => e as int,
            None => start as int + 1,
        },
        paid(2, old(memo).work(), final(memo).work(), start as int, start as int + 1),
)]
fn quote_end(
    s: &str,
    start: usize,
    quote: u8,
    in_search: bool,
    memo: &mut Skip,
) -> (Option<usize>, usize) {
    proof! {
        lemma_rule(quote);
        lemma_spl_kernel(s.spec_bytes(), quote, start as int + 1);
    }
    let rule = if quote == b'"' { DOUBLE } else { SINGLE };
    let before = memo.spans();
    let r = opentide_parse::quote_end(s, start, rule, memo);
    let read = memo.spans() - before;
    match r {
        Some(end) => {
            if quote == b'\'' && in_search && word_continues(s, end) {
                // A word goes on after it: the next token may start at an
                // escaped quote inside, whose scan closes here too.
                proof_with! { Ghost(s.spec_bytes()), Ghost(rule) }
                memo.decline(start, end);
                return (None, read);
            }
            (Some(end), read)
        }
        None => (None, read),
    }
}

/// Where no compound value starts: from no char boundary in `lo..hi`, and the scans' work: the
/// bytes they have read (`reads`), where they have read to (`front`), where the last compound found
/// ended (`hit`), and the last start at a `"` whose part does not close (`fail_at`, `-1`: none) and
/// where that scan stopped reading (`fail_end`), and how many scans were made (`scans`).
#[verus_verify]
#[derive(Clone, Copy)]
struct NoCompound {
    lo: usize,
    hi: usize,
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    front: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    hit: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    fail_at: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    fail_end: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    scans: Ghost<int>,
}

#[verus_verify]
impl NoCompound {
    /// The memo that says nothing.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] compound_ok(r, b),
            compound_pos(r, 0),
            r.reads@ == 0,
            r.hi == 0,
            r.hit@ == 0,
            r.fail_end@ == 0,
            r.scans@ == 0,
    )]
    fn new() -> Self {
        proof_with! { reads: Ghost(0), front: Ghost(0), hit: Ghost(0), fail_at: Ghost(-1), fail_end: Ghost(0), scans: Ghost(0) }
        let r = NoCompound { lo: 0, hi: 0 };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] compound_ok(r, b) by {
                reveal(none_from);
                reveal(tame_from);
            }
        }
        r
    }
}

/// The compound value at `pos` of `s`, the text of `compound_len`: its length
/// when the scan from `pos` finds one (`compound_ref`), and the bytes read. A
/// scan that finds none records the starts up to its first quoted unit, that unit's
/// start included (a scan from there is the same scan, `lemma_compound_same`), and
/// a later start among them is not scanned: the memo skips only starts that
/// find none, so the answer is the scan's whatever the memo holds.
///
/// The bytes read are counted in `reads`, which are at most the growth of `front`,
/// `hi`, `hit` and `fail_end` and ten for each scan (`compound_ok`, `lemma_compound_cost`): a
/// scan reads the units up to its first quoted unit, which no later start reads again (the
/// memo covers them), and past it only that unit (an escape of five bytes at most, or a part
/// to its closing quote, which no start that no backslash precedes lies inside: the closing
/// quote is the next step of any walk through it, `lemma_tail`), and what it stops at (four bytes, or
/// a part that does not close, read to where it fails, once, `lemma_no_guarded_quote`). The start
/// is one no backslash precedes: the caller's token before it is white space, a comment or
/// the operator, none of which ends in one.
#[verus_spec(r =>
    requires
        compound_ok(*old(memo), s.spec_bytes()),
        compound_pos(*old(memo), pos as int),
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        guarded(s.spec_bytes(), pos as int),
    ensures
        compound_ok(*final(memo), s.spec_bytes()),
        r.0 matches Some(n) ==> pos + n <= s.spec_bytes().len() && compound_ref(
            s.spec_bytes(),
            pos as int,
        ).0 && n == compound_ref(s.spec_bytes(), pos as int).1 - pos && is_char_boundary(
            s.spec_bytes(),
            pos + n,
        ) && compound_pos(*final(memo), pos as int + n),
        r.0 is None ==> !compound_ref(s.spec_bytes(), pos as int).0 && compound_pos(
            *final(memo),
            pos as int,
        ),
        final(memo).reads@ == old(memo).reads@ + r.1 as int,
)]
fn compound_at(s: &str, pos: usize, memo: &mut NoCompound) -> (Option<usize>, usize) {
    let b = s.as_bytes();
    if memo.lo <= pos && pos < memo.hi {
        proof! {
            reveal(none_from);
        }
        return (None, 0);
    }
    let (found, end, clear, reach) = compound_scan(s, pos);
    proof! {
        encode_utf8_valid_utf8(s@);
        lemma_cr_basic(b@, pos as int);
        lemma_compound_cost(
            b@,
            pos as int,
            memo.front@,
            memo.hi as int,
            memo.hit@,
            memo.fail_at@,
            memo.fail_end@,
            memo.scans@,
            memo.reads@,
        );
        lemma_tame_step(
            b@,
            pos as int,
            memo.front@,
            memo.hi as int,
            memo.hit@,
            if memo.front@ > reach as int {
                memo.front@
            } else {
                reach as int
            },
            if found {
                memo.hi as int
            } else if clear < b.len() {
                clear as int + 1
            } else {
                b.len() as int
            },
            if found {
                end as int
            } else {
                memo.hit@
            },
        );
        if opener_fail(b@, pos as int) {
            lemma_opener_scan(b@, pos as int);
        }
    }
    proof! { memo.reads = Ghost(memo.reads@ + (reach - pos) as int); }
    proof! {
        memo.front = Ghost(
            if memo.front@ > reach as int {
                memo.front@
            } else {
                reach as int
            },
        );
    }
    proof! { memo.scans = Ghost(memo.scans@ + 1); }
    if found {
        proof! { memo.hit = Ghost(end as int); }
        return (Some(end - pos), reach - pos);
    }
    if clear < b.len() {
        memo.hi = clear + 1;
    } else {
        memo.hi = b.len();
    }
    memo.lo = pos;
    proof! {
        reveal(none_from);
        assert forall|p: int| pos <= p < memo.hi && is_char_boundary(b@, p) implies !(
        #[trigger] compound_ref(b@, p)).0 by {
            lemma_compound_same(b@, pos as int, p);
        }
    }
    if end == pos && b[pos] == b'"' {
        // The scan stopped at once, at a part that does not close.
        proof! {
            lemma_run_stop(b@, pos as int, false, false, None);
        }
        proof! { memo.fail_at = Ghost(pos as int); }
        proof! { memo.fail_end = Ghost(reach as int); }
    }
    (None, reach - pos)
}

/// The search token at `pos` of `s` where no word starts, logos's longest
/// match (`Search`): the token and its length. Trusted: logos is outside the
/// proof; it ends every token after its start on a char boundary (a `str`
/// source's spans are, and `Lexer::bump` asserts it; docs/internal/proofs.md).
/// Words and call words do not come here: `word_token` reads them; nor does a
/// backtick: `scan_tick_at` reads it. What is left is white space (`space_tail`
/// reads its run and the character after it, up to four bytes), the operators (a lookahead of one
/// byte: `=` or `==`, `=>`, `=<`; `<`, `<=`, `<>`; `!=`, `!~`) and the single-byte
/// tokens, so the bytes it reads are at most the token's and four more
/// (`reads`): the one claim of docs/internal/proofs.md for this adapter.
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        r matches Some(t) ==> 0 < t.1 && pos + t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            pos + t.1,
        ),
        old(reads)@ <= final(reads)@,
        final(reads)@ <= old(reads)@ + (match r {
            Some(t) => t.1 as int,
            None => 0int,
        }) + 4,
)]
fn search_at(s: &str, pos: usize) -> Option<(Search, usize)> {
    let mut lexer = Search::lexer(s.get(pos..).unwrap_or(""));
    match lexer.next() {
        Some(Ok(token)) => Some((token, lexer.span().end)),
        _ => None,
    }
}

/// The expression token at `pos` of `s`, logos's longest match (`Expr`): its
/// kind and length. Trusted, as `search_at`. The bytes it reads (`reads`) are at
/// most the token's and four more: a name reads the character that ends it, a dotted name's tail
/// (`ident_tail`) reads the `.` and the character after it, and white space reads its run and the
/// character after it (`space_tail`, up to four bytes). The two tokens whose regexes read a run past the
/// token before they fail, a dynamic name (`a{b}c`) and a token name (`$name$`), are not in
/// `Expr`: `dynamic_end` and `token_name_end` read them, with proofs of their own.
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        r matches Some(t) ==> 0 < t.1 && pos + t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            pos + t.1,
        ),
        old(reads)@ <= final(reads)@,
        final(reads)@ <= old(reads)@ + (match r {
            Some(t) => t.1 as int,
            None => 0int,
        }) + 4,
)]
fn expr_at(s: &str, pos: usize) -> Option<(K, usize)> {
    let mut lexer = Expr::lexer(s.get(pos..).unwrap_or(""));
    match lexer.next() {
        Some(Ok(token)) => Some((expr_kind(token), lexer.span().end)),
        _ => None,
    }
}

/// Where the run of ASCII bytes `class` takes from `i` ends (`class_takes`).
/// It reads one byte per byte of the run, and the byte that ends it (`reads`): the count is
/// exact (`==` in the loop's invariant), which is what makes a caller's bound real, since the
/// callers' own `ensures` are `<=` and would not catch a read that went uncounted.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus specifies no `RangeInclusive::contains`"
)]
#[expect(
    clippy::many_single_char_names,
    reason = "byte-scan names, as the reference scans it is held to"
)]
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        i <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        end == run_end(s.spec_bytes(), class, i as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + (end - i) + 1,
)]
fn run_of(s: &str, i: usize, class: u8) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut j = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            i <= j <= n,
            is_char_boundary(s.spec_bytes(), j as int),
            run_end(b@, class, j as int) == run_end(b@, class, i as int),
            reads@ == old(reads)@ + (j - i),
        ensures
            i <= j <= n,
            is_char_boundary(s.spec_bytes(), j as int),
            j as int == run_end(b@, class, i as int),
            reads@ == old(reads)@ + (j - i),
        decreases n - j,
    ))]
    while j < n {
        let c = b[j];
        let takes = match class {
            0 => is_name(c),
            1 => is_name(c) || c == b':',
            2 => is_name(c) || c == b'.' || c == b'*',
            4 => is_name(c) || c == b'.',
            5 => is_alpha(c) || c == b'_',
            6 => is_name(c) || c == b'.' || c == b':',
            7 => b'0' <= c && c <= b'9',
            _ => (b'A' <= c && c <= b'Z') || (b'0' <= c && c <= b'9') || c == b'_',
        };
        proof! { assert(takes == class_takes(class, c)); }
        if !takes {
            proof! { assert(run_end(b@, class, j as int) == j as int); }
            break;
        }
        proof! {
            lemma_after_ascii(s, j as int);
        }
        j += 1;
        proof! { *reads = Ghost(reads@ + 1); }
    }
    proof! { *reads = Ghost(reads@ + 1); }
    j
}

/// The end of the run of bytes `class` from `q` (`run_of`), unless the memo
/// knows it: a scan records the run it read, and a later start in it is not
/// scanned again. A start is at or after the memo's (`old(memo).lo <= q`), so
/// one outside the memo is past its end: the bytes read are at most the growth
/// of the memo's end and one more, and none when the memo knew (`reads`).
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        q <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), q as int),
        run_memo_ok(s.spec_bytes(), class, *old(memo)),
        old(memo).lo <= old(memo).hi ==> old(memo).lo <= q,
    ensures
        run_memo_ok(s.spec_bytes(), class, *final(memo)),
        q <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        end == run_end(s.spec_bytes(), class, q as int),
        final(memo).lo <= final(memo).hi,
        final(memo).lo <= q,
        old(memo).hi <= final(memo).hi,
        final(memo).hi <= s.spec_bytes().len(),
        final(reads)@ <= old(reads)@ + (final(memo).hi - old(memo).hi) + 1,
)]
fn run_memo_at(s: &str, q: usize, class: u8, memo: &mut RunMemo) -> usize {
    if memo.lo <= q && q <= memo.hi {
        proof! {
            reveal(run_memo_ok);
        }
        return memo.hi;
    }
    proof_with! { Tracked(reads) }
    let end = run_of(s, q, class);
    proof! {
        reveal(run_memo_ok);
        assert forall|p: int| q <= p <= end implies #[trigger] run_end(s.spec_bytes(), class, p)
            == end by {
            lemma_run_end_from(s.spec_bytes(), class, q as int, p);
        }
    }
    memo.lo = q;
    memo.hi = end;
    end
}

/// `pad_end`, read: past the spaces and tabs at `i`, none of them a backtick.
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        i <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i as int),
    ensures
        i <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        end == pad_end(s.spec_bytes(), i as int),
        forall|k: int| i <= k < end ==> #[trigger] s.spec_bytes()[k] != 0x60u8,
        final(reads)@ <= old(reads)@ + (end - i) + 1,
)]
fn pad_of(s: &str, i: usize) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut end = i;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            i <= end <= n,
            is_char_boundary(s.spec_bytes(), end as int),
            pad_end(b@, end as int) == pad_end(b@, i as int),
            forall|k: int| i <= k < end ==> #[trigger] b@[k] != 0x60u8,
            reads@ == old(reads)@ + (end - i),
        decreases n - end,
    ))]
    while end < n && (b[end] == b' ' || b[end] == b'\t') {
        proof! {
            lemma_after_ascii(s, end as int);
            *reads = Ghost(reads@ + 1);
        }
        end += 1;
    }
    proof! { *reads = Ghost(reads@ + 1); }
    end
}

/// The comment or macro at the backtick at `pos` (`scan_tick`): whether it is
/// a comment, and its end. A comment is three or more backticks, a body with
/// no run of three, and a closing run; a macro is a name, optional arguments
/// in parentheses that may hold anything but a backtick that no backslash
/// escapes, and a backtick. An escaped backtick opens no macro.
///
/// The bytes it reads (`reads`) are at most three for each byte of the comment or
/// macro (the search for a closing run reads three at each position) and eleven
/// more, and two memos keep the others amortised: a comment scan that finds no
/// closing run reads to the end of the text, once (`triple`: later starts know
/// there is none), and a macro scan that fails reads no further than the next
/// backtick, so the scan of the next start (a backtick, at or past it) reads
/// bytes this one did not (`gap_lo..gap_hi`). A start is past the memo's
/// (`old(memo).gap_lo < pos`) and, where the memo knows no run of three, within
/// three bytes of it (`old(memo).triple <= pos + 3`). The backslashes before
/// `pos` are not in `reads`: runs of them do not overlap (`escaped_at`).
#[expect(
    clippy::too_many_lines,
    reason = "one scan, comment and macro, with the proof of its memos' reads"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        tick_memo_ok(s.spec_bytes(), *old(memo)),
        old(memo).triple != usize::MAX ==> old(memo).triple <= pos + 3,
        old(memo).gap_lo <= old(memo).gap_hi ==> old(memo).gap_lo < pos,
    ensures
        tick_opt(r) == tick_ref(s.spec_bytes(), pos as int),
        tick_memo_ok(s.spec_bytes(), *final(memo)),
        r matches Some(t) ==> pos < t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            t.1 as int,
        ),
        final(memo).triple != usize::MAX ==> final(memo).triple <= pos + 3,
        final(memo).gap_lo <= final(memo).gap_hi ==> final(memo).gap_lo <= pos,
        old(memo).gap_hi <= final(memo).gap_hi,
        final(memo).gap_hi <= s.spec_bytes().len(),
        old(memo).triple != usize::MAX ==> final(memo).triple == old(memo).triple,
        final(reads)@ <= old(reads)@ + 11 + (match r {
            Some(t) => 3 * (t.1 - pos),
            None => 0int,
        }) + trip_cost(old(memo).triple, final(memo).triple, s.spec_bytes().len() as int) + (
        final(memo).gap_hi - old(memo).gap_hi),
)]
fn scan_tick_at(s: &str, pos: usize, memo: &mut TickMemo) -> Option<(bool, usize)> {
    let b = s.as_bytes();
    let n = b.len();
    let mut run = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            *memo == *old(memo),
            tick_memo_ok(s.spec_bytes(), *old(memo)),
            old(memo).triple != usize::MAX ==> old(memo).triple <= pos + 3,
            old(memo).gap_lo <= old(memo).gap_hi ==> old(memo).gap_lo < pos,
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= run <= n,
            run - pos <= 6,
            forall|k: int| pos <= k < run ==> b@[k] == 0x60u8,
            reads@ == old(reads)@ + (run - pos),
        decreases n - run,
    ))]
    while run < n && run - pos < 6 && b[run] == b'`' {
        run += 1;
        proof! { *reads = Ghost(reads@ + 1); }
    }
    proof! { *reads = Ghost(reads@ + 1); }
    if run - pos >= 3 {
        proof! {
            assert(triple_at(b@, pos as int));
            if memo.triple <= pos + 3 {
                lemma_no_triple(b@, pos + 3);
            }
        }
        if memo.triple <= pos + 3 {
            return None;
        }
        let mut j = pos + 3;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *memo == *old(memo),
                tick_memo_ok(s.spec_bytes(), *old(memo)),
                old(memo).triple != usize::MAX ==> old(memo).triple <= pos + 3,
                old(memo).gap_lo <= old(memo).gap_hi ==> old(memo).gap_lo < pos,
                n == s.spec_bytes().len(),
                b@ == s.spec_bytes(),
                pos + 3 <= j <= n,
                triple_at(b@, pos as int),
                first_triple(b@, j as int) == first_triple(b@, pos + 3),
                forall|p: int| pos + 3 <= p < j ==> !#[trigger] triple_at(b@, p),
                reads@ <= old(reads)@ + 1 + (run - pos) + 3 * (j - pos - 3),
                run - pos <= 6,
            decreases n - j,
        ))]
        while n - j >= 3 {
            if b[j] == b'`' && b[j + 1] == b'`' && b[j + 2] == b'`' {
                proof! { *reads = Ghost(reads@ + 3); }
                proof! {
                    lemma_after_ascii(s, j as int);
                    lemma_after_ascii(s, j + 1);
                    lemma_after_ascii(s, j + 2);
                }
                return Some((true, j + 3));
            }
            j += 1;
            proof! { *reads = Ghost(reads@ + 3); }
        }
        proof! {
            assert forall|p: int| p >= pos + 3 implies !#[trigger] triple_at(b@, p) by {
                if p < j {
                } else {
                    assert(p + 2 >= n);
                }
            }
        }
        memo.triple = pos + 3;
        return None;
    }
    if run - pos != 1 || escaped_at(b, pos) {
        return None;
    }
    proof! {
        lemma_after_ascii(s, pos as int);
    }
    proof! {
        // The memo's gap is before this backtick.
        if memo.gap_lo <= memo.gap_hi {
            assert(open_tick(b@, pos as int));
        }
    }
    proof_with! { Tracked(reads) }
    let from = pad_of(s, pos + 1);
    proof! {
        lemma_no_tick_in_run(b@, from as int);
    }
    proof_with! { Tracked(reads) }
    let after = run_of(s, from, 0);
    if after == from || after >= n {
        // A failed macro: nothing after the first backtick up to `after` is one.
        memo.gap_lo = pos;
        memo.gap_hi = after;
        return None;
    }
    if b[after] != b'(' {
        proof_with! { Tracked(reads) }
        let bare = pad_of(s, after);
        if bare < n && b[bare] == b'`' {
            proof! {
                lemma_after_ascii(s, bare as int);
            }
            return Some((false, bare + 1));
        }
        memo.gap_lo = pos;
        memo.gap_hi = bare;
        return None;
    }
    proof! {
        lemma_run_last(b@, from as int);
    }
    let mut close = after;
    // Whether an odd run of backslashes ends just before `close`.
    let mut escaped = false;
    // Where the arguments end, without the padding before `close`.
    let mut last = after;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            *memo == *old(memo),
            tick_memo_ok(s.spec_bytes(), *old(memo)),
            old(memo).triple != usize::MAX ==> old(memo).triple <= pos + 3,
            old(memo).gap_lo <= old(memo).gap_hi ==> old(memo).gap_lo < pos,
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            after <= close <= n,
            after <= last <= close,
            last == pad_start(b@, after as int, close as int),
            next_tick(b@, close as int) == next_tick(b@, after as int),
            escaped == escaped_quote(b@, close as int),
            forall|k: int| pos < k < close ==> !#[trigger] open_tick(b@, k),
            reads@ <= old(reads)@ + 3 + (run - pos) + (after - pos) + (close - after),
        decreases n - close,
    ))]
    while close < n && (b[close] != b'`' || escaped) {
        escaped = b[close] == b'\\' && !escaped;
        if b[close] != b' ' && b[close] != b'\t' {
            last = close + 1;
        }
        close += 1;
        proof! { *reads = Ghost(reads@ + 1); }
    }
    if close >= n || last <= after + 1 || b[last - 1] != b')' {
        memo.gap_lo = pos;
        memo.gap_hi = close;
        return None;
    }
    proof! {
        lemma_after_ascii(s, close as int);
    }
    Some((false, close + 1))
}

/// Where the raw text of a directive from `pos` ends (`term_text_len_up_to`):
/// characters that are not white space up to `)`, `[` or `]`, with quoted parts allowed to
/// hold anything, an unquoted `|` ending it and a backslash taking what is after it; it stops once the length is
/// more than `cap` (`usize::MAX` for every caller but the test of the reference
/// scan). A quoted part that does not close ends the text before its `"`.
///
/// The bytes it reads are counted in `reads`: four for a character (its byte and
/// the two after it, for white space), the quoted parts it takes whole, and a part
/// that does not close, from its `"` to where the scan stopped: five bytes to a byte
/// of the text, four more (the read at the character it stops at), and the growth
/// of the part memo's end. The memo makes the failure known to every start in it: a
/// part that fails at `f` fails from each `"` it stepped over as an escaped byte
/// (`\"`), which a later directive's text (`TERM(\"a ` repeated) reaches, so that
/// the part is read to its end once. A start is at or past the memo's
/// (`old(part).lo <= pos`).
#[expect(
    clippy::too_many_lines,
    reason = "one scan, with the proof of its end and of its reads"
)]
#[expect(
    clippy::many_single_char_names,
    reason = "byte-scan names, as the reference scans it is held to"
)]
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        part_memo_ok(s.spec_bytes(), *old(part)),
        old(part).lo <= old(part).hi ==> old(part).lo <= pos,
    ensures
        end == term_ref(s.spec_bytes(), pos as int, pos as int, cap as int),
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        part_memo_ok(s.spec_bytes(), *final(part)),
        old(part).hi <= final(part).hi <= s.spec_bytes().len(),
        final(part).lo <= final(part).hi ==> final(part).lo <= end,
        final(reads)@ <= old(reads)@ + 5 * (end - pos) + 4 + (final(part).hi - old(part).hi),
)]
fn term_text_end(s: &str, pos: usize, cap: usize, part: &mut PartMemo) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            *part == *old(part),
            part_memo_ok(s.spec_bytes(), *old(part)),
            old(part).lo <= old(part).hi ==> old(part).lo <= pos,
            term_ref(b@, i as int, pos as int, cap as int)
                == term_ref(b@, pos as int, pos as int, cap as int),
        invariant_except_break
            reads@ <= old(reads)@ + 5 * (i - pos),
        ensures
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            *part == *old(part),
            i == term_ref(b@, pos as int, pos as int, cap as int),
            reads@ <= old(reads)@ + 5 * (i - pos) + 4,
        decreases n - i,
    ))]
    while i < n && i - pos <= cap {
        // A character is looked at (its byte and the two after it, for white space).
        proof! { *reads = Ghost(reads@ + 4); }
        let c = b[i];
        if c == b')' || c == b'|' || c == b'[' || c == b']' {
            break;
        }
        if c == b'"' {
            if part.lo <= i && i < part.hi {
                // The part does not close, as an earlier scan found.
                proof! {
                    assert(b@[i as int] == 0x22u8);
                }
                return i;
            }
            proof! {
                // The part memo's end is at or before this start.
                assert(old(part).hi <= i);
            }
            let mut j = i + 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    reads@ <= old(reads)@ + 5 * (i - pos) + 4,
                    n == s.spec_bytes().len(),
                    b@ == s.spec_bytes(),
                    pos <= i < j <= n,
                    b@[i as int] == 0x22u8,
                    is_char_boundary(s.spec_bytes(), i as int),
                    part_close(b@, j as int) == part_close(b@, i as int + 1),
                    forall|k: int|
                        i < k < j && b@[k] == 0x22u8 ==> #[trigger] part_close(b@, k + 1)
                            == part_close(b@, i as int + 1),
                    *part == *old(part),
                    part_memo_ok(s.spec_bytes(), *old(part)),
                    old(part).lo <= old(part).hi ==> old(part).lo <= pos,
                    old(part).hi <= i,
                    i - pos <= cap,
                    term_ref(b@, i as int, pos as int, cap as int)
                        == term_ref(b@, pos as int, pos as int, cap as int),
                ensures
                    j < n,
                    b@[j as int] == 0x22u8,
                    reads@ <= old(reads)@ + 5 * (i - pos) + 4,
                decreases n - j,
            ))]
            loop {
                if j >= n {
                    count_term_tail_reads(j - i);
                    record_part_failure(s, i, j, part);
                    proof! { *reads = Ghost(reads@ + (j - i - 1)); }
                    return i;
                }
                if b[j] == b'"' {
                    break;
                }
                if b[j] == b'\\' {
                    if j + 1 < n {
                        j += 2;
                    } else {
                        count_term_tail_reads(j + 1 - i);
                        record_part_failure(s, i, j, part);
                        proof! { *reads = Ghost(reads@ + (j - i - 1)); }
                        return i;
                    }
                } else {
                    j += 1;
                }
            }
            proof! {
                lemma_after_ascii(s, j as int);
            }
            // The quoted part, read to its closing quote, is taken whole.
            proof! { *reads = Ghost(reads@ + (j + 1 - i)); }
            i = j + 1;
        } else if c == b'\\' && i + 1 < n && b[i + 1] < 0x80 && !is_white_space_at(b, i + 1) {
            proof! {
                lemma_after_ascii(s, i as int);
                lemma_after_ascii(s, i + 1);
            }
            i += 2;
        } else {
            if is_white_space_at(b, i) {
                break;
            }
            proof! {
                lemma_step(s, i as int);
            }
            i += lead_width_of(c);
        }
    }
    i
}

/// The end of the call word at `pos` (`callword_len`): letters and `_`, then
/// `()`. The letters are a run of class `5`, read through its memo (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 5, *old(memo)),
        old(memo).lo <= old(memo).hi ==> old(memo).lo <= pos,
    ensures
        opt(r) == callword_ref(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 5, *final(memo)),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).lo <= final(memo).hi,
        final(memo).lo <= pos,
        old(memo).hi <= final(memo).hi,
        final(memo).hi <= s.spec_bytes().len(),
        final(reads)@ <= old(reads)@ + (final(memo).hi - old(memo).hi) + 1,
)]
fn callword_end(s: &str, pos: usize, memo: &mut RunMemo) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof_with! { Tracked(reads) }
    let a = run_memo_at(s, pos, 5, memo);
    if a > pos && n - a >= 2 && b[a] == b'(' && b[a + 1] == b')' {
        proof! {
            lemma_after_ascii(s, a + 1);
        }
        Some(a + 2)
    } else {
        None
    }
}

/// The end of the identifier at `pos` (`ident_len`): a name, then dotted
/// segments (`alert.attack`). It reads the identifier and one byte more, none
/// when there is none (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        opt(r) == ident_ref(s.spec_bytes(), pos as int),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(reads)@ <= old(reads)@ + match r {
            Some(e) => e - pos + 1,
            None => 0int,
        },
)]
fn ident_end(s: &str, pos: usize) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    if !(is_alpha(b[pos]) || b[pos] == b'_') {
        return None;
    }
    proof! {
        lemma_after_ascii(s, pos as int);
    }
    proof_with! { Tracked(reads) }
    let mut i = run_of(s, pos + 1, 1);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos < i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            segments_ref(b@, i as int) == segments_ref(b@, run_end(b@, 1, pos + 1)),
        invariant_except_break
            reads@ <= old(reads)@ + (i - pos),
        ensures
            pos < i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            i == segments_ref(b@, run_end(b@, 1, pos + 1)),
            reads@ <= old(reads)@ + (i - pos) + 1,
        decreases n - i,
    ))]
    while i < n && b[i] == b'.' {
        proof! {
            lemma_after_ascii(s, i as int);
        }
        proof_with! { Tracked(reads) }
        let segment = run_of(s, i + 1, 1);
        if segment == i + 1 {
            break;
        }
        i = segment;
    }
    Some(i)
}

/// The `foreach` template at `pos` (`template_len`): name characters
/// (`[A-Za-z0-9_.]`) and `<<FIELD>>` markers, at least one marker. `Ok` with
/// its end; `Err` with the end of the first run of name characters, when no
/// marker follows it, which is the only way there is none.
///
/// The marker's name is read through `probe`'s memo (class `3`; a start at or
/// after the memo's, or two bytes past `pos` at most: `old(probe).lo <= pos +
/// 2`). It reads the name characters, each marker, and the name after the last
/// `<<` that opens no marker: at most the scan's length and two bytes more,
/// and the growth of the probe memo (`reads`). Where it ends, `Ok(e)` or
/// `Err(e)`, no marker starts and a run of name characters ends.
#[expect(
    clippy::many_single_char_names,
    reason = "byte-scan names, as the reference scans it is held to"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 3, *old(probe)),
        old(probe).hi <= s.spec_bytes().len(),
        old(probe).lo <= old(probe).hi ==> old(probe).lo <= pos + 2,
    ensures
        run_memo_ok(s.spec_bytes(), 3, *final(probe)),
        (r is Err) == !marker_at(s.spec_bytes(), run_end(s.spec_bytes(), 4, pos as int)),
        r matches Err(stop) ==> stop == run_end(s.spec_bytes(), 4, pos as int) && pos <= stop
            <= s.spec_bytes().len(),
        r matches Ok(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ) && e == run_end(s.spec_bytes(), 4, e as int) && !marker_at(s.spec_bytes(), e as int),
        old(probe).hi <= final(probe).hi <= s.spec_bytes().len(),
        final(probe).lo <= final(probe).hi ==> final(probe).lo <= match r {
            Ok(e) => e + 2,
            Err(e) => e + 2,
        },
        final(reads)@ <= old(reads)@ + (match r {
            Ok(e) => e - pos,
            Err(e) => e - pos,
        }) + 2 + (final(probe).hi - old(probe).hi),
)]
fn template_end(s: &str, pos: usize, probe: &mut RunMemo) -> Result<usize, usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof_with! { Tracked(reads) }
    let stop = run_of(s, pos, 4);
    proof! {
        lemma_run_end_from(b@, 4, pos as int, stop as int);
    }
    let mut i = stop;
    let mut seen = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= stop <= i <= n,
            stop == run_end(b@, 4, pos as int),
            i == run_end(b@, 4, i as int),
            is_char_boundary(s.spec_bytes(), i as int),
            seen ==> pos < i,
            !seen ==> i == stop,
            seen ==> marker_at(b@, stop as int),
            run_memo_ok(b@, 3, *probe),
            probe.lo <= probe.hi ==> probe.lo <= i + 2,
            old(probe).hi <= probe.hi <= n,
        invariant_except_break
            reads@ <= old(reads)@ + (i - pos) + 1 + (probe.hi - old(probe).hi),
        ensures
            pos <= stop <= i <= n,
            i == run_end(b@, 4, i as int),
            is_char_boundary(s.spec_bytes(), i as int),
            seen ==> pos < i,
            !seen ==> i == stop,
            seen == marker_at(b@, stop as int),
            !marker_at(b@, i as int),
            run_memo_ok(b@, 3, *probe),
            probe.lo <= probe.hi ==> probe.lo <= i + 2,
            old(probe).hi <= probe.hi <= n,
            reads@ <= old(reads)@ + (i - pos) + 2 + (probe.hi - old(probe).hi),
        decreases n - i,
    ))]
    loop {
        if n - i >= 2 && b[i] == b'<' && b[i + 1] == b'<' {
            proof! {
                lemma_after_ascii(s, i as int);
                lemma_after_ascii(s, i + 1);
            }
            proof_with! { Tracked(reads) }
            let k = run_memo_at(s, i + 2, 3, probe);
            if k > i + 2 && n - k >= 2 && b[k] == b'>' && b[k + 1] == b'>' {
                proof! {
                    lemma_after_ascii(s, k + 1);
                }
                proof_with! { Tracked(reads) }
                let next = run_of(s, k + 2, 4);
                proof! {
                    lemma_run_end_from(b@, 4, (k + 2) as int, next as int);
                }
                i = next;
                seen = true;
                continue;
            }
            // The name after the `<<` is empty, or no `>>` follows it.

            proof! {
                assert(!marker_at(b@, i as int));
            }
            break;
        }
        // No `<<` starts here.

        proof! {
            assert(!marker_at(b@, i as int));
        }
        break;
    }
    if seen { Ok(i) } else { Err(stop) }
}

/// The template at `pos` of `s` (`template_end`), unless the memo knows there
/// is none: a scan records where it stopped (the end of the first run of name
/// characters when no marker follows it, the end of the template when one
/// does, and the last marker that opens none), and a later start in that run,
/// from which the scan stops at the same place, is not scanned again. A start
/// is at or after the memo's (`old(memo).lo <= pos`), so one outside it is
/// past its end: the bytes read are at most the growth of the two memos' ends
/// and two more (`reads`); `probe` is the memo of the marker's name, whose
/// start is at most two bytes past the template memo's end.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        no_template(s.spec_bytes(), *old(memo)),
        run_memo_ok(s.spec_bytes(), 3, *old(probe)),
        old(probe).hi <= s.spec_bytes().len(),
        old(memo).lo <= old(memo).hi ==> old(memo).lo <= pos,
        old(probe).lo <= old(probe).hi ==> old(memo).lo <= old(memo).hi && old(probe).lo <= old(
            memo,
        ).hi + 2,
    ensures
        no_template(s.spec_bytes(), *final(memo)),
        run_memo_ok(s.spec_bytes(), 3, *final(probe)),
        (r is None) == !marker_at(s.spec_bytes(), run_end(s.spec_bytes(), 4, pos as int)),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).lo <= final(memo).hi,
        r is None ==> final(memo).lo <= pos,
        r matches Some(e) ==> final(memo).lo <= e,
        old(memo).hi <= final(memo).hi <= s.spec_bytes().len(),
        old(probe).hi <= final(probe).hi <= s.spec_bytes().len(),
        final(probe).lo <= final(probe).hi ==> final(probe).lo <= final(memo).hi + 2,
        final(reads)@ <= old(reads)@ + (final(memo).hi - old(memo).hi) + (final(probe).hi - old(
            probe,
        ).hi) + 2,
)]
fn template_at(s: &str, pos: usize, memo: &mut NoTemplate, probe: &mut RunMemo) -> Option<usize> {
    if memo.lo <= pos && pos <= memo.hi {
        proof! {
            reveal(no_template);
        }
        return None;
    }
    proof! {
        reveal(no_template);
    }
    proof_with! { Tracked(reads) }
    let call_1 = template_end(s, pos, probe);
    match call_1 {
        Ok(end) => {
            proof! {
                reveal(no_template);
            }
            memo.lo = end;
            memo.hi = end;
            Some(end)
        }
        Err(stop) => {
            proof! {
                reveal(no_template);
                assert forall|p: int| pos <= p <= stop implies #[trigger] run_end(
                    s.spec_bytes(),
                    4,
                    p,
                ) == stop by {
                    lemma_run_end_from(s.spec_bytes(), 4, pos as int, p);
                }
            }
            memo.lo = pos;
            memo.hi = stop;
            None
        }
    }
}

/// The end of the tstats prefix field at `pos` (`prefix_field_len`): name
/// characters, `.` and `*` (a run of class `2`, read through its memo:
/// `reads`), then `=`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 2, *old(memo)),
        old(memo).lo <= old(memo).hi ==> old(memo).lo <= pos,
    ensures
        opt(r) == prefix_field_ref(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 2, *final(memo)),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).lo <= final(memo).hi,
        final(memo).lo <= pos,
        old(memo).hi <= final(memo).hi,
        final(memo).hi <= s.spec_bytes().len(),
        final(reads)@ <= old(reads)@ + (final(memo).hi - old(memo).hi) + 1,
)]
fn prefix_field_end(s: &str, pos: usize, memo: &mut RunMemo) -> Option<usize> {
    let b = s.as_bytes();
    proof_with! { Tracked(reads) }
    let name = run_memo_at(s, pos, 2, memo);
    if name > pos && name < b.len() && b[name] == b'=' {
        proof! {
            lemma_after_ascii(s, name as int);
        }
        Some(name + 1)
    } else {
        None
    }
}

/// The end of the dynamic name at `pos` (`dynamic_ref`), through its memo. The run of name
/// characters from `pos` is read from `pos`, past the memo's end (a start in the memo is answered
/// by it), so its bytes are the growth of the memo's end and one more; the name after a `{` is
/// read from after the `{`, which is at or past `fend`, so its bytes are the growth of `fend`
/// (and what it reads after the closing `}`, the token's); the name characters after the `}`
/// are the token's. The bytes read (`reads`) are at most those, and four more.
#[expect(
    clippy::many_single_char_names,
    reason = "byte-scan names, as the reference scans it is held to"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        dyn_memo_ok(s.spec_bytes(), *old(memo)),
        old(memo).lo <= old(memo).hi ==> old(memo).lo <= pos,
    ensures
        dyn_memo_ok(s.spec_bytes(), *final(memo)),
        end_is(dynamic_ref(s.spec_bytes(), pos as int), r),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).lo <= final(memo).hi,
        final(memo).lo <= pos,
        old(memo).hi <= final(memo).hi,
        old(memo).fend <= final(memo).fend,
        final(reads)@ <= old(reads)@ + (final(memo).hi - old(memo).hi) + (final(memo).fend - old(
            memo,
        ).fend) + (match r {
            Some(e) => (e - pos) as int,
            None => 0int,
        }) + 4,
)]
fn dynamic_end(s: &str, pos: usize, memo: &mut DynMemo) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        reveal(dyn_memo_ok);
    }
    if memo.lo <= pos && pos <= memo.hi {
        return memo.end;
    }
    proof_with! { Tracked(reads) }
    let r0 = run_of(s, pos, 0);
    let mut res: Option<usize> = None;
    let mut fend = memo.fend;
    let mut stop = r0;
    proof! {
        // A start past the memo's end, or the memo knows nothing: a `{` at `r0` is at or after
        // where the last name read ended.
        if memo.lo <= memo.hi {
            assert(memo.hi < pos);
        }
        assert(r0 as int == run_end(s.spec_bytes(), 0, pos as int));
    }
    if n - r0 > 1 && b[r0] == b'{' {
        proof! {
            lemma_after_ascii(s, r0 as int);
            if memo.lo <= memo.hi {
                if (r0 as int) < memo.fend {
                    assert(s.spec_bytes()[r0 as int] != 0x7Bu8);
                }
            }
            assert(memo.fend <= r0);
        }
        // The byte after the `{`, which the scan reads whether or not a name starts there.
        count_name_reads(0);
        proof! { *reads = Ghost(reads@ + 1); }
        if is_alpha(b[r0 + 1]) || b[r0 + 1] == b'_' {
            proof! {
                lemma_after_ascii(s, r0 as int + 1);
            }
            proof_with! { Tracked(reads) }
            let j = run_of(s, r0 + 2, 4);
            fend = j;
            stop = j;
            if j < n && b[j] == b'}' {
                proof! {
                    lemma_after_ascii(s, j as int);
                }
                proof_with! { Tracked(reads) }
                let e = run_of(s, j + 1, 0);
                res = Some(e);
                stop = e;
            }
        }
    }
    proof! {
        let bs = s.spec_bytes();
        assert forall|p: int| pos <= p <= r0 implies end_is(#[trigger] dynamic_ref(bs, p), res) by {
            lemma_run_end_from(bs, 0, pos as int, p);
        }
        assert forall|k: int| r0 < k < fend implies #[trigger] bs[k] != 0x7Bu8 by {
            if fend != memo.fend {
                if k > r0 + 1 {
                    lemma_run_takes(bs, 4, r0 as int + 2, k);
                }
            }
        }
    }
    count_name_reads(stop - pos);
    memo.lo = pos;
    memo.hi = r0;
    memo.end = res;
    memo.fend = fend;
    res
}

/// The end of the token name at `pos` (`token_name_ref`), when a `$` starts one. A scan reads the
/// bytes from `pos` to where its run ends, one more, and the `$` before it: the growth of
/// `fend` and three bytes (`reads`). Only a `$` starts a scan, and a `$` is not in a run, so the
/// next one starts at or after the end of the run this one read.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        name_memo_ok(s.spec_bytes(), *old(memo)),
        old(memo).lo <= pos,
    ensures
        name_memo_ok(s.spec_bytes(), *final(memo)),
        end_is(token_name_ref(s.spec_bytes(), pos as int), r),
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).lo <= pos + 1,
        old(memo).fend <= final(memo).fend,
        final(reads)@ <= old(reads)@ + (final(memo).fend - old(memo).fend) + 3,
)]
fn token_name_end(s: &str, pos: usize, memo: &mut NameMemo) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        reveal(name_memo_ok);
    }
    if b[pos] != b'$' {
        count_name_reads(0);
        proof! { *reads = Ghost(reads@ + 1); }
        return None;
    }
    proof! {
        lemma_after_ascii(s, pos as int);
        // The `$` is not in `lo..fend`: the scan starts at or after the end of the last one's run.
        assert(memo.fend <= pos);
    }
    if n - pos > 1 && (is_alpha(b[pos + 1]) || b[pos + 1] == b'_') {
        proof! {
            lemma_after_ascii(s, pos as int + 1);
        }
        proof! { *reads = Ghost(reads@ + 1); }
        proof_with! { Tracked(reads) }
        let j = run_of(s, pos + 2, 6);
        proof! {
            let bs = s.spec_bytes();
            assert forall|k: int| pos + 1 <= k < j implies #[trigger] bs[k] != 0x24u8 by {
                if k > pos + 1 {
                    lemma_run_takes(bs, 6, pos as int + 2, k);
                }
            }
        }
        count_name_reads(j - pos);
        proof! { *reads = Ghost(reads@ + 1); }
        memo.lo = pos + 1;
        memo.fend = j;
        if j < n && b[j] == b'$' {
            proof! {
                lemma_after_ascii(s, j as int);
            }
            Some(j + 1)
        } else {
            None
        }
    } else {
        count_name_reads(1);
        proof! { *reads = Ghost(reads@ + 2); }
        memo.lo = pos + 1;
        memo.fend = pos + 1;
        None
    }
}

/// Whether byte `i` of `b` is `c`.
#[verus_spec(r => ensures r == byte_is(b@, i as int, c))]
fn is_byte(b: &[u8], i: usize, c: u8) -> bool {
    i < b.len() && b[i] == c
}

/// Whether byte `i` of `b` is a digit.
#[verus_spec(r => ensures r == digit_at(b@, i as int))]
fn is_digit_at(b: &[u8], i: usize) -> bool {
    i < b.len() && b'0' <= b[i] && b[i] <= b'9'
}

/// Whether byte `i` of `b` starts an exponent: `e` or `E`.
#[verus_spec(r => ensures r == exponent_at(b@, i as int))]
fn is_exponent_at(b: &[u8], i: usize) -> bool {
    is_byte(b, i, b'e') || is_byte(b, i, b'E')
}

/// The number at the digit at `pos` of `s`, as Splunk reads one as far as it goes (`number_ref`,
/// #5291): its end, and whether it is a number. Digits, a point with digits or an exponent after
/// it, and an exponent; what goes on where no number can (`1.2.3`, `1..2`, `1e`, `1e5.5`) is
/// taken with it, and it is none. A point that neither a digit nor an exponent follows is left to
/// the parser (`1.`, `5.b`). Whether the value is finite is not asked here (`crate::operands`).
///
/// It reads each byte of the token once but those it looks at first and the runs read again, and
/// at most four more in all (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        digit_at(s.spec_bytes(), pos as int),
    ensures
        (r.0 as int, r.1) == number_ref(s.spec_bytes(), pos as int),
        pos < r.0 <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), r.0 as int),
        old(reads)@ <= final(reads)@ <= old(reads)@ + (r.0 - pos) + 4,
)]
pub(crate) fn number_end(s: &str, pos: usize) -> (usize, bool) {
    let b = s.as_bytes();
    // No position in the text overflows one past it.
    let _ = b.len();
    proof_with! { Tracked(reads) }
    let whole = run_of(s, pos, 7);
    proof! {
        assert(run_end(s.spec_bytes(), 7, pos as int) == run_end(s.spec_bytes(), 7, pos + 1));
        lemma_run_grows_past(s.spec_bytes(), 7, pos + 1);
    }
    let mut pointed = false;
    let mut fraction = whole;
    if is_byte(b, whole, b'.') {
        proof! {
            lemma_after_ascii(s, whole as int);
            *reads = Ghost(reads@ + 1);
        }
        if is_byte(b, whole + 1, b'.') {
            proof_with! { Tracked(reads) }
            let end = run_of(s, whole + 1, 4);
            return (end, false);
        }
        if is_digit_at(b, whole + 1) || is_exponent_at(b, whole + 1) {
            pointed = true;
            proof_with! { Tracked(reads) }
            let digits = run_of(s, whole + 1, 7);
            fraction = digits;
        }
    }
    if is_exponent_at(b, fraction) {
        proof! {
            lemma_after_ascii(s, fraction as int);
            *reads = Ghost(reads@ + 1);
        }
        let mut power = fraction + 1;
        if is_byte(b, power, b'+') || is_byte(b, power, b'-') {
            proof! {
                lemma_after_ascii(s, power as int);
            }
            power += 1;
        }
        if !is_digit_at(b, power) {
            proof_with! { Tracked(reads) }
            let end = run_of(s, power, 4);
            return (end, false);
        }
        proof_with! { Tracked(reads) }
        let last = run_of(s, power, 7);
        if is_exponent_at(b, last) {
            proof_with! { Tracked(reads) }
            let end = run_of(s, last, 4);
            return (end, false);
        }
        if is_byte(b, last, b'.') {
            proof! {
                lemma_after_ascii(s, last as int);
                *reads = Ghost(reads@ + 1);
            }
            if is_digit_at(b, last + 1) || is_byte(b, last + 1, b'.') {
                proof_with! { Tracked(reads) }
                let end = run_of(s, last + 1, 4);
                return (end, false);
            }
        }
        return (last, true);
    }
    if pointed && is_byte(b, fraction, b'.') {
        proof! {
            lemma_after_ascii(s, fraction as int);
            *reads = Ghost(reads@ + 1);
        }
        if is_digit_at(b, fraction + 1) || is_byte(b, fraction + 1, b'.') {
            proof_with! { Tracked(reads) }
            let end = run_of(s, fraction + 1, 4);
            return (end, false);
        }
    }
    (fraction, true)
}

/// Where the first hit from `from` is (`at`), when `from <= at`; nothing known
/// when `from > at`.
#[verus_verify]
#[derive(Clone, Copy)]
struct Cursor {
    from: usize,
    at: usize,
    /// The bytes the cursor's scans have read in this run.
    #[cfg(verus_keep_ghost_body)]
    cr: Ghost<int>,
}

/// The cursor that knows nothing.
#[verus_spec(c => ensures c.from > c.at, c.cr@ == 0)]
fn unknown() -> Cursor {
    proof_with! { cr: Ghost(0) }
    Cursor { from: 1, at: 0 }
}

/// The run of word bytes the last search word read, `lo..end`, so that a word
/// cut inside it does not read it again (a word of a command that takes names
/// stops at each `'`, a word of `fields` at a `+`): every word that starts in
/// it ends at `end`, and the cursors remember where the next `'`, `+`, `*` and
/// byte that is no letter are.
#[verus_verify]
#[derive(Clone, Copy)]
struct WordRun {
    lo: usize,
    end: usize,
    quote: Cursor,
    plus: Cursor,
    star: Cursor,
    other: Cursor,
    /// The bytes the scan of the run has read (three to a byte it took,
    /// which is what `word_stops` looks at, and three more).
    #[cfg(verus_keep_ghost_body)]
    scan: Ghost<int>,
}

#[verus_verify]
impl WordRun {
    /// The memo that says nothing.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] run_ok(r, b),
            r.lo == 0,
            r.end == 0,
            run_reads(r) == 0,
            forall|pos: int| #[trigger] cursors_before(r, pos),
    )]
    fn new() -> Self {
        proof_with! { scan: Ghost(0) }
        WordRun {
            lo: 0,
            end: 0,
            quote: unknown(),
            plus: unknown(),
            star: unknown(),
            other: unknown(),
        }
    }
}

/// The first byte `kind` hits in `p..end` of the run (`first_hit`), from the
/// cursor when it knows, else by a scan that the cursor then remembers.
#[expect(
    clippy::many_single_char_names,
    reason = "byte-scan names, as the reference scans it is held to"
)]
#[verus_spec(r =>
    with
        Tracked(lo): Tracked<Ghost<int>>
    requires
        cursor_ok(*old(c), s.spec_bytes(), kind, lo@, end as int),
        lo@ <= p <= end <= s.spec_bytes().len(),
        old(c).from <= old(c).at ==> old(c).from <= p,
    ensures
        cursor_ok(*final(c), s.spec_bytes(), kind, lo@, end as int),
        r == first_hit(s.spec_bytes(), kind, p as int, end as int),
        p <= r <= end,
        final(c).from <= final(c).at ==> final(c).from <= p,
)]
fn seek(s: &str, c: &mut Cursor, kind: u8, p: usize, end: usize) -> usize {
    if c.from <= p && p <= c.at {
        proof! {
            lemma_first_hit_from(s.spec_bytes(), kind, c.from as int, p as int, end as int);
        }
        return c.at;
    }
    let b = s.as_bytes();
    let mut k = p;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == s.spec_bytes(),
            p <= k <= end <= b@.len(),
            first_hit(b@, kind, k as int, end as int) == first_hit(b@, kind, p as int, end as int),
        decreases end - k,
    ))]
    while k < end && !hits_byte(kind, b[k]) {
        k += 1;
    }
    // A start outside the cursor's is past its end, so the bytes read are the
    // run's from `p` to the hit and no more of them than the run holds.
    proof! { c.cr = Ghost(c.cr@ + (k - p) + 1); }
    c.from = p;
    c.at = k;
    k
}

/// The search word at `pos` (which no word stops at): its kind and length,
/// `word_len_ref` whatever the memo says. A word that starts in the last run
/// ends where it does, and the cursors find the next `'`, `+`, `*` and byte
/// that is no letter without reading again what they read, so a run of words
/// cut inside it is read once.
#[verus_verify(rlimit(100))]
#[verus_spec(r =>
    with
        Tracked(done): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        !stops_word(s.spec_bytes(), pos as int),
        run_ok(*old(run), s.spec_bytes()),
        cursors_before(*old(run), pos as int),
        old(run).lo <= pos,
        old(done)@ <= 14 * old(run).lo,
    ensures
        run_ok(*final(run), s.spec_bytes()),
        r.1 == word_len_ref(s.spec_bytes(), pos as int, ctx),
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        cursors_before(*final(run), (pos + r.1) as int),
        final(run).lo <= pos,
        final(done)@ <= 14 * final(run).lo,
)]
fn word_token(s: &str, pos: usize, ctx: Ctx, run: &mut WordRun) -> (K, usize) {
    let b = s.as_bytes();
    let n = b.len();
    proof_decl! { let ghost bs = b@; }
    if !(run.lo <= pos && pos < run.end) {
        // A new run: read it to its end once. The runs before it end at or
        // before `pos`, and their scans' reads are `done`.
        proof! {
            lemma_run_reads(*run, bs);
        }
        proof! { *done = Ghost(done@ + run_reads(*run)); }
        let mut e = pos;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                b@ == bs,
                bs == s.spec_bytes(),
                n == bs.len(),
                pos <= e <= n,
                e == pos ==> !stops_word(bs, pos as int),
                word_end(bs, e as int) == word_end(bs, pos as int),
            decreases n - e,
        ))]
        while !word_stops(b, e) {
            e += 1;
        }
        proof_with! { scan: Ghost(3 * (e - pos) + 3) }
        let call_1 = WordRun {
            lo: pos,
            end: e,
            quote: unknown(),
            plus: unknown(),
            star: unknown(),
            other: unknown(),
        };
        *run = call_1;
    }
    proof! {
        lemma_word_end(bs, run.lo as int);
        lemma_word_end_from(bs, run.lo as int, pos as int);
        lemma_stop_boundary(s, run.end as int);
        lemma_step(s, pos as int);
        encode_utf8_valid_utf8(s@);
        opentide_spec::lemma_char_within(bs, pos as int, run.end as int);
    }
    let end = run.end;
    proof_decl! { let ghost lo: int = run.lo as int; }
    if n - end >= 2 && b[end] == b'(' && b[end + 1] == b')' {
        proof_with! { Tracked(Ghost(lo)) }
        let hit = seek(s, &mut run.other, 3, pos, end);
        if hit == end {
            proof! {
                lemma_after_ascii(s, end + 1);
            }
            if ctx.not_search && !ctx.after_operator && !ctx.call_words {
                // `count()` is a name, `(`, `)`: not a search word.
                return (K::IDENT, end - pos);
            }
            return (K::CALL_WORD, end + 2 - pos);
        }
    }
    if ctx.narrow_words {
        proof_with! { Tracked(Ghost(lo)) }
        let star = seek(s, &mut run.star, 2, pos, end);
        if star == end {
            proof_with! { Tracked(Ghost(lo)) }
            let quote = seek(s, &mut run.quote, 0, pos, end);
            proof! {
                lemma_first_hit(bs, 0, pos as int, end as int);
            }
            if quote < end {
                // At the `'`, or past it when it comes first.
                let head = if quote == pos { pos + 1 } else { quote };
                proof! {
                    lemma_after_ascii(s, quote as int);
                }
                return (classify_at(s, pos, head), head - pos);
            }
        }
    }
    let sign = b[pos] == b'+' || b[pos] == b'-';
    if ctx.signs && !sign {
        // After the first character, which can be any character.
        let first = pos + lead_width_of(b[pos]);
        proof_with! { Tracked(Ghost(lo)) }
        let plus = seek(s, &mut run.plus, 1, first, end);
        proof! {
            lemma_first_hit(bs, 1, first as int, end as int);
        }
        if plus < end {
            proof! {
                lemma_after_ascii(s, plus as int);
            }
            return (classify_at(s, pos, plus), plus - pos);
        }
    }
    if ctx.signs && sign {
        proof! {
            lemma_after_ascii(s, pos as int);
        }
        return (if b[pos] == b'+' { K::PLUS } else { K::MINUS }, 1);
    }
    (word_kind_at(s, pos, end, false), end - pos)
}

/// What the scans remember between tokens: the string memos, the compound
/// memo, the word run, the memos of the run scans (the template's, the marker
/// name's, the tstats prefix field's and the call word's), and, as a ghost, the
/// bytes the run scans have read (`runs`).
#[verus_verify]
struct Scans {
    quote_miss: QuoteMemo,
    no_compound: NoCompound,
    words: WordRun,
    no_template: NoTemplate,
    probe: RunMemo,
    prefix: RunMemo,
    call: RunMemo,
    #[cfg(verus_keep_ghost_body)]
    runs: Ghost<int>,
    tick: TickMemo,
    #[cfg(verus_keep_ghost_body)]
    ticks: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    wdone: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    raw: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    logos: Ghost<int>,
    part: PartMemo,
}

#[verus_verify]
impl Scans {
    /// The scans, which remember nothing yet.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>| #[trigger] scans_ok(r, b, 0),
            r.runs@ == 0,
            hisum(r) == 0,
            r.ticks@ == 0,
            r.tick.gap_hi == 0,
            r.tick.triple == usize::MAX,
            r.wdone@ == 0,
            run_reads(r.words) == 0,
            r.raw@ == 0,
            r.logos@ == 0,
            r.part.hi == 0,
            forall|pos: int| #[trigger] part_floor(r, pos),
    )]
    fn new() -> Self {
        proof_with! { runs: Ghost(0), ticks: Ghost(0), wdone: Ghost(0), raw: Ghost(0), logos: Ghost(0) }
        let r = Scans {
            quote_miss: QuoteMemo::new(),
            no_compound: NoCompound::new(),
            words: WordRun::new(),
            no_template: NoTemplate::new(),
            probe: RunMemo::new(),
            prefix: RunMemo::new(),
            call: RunMemo::new(),
            tick: TickMemo::new(),
            part: PartMemo::new(),
        };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] scans_ok(r, b, 0) by {
                reveal(no_template);
                reveal(run_memo_ok);
            }
        }
        r
    }
}

/// What the expression scans of dynamic names and token names remember between tokens, apart
/// from the other scans' (`Scans`): their memos, and, as a ghost, the bytes each has read.
#[verus_verify]
struct Names {
    dm: DynMemo,
    tm: NameMemo,
    #[cfg(verus_keep_ghost_body)]
    dynr: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    tnr: Ghost<int>,
}

#[verus_verify]
impl Names {
    /// The name scans, which remember nothing yet.
    #[verus_spec(r => ensures forall|b: Seq<u8>| #[trigger] names_ok(r, b, 0))]
    fn new() -> Self {
        proof_with! { dynr: Ghost(0), tnr: Ghost(0) }
        let r = Names {
            dm: DynMemo::new(),
            tm: NameMemo::new(),
        };
        proof! {
            assert forall|b: Seq<u8>| #[trigger] names_ok(r, b, 0) by {
                reveal(dyn_memo_ok);
                reveal(name_memo_ok);
            }
        }
        r
    }
}

/// The expression token at `pos` that is no string, the longest match of what logos's `Expr` was
/// before #2748, but for a number (#5291): a dynamic name when one starts here (it contains a `{`
/// and a `}`, which no other token does, so nothing is longer or equal), else a token name (the
/// only token that starts with a `$`), else at a digit a number (`number_end`), else the longest
/// match of the rest (`expr_at`). It is read through the name scans' memos,
/// which this moves on (`names_memos` at the next byte: the token is at least one long); the
/// bytes they read are the growth of their memos' ends and the token's, and four (three) more.
#[verus_spec(r =>
    with
        Tracked(logos): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        names_memos(*old(names), s.spec_bytes(), pos as int),
    ensures
        r matches Some(t) ==> 0 < t.1 && pos + t.1 <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            pos + t.1,
        ),
        names_memos(*final(names), s.spec_bytes(), pos as int + 1),
        old(names).dm.hi <= final(names).dm.hi,
        old(names).dm.fend <= final(names).dm.fend,
        old(names).tm.fend <= final(names).tm.fend,
        old(logos)@ <= final(logos)@,
        final(logos)@ <= old(logos)@ + (match r {
            Some(t) => t.1 as int,
            None => 0int,
        }) + 4,
        final(names).dynr@ <= old(names).dynr@ + (final(names).dm.hi - old(names).dm.hi) + (
        final(names).dm.fend - old(names).dm.fend) + (match r {
            Some(t) => t.1 as int,
            None => 0int,
        }) + 4,
        final(names).tnr@ <= old(names).tnr@ + (final(names).tm.fend - old(names).tm.fend) + 3,
)]
fn expr_found(s: &str, pos: usize, names: &mut Names) -> Option<(K, usize)> {
    proof_with! { Tracked(&mut names.dynr) }
    let call_1 = dynamic_end(s, pos, &mut names.dm);
    if let Some(end) = call_1 {
        return Some((K::DYNAMIC_NAME, end - pos));
    }
    proof_with! { Tracked(&mut names.tnr) }
    let call_2 = token_name_end(s, pos, &mut names.tm);
    if let Some(end) = call_2 {
        return Some((K::TOKEN_NAME, end - pos));
    }
    if is_digit_at(s.as_bytes(), pos) {
        proof_with! { Tracked(logos) }
        let call_3 = number_end(s, pos);
        return Some((K::NUMBER_TOKEN, call_3.0 - pos));
    }
    proof_with! { Tracked(logos) }
    expr_at(s, pos)
}

/// A token inside an expression's parentheses.
#[expect(clippy::collapsible_if, reason = "Verus does not take let chains")]
// The proof of the expression dispatch, with the memos of every scan it calls, takes more than the
// default budget (the counts of the run, tick, word and logos scans made it longer).
#[verus_verify(rlimit(100))]
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        first_char == lead_width(s.spec_bytes()[pos as int]),
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
        names_ok(*old(names), s.spec_bytes(), pos as int),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        scans_ok(*final(scans), s.spec_bytes(), pos + r.1),
        names_ok(*final(names), s.spec_bytes(), pos + r.1),
        final(scans).runs@ <= old(scans).runs@ + (hisum(*final(scans)) - hisum(*old(scans))) + 2,
        ticks_same(*old(scans), *final(scans)),
        final(scans).logos@ <= old(scans).logos@ + r.1 + 4,
)]
fn expr_token(
    s: &str,
    pos: usize,
    first_char: usize,
    scans: &mut Scans,
    names: &mut Names,
) -> (K, usize) {
    proof! {
        lemma_step(s, pos as int);
    }
    if let Some(end) = string_end(s, pos, false, scans) {
        return (K::STRING_TOKEN, end - pos);
    }
    proof! {
        assert(scans_ok(*scans, s.spec_bytes(), pos + 1));
    }
    proof_with! { Tracked(&mut scans.logos) }
    let call_1 = expr_found(s, pos, names);
    match call_1 {
        Some((kind, len)) => {
            proof_with! { Tracked(&mut scans.runs) }
            let call_2 = template_at(s, pos, &mut scans.no_template, &mut scans.probe);
            if let Some(t) = call_2 {
                if t - pos >= len {
                    return (K::TEMPLATE_NAME, t - pos);
                }
            }
            (kind, len)
        }
        None => (K::ERROR_TOKEN, first_char),
    }
}

/// A token in a search or a list.
// The proof of the whole search dispatch, with the memos of every scan it calls, takes more than
// the default budget (the word state made it longer); `opentide-core`'s `mask.rs` does the same.
#[verus_verify(rlimit(100))]
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        first_char == lead_width(s.spec_bytes()[pos as int]),
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        scans_ok(*final(scans), s.spec_bytes(), pos + r.1),
        final(scans).runs@ <= old(scans).runs@ + (hisum(*final(scans)) - hisum(*old(scans))) + 1,
        ticks_same(*old(scans), *final(scans)),
        final(scans).logos@ <= old(scans).logos@ + r.1 + 4,
)]
fn search_token(s: &str, pos: usize, first_char: usize, ctx: Ctx, scans: &mut Scans) -> (K, usize) {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        lemma_step(s, pos as int);
    }
    if ctx.prefix_fields {
        proof_with! { Tracked(&mut scans.runs) }
        let call_1 = prefix_field_end(s, pos, &mut scans.prefix);
        if let Some(end) = call_1 {
            return (K::PREFIX_FIELD, end - pos);
        }
    }
    // The scan is `compound_at`, proved, with its memo. `after_equals` means the token before it is
    // the operator and what lies between is white space or a comment: none ends in a backslash, so
    // the test of the byte before `pos` never fails, and the proof of the scan's reads has the
    // fact (`guarded`).

    if ctx.after_equals && ctx.not_search {
        if pos == 0 || b[pos - 1] != b'\\' {
            let (found, scanned) = compound_at(s, pos, &mut scans.no_compound);
            count_compound_reads(scanned);
            if let Some(len) = found {
                proof! {
                    lemma_compound_end(s.spec_bytes(), pos as int);
                }
                return (K::STRING_TOKEN, len);
            }
        } else {
            // The test builds count the refusals: none ever happens (the tests hold it), so the
            // guard changes no output.
            count_compound_refusal();
        }
    }
    if let Some(end) = string_end(s, pos, true, scans) {
        return (K::STRING_TOKEN, end - pos);
    }
    proof! {
        assert(scans_ok(*scans, s.spec_bytes(), pos + 1));
    }
    if ctx.not_search && !ctx.at_start && n - pos >= 2 {
        // The loose comparisons are a search's: here a `=` is itself whatever follows it (`==` is
        // `=` and `=`), and `<>` is `<` and `>`.
        if b[pos] == b'=' {
            proof! {
                lemma_after_ascii(s, pos as int);
            }
            return (K::EQ, 1);
        }
        if b[pos] == b'<' && b[pos + 1] == b'>' {
            proof! {
                lemma_after_ascii(s, pos as int);
            }
            return (K::LT, 1);
        }
    }
    if !word_stops(b, pos) {
        // A word, or a call word: read without logos, with the word memo.
        proof_with! { Tracked(&mut scans.wdone) }
        let call_2 = word_token(s, pos, ctx, &mut scans.words);
        return call_2;
    }
    proof_with! { Tracked(&mut scans.logos) }
    let call_3 = search_at(s, pos);
    match call_3 {
        Some((token, len)) => (search_kind_at(token, s, pos, pos + len), len),
        None => (K::ERROR_TOKEN, first_char),
    }
}

/// The raw text of a directive at `pos`, when it is one: its length. A call
/// word is not text (`CASE(Admin()`: the call word is longer than the text,
/// which ends at the `)` of its `()`), so it is looked for first, through its
/// memo, and the text is not read where there is one. A macro of `macro_len`
/// bytes (none: `0`) takes the place of the text when it is no shorter. The raw
/// text is no longer due once the branch decides (`clear_raw`), unless a macro
/// wins. The bytes the text takes are counted in `raw`: at most five to a byte
/// of it, four more, and, for a quoted part that does not close, the growth of the
/// part memo's end.
#[verus_spec(r =>
    with
        Tracked(runs): Tracked<&mut Ghost<int>>,
        Tracked(raw): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        run_memo_ok(s.spec_bytes(), 5, *old(call)),
        old(call).lo <= old(call).hi ==> old(call).lo <= pos,
        part_memo_ok(s.spec_bytes(), *old(part)),
        old(part).lo <= old(part).hi ==> old(part).lo <= pos,
    ensures
        opt(r) == raw_ref(s.spec_bytes(), pos as int, macro_len as int),
        run_memo_ok(s.spec_bytes(), 5, *final(call)),
        part_memo_ok(s.spec_bytes(), *final(part)),
        old(part).hi <= final(part).hi <= s.spec_bytes().len(),
        final(part).lo <= final(part).hi ==> final(part).lo <= pos + (match r {
            Some(len) => len as int,
            None => if macro_len > 1 {
                macro_len as int
            } else {
                1int
            },
        }),
        r matches Some(len) ==> 0 < len <= s.spec_bytes().len() - pos && is_char_boundary(
            s.spec_bytes(),
            (pos + len) as int,
        ) && len > macro_len,
        final(call).lo <= final(call).hi,
        final(call).lo <= pos,
        old(call).hi <= final(call).hi,
        final(call).hi <= s.spec_bytes().len(),
        final(runs)@ <= old(runs)@ + (final(call).hi - old(call).hi) + 1,
        final(raw)@ <= old(raw)@ + (match r {
            Some(len) => 5 * len + 4,
            None => 5 * macro_len + 9,
        }) + (final(part).hi - old(part).hi),
)]
fn raw_branch(
    s: &str,
    pos: usize,
    macro_len: usize,
    modes: &mut Modes<'_>,
    call: &mut RunMemo,
    part: &mut PartMemo,
) -> Option<usize> {
    let b = s.as_bytes();
    proof_with! { Tracked(runs) }
    let call_1 = callword_end(s, pos, call);
    let call_len = match call_1 {
        Some(end) => end - pos,
        None => 0,
    };
    if call_len > 0 {
        clear_raw(modes);
        return None;
    }
    proof_with! { Tracked(raw) }
    let call_2 = term_text_end(s, pos, usize::MAX, part);
    let len = call_2 - pos;
    if macro_len > 0 && macro_len >= len {
        return None;
    }
    clear_raw(modes);
    // `CASE( ( x)`: a lone `(` is the token, not the text.
    let lone = len == 1 && b[pos] == b'(';
    if len > 0 && !lone { Some(len) } else { None }
}

/// The next token at `pos`: its kind and length. Every token is at least one
/// byte long and ends on a char boundary inside the source, whatever the stage
/// tracker says, and the scans' memos stay true.
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
        names_ok(*old(names), s.spec_bytes(), pos as int),
        part_floor(*old(scans), pos as int),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        scans_ok(*final(scans), s.spec_bytes(), pos + r.1),
        names_ok(*final(names), s.spec_bytes(), pos + r.1),
        part_floor(*final(scans), (pos + r.1) as int),
        final(scans).runs@ <= old(scans).runs@ + (hisum(*final(scans)) - hisum(*old(scans))) + r.1
            + 3,
        final(scans).ticks@ <= old(scans).ticks@ + 11 + 3 * r.1 + (tick_slack(
            *final(scans),
            s.spec_bytes().len() as int,
        ) - tick_slack(*old(scans), s.spec_bytes().len() as int)),
        final(scans).raw@ <= old(scans).raw@ + 5 * r.1 + 9 + (final(scans).part.hi - old(
            scans,
        ).part.hi),
        final(scans).logos@ <= old(scans).logos@ + r.1 + 4,
)]
fn next_token(
    s: &str,
    pos: usize,
    modes: &mut Modes<'_>,
    scans: &mut Scans,
    names: &mut Names,
) -> (K, usize) {
    let b = s.as_bytes();
    proof! {
        lemma_step(s, pos as int);
    }
    let first_char = lead_width_of(b[pos]);
    if b[pos] == b'`' {
        // A backtick starts a comment or a macro, or is a token of its own: none
        // of the scanners below reads one (the tracker's flags are not needed).
        proof_with! { Tracked(&mut scans.ticks) }
        let tick = scan_tick_at(s, pos, &mut scans.tick);
        let comment = matches!(tick, Some((true, _)));
        // A comment, or a macro no longer than the text, takes the place of the
        // raw text of a directive.
        if raw_due(modes) && !comment {
            let macro_len = match tick {
                Some((false, end)) => end - pos,
                _ => 0,
            };
            proof_with! { Tracked(&mut scans.runs), Tracked(&mut scans.raw) }
            let call_1 = raw_branch(s, pos, macro_len, modes, &mut scans.call, &mut scans.part);
            if let Some(len) = call_1 {
                return (K::TERM_TEXT_TOKEN, len);
            }
        }
        return tick_token(s, pos, tick);
    }
    if raw_due(modes) && !is_white_space_at(b, pos) {
        proof_with! { Tracked(&mut scans.runs), Tracked(&mut scans.raw) }
        let call_2 = raw_branch(s, pos, 0, modes, &mut scans.call, &mut scans.part);
        if let Some(len) = call_2 {
            return (K::TERM_TEXT_TOKEN, len);
        }
    }
    if command_position(modes) {
        // tree-sitter reads the command word as an identifier here, where
        // only a command (or a macro) can start: `fields{` is `fields`
        // then `{`, `a{}.b` is `a` then `{}.b`.
        proof_with! { Tracked(&mut scans.runs) }
        let call_3 = ident_end(s, pos);
        if let Some(end) = call_3 {
            return (K::IDENT, end - pos);
        }
    }
    let (expr, ctx) = context(modes, pos);
    if expr {
        expr_token(s, pos, first_char, scans, names)
    } else {
        search_token(s, pos, first_char, ctx, scans)
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The memo of the string scan and the scan it saves are proved with Verus
// (#2639, `.agents/skills/verus/SKILL.md`), over the source's bytes:
// `string_at` is the reference scan `string_ref` for every memo the kernel's
// `Skip::wf` holds of, and leaves one; every end it returns is after an ASCII
// quote, inside the source and on a char boundary. The driver holds one memo
// per quote kind, starts it at `Skip::new()` and writes it through `string_at`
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
/// it is the end; `Err` with the offset the scan stopped at: the end, or a
/// backslash that ends the text.
pub open spec fn quoted_ref(b: Seq<u8>, quote: u8, i: int) -> Result<int, int>
    decreases b.len() - i,
{
    if i >= b.len() {
        Err(b.len() as int)
    } else if i < 0 {
        Err(i)
    } else if b[i] == 0x5Cu8 {
        if i + 1 < b.len() {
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
/// character is not a space or one of `"()[]|=<>!,` and a backtick. That is
/// `stops_word` not holding at `e`: white space is read from the character's
/// bytes (`blank_at`: ASCII's six), and the other characters are ASCII.
pub open spec fn continues(b: Seq<u8>, e: int) -> bool {
    !stops_word(b, e)
}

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

/// The rule of the quote `q`.
pub(crate) open spec fn rule_of(q: u8) -> QuoteRule {
    if q == 0x22u8 {
        DOUBLE
    } else {
        SINGLE
    }
}

/// SPL's rules are ones the kernel scans by: no byte stops a string, and a
/// backslash takes any byte.
pub(crate) proof fn lemma_rule(q: u8)
    requires
        q == 0x22u8 || q == 0x27u8,
    ensures
        rule_of(q).wf(),
        rule_of(q).delim == q,
        rule_of(q).escape is Backslash,
        forall|c: u8| !#[trigger] rule_of(q).stops@.contains(c),
        forall|c: u8| !#[trigger] rule_of(q).unescaped@.contains(c),
{
    assert forall|c: u8| !#[trigger] rule_of(q).stops@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
    assert forall|c: u8| !#[trigger] rule_of(q).unescaped@.contains(c) by {
        let i = c as u128;
        assert((0u128 >> i) & 1u128 != 1u128) by (bit_vector);
    }
}

/// The kernel's scan under `q`'s rule is SPL's `quoted_ref`, step for step.
proof fn lemma_spl_kernel(b: Seq<u8>, q: u8, i: int)
    requires
        q == 0x22u8 || q == 0x27u8,
        0 <= i,
    ensures
        kernel_quoted_ref(b, rule_of(q), i) == quoted_ref(b, q, i),
    decreases b.len() - i,
{
    lemma_rule(q);
    if i < b.len() {
        assert(!rule_of(q).stops@.contains(b[i]));
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() {
                lemma_spl_kernel(b, q, i + 2);
            }
        } else if b[i] != q {
            lemma_spl_kernel(b, q, i + 1);
        }
    }
}

/// Where the quoted part read from `j` (after its opening `"`) closes: the
/// offset of its closing quote; a backslash takes the byte after it unless
/// it is the end, and none closes it then.
pub open spec fn part_close(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        None
    } else if b[j] == 0x22u8 {
        Some(j)
    } else if b[j] == 0x5Cu8 {
        if j + 1 < b.len() {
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
    } else if blank_at(b, i) {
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

/// No compound scan from a char boundary in `lo..hi` finds one.
#[verifier::opaque]
spec fn none_from(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|p: int| lo <= p < hi && is_char_boundary(b, p) ==> !(#[trigger] compound_ref(b, p)).0
}

/// What the memo says of the source is true, and its counts are in step: the scans have read at
/// most `front` and `hi` and `hit` and the end of the last failed part and ten for each scan, and
/// every start they can still make is tame (`tame_from`).
spec fn compound_ok(m: NoCompound, b: Seq<u8>) -> bool {
    &&& m.lo <= m.hi <= b.len() && none_from(b, m.lo as int, m.hi as int)
    &&& 0 <= m.front@ <= b.len()
    &&& 0 <= m.hit@ <= b.len()
    &&& 0 <= m.fail_end@ <= b.len()
    &&& 0 <= m.scans@
    &&& m.fail_at@ >= 0 ==> opener_fail(b, m.fail_at@) && m.fail_end@ == part_reach(b, m.fail_at@)
    &&& m.fail_at@ >= 0 ==> m.fail_at@ < m.hi
    &&& m.fail_at@ < 0 ==> m.fail_end@ == 0
    &&& m.scans@ <= (if m.hi > m.hit@ {
        m.hi as int
    } else {
        m.hit@
    })
    &&& 0 <= m.reads@ <= m.front@ + m.hi + m.hit@ + m.fail_end@ + 10 * m.scans@
    &&& tame_from(b, m.front@, m.hi as int, m.hit@)
}

/// The next scan starts at or past the memo's start, the last compound's end and the last failed
/// part's start, and the scans are no more than the bytes lexed.
spec fn compound_pos(m: NoCompound, pos: int) -> bool {
    &&& m.lo <= pos
    &&& m.hit@ <= pos
    &&& m.fail_at@ <= pos
}

// The driver is proved with Verus too (#2639). `next_token` is every scanner
// of the lexer, over the source's bytes: whatever the stage tracker says
// (`Modes`, behind adapters that claim nothing), the token it returns is at
// least one byte long and ends on a char boundary inside the source, so
// `lex`'s loop moves from token to token and the lexemes tile the source.
// The string and compound memos ride in `Scans` (`scans_ok`): that a string
// scan starts at or past its memo's `last` is proved, not trusted. Trusted:
// logos's search and expression tokens end on a char boundary, a search
// call word in `()` (`search_at`, `expr_at`). White space is read from its
// bytes (`blank_at`), which a test holds to ASCII's six white space characters.
// The stage tracker, opaque: the scanners read it through the adapters below.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExModes<'s>(Modes<'s>);

// A search token, opaque: only `search_kind_at` reads it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSearch(Search);

/// The character that starts at char boundary `i` of `s` ends on a char
/// boundary inside it.
proof fn lemma_step(s: &str, i: int)
    requires
        0 <= i < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i),
    ensures
        i + lead_width(s.spec_bytes()[i]) <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), i + lead_width(s.spec_bytes()[i])),
{
    encode_utf8_valid_utf8(s@);
    lemma_char_end(s.spec_bytes(), i);
}

/// After an ASCII byte of `s` comes a char boundary.
proof fn lemma_after_ascii(s: &str, i: int)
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

/// An ASCII letter.
pub open spec fn alpha(c: u8) -> bool {
    (0x61u8 <= c <= 0x7Au8) || (0x41u8 <= c <= 0x5Au8)
}

/// Whether the byte class `class` takes `c`: `0` letters, digits and `_`;
/// `1` those and `:`; `2` those and `.`, `*`; `4` those and `.`; `5` letters and
/// `_`; `6` those of `0` and `.`, `:`; `7` digits; any other, upper-case letters, digits and `_`.
pub open spec fn class_takes(class: u8, c: u8) -> bool {
    let name = alpha(c) || (0x30u8 <= c <= 0x39u8) || c == 0x5Fu8;
    if class == 0 {
        name
    } else if class == 1 {
        name || c == 0x3Au8
    } else if class == 2 {
        name || c == 0x2Eu8 || c == 0x2Au8
    } else if class == 4 {
        name || c == 0x2Eu8
    } else if class == 5 {
        alpha(c) || c == 0x5Fu8
    } else if class == 6 {
        name || c == 0x2Eu8 || c == 0x3Au8
    } else if class == 7 {
        0x30u8 <= c <= 0x39u8
    } else {
        (0x41u8 <= c <= 0x5Au8) || (0x30u8 <= c <= 0x39u8) || c == 0x5Fu8
    }
}

/// Where the run of bytes `class` takes from `i` ends.
pub open spec fn run_end(b: Seq<u8>, class: u8, i: int) -> int
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() || !class_takes(class, b[i]) {
        i
    } else {
        run_end(b, class, i + 1)
    }
}

/// A run read from inside it ends where it does.
proof fn lemma_run_end_from(b: Seq<u8>, class: u8, i: int, j: int)
    requires
        0 <= i <= j <= run_end(b, class, i),
    ensures
        run_end(b, class, j) == run_end(b, class, i),
    decreases j - i,
{
    if i < j {
        lemma_run_end_from(b, class, i + 1, j);
    }
}

/// What the run memo says of the source is true.
#[verifier::opaque]
spec fn run_memo_ok(b: Seq<u8>, class: u8, m: RunMemo) -> bool {
    &&& m.lo > m.hi ==> m.hi == 0
    &&& m.lo <= m.hi ==> {
        &&& m.hi <= b.len()
        &&& is_char_boundary(b, m.hi as int)
        &&& forall|p: int| m.lo <= p <= m.hi ==> #[trigger] run_end(b, class, p) == m.hi
    }
}

/// What a scan that sets the memo's `triple` may read: the text, once (three bytes a position).
pub open spec fn trip_cost(old_triple: usize, new_triple: usize, n: int) -> int {
    if old_triple == usize::MAX && new_triple != usize::MAX {
        3 * n
    } else {
        0int
    }
}

/// Whether a backtick that no backslash escapes stands at `p`.
pub open spec fn open_tick(b: Seq<u8>, p: int) -> bool {
    0 <= p < b.len() && b[p] == 0x60u8 && !escaped_quote(b, p)
}

/// Whether three backticks start at `p`.
pub open spec fn triple_at(b: Seq<u8>, p: int) -> bool {
    0 <= p && p + 2 < b.len() && b[p] == 0x60u8 && b[p + 1] == 0x60u8 && b[p + 2] == 0x60u8
}

/// What the tick memo says of the source is true.
spec fn tick_memo_ok(b: Seq<u8>, m: TickMemo) -> bool {
    &&& m.triple != usize::MAX ==> forall|p: int| p >= m.triple ==> !#[trigger] triple_at(b, p)
    &&& m.gap_lo > m.gap_hi ==> m.gap_hi == 0
    &&& m.gap_lo <= m.gap_hi ==> {
        &&& m.gap_hi <= b.len()
        &&& forall|k: int| m.gap_lo < k < m.gap_hi ==> !#[trigger] open_tick(b, k)
    }
}

/// A run of name bytes holds no backtick.
proof fn lemma_no_tick_in_run(b: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        forall|k: int| i <= k < run_end(b, 0, i) ==> #[trigger] b[k] != 0x60u8,
    decreases b.len() - i,
{
    if i < b.len() && class_takes(0, b[i]) {
        lemma_no_tick_in_run(b, i + 1);
    }
}

/// The last byte of a run of name bytes is a name byte, so no backslash.
proof fn lemma_run_last(b: Seq<u8>, i: int)
    requires
        0 <= i < run_end(b, 0, i),
    ensures
        class_takes(0, b[run_end(b, 0, i) - 1]),
    decreases b.len() - i,
{
    if i + 1 < run_end(b, 0, i + 1) {
        lemma_run_last(b, i + 1);
    }
}

/// What the part memo says of the source is true: from each `"` in `lo..hi` the part does
/// not close (`part_close`).
spec fn part_memo_ok(b: Seq<u8>, m: PartMemo) -> bool {
    &&& m.lo > m.hi ==> m.hi == 0
    &&& m.lo <= m.hi ==> {
        &&& m.hi <= b.len()
        &&& forall|k: int|
            m.lo <= k < m.hi && #[trigger] b[k] == 0x22u8 ==> part_close(b, k + 1) is None
    }
}

/// The first three backticks at or after `j`.
pub open spec fn first_triple(b: Seq<u8>, j: int) -> Option<int>
    decreases b.len() - j,
{
    if j < 0 || j + 2 >= b.len() {
        None
    } else if triple_at(b, j) {
        Some(j)
    } else {
        first_triple(b, j + 1)
    }
}

/// There are none where none starts.
proof fn lemma_no_triple(b: Seq<u8>, j: int)
    requires
        forall|p: int| p >= j ==> !#[trigger] triple_at(b, p),
    ensures
        first_triple(b, j) is None,
    decreases b.len() - j,
{
    if 0 <= j && j + 2 < b.len() {
        lemma_no_triple(b, j + 1);
    }
}

/// Whether white space starts at `i` of `b`: a space, a tab, a line feed, a vertical tab, a form
/// feed or a carriage return. Splunk 10.6 takes no other character for white space (#5018).
pub open spec fn blank_at(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && (0x09u8 <= b[i] <= 0x0Du8 || b[i] == 0x20u8)
}

/// Whether `c` may stand between a macro's backtick and its name or its end: a space or a tab.
pub open spec fn pad(c: u8) -> bool {
    c == 0x20u8 || c == 0x09u8
}

/// The first byte at or after `i` that is no padding.
pub open spec fn pad_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && pad(b[i]) {
        pad_end(b, i + 1)
    } else {
        i
    }
}

/// `hi`, without the padding before it, no lower than `lo`.
pub open spec fn pad_start(b: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if 0 <= lo < hi <= b.len() && pad(b[hi - 1]) {
        pad_start(b, lo, hi - 1)
    } else {
        hi
    }
}

/// The first backtick at or after `i` that no backslash escapes, or the end.
pub open spec fn next_tick(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if 0 <= i < b.len() && !open_tick(b, i) {
        next_tick(b, i + 1)
    } else {
        i
    }
}

/// The comment (`true`) or macro (`false`) that starts at `p`, and its end. A comment opens with
/// three backticks and ends with the first three after them. A macro is a backtick, a name, maybe
/// `(`, anything but a backtick and `)`, and a backtick; spaces and tabs may stand before the name
/// and before the closing backtick. A backtick that a backslash escapes neither opens a macro nor
/// closes its arguments (#5020).
pub open spec fn tick_ref(b: Seq<u8>, p: int) -> Option<(bool, int)> {
    if triple_at(b, p) {
        match first_triple(b, p + 3) {
            Some(j) => Some((true, j + 3)),
            None => None,
        }
    } else if p < 0 || !open_tick(b, p) {
        None
    } else {
        let from = pad_end(b, p + 1);
        let name = run_end(b, 0, from);
        let close = next_tick(b, name);
        let last = pad_start(b, name, close);
        let bare = pad_end(b, name);
        if name == from || name >= b.len() {
            None
        } else if b[name] == 0x28u8 {
            if close < b.len() && last > name + 1 && b[last - 1] == 0x29u8 {
                Some((false, close + 1))
            } else {
                None
            }
        } else if bare < b.len() && b[bare] == 0x60u8 {
            Some((false, bare + 1))
        } else {
            None
        }
    }
}

/// A tick scan's answer as the specification's.
pub open spec fn tick_opt(r: Option<(bool, usize)>) -> Option<(bool, int)> {
    match r {
        Some(t) => Some((t.0, t.1 as int)),
        None => None,
    }
}

/// The end of the call word at `p`: letters and `_`, then `()`.
pub open spec fn callword_ref(b: Seq<u8>, p: int) -> Option<int> {
    let e = run_end(b, 5, p);
    if e > p && e + 1 < b.len() && b[e] == 0x28u8 && b[e + 1] == 0x29u8 {
        Some(e + 2)
    } else {
        None
    }
}

/// The end of the tstats prefix field at `p`: name characters, `.` and `*`, then `=`.
pub open spec fn prefix_field_ref(b: Seq<u8>, p: int) -> Option<int> {
    let e = run_end(b, 2, p);
    if e > p && e < b.len() && b[e] == 0x3Du8 {
        Some(e + 1)
    } else {
        None
    }
}

/// Where the dotted segments from `i` end: a `.` and a run of class `1`, as many as there are.
pub open spec fn segments_ref(b: Seq<u8>, i: int) -> int
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if 0 <= i < b.len() && b[i] == 0x2Eu8 && run_end(b, 1, i + 1) > i + 1 {
        segments_ref(b, run_end(b, 1, i + 1))
    } else {
        i
    }
}

/// The end of the identifier at `p`: a letter or `_`, a run of class `1`, then dotted segments.
pub open spec fn ident_ref(b: Seq<u8>, p: int) -> Option<int> {
    if 0 <= p < b.len() && class_takes(5, b[p]) {
        Some(segments_ref(b, run_end(b, 1, p + 1)))
    } else {
        None
    }
}

/// Whether a backslash at `i` takes the character after it into a directive's text: any ASCII one
/// but a blank.
pub open spec fn escapes(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 1 < b.len() && b[i] == 0x5Cu8 && b[i + 1] < 0x80 && !blank_at(b, i + 1)
}

/// Where the raw text of a directive that starts at `start` ends, read from `i`: before the
/// first `)`, `|`, `[`, `]`, white space or `"` that opens no quoted part, outside the quoted parts
/// and not after a backslash; or once more than `cap` bytes are read.
pub open spec fn term_ref(b: Seq<u8>, i: int, start: int, cap: int) -> int
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
    when 0 <= i
    via term_ref_ends
{
    if i >= b.len() || i - start > cap || b[i] == 0x29u8 || b[i] == 0x7Cu8 || b[i] == 0x5Bu8 || b[i]
        == 0x5Du8 {
        i
    } else if b[i] == 0x22u8 {
        match part_close(b, i + 1) {
            Some(j) => term_ref(b, j + 1, start, cap),
            None => i,
        }
    } else if escapes(b, i) {
        term_ref(b, i + 2, start, cap)
    } else if blank_at(b, i) {
        i
    } else {
        term_ref(b, i + lead_width(b[i]), start, cap)
    }
}

#[via_fn]
proof fn term_ref_ends(b: Seq<u8>, i: int, start: int, cap: int) {
    if i < b.len() {
        lemma_part_stop(b, i + 1);
    }
}

/// Whether a `<<FIELD>>` marker starts at `e`: `<<`, upper-case letters,
/// digits and `_` (one at least), `>>`.
pub open spec fn marker_at(b: Seq<u8>, e: int) -> bool {
    let k = run_end(b, 3, e + 2);
    &&& 0 <= e && e + 1 < b.len() && b[e] == 0x3Cu8 && b[e + 1] == 0x3Cu8
    &&& k > e + 2 && k + 1 < b.len() && b[k] == 0x3Eu8 && b[k + 1] == 0x3Eu8
}

/// What the template memo says of the source is true.
#[verifier::opaque]
spec fn no_template(b: Seq<u8>, m: NoTemplate) -> bool {
    &&& m.lo > m.hi ==> m.hi == 0
    &&& m.lo <= m.hi ==> {
        &&& m.hi <= b.len()
        &&& forall|p: int| m.lo <= p <= m.hi ==> #[trigger] run_end(b, 4, p) == m.hi
        &&& !marker_at(b, m.hi as int)
    }
}

/// A run ends no earlier than it starts.
proof fn lemma_run_grows_past(b: Seq<u8>, class: u8, i: int)
    ensures
        run_end(b, class, i) >= i,
    decreases b.len() - i,
{
    if 0 <= i < b.len() && class_takes(class, b[i]) {
        lemma_run_grows_past(b, class, i + 1);
    }
}

/// Whether byte `i` of `b` is `c`.
pub open spec fn byte_is(b: Seq<u8>, i: int, c: u8) -> bool {
    0 <= i < b.len() && b[i] == c
}

/// Whether byte `i` of `b` is a digit.
pub open spec fn digit_at(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && 0x30u8 <= b[i] <= 0x39u8
}

/// Whether byte `i` of `b` is `e` or `E`, which start an exponent.
pub open spec fn exponent_at(b: Seq<u8>, i: int) -> bool {
    byte_is(b, i, 0x65u8) || byte_is(b, i, 0x45u8)
}

/// Whether a point at `i` goes on where a number has ended: a digit or a point follows it.
pub open spec fn point_goes_on(b: Seq<u8>, i: int) -> bool {
    byte_is(b, i, 0x2Eu8) && (digit_at(b, i + 1) || byte_is(b, i + 1, 0x2Eu8))
}

/// The number that starts at the digit at `p`, as Splunk 10.6.1 reads one as far as it goes
/// (#5291): where it ends, and whether it is a number.
///
/// Digits; then a point, when a digit or an exponent follows it, and digits; then an exponent:
/// `e` or `E`, a sign or none, and digits. Where no number can go on and the text does, the number
/// takes the letters, digits, `_` and points from there, and is none: two points, an exponent with
/// no digit (`1e`, `1e+b`, `5.eb`), and after a fraction or an exponent a second one (`1.2.3`,
/// `1e5e5`, `1e5.5`). A point that neither a digit nor an exponent follows ends the number: the
/// grammar takes it (`1.`) or joins with it (`5.b`).
pub open spec fn number_ref(b: Seq<u8>, p: int) -> (int, bool) {
    let whole = run_end(b, 7, p);
    if byte_is(b, whole, 0x2Eu8) && byte_is(b, whole + 1, 0x2Eu8) {
        (run_end(b, 4, whole + 1), false)
    } else {
        let pointed = byte_is(b, whole, 0x2Eu8) && (digit_at(b, whole + 1) || exponent_at(
            b,
            whole + 1,
        ));
        let fraction = if pointed {
            run_end(b, 7, whole + 1)
        } else {
            whole
        };
        if exponent_at(b, fraction) {
            exponent_ref(b, fraction)
        } else if pointed && point_goes_on(b, fraction) {
            (run_end(b, 4, fraction + 1), false)
        } else {
            (fraction, true)
        }
    }
}

/// The number whose exponent's `e` is at `e`: `number_ref` from there.
pub open spec fn exponent_ref(b: Seq<u8>, e: int) -> (int, bool) {
    let power = if byte_is(b, e + 1, 0x2Bu8) || byte_is(b, e + 1, 0x2Du8) {
        e + 2
    } else {
        e + 1
    };
    let last = run_end(b, 7, power);
    if !digit_at(b, power) {
        (run_end(b, 4, power), false)
    } else if exponent_at(b, last) {
        (run_end(b, 4, last), false)
    } else if point_goes_on(b, last) {
        (run_end(b, 4, last + 1), false)
    } else {
        (last, true)
    }
}

/// The bytes `class` takes from `i` up to where its run ends are all taken.
proof fn lemma_run_takes(b: Seq<u8>, class: u8, i: int, k: int)
    requires
        0 <= i <= k < run_end(b, class, i),
    ensures
        class_takes(class, b[k]),
    decreases k - i,
{
    if i < k {
        lemma_run_takes(b, class, i + 1, k);
    }
}

/// Whether the dynamic name that logos's `Dynamic` reads from where a run of name characters
/// ends, at `r`, ends where `e` says (`end_is`): `{`, a letter or `_`, name characters and `.`,
/// `}`, and name characters, as many as there are.
pub open spec fn dyn_tail(b: Seq<u8>, r: int) -> Option<int> {
    let j = run_end(b, 4, r + 2);
    if 0 <= r && r + 1 < b.len() && b[r] == 0x7Bu8 && class_takes(5, b[r + 1]) && j < b.len()
        && b[j] == 0x7Du8 {
        Some(run_end(b, 0, j + 1))
    } else {
        None
    }
}

/// The end of the dynamic name that starts at `p` (`[A-Za-z0-9_]*\{[A-Za-z_][A-Za-z0-9_.]*\}
/// [A-Za-z0-9_]*`, logos's `Dynamic` before #2748), when there is one. The `{` no name character
/// is, so the run before it is the whole run from `p`, the name's end is where its run ends
/// (a `}` is no name byte), and the longest match takes every name character after the `}`: the
/// match is unique, and this is it.
pub open spec fn dynamic_ref(b: Seq<u8>, p: int) -> Option<int> {
    dyn_tail(b, run_end(b, 0, p))
}

/// The end of the token name that starts at `p` (`\$[A-Za-z_][A-Za-z0-9_.:]*\$`, logos's
/// `TokenName` before #2748), when there is one: the name's run ends at the first byte it does
/// not take, which a `$` is not, so it must be the closing `$`.
pub open spec fn token_name_ref(b: Seq<u8>, p: int) -> Option<int> {
    let j = run_end(b, 6, p + 2);
    if 0 <= p && p + 1 < b.len() && b[p] == 0x24u8 && class_takes(5, b[p + 1]) && j < b.len()
        && b[j] == 0x24u8 {
        Some(j + 1)
    } else {
        None
    }
}

/// A scan's answer is the end the reference says.
pub open spec fn end_is(a: Option<int>, e: Option<usize>) -> bool {
    match (a, e) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y as int,
        _ => false,
    }
}

/// What the dynamic name memo says of the source is true.
#[verifier::opaque]
spec fn dyn_memo_ok(b: Seq<u8>, m: DynMemo) -> bool {
    &&& m.lo > m.hi ==> m.hi == 0 && m.fend == 0
    &&& m.hi <= b.len()
    &&& m.fend <= b.len()
    &&& m.lo <= m.hi ==> {
        &&& forall|p: int| m.lo <= p <= m.hi ==> end_is(#[trigger] dynamic_ref(b, p), m.end)
        &&& m.end matches Some(e) ==> m.hi < e <= b.len() && is_char_boundary(b, e as int)
    }
    &&& forall|k: int| m.hi < k < m.fend ==> #[trigger] b[k] != 0x7Bu8
}

/// What the token name memo says of the source is true.
#[verifier::opaque]
spec fn name_memo_ok(b: Seq<u8>, m: NameMemo) -> bool {
    &&& m.fend <= b.len()
    &&& forall|k: int| m.lo <= k < m.fend ==> #[trigger] b[k] != 0x24u8
}

/// A byte that ends a search word, or starts none: ``"()[]|=<>!,`` and a
/// backtick.
pub open spec fn word_stop_byte(c: u8) -> bool {
    c == 0x22u8 || c == 0x28u8 || c == 0x29u8 || c == 0x5Bu8 || c == 0x5Du8 || c == 0x7Cu8 || c
        == 0x3Du8 || c == 0x3Cu8 || c == 0x3Eu8 || c == 0x21u8 || c == 0x2Cu8 || c == 0x60u8
}

/// Whether the stop byte at `i` of `b` is escaped: Splunk reads the backslashes of
/// a word as pairs from its start, so it is when an odd run of backslashes
/// ends just before it (`opentide_spec::backslashes_before`). `a=*\"x\"*`
/// is one word, `a=x\\"y` a word and a string (#4030).
pub open spec fn escaped_quote(b: Seq<u8>, i: int) -> bool {
    backslashes_before(b, i) % 2 == 1
}

/// Whether a search word stops at `i` of `b`: the end, white space, or a stop
/// byte (logos's `Search::Word`: its first character is none of them, and
/// `word_tail` reads up to the first). A stop byte that a backslash escapes is
/// none: it belongs to the word (#4030, #5020, #5099), so `(path=C:\dir\)` is
/// never closed. Three backticks are a comment's, which Splunk takes out before
/// it reads escapes. An escaped blank ends the word here; in Splunk it does in
/// some places (`path=C:\dir\ OR a=1`) and not in others (`a\ b=1`).
pub open spec fn stops_word(b: Seq<u8>, i: int) -> bool {
    i < 0 || i >= b.len() || (word_stop_byte(b[i]) && (triple_at(b, i) || !escaped_quote(b, i)))
        || blank_at(b, i)
}

/// Where the search word that starts at `i` ends: the first byte it stops at.
pub open spec fn word_end(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if stops_word(b, i) {
        i
    } else {
        word_end(b, i + 1)
    }
}

/// A word read from inside it ends where it does.
proof fn lemma_word_end_from(b: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= word_end(b, i),
    ensures
        word_end(b, j) == word_end(b, i),
    decreases j - i,
{
    if i < j {
        lemma_word_end_from(b, i + 1, j);
    }
}

/// A word ends inside the source, at or after its start.
proof fn lemma_word_end(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= word_end(b, i) <= b.len(),
        stops_word(b, word_end(b, i)),
    decreases b.len() - i,
{
    if !stops_word(b, i) {
        lemma_word_end(b, i + 1);
    }
}

/// Where a word stops is a char boundary: the end, an ASCII byte, or the lead
/// byte of a white-space character.
proof fn lemma_stop_boundary(s: &str, e: int)
    requires
        0 <= e <= s.spec_bytes().len(),
        stops_word(s.spec_bytes(), e),
    ensures
        is_char_boundary(s.spec_bytes(), e),
{
    encode_utf8_valid_utf8(s@);
    if e == s.spec_bytes().len() {
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    } else if s.spec_bytes()[e] < 0x80u8 {
        lemma_ascii_char(s.spec_bytes(), e);
    } else {
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(s.spec_bytes(), e);
    }
}

/// What a word's cursor looks for: `0` a `'`, `1` a `+`, `2` a `*`, `3` a byte
/// that is no ASCII letter or `_`.
pub open spec fn hits(kind: u8, c: u8) -> bool {
    if kind == 0 {
        c == 0x27u8
    } else if kind == 1 {
        c == 0x2Bu8
    } else if kind == 2 {
        c == 0x2Au8
    } else {
        !(alpha(c) || c == 0x5Fu8)
    }
}

/// The first byte `kind` hits in `p..end`, or `end`.
pub open spec fn first_hit(b: Seq<u8>, kind: u8, p: int, end: int) -> int
    decreases end - p,
{
    if p < 0 || p >= end {
        end
    } else if hits(kind, b[p]) {
        p
    } else {
        first_hit(b, kind, p + 1, end)
    }
}

/// From a start between `f` and the first hit from `f`, the first hit is the
/// same: no byte before it hits.
proof fn lemma_first_hit_from(b: Seq<u8>, kind: u8, f: int, p: int, end: int)
    requires
        0 <= f <= p <= first_hit(b, kind, f, end),
        p <= end,
    ensures
        first_hit(b, kind, p, end) == first_hit(b, kind, f, end),
    decreases p - f,
{
    if f < p {
        lemma_first_hit_from(b, kind, f + 1, p, end);
    }
}

/// The first hit is between the start and the end, and is a hit.
proof fn lemma_first_hit(b: Seq<u8>, kind: u8, p: int, end: int)
    requires
        0 <= p <= end <= b.len(),
    ensures
        p <= first_hit(b, kind, p, end) <= end,
        first_hit(b, kind, p, end) < end ==> hits(kind, b[first_hit(b, kind, p, end)]),
    decreases end - p,
{
    if p < end && !hits(kind, b[p]) {
        lemma_first_hit(b, kind, p + 1, end);
    }
}

/// What a cursor says of the source is true, inside the run `lo..end`, and the
/// bytes it has read in the run are at most the run's up to where it found
/// (one more than it: the byte that hit).
spec fn cursor_ok(c: Cursor, b: Seq<u8>, kind: u8, lo: int, end: int) -> bool {
    &&& c.from <= c.at ==> lo <= c.from && c.at <= end && c.at == first_hit(
        b,
        kind,
        c.from as int,
        end,
    ) && c.cr@ <= c.at - lo + 1
    &&& c.from > c.at ==> c.cr@ == 0
}

/// The bytes the run's scans have read: its own and its cursors'.
spec fn run_reads(r: WordRun) -> int {
    r.scan@ + r.quote.cr@ + r.plus.cr@ + r.star.cr@ + r.other.cr@
}

/// What the word memo says of the source is true.
spec fn run_ok(r: WordRun, b: Seq<u8>) -> bool {
    &&& r.lo <= r.end <= b.len()
    &&& r.lo < r.end ==> r.scan@ <= 3 * (r.end - r.lo) + 3
    &&& r.lo >= r.end ==> r.scan@ == 0 && r.quote.cr@ == 0 && r.plus.cr@ == 0 && r.star.cr@ == 0
        && r.other.cr@ == 0
    &&& r.lo < r.end ==> word_end(b, r.lo as int) == r.end
    &&& cursor_ok(r.quote, b, 0, r.lo as int, r.end as int)
    &&& cursor_ok(r.plus, b, 1, r.lo as int, r.end as int)
    &&& cursor_ok(r.star, b, 2, r.lo as int, r.end as int)
    &&& cursor_ok(r.other, b, 3, r.lo as int, r.end as int)
}

/// A run's scans, if the run is not empty, have read at most fourteen bytes for
/// each byte of it: six for the scan, two for each of four cursors.
proof fn lemma_run_reads(r: WordRun, b: Seq<u8>)
    requires
        run_ok(r, b),
    ensures
        run_reads(r) <= 14 * (r.end - r.lo),
{
}

/// The cursors of a run start at or before the token at `pos`, which is
/// where a new scan of one starts at or after.
spec fn cursors_before(r: WordRun, pos: int) -> bool {
    &&& r.quote.from <= r.quote.at ==> r.quote.from <= pos
    &&& r.plus.from <= r.plus.at ==> r.plus.from <= pos
    &&& r.star.from <= r.star.at ==> r.star.from <= pos
    &&& r.other.from <= r.other.at ==> r.other.from <= pos
}

/// Whether `c` is a sign, `+` or `-`.
pub open spec fn sign_byte(c: u8) -> bool {
    c == 0x2Bu8 || c == 0x2Du8
}

/// The length of the search word at `p` with the frame's spelling rules
/// (`search_lexed`), read without a memo: a call word (letters and `_` to
/// the word's end, then `()`) is a name, `(` and `)` where a name is wanted;
/// a word of a command that takes names stops at its first `'` (that quote
/// alone when it comes first) unless it holds a `*`; a word of `fields`
/// stops at a `+` after its first character; a sign is alone.
spec fn word_len_ref(b: Seq<u8>, p: int, ctx: Ctx) -> int {
    let end = word_end(b, p);
    let call = first_hit(b, 3, p, end) == end && end + 1 < b.len() && b[end] == 0x28u8 && b[end + 1]
        == 0x29u8;
    let quote = first_hit(b, 0, p, end);
    let plus = first_hit(b, 1, p + lead_width(b[p]), end);
    if call {
        if ctx.not_search && !ctx.after_operator && !ctx.call_words {
            end - p
        } else {
            end + 2 - p
        }
    } else if ctx.narrow_words && first_hit(b, 2, p, end) == end && quote < end {
        if quote == p {
            1
        } else {
            quote - p
        }
    } else if ctx.signs && !sign_byte(b[p]) && plus < end {
        plus - p
    } else if ctx.signs && sign_byte(b[p]) {
        1
    } else {
        end - p
    }
}

/// A compound scan's end is at or after its start, and past it when it finds
/// a compound (a compound is two units at least).
proof fn lemma_run_grows(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>)
    ensures
        compound_run(b, i, prev, found, first).1 >= i,
        compound_run(b, i, prev, found, first).0 && !found ==> compound_run(
            b,
            i,
            prev,
            found,
            first,
        ).1 > i,
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => {},
        Some((l, q)) => if l > 0 && i + l <= b.len() {
            lemma_run_grows(
                b,
                i + l,
                q,
                found || prev,
                if first is None && q {
                    Some(i)
                } else {
                    first
                },
            );
        },
    }
}

/// A compound found from `p` ends past `p`.
proof fn lemma_compound_end(b: Seq<u8>, p: int)
    requires
        compound_ref(b, p).0,
    ensures
        compound_ref(b, p).1 > p,
{
    lemma_run_grows(b, p, false, false, None);
}

/// The run scans' memos are true of the source, and each start the scans make
/// from the token at `pos` is at or after its memo's start (a memo records the
/// start of its last scan, which is at the token that scanned it or one byte
/// past). The marker name's memo starts at most two bytes past the template
/// memo's end, where the next marker name starts or after it.
spec fn runs_ok(m: Scans, b: Seq<u8>, pos: int) -> bool {
    &&& no_template(b, m.no_template)
    &&& run_memo_ok(b, 3, m.probe)
    &&& run_memo_ok(b, 2, m.prefix)
    &&& run_memo_ok(b, 5, m.call)
    &&& m.no_template.lo <= m.no_template.hi ==> m.no_template.lo <= pos
    &&& m.prefix.lo <= m.prefix.hi ==> m.prefix.lo <= pos
    &&& m.call.lo <= m.call.hi ==> m.call.lo <= pos
    &&& m.probe.lo <= m.probe.hi ==> m.no_template.lo <= m.no_template.hi && m.probe.lo
        <= m.no_template.hi + 2
    &&& m.no_template.hi <= b.len()
    &&& m.probe.hi <= b.len()
    &&& m.prefix.hi <= b.len()
    &&& m.call.hi <= b.len()
    &&& tick_memo_ok(b, m.tick)
    &&& m.tick.triple != usize::MAX ==> m.tick.triple <= pos + 3
    &&& m.tick.gap_lo <= m.tick.gap_hi ==> m.tick.gap_lo < pos
}

/// The ends of the run scans' memos, which bound what they have read.
spec fn hisum(m: Scans) -> int {
    m.no_template.hi + m.probe.hi + m.prefix.hi + m.call.hi
}

/// The run scans' memos and count are those of `a`.
spec fn runs_same(a: Scans, b: Scans) -> bool {
    &&& a.no_template.lo == b.no_template.lo
    &&& a.no_template.hi == b.no_template.hi
    &&& a.probe.lo == b.probe.lo
    &&& a.probe.hi == b.probe.hi
    &&& a.prefix.lo == b.prefix.lo
    &&& a.prefix.hi == b.prefix.hi
    &&& a.call.lo == b.call.lo
    &&& a.call.hi == b.call.hi
    &&& a.runs@ == b.runs@
    &&& a.tick.triple == b.tick.triple
    &&& a.tick.gap_lo == b.tick.gap_lo
    &&& a.tick.gap_hi == b.tick.gap_hi
    &&& a.ticks@ == b.ticks@
}

/// The tick scans' memo and count, and the raw-text count, are those of `a`.
spec fn ticks_same(a: Scans, b: Scans) -> bool {
    &&& a.tick.triple == b.tick.triple
    &&& a.tick.gap_lo == b.tick.gap_lo
    &&& a.tick.gap_hi == b.tick.gap_hi
    &&& a.ticks@ == b.ticks@
    &&& a.raw@ == b.raw@
    &&& a.part.lo == b.part.lo
    &&& a.part.hi == b.part.hi
}

/// What the tick scans may still read beyond the bytes lexed: the text, once,
/// when a comment scan found no closing run, and the macro gap's end.
spec fn tick_slack(m: Scans, n: int) -> int {
    m.tick.gap_hi + if m.tick.triple != usize::MAX {
        3 * n
    } else {
        0int
    }
}

/// The scans' memos are true of the source, and the next string scan of each
/// kind starts at or past its memo's `last` (`pos`). The bytes each string
/// memo's scans have read are at most two for each byte lexed, and what its
/// front has moved (`Skip::work`: the kernel's `paid`, per token).
spec fn scans_ok(m: Scans, b: Seq<u8>, pos: int) -> bool {
    &&& m.quote_miss.double.wf(b, DOUBLE)
    &&& m.quote_miss.single.wf(b, SINGLE)
    &&& m.quote_miss.double.last() <= pos
    &&& m.quote_miss.single.last() <= pos
    &&& m.quote_miss.double.work().reads <= 2 * pos + m.quote_miss.double.work().front
    &&& m.quote_miss.single.work().reads <= 2 * pos + m.quote_miss.single.work().front
    &&& compound_ok(m.no_compound, b)
    &&& compound_pos(m.no_compound, pos)
    &&& run_ok(m.words, b)
    &&& runs_ok(m, b, pos)
    &&& words_ok(m, pos)
    &&& part_memo_ok(b, m.part)
}

/// The part memo starts at or before the token at `pos`, where the raw text's scan of a quoted part
/// starts at or after (the one thing `scans_ok` does not hold of it: the scans of a token that is
/// not raw text do not touch it, and the raw-text branch moves it as far as the text it scans).
spec fn part_floor(m: Scans, pos: int) -> bool {
    m.part.lo <= m.part.hi ==> m.part.lo <= pos
}

/// The word run's cursors and start are at or before the token at `pos`, and the
/// reads of the runs before it are at most fourteen to a byte of them.
spec fn words_ok(m: Scans, pos: int) -> bool {
    &&& cursors_before(m.words, pos)
    &&& m.words.lo <= pos
    &&& m.wdone@ <= 14 * m.words.lo
}

/// The name scans' memos are true of the source, and the next scan of each starts at or after its
/// memo's start (`pos`).
spec fn names_memos(m: Names, b: Seq<u8>, pos: int) -> bool {
    &&& dyn_memo_ok(b, m.dm)
    &&& m.dm.lo <= m.dm.hi ==> m.dm.lo <= pos
    &&& name_memo_ok(b, m.tm)
    &&& m.tm.lo <= pos
}

/// The name scans' memos are true of the source, and the bytes they have read are at most five
/// (the dynamic name scans') and three (the token name scans') to a byte of the text lexed, and the
/// memos' ends.
spec fn names_ok(m: Names, b: Seq<u8>, pos: int) -> bool {
    &&& names_memos(m, b, pos)
    &&& m.dynr@ <= 5 * pos + m.dm.hi + m.dm.fend
    &&& m.tnr@ <= 3 * pos + m.tm.fend
}

/// The bytes the run scans have read are at most twelve for each byte of the
/// source: eight for each byte lexed (what a token reads beyond its memos'
/// growth), and the memos' ends, four of at most `n` each. The tick scans'
/// are at most eighteen: fourteen for each byte lexed (a token reads at most three bytes a byte it
/// returns, and eleven more), three for the text once for a comment that never closes (it reads
/// three bytes at each position it looks at), and one for the macro gap's end. The compound
/// scans' are at most fourteen: the four furthest ends the memo and the scans have reached
/// (`front`, `hi`, `hit` and `fail_end`) and ten for each scan, which are at most `n`
/// (`compound_ok`, `lemma_compound_cost`). The string scans' are at most six: each kind's at most
/// two for each byte lexed and its front, which is inside the text (`scans_ok`, `Skip::lemma_wf`).
proof fn lemma_reads_total(m: Scans, nm: Names, b: Seq<u8>, n: int)
    requires
        n == b.len(),
        scans_ok(m, b, n),
        names_ok(nm, b, n),
        runs_ok(m, b, n),
        m.runs@ <= 8 * n + hisum(m),
        m.ticks@ <= 14 * n + tick_slack(m, n),
        run_ok(m.words, b),
        m.wdone@ <= 14 * m.words.lo,
        m.raw@ <= 14 * n + m.part.hi,
        m.part.hi <= n,
        m.logos@ <= 5 * n,
        compound_ok(m.no_compound, b),
    ensures
        m.runs@ + m.ticks@ + m.wdone@ + run_reads(m.words) + m.raw@ + m.logos@ + nm.dynr@ + nm.tnr@
            + m.no_compound.reads@ + m.quote_miss.double.work().reads
            + m.quote_miss.single.work().reads <= 95 * n,
{
    reveal(dyn_memo_ok);
    reveal(name_memo_ok);
    lemma_run_reads(m.words, b);
    m.quote_miss.double.lemma_wf(b, DOUBLE);
    m.quote_miss.single.lemma_wf(b, SINGLE);
}

/// Where the quoted part read from `j` (after its opening `"`) stops: its closing quote, or where it
/// fails (a backslash that ends the text, or the end of the text). `part_close` is
/// `Some` of it exactly when it is a closing quote (`lemma_part_stop`).
pub open spec fn part_stop(b: Seq<u8>, j: int) -> int
    decreases b.len() - j,
{
    if j < 0 || j >= b.len() {
        j
    } else if b[j] == 0x22u8 {
        j
    } else if b[j] == 0x5Cu8 {
        if j + 1 < b.len() {
            part_stop(b, j + 2)
        } else {
            j
        }
    } else {
        part_stop(b, j + 1)
    }
}

/// `part_stop` is at or after `j`, inside the text, and `part_close` is the closing quote there.
proof fn lemma_part_stop(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        j <= part_stop(b, j) <= b.len(),
        part_close(b, j) == (if part_stop(b, j) < b.len() && b[part_stop(b, j)] == 0x22u8 {
            Some(part_stop(b, j))
        } else {
            None::<int>
        }),
    decreases b.len() - j,
{
    if j < b.len() && b[j] != 0x22u8 {
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() {
                lemma_part_stop(b, j + 2);
            }
        } else {
            lemma_part_stop(b, j + 1);
        }
    }
}

/// `part_stop` is the toolkit's quote kernel under [`DOUBLE`] (#2916): the
/// closing quote where the kernel closes the part (the byte before its end),
/// where it leaves the part unclosed otherwise. So `compound_scan`'s and
/// `term_text_end`'s quoted parts are read as the lexer's strings are.
proof fn lemma_part_kernel(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        part_stop(b, j) == match kernel_quoted_ref(b, DOUBLE, j) {
            Ok(e) => e - 1,
            Err(f) => f,
        },
    decreases b.len() - j,
{
    lemma_rule(0x22u8);
    if j < b.len() {
        assert(!DOUBLE.stops@.contains(b[j]));
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() {
                assert(!DOUBLE.unescaped@.contains(b[j + 1]));
                lemma_part_kernel(b, j + 2);
            }
        } else if b[j] != 0x22u8 {
            lemma_part_kernel(b, j + 1);
        }
    }
}

/// The offsets the walk of a quoted part from `j` steps at: `s` is one when the walk reaches it
/// (a backslash takes the byte after it, so that byte is not one; the walk ends at the first `"`
/// it steps at, which is a step too).
pub open spec fn step_start(b: Seq<u8>, j: int, s: int) -> bool
    decreases b.len() - j,
{
    if j == s {
        true
    } else if j < 0 || j >= b.len() || j > s {
        false
    } else if b[j] == 0x22u8 {
        false
    } else if b[j] == 0x5Cu8 {
        j + 1 < b.len() && step_start(b, j + 2, s)
    } else {
        step_start(b, j + 1, s)
    }
}

/// Every offset of the walk from `j` that no backslash precedes is a step of it: a byte is the
/// second of an escape pair only when the byte before it is a backslash. (A walk that closes, or
/// that fails, stops at `part_stop`.)
proof fn lemma_steps_cover(b: Seq<u8>, j: int, s: int)
    requires
        0 <= j <= s <= part_stop(b, j),
        j <= b.len(),
        s == j || b[s - 1] != 0x5Cu8,
    ensures
        step_start(b, j, s),
    decreases b.len() - j,
{
    if s != j {
        if b[j] == 0x5Cu8 {
            lemma_steps_cover(b, j + 2, s);
        } else {
            lemma_steps_cover(b, j + 1, s);
        }
    }
}

/// A step before the end of the walk is no `"` and is inside the text.
proof fn lemma_step_not_quote(b: Seq<u8>, j: int, s: int)
    requires
        0 <= j,
        step_start(b, j, s),
        s < part_stop(b, j),
    ensures
        s < b.len(),
        b[s] != 0x22u8,
    decreases b.len() - j,
{
    if s != j {
        if b[j] == 0x5Cu8 {
            lemma_step_not_quote(b, j + 2, s);
        } else {
            lemma_step_not_quote(b, j + 1, s);
        }
    }
}

/// The walks from two steps of one walk stop at the same place.
proof fn lemma_step_stop(b: Seq<u8>, j: int, s: int)
    requires
        0 <= j,
        step_start(b, j, s),
    ensures
        part_stop(b, j) == part_stop(b, s),
    decreases b.len() - j,
{
    if s != j {
        if b[j] == 0x5Cu8 {
            lemma_step_stop(b, j + 2, s);
        } else {
            lemma_step_stop(b, j + 1, s);
        }
    }
}

/// A step of a step of a walk is a step of it.
proof fn lemma_step_trans(b: Seq<u8>, j: int, i: int, s: int)
    requires
        0 <= j,
        step_start(b, j, i),
        step_start(b, i, s),
    ensures
        step_start(b, j, s),
    decreases b.len() - j,
{
    if j != i {
        if b[j] == 0x5Cu8 {
            lemma_step_trans(b, j + 2, i, s);
        } else {
            lemma_step_trans(b, j + 1, i, s);
        }
    }
}

/// A run of bytes that are neither `"` nor `\` is stepped over one byte at a time.
proof fn lemma_plain_run(b: Seq<u8>, k: int, e: int)
    requires
        0 <= k <= e <= b.len(),
        forall|m: int| k <= m < e ==> b[m] != 0x22u8 && b[m] != 0x5Cu8,
    ensures
        step_start(b, k, e),
    decreases e - k,
{
    if k < e {
        lemma_plain_run(b, k + 1, e);
    }
}

/// No `"` or `\` byte lies inside a character: its continuation bytes are not ASCII.
proof fn lemma_no_special_inside(b: Seq<u8>, i: int, k: int)
    requires
        valid_utf8(b),
        0 <= i < k < i + lead_width(b[i]),
        k < b.len(),
        is_char_boundary(b, i),
    ensures
        b[k] != 0x22u8,
        b[k] != 0x5Cu8,
{
    if b[k] < 0x80u8 {
        lemma_ascii_char(b, k);
        lemma_char_within(b, i, k);
    }
}

/// A unit read at a step of a walk before its end, whose scan the walk's steps follow: the unit
/// ends at a step of the walk, at or before its end, on a char boundary. A unit is a quoted part
/// only at a `"`, which is no step before the walk's end, so the unit is a character or an escape.
proof fn lemma_unit_step(b: Seq<u8>, j: int, i: int, l: int, q: bool)
    requires
        valid_utf8(b),
        0 <= j,
        step_start(b, j, i),
        is_char_boundary(b, i),
        i < part_stop(b, j),
        unit_at(b, i) == Some((l, q)),
    ensures
        l >= 1,
        step_start(b, j, i + l),
        i + l <= part_stop(b, j),
        is_char_boundary(b, i + l),
        i + l <= b.len(),
        q ==> b[i] == 0x5Cu8,
{
    lemma_step_not_quote(b, j, i);
    lemma_step_stop(b, j, i);
    if b[i] == 0x5Cu8 {
        lemma_ascii_char(b, i);
        lemma_char_end(b, i + 1);
        let w = lead_width(b[i + 1]);
        assert forall|m: int| i + 2 <= m < i + 1 + w implies b[m] != 0x22u8 && b[m] != 0x5Cu8 by {
            lemma_no_special_inside(b, i + 1, m);
        }
        lemma_plain_run(b, i + 2, i + 1 + w);
        assert(i + 1 < b.len() && b[i + 1] != 0x0Au8);
        reveal_with_fuel(step_start, 2);
        assert(step_start(b, i, i + 2));
        lemma_step_trans(b, i, i + 2, i + 1 + w);
        lemma_step_trans(b, j, i, i + 1 + w);
        lemma_step_stop(b, i, i + 1 + w);
        lemma_part_stop(b, i + 1 + w);
    } else {
        lemma_char_end(b, i);
        let w = lead_width(b[i]);
        assert forall|m: int| i + 1 <= m < i + w implies b[m] != 0x22u8 && b[m] != 0x5Cu8 by {
            lemma_no_special_inside(b, i, m);
        }
        lemma_plain_run(b, i + 1, i + w);
        lemma_step_trans(b, j, i, i + w);
        lemma_step_stop(b, i, i + w);
        lemma_part_stop(b, i + w);
    }
}

/// The bytes a compound scan reads, past where it stops at `i`: the part that does not close when
/// `i` is a `"` (to where it fails, that byte and the one it looks at after a backslash
/// included), or four bytes (white space is read from up to three, a stop is one) otherwise.
pub open spec fn part_reach(b: Seq<u8>, i: int) -> int {
    let e = part_stop(b, i + 1);
    if e >= b.len() {
        b.len() as int
    } else if e + 2 < b.len() {
        e + 2
    } else {
        b.len() as int
    }
}

/// How far a compound scan that stops at `i` has read: `part_reach` at a `"`, else four bytes.
pub open spec fn unit_reach(b: Seq<u8>, i: int) -> int {
    if 0 <= i < b.len() && b[i] == 0x22u8 {
        part_reach(b, i)
    } else if i + 4 < b.len() {
        i + 4
    } else {
        b.len() as int
    }
}

/// A unit of a compound value that `unit_at` finds at a char boundary ends on one, inside the text.
proof fn lemma_unit_valid(b: Seq<u8>, i: int, l: int, q: bool)
    requires
        valid_utf8(b),
        0 <= i < b.len(),
        is_char_boundary(b, i),
        unit_at(b, i) == Some((l, q)),
    ensures
        l >= 1,
        i + l <= b.len(),
        is_char_boundary(b, i + l),
{
    if b[i] == 0x22u8 {
        lemma_part_stop(b, i + 1);
        lemma_ascii_char(b, part_stop(b, i + 1));
    } else if b[i] == 0x5Cu8 {
        lemma_ascii_char(b, i);
        lemma_char_end(b, i + 1);
    } else {
        lemma_char_end(b, i);
    }
}

/// A compound scan from a char boundary ends on one, inside the text, at a unit that is none.
proof fn lemma_run_stop(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>)
    requires
        valid_utf8(b),
        0 <= i <= b.len(),
        is_char_boundary(b, i),
    ensures
        ({
            let r = compound_run(b, i, prev, found, first);
            i <= r.1 <= b.len() && is_char_boundary(b, r.1) && unit_at(b, r.1) is None
        }),
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => {},
        Some((l, q)) => {
            lemma_unit_valid(b, i, l, q);
            lemma_run_stop(
                b,
                i + l,
                q,
                found || prev,
                if first is None && q {
                    Some(i)
                } else {
                    first
                },
            );
        },
    }
}

/// A first quoted unit already found stays; one the scan finds is at or after where it was, and
/// before where it ends.
proof fn lemma_run_first(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>)
    ensures
        ({
            let r = compound_run(b, i, prev, found, first);
            (first is Some ==> r.2 == first) && (first is None ==> (r.2 is Some ==> i <= r.2->Some_0
                < r.1))
        }),
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => {},
        Some((l, q)) => if l > 0 && i + l <= b.len() {
            let f2 = if first is None && q {
                Some(i)
            } else {
                first
            };
            lemma_run_first(b, i + l, q, found || prev, f2);
            lemma_run_grows(b, i + l, q, found || prev, f2);
        },
    }
}

/// The states a scan can be in once it has met a quoted unit: either a unit followed it (a
/// compound), or the quoted unit is the one just read.
spec fn miss_state(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>) -> bool {
    match first {
        None => true,
        Some(cc) => found || (prev && match unit_at(b, cc) {
            Some((l, q)) => q && i == cc + l,
            None => false,
        }),
    }
}

/// A scan that finds no compound ends where its first quoted unit does: that unit is its last.
proof fn lemma_run_miss(b: Seq<u8>, i: int, prev: bool, found: bool, first: Option<int>)
    requires
        miss_state(b, i, prev, found, first),
    ensures
        ({
            let r = compound_run(b, i, prev, found, first);
            (!r.0 && r.2 is Some) ==> (match unit_at(b, r.2->Some_0) {
                Some((l, q)) => q && r.1 == r.2->Some_0 + l,
                None => false,
            })
        }),
    decreases b.len() - i,
{
    match unit_at(b, i) {
        None => {},
        Some((l, q)) => if l > 0 && i + l <= b.len() {
            lemma_run_miss(
                b,
                i + l,
                q,
                found || prev,
                if first is None && q {
                    Some(i)
                } else {
                    first
                },
            );
        },
    }
}

/// Where the walk of a quoted part stops at an offset that is not a closing quote: the end of the
/// text, or a backslash that takes no byte.
proof fn lemma_stop_at(b: Seq<u8>, e: int)
    requires
        0 <= e <= b.len(),
        part_stop(b, e) == e,
    ensures
        e == b.len() || b[e] == 0x22u8 || (b[e] == 0x5Cu8 && e + 1 >= b.len()),
{
    if e < b.len() && b[e] != 0x22u8 {
        if b[e] == 0x5Cu8 {
            if e + 1 < b.len() {
                lemma_part_stop(b, e + 2);
            }
        } else {
            lemma_part_stop(b, e + 1);
        }
    }
}

/// A compound scan that starts at a step of a quoted part's walk reads units that end at steps of
/// it, up to the walk's end `e` (a `"` where the part closes, or where it fails): it stops at a
/// step before `e` or at `e`, where only a part that does not close stops it, or it goes on past
/// `e`, over the part that closes there. Its first quoted unit before `e` is an escape.
proof fn lemma_run_walk(b: Seq<u8>, j0: int, i: int, prev: bool, found: bool, first: Option<int>)
    requires
        valid_utf8(b),
        0 <= j0 <= b.len(),
        step_start(b, j0, i),
        is_char_boundary(b, i),
        i <= part_stop(b, j0),
    ensures
        ({
            let r = compound_run(b, i, prev, found, first);
            let e = part_stop(b, j0);
            &&& i <= r.1
            &&& (r.1 > e ==> e < b.len() && b[e] == 0x22u8 && part_close(b, e + 1) is Some
                && r.2 is Some)
            &&& (r.1 <= e ==> step_start(b, j0, r.1))
            &&& (r.1 == e ==> e >= b.len() || b[e] != 0x22u8 || part_close(b, e + 1) is None)
            &&& (first is Some ==> r.2 == first)
            &&& (first is None ==> (r.2 is Some ==> (r.2->Some_0 <= e && (r.2->Some_0 < e ==> (
            b[r.2->Some_0] == 0x5Cu8 && match unit_at(b, r.2->Some_0) {
                Some((l, q)) => r.2->Some_0 + l <= e,
                None => false,
            })))))
        }),
    decreases b.len() - i,
{
    let e = part_stop(b, j0);
    lemma_run_first(b, i, prev, found, first);
    match unit_at(b, i) {
        None => {
            if i == e && i < b.len() && b[i] == 0x22u8 {
                lemma_part_stop(b, i + 1);
            }
        },
        Some((l, q)) => {
            lemma_unit_valid(b, i, l, q);
            let f2 = if first is None && q {
                Some(i)
            } else {
                first
            };
            lemma_run_grows(b, i + l, q, found || prev, f2);
            if i < e {
                lemma_unit_step(b, j0, i, l, q);
                lemma_run_walk(b, j0, i + l, q, found || prev, f2);
                lemma_run_first(b, i + l, q, found || prev, f2);
            } else {
                lemma_step_stop(b, j0, i);
                lemma_stop_at(b, i);
                lemma_part_stop(b, i + 1);
                lemma_run_first(b, i + l, q, found || prev, f2);
            }
        },
    }
}

/// A compound scan that ends past the walk's end `e`, from a step of the walk, is at `e` in some
/// state: it read the units up to `e`, and the part that closes there.
proof fn lemma_run_cross(
    b: Seq<u8>,
    j0: int,
    i: int,
    prev: bool,
    found: bool,
    first: Option<int>,
) -> (st: (bool, bool, Option<int>))
    requires
        valid_utf8(b),
        0 <= j0 <= b.len(),
        step_start(b, j0, i),
        is_char_boundary(b, i),
        i <= part_stop(b, j0),
        compound_run(b, i, prev, found, first).1 > part_stop(b, j0),
    ensures
        compound_run(b, i, prev, found, first) == compound_run(
            b,
            part_stop(b, j0),
            st.0,
            st.1,
            st.2,
        ),
    decreases b.len() - i,
{
    let e = part_stop(b, j0);
    if i == e {
        (prev, found, first)
    } else {
        match unit_at(b, i) {
            None => { (prev, found, first) },
            Some((l, q)) => {
                lemma_unit_valid(b, i, l, q);
                lemma_unit_step(b, j0, i, l, q);
                let f2 = if first is None && q {
                    Some(i)
                } else {
                    first
                };
                lemma_run_cross(b, j0, i + l, q, found || prev, f2)
            },
        }
    }
}

/// How far the compound scan from `p` has read when it stops: `unit_reach` at its end.
pub open spec fn cr_reach(b: Seq<u8>, p: int) -> int {
    unit_reach(b, compound_ref(b, p).1)
}

/// Where the tail of the compound scan from `p` starts: its end when it finds a compound, else its
/// first quoted unit (or its end). A later start at or after it is not one the scan covered.
pub open spec fn cr_tail(b: Seq<u8>, p: int) -> int {
    if compound_ref(b, p).0 {
        compound_ref(b, p).1
    } else {
        clear_of(compound_ref(b, p))
    }
}

/// The scan from `p` reads little past what was read to `f`: its tail starts within ten bytes of
/// `f`, or it reads at most ten bytes past its tail's start.
pub open spec fn tame(b: Seq<u8>, p: int, f: int) -> bool {
    cr_tail(b, p) + 10 >= f || cr_reach(b, p) <= cr_tail(b, p) + 10
}

/// A `"` at `p` opens a part that does not close.
pub open spec fn opener_fail(b: Seq<u8>, p: int) -> bool {
    0 <= p < b.len() && b[p] == 0x22u8 && part_close(b, p + 1) is None
}

/// No backslash comes before `p`.
pub open spec fn guarded(b: Seq<u8>, p: int) -> bool {
    p == 0 || (0 < p <= b.len() && b[p - 1] != 0x5Cu8)
}

/// A scan that stops at `i` has read from `i` up to `unit_reach`, inside the text.
proof fn lemma_unit_reach_bounds(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= unit_reach(b, i) <= b.len(),
        i < b.len() && b[i] == 0x22u8 ==> i < unit_reach(b, i),
{
    if i < b.len() && b[i] == 0x22u8 {
        lemma_part_stop(b, i + 1);
    }
}

/// The scan from a char boundary `p` ends and has its tail at or after `p`, the tail at or before
/// the end, and reads from `p` to inside the text.
proof fn lemma_cr_basic(b: Seq<u8>, p: int)
    requires
        valid_utf8(b),
        0 <= p <= b.len(),
        is_char_boundary(b, p),
    ensures
        p <= cr_tail(b, p) <= compound_ref(b, p).1 <= cr_reach(b, p) <= b.len(),
        compound_ref(b, p).1 > p || !compound_ref(b, p).0,
{
    lemma_run_stop(b, p, false, false, None);
    lemma_run_first(b, p, false, false, None);
    lemma_run_grows(b, p, false, false, None);
    lemma_unit_reach_bounds(b, compound_ref(b, p).1);
}

/// A scan from a step of a walk, before it goes past the walk's end `e`, has its tail within five
/// bytes of its end (an escape is five bytes at most), and past it, at `e` or after it, at `e`
/// when it finds no compound (its first quoted unit is the part at `e`, which it reads).
proof fn lemma_tail5(b: Seq<u8>, j0: int, p: int)
    requires
        valid_utf8(b),
        0 <= j0 <= b.len(),
        step_start(b, j0, p),
        is_char_boundary(b, p),
        p <= part_stop(b, j0),
    ensures
        ({
            let r = compound_ref(b, p);
            let e = part_stop(b, j0);
            &&& (r.1 <= e ==> cr_tail(b, p) + 5 >= r.1)
            &&& (r.1 > e ==> cr_tail(b, p) >= e && (!r.0 ==> cr_tail(b, p) == e))
        }),
{
    lemma_part_stop(b, j0);
    lemma_run_walk(b, j0, p, false, false, None);
    lemma_run_first(b, p, false, false, None);
    lemma_run_miss(b, p, false, false, None);
    lemma_cr_basic(b, p);
    let r = compound_ref(b, p);
    if !r.0 {
        match r.2 {
            Some(c) => {
                match unit_at(b, c) {
                    Some((l, q)) => {
                        if c < part_stop(b, j0) {
                            if b[c] == 0x5Cu8 {
                            }
                        }
                    },
                    None => {},
                }
            },
            None => {},
        }
    }
}

/// The walk from the offset where a walk stops stops there too.
proof fn lemma_stop_fixed(b: Seq<u8>, j: int)
    requires
        0 <= j <= b.len(),
    ensures
        part_stop(b, part_stop(b, j)) == part_stop(b, j),
    decreases b.len() - j,
{
    if j < b.len() && b[j] != 0x22u8 {
        if b[j] == 0x5Cu8 {
            if j + 1 < b.len() {
                lemma_stop_fixed(b, j + 2);
            }
        } else {
            lemma_stop_fixed(b, j + 1);
        }
    }
}

/// A scan starting inside the tail of another (the other's end, or, for one that finds none, past
/// its first quoted unit) that no backslash precedes and that opens no part that fails reads
/// little past where the other read to: it is `tame`. The part of the other's end that fails is
/// walked step by step, so a start inside it reads units to the first stop; a start inside the
/// quoted unit (the only one of a scan that finds none) reads the units of that part to the quote
/// that closes it, and the part after it (an escape is five bytes, and a `""` that closes at the
/// failing part's opening quote is two).
proof fn lemma_tail(b: Seq<u8>, p0: int, p: int)
    requires
        valid_utf8(b),
        0 <= p0 < b.len(),
        is_char_boundary(b, p0),
        0 <= p < b.len(),
        is_char_boundary(b, p),
        guarded(b, p),
        !opener_fail(b, p),
        (if compound_ref(b, p0).0 {
            compound_ref(b, p0).1 <= p
        } else {
            clear_of(compound_ref(b, p0)) < p
        }),
        p < cr_reach(b, p0),
    ensures
        tame(b, p, cr_reach(b, p0)),
{
    let r = compound_ref(b, p0);
    let e = r.1;
    lemma_cr_basic(b, p0);
    lemma_cr_basic(b, p);
    lemma_run_stop(b, p0, false, false, None);
    if p >= e {
        if e >= b.len() || b[e] != 0x22u8 {
        } else {
            // The scan stops at a part that does not close, and `p` is inside it.
            assert(part_close(b, e + 1) is None);
            lemma_part_stop(b, e + 1);
            let e2 = part_stop(b, e + 1);
            assert(p > e);
            lemma_stop_fixed(b, e + 1);
            lemma_stop_at(b, e2);
            assert(p <= e2);
            lemma_steps_cover(b, e + 1, p);
            lemma_run_walk(b, e + 1, p, false, false, None);
            lemma_tail5(b, e + 1, p);
            let q = compound_ref(b, p);
            if q.1 < e2 {
                lemma_step_not_quote(b, e + 1, q.1);
            }
        }
    } else {
        lemma_run_miss(b, p0, false, false, None);
        lemma_run_first(b, p0, false, false, None);
        let c = clear_of(r);
        assert(r.2 is Some);
        assert(c < p < e);
        if b[c] == 0x5Cu8 {
            lemma_ascii_char(b, c);
            if p > c + 1 {
                lemma_char_within(b, c + 1, p);
            }
        } else {
            assert(b[c] == 0x22u8);
            lemma_part_stop(b, c + 1);
            let ee = part_stop(b, c + 1);
            assert(e == ee + 1);
            lemma_steps_cover(b, c + 1, p);
            lemma_run_walk(b, c + 1, p, false, false, None);
            lemma_tail5(b, c + 1, p);
            let q = compound_ref(b, p);
            if q.1 < ee {
                lemma_step_not_quote(b, c + 1, q.1);
            }
            if q.1 > ee && e < b.len() && b[e] == 0x22u8 {
                // The part that closes at `ee` closes at once, at the opening quote of the part
                // the scan stopped at, and the scan goes on in that part's walk.
                assert(part_close(b, e + 1) is None);
                let st = lemma_run_cross(b, c + 1, p, false, false, None);
                lemma_ascii_char(b, ee);
                assert(part_close(b, ee + 1) == Some(ee + 1));
                lemma_unit_valid(b, ee, 2, true);
                lemma_part_stop(b, e + 1);
                lemma_ascii_char(b, e);
                let e2 = part_stop(b, e + 1);
                lemma_run_walk(
                    b,
                    e + 1,
                    e + 1,
                    true,
                    st.1 || st.0,
                    if st.2 is None {
                        Some(ee)
                    } else {
                        st.2
                    },
                );
                lemma_run_miss(b, p, false, false, None);
                if q.1 < e2 {
                    lemma_step_not_quote(b, e + 1, q.1);
                }
            }
        }
    }
}

/// A `"` that no backslash precedes is a step of a walk, so it ends the walk: none lies after the
/// opening quote of a part that does not close, up to where the part fails. Two such parts that
/// fail from starts no backslash precedes are disjoint.
proof fn lemma_no_guarded_quote(b: Seq<u8>, q: int, k: int)
    requires
        0 <= q,
        opener_fail(b, q),
        q < k <= part_stop(b, q + 1),
        k < b.len(),
        guarded(b, k),
    ensures
        b[k] != 0x22u8,
{
    lemma_part_stop(b, q + 1);
    lemma_steps_cover(b, q + 1, k);
    if k < part_stop(b, q + 1) {
        lemma_step_not_quote(b, q + 1, k);
    }
}

/// A scan from a `"` whose part does not close stops at once and reads the part.
proof fn lemma_opener_scan(b: Seq<u8>, p: int)
    requires
        opener_fail(b, p),
    ensures
        compound_ref(b, p) == (false, p, None::<int>),
        cr_reach(b, p) == part_reach(b, p),
{
}

/// The starts after a scan that every later scan not skipped reads little past: for each char
/// boundary `p` from where a scan can start (`hi`, `hit`) up to where the scans have read
/// (`front`) that no backslash precedes and that opens no part that fails, the scan from `p`
/// is `tame`.
#[verifier::opaque]
spec fn tame_from(b: Seq<u8>, front: int, hi: int, hit: int) -> bool {
    forall|p: int|
        (if hi > hit {
            hi
        } else {
            hit
        }) <= p < front && p < b.len() && is_char_boundary(b, p) && guarded(b, p) && !opener_fail(
            b,
            p,
        ) ==> #[trigger] tame(b, p, front)
}

/// The scan from `p0` leaves the starts after it tame: the scans have now read to `front2`, no
/// start is before `hi2` or `hit2`, and from each start `lemma_tail` covers, or the old facts do.
proof fn lemma_tame_step(
    b: Seq<u8>,
    p0: int,
    front: int,
    hi: int,
    hit: int,
    front2: int,
    hi2: int,
    hit2: int,
)
    requires
        valid_utf8(b),
        0 <= p0 < b.len(),
        is_char_boundary(b, p0),
        tame_from(b, front, hi, hit),
        hi <= p0,
        hit <= p0,
        front2 == (if front > cr_reach(b, p0) {
            front
        } else {
            cr_reach(b, p0)
        }),
        compound_ref(b, p0).0 ==> hi2 == hi && hit2 == compound_ref(b, p0).1,
        !compound_ref(b, p0).0 ==> hi2 == (if clear_of(compound_ref(b, p0)) + 1 < b.len() {
            clear_of(compound_ref(b, p0)) + 1
        } else {
            b.len() as int
        }) && hit2 == hit,
    ensures
        tame_from(b, front2, hi2, hit2),
{
    lemma_cr_basic(b, p0);
    reveal(tame_from);
    assert forall|p: int|
        (if hi2 > hit2 {
            hi2
        } else {
            hit2
        }) <= p < front2 && p < b.len() && is_char_boundary(b, p) && guarded(b, p) && !opener_fail(
            b,
            p,
        ) implies #[trigger] tame(b, p, front2) by {
        if cr_reach(b, p0) <= front {
            assert(hi <= hi2 && hit <= hit2);
            assert(tame(b, p, front));
        } else {
            lemma_tail(b, p0, p);
        }
    }
}

/// What a scan from `p0` costs, against what the scans so far have read: its reads, from `p0` to
/// `cr_reach`, are paid by the growth of `front` (what it reads past it, and ten for each scan),
/// of `hi` (a scan that finds none: the units from `p0` to its first quoted unit, which no later
/// start rereads) or `hit` (one that finds a compound: the compound), and of `fail_end` (a scan
/// that starts at a `"` whose part fails reads the part, and no start no backslash precedes lies
/// in the part of an earlier one: `lemma_no_guarded_quote`).
proof fn lemma_compound_cost(
    b: Seq<u8>,
    p: int,
    front: int,
    hi: int,
    hit: int,
    fail_at: int,
    fail_end: int,
    cnt: int,
    reads: int,
)
    requires
        valid_utf8(b),
        0 <= p < b.len(),
        is_char_boundary(b, p),
        guarded(b, p),
        hi <= p,
        hit <= p,
        fail_at < p,
        0 <= front <= b.len(),
        fail_at >= 0 ==> opener_fail(b, fail_at) && fail_end == part_reach(b, fail_at),
        fail_at < 0 ==> fail_end == 0,
        reads <= front + hi + hit + fail_end + 10 * cnt,
        tame_from(b, front, hi, hit),
    ensures
        ({
            let r = compound_ref(b, p);
            let reach = cr_reach(b, p);
            let front2 = if front > reach {
                front
            } else {
                reach
            };
            let hi2 = if r.0 {
                hi
            } else if clear_of(r) + 1 < b.len() {
                clear_of(r) + 1
            } else {
                b.len() as int
            };
            let hit2 = if r.0 {
                r.1
            } else {
                hit
            };
            let fail_end2 = if opener_fail(b, p) {
                reach
            } else {
                fail_end
            };
            reads + (reach - p) <= front2 + hi2 + hit2 + fail_end2 + 10 * (cnt + 1)
        }),
{
    lemma_cr_basic(b, p);
    let r = compound_ref(b, p);
    let reach = cr_reach(b, p);
    if opener_fail(b, p) {
        // The scan stops at once, at a part that does not close: it reads that part.
        lemma_part_stop(b, p + 1);
        if fail_at >= 0 {
            lemma_part_stop(b, fail_at + 1);
            if p <= part_stop(b, fail_at + 1) {
                lemma_no_guarded_quote(b, fail_at, p);
            }
        }
        assert(r == (false, p, None::<int>));
    } else {
        reveal(tame_from);
        if p < front {
            assert(tame(b, p, front));
        }
        assert(tame(b, p, front));
    }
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

    /// `==`, `=>`, `=<` and `<>` are one operator each in a search. In the arguments of a command
    /// that takes neither a search nor an expression (`dedup`) they are their two characters, and
    /// `<=`, `=` and `<`, operators everywhere, are read whole.
    #[test]
    fn the_loose_comparisons_of_a_search_are_two_tokens_in_plain_arguments() {
        for (operator, whole, halves) in [
            ("==", K::EQ2, [(K::EQ, "="), (K::EQ, "=")]),
            ("=>", K::EQ_GT, [(K::EQ, "="), (K::GT, ">")]),
            ("=<", K::EQ_LT, [(K::EQ, "="), (K::LT, "<")]),
            ("<>", K::LT_GT, [(K::LT, "<"), (K::GT, ">")]),
        ] {
            assert_eq!(
                kinds(&format!("index=web status{operator}500")).get(4),
                Some(&(whole, operator)),
                "{operator} in a search"
            );
            assert_eq!(
                kinds(&format!("| dedup host status{operator}500")).get(4..6),
                Some(halves.as_slice()),
                "{operator} in the arguments of a command"
            );
        }
        for (operator, kind) in [("<=", K::LE), ("=", K::EQ), ("<", K::LT)] {
            assert_eq!(
                kinds(&format!("| dedup host status{operator}500")).get(4..),
                Some([(kind, operator), (K::NUMBER_TOKEN, "500")].as_slice()),
                "{operator} in the arguments of a command"
            );
        }
    }

    /// #4030: Splunk reads `a=*\"privileged\":true*` as one term: a `"` that a backslash
    /// escapes belongs to its word. The backslashes are read as pairs from the word's start,
    /// so `\\"` ends the word and the `"` opens a string, as Splunk's own parser reads it
    /// ("Unbalanced quotes" for `a=x\\"y`, none for `a=x\\\"y`).
    #[test]
    fn a_quote_a_backslash_escapes_stays_in_its_word() {
        assert_eq!(
            kinds(r#"k=*\"privileged\":true*"#),
            vec![
                (K::IDENT, "k"),
                (K::EQ, "="),
                (K::GLOB_TOKEN, r#"*\"privileged\":true*"#),
            ]
        );
        assert_eq!(
            kinds(r#"\"x\" a"#),
            vec![(K::SEARCH_WORD_TOKEN, r#"\"x\""#), (K::IDENT, "a"),]
        );
        // One backslash escapes the quote, two do not, three do.
        assert_eq!(kinds(r#"a\"b"#), vec![(K::SEARCH_WORD_TOKEN, r#"a\"b"#)]);
        assert_eq!(
            kinds(r#"a\\"b c"#),
            vec![
                (K::SEARCH_WORD_TOKEN, r"a\\"),
                (K::ERROR_TOKEN, "\""),
                (K::IDENT, "b"),
                (K::IDENT, "c"),
            ]
        );
        assert_eq!(
            kinds(r#"a\\\"b"#),
            vec![(K::SEARCH_WORD_TOKEN, r#"a\\\"b"#)]
        );
        // A quote after another word byte or a space is not escaped.
        assert_eq!(
            kinds(r#"a\ "b""#),
            vec![(K::SEARCH_WORD_TOKEN, r"a\"), (K::STRING_TOKEN, r#""b""#),]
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

    /// A comment ends where the lexer ends it, for the text scanners too: the lint and
    /// the scans of `scan` hide a comment's bytes by `skip_comment`. Both end it at the first
    /// three backticks, as Splunk does: a fourth opens a macro (#5018).
    #[test]
    fn skip_comment_ends_a_comment_where_the_lexer_does() {
        let bodies = ["", "a", " x ", "a`", "a``", "`a"];
        let tails = ["", "x", "`m` *foo*", " `m`", "````"];
        let mut checked = 0;
        for open in 3..=8 {
            for close in 0..=8 {
                for body in bodies {
                    for tail in tails {
                        let text = format!("{}{body}{}{tail}", "`".repeat(open), "`".repeat(close));
                        let Some((Tick::Comment, end)) = scan_tick(&text) else {
                            continue;
                        };
                        assert_eq!(
                            crate::scan::skip_comment(&text, 0, text.len()),
                            Some(end),
                            "{text:?}"
                        );
                        // Bounded by a stage's end inside the comment: no further than it.
                        for stop in 0..=text.len() {
                            let bounded = crate::scan::skip_comment(&text, 0, stop);
                            assert!(bounded.is_none_or(|n| n <= stop), "{text:?} up to {stop}");
                            if stop >= end {
                                assert_eq!(bounded, Some(end), "{text:?} up to {stop}");
                            }
                        }
                        checked += 1;
                    }
                }
            }
        }
        assert!(checked > 500, "{checked} comments compared");
        // The tree agrees: a macro may touch the comment before it, and so may a comment.
        let tokens = kinds("```note````m` x");
        assert_eq!(tokens[0], (K::COMMENT, "```note```"), "{tokens:?}");
        assert_eq!(tokens[1], (K::MACRO_TOKEN, "`m`"), "{tokens:?}");
        let tokens = kinds("```a``````b``` x");
        assert_eq!(tokens[0], (K::COMMENT, "```a```"), "{tokens:?}");
        assert_eq!(tokens[1], (K::COMMENT, "```b```"), "{tokens:?}");
    }

    /// What the lexer reads at the backtick at `at` of `text[..end]`, as `skip_hidden` answers:
    /// the end of a comment or a macro, `None` for a stray backtick.
    fn lexer_tick(text: &str, at: usize, end: usize) -> Option<usize> {
        scan_tick(text.get(at..end)?).map(|(_, len)| at + len)
    }

    /// The text scanners read comments and macros as the lexer does (#2828, #2840): at every
    /// backtick of every text over an alphabet that makes all the shapes (runs of backticks, a
    /// name, parentheses, a character that is none), and at every end it may be cut at.
    #[test]
    fn skip_hidden_reads_a_backtick_as_the_lexer_does() {
        let alphabet = ['`', 'a', '(', ')', '-'];
        let mut texts: Vec<String> = vec![String::new()];
        let mut start = 0;
        let mut compared = 0usize;
        for length in 1..=8 {
            let end = texts.len();
            for i in start..end {
                for c in alphabet {
                    let mut text = texts[i].clone();
                    text.push(c);
                    texts.push(text);
                }
            }
            start = end;
            for text in &texts[start..] {
                for (at, _) in text.match_indices('`') {
                    // Every end for the short texts, the whole text for the long.
                    let ends: Vec<usize> = if length <= 6 {
                        (at + 1..=text.len()).collect()
                    } else {
                        vec![text.len()]
                    };
                    for end in ends {
                        assert_eq!(
                            crate::scan::skip_hidden(text, at, end),
                            lexer_tick(text, at, end),
                            "{text:?} at {at} up to {end}"
                        );
                        compared += 1;
                    }
                }
            }
        }
        assert!(compared > 500_000, "{compared} comparisons");
    }

    /// The name class of a macro, byte by byte: every ASCII byte, and a character that is none,
    /// in each place a name byte can stand (first, last, and before its arguments).
    #[test]
    fn a_macros_name_class_is_the_lexers() {
        let mut compared = 0;
        let bytes = (0u8..128).map(char::from).chain(['é', '\u{1F600}']);
        for c in bytes {
            for text in [
                format!("`{c}`"),
                format!("`a{c}`"),
                format!("`{c}b`"),
                format!("`a{c}b`"),
                format!("`{c}(x)`"),
                format!("`a{c}(x)`"),
                format!("`a({c})`"),
                format!("`a(x){c}`"),
            ] {
                assert_eq!(
                    crate::scan::skip_hidden(&text, 0, text.len()),
                    lexer_tick(&text, 0, text.len()),
                    "{text:?}"
                );
                compared += 1;
            }
        }
        assert_eq!(compared, 130 * 8);
    }

    /// The same at random over a wider alphabet (quotes, a backslash, a line break): wherever the
    /// lexer reads a closed `"` string, the scan ends it at the same byte. (An unclosed one is
    /// read to the end of the text by the scanners and not at all by the lexer: #2827's `perf`
    /// reads it as the lexer does, and the plan's scans, which only skip, keep the old end.) A
    /// quote or a backtick that a backslash escapes is text, and hides nothing (#5020).
    #[test]
    fn skip_hidden_ends_a_closed_string_where_the_lexer_does() {
        // A backslash too (#2916): one before a line break takes nothing, and
        // the string is unclosed there.
        let alphabet: Vec<char> = "`\"'a( )-\n_\\".chars().collect();
        let mut seed: u32 = 99;
        let mut compared = 0;
        let mut escaped = 0;
        for _ in 0..60_000 {
            let mut text = String::new();
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            for _ in 0..=((seed >> 16) % 18) {
                seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                text.push(alphabet[((seed >> 16) as usize) % alphabet.len()]);
            }
            for (at, _) in text.match_indices(['`', '"']) {
                let (before, rest) = text.split_at(at);
                let slashes = before.len() - before.trim_end_matches('\\').len();
                if slashes % 2 == 1 && !matches!(scan_tick(rest), Some((Tick::Comment, _))) {
                    let hidden = crate::scan::skip_hidden(&text, at, text.len());
                    assert_eq!(hidden, None, "{text:?} at {at}, escaped");
                    escaped += 1;
                } else if rest.starts_with('"') {
                    let mut miss = [(0, 0); 2];
                    if let Some(len) = string_reference(rest, false, &mut miss, 0) {
                        assert_eq!(
                            crate::scan::skip_hidden(&text, at, text.len()),
                            Some(at + len),
                            "{text:?} at {at}"
                        );
                        compared += 1;
                    } else {
                        // Unclosed for the lexer: the scanners read it to the end.
                        assert_eq!(
                            crate::scan::skip_hidden(&text, at, text.len()),
                            Some(text.len()),
                            "{text:?} at {at}, unclosed"
                        );
                    }
                } else {
                    assert_eq!(
                        crate::scan::skip_hidden(&text, at, text.len()),
                        lexer_tick(&text, at, text.len()),
                        "{text:?} at {at}"
                    );
                }
            }
        }
        assert!(compared > 2_000, "{compared} closed strings compared");
        assert!(
            escaped > 1_000,
            "{escaped} escaped quotes and backticks compared"
        );
    }

    #[test]
    fn a_keyword_is_remembered_as_it_is_or_in_lower_case() {
        for word in NOT_CALLS
            .iter()
            .chain(&["TERM", "CASE", "PREFIX", "xor", "like"])
        {
            assert_eq!(remembered(word), *word);
        }
        for (word, kept) in [
            ("And", "and"),
            ("OutputNew", "outputnew"),
            ("Prefix", "prefix"),
            ("XOR", "xor"),
            ("term", ""),
            ("Case", ""),
            ("outputnews", ""),
            ("a", ""),
        ] {
            assert_eq!(remembered(word), kept, "{word}");
        }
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
        assert_eq!(open[3], (K::TERM_TEXT_TOKEN, "b"));
        // Past a macro, a `(` alone and a nested search; not in `TERM (a)`, a word and a group.
        let texts = |source| {
            kinds(source)
                .iter()
                .filter(|(kind, _)| *kind == K::TERM_TEXT_TOKEN)
                .map(|(_, text)| *text)
                .collect::<Vec<_>>()
        };
        assert_eq!(texts("CASE(a, `m` b ( c) d"), ["a,", "b", "c"]);
        assert_eq!(texts("TERM( [ search x ] a) b"), ["a"]);
        assert_eq!(texts("x=TERM(a b) c"), ["a", "b"]);
        assert_eq!(texts("| tstats count where x by PREFIX(a b) c"), ["a", "b"]);
        assert_eq!(texts("TERM (a b)"), [""; 0]);
        assert_eq!(texts("| where x=TERM(a b)"), [""; 0]);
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
        // The second alphabet adds what can follow a closed string: a space, a stop byte,
        // white space of three bytes and a letter of two.
        let alphabets: [(&[char], u32); 2] = [
            (&['"', '\'', '\\', 'a', '\n'], 8),
            (&['"', '\'', '\\', 'a', '\n', ' ', '(', '\u{3000}', 'é'], 6),
        ];
        for (alphabet, longest) in alphabets {
            for len in 1..=longest {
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

    /// The proved scanners are the scans as they were (`scan_tick`, `term_text_len_up_to`,
    /// `callword_len`, `ident_len`, `template_len`, `prefix_field_len`, and logos's search
    /// token through `search_lexed`), from every character of every text of up to four
    /// characters of what each reads, the word and template scans alone and with the memo
    /// kept across the text's characters, as the driver keeps it.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one exhaustive sweep, scanner by scanner"
    )]
    fn the_proved_scanners_are_the_reference() {
        let alphabet = [
            '`', '(', ')', '"', '\\', '\'', '|', '<', '>', '=', '+', '-', '*', '.', ':', 'a', 'B',
            '_', '1', ' ', '\u{3000}', 'é',
        ];
        let class = |c| if c { Class::Generic } else { Class::Search };
        for len in 1..=4_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let mut kept_runs = [WordRun::new(); 64];
                let mut kept_template = NoTemplate::new();
                let mut kept_probe = RunMemo::new();
                let mut kept_prefix = RunMemo::new();
                let mut kept_call = RunMemo::new();
                let mut kept_tick = TickMemo::new();
                for (at, _) in source.char_indices() {
                    let (before, rest) = source.split_at(at);
                    // A backtick that a backslash escapes opens no macro (#5020).
                    let slashes = before.len() - before.trim_end_matches('\\').len();
                    let tick = scan_tick(rest)
                        .map(|(t, l)| (t == Tick::Comment, l))
                        .filter(|(comment, _)| *comment || slashes % 2 == 0);
                    assert_eq!(
                        scan_tick_at(&source, at, &mut TickMemo::new()).map(|(c, e)| (c, e - at)),
                        tick,
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        scan_tick_at(&source, at, &mut kept_tick).map(|(c, e)| (c, e - at)),
                        tick,
                        "{source:?} at {at}, with the memo"
                    );
                    for cap in [0, 1, 2, usize::MAX] {
                        assert_eq!(
                            term_text_end(&source, at, cap, &mut PartMemo::new()) - at,
                            term_text_len_up_to(rest, cap),
                            "{source:?} at {at}, cap {cap}"
                        );
                    }
                    assert_eq!(
                        callword_end(&source, at, &mut RunMemo::new()).map(|e| e - at),
                        callword_len(rest),
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        callword_end(&source, at, &mut kept_call).map(|e| e - at),
                        callword_len(rest),
                        "{source:?} at {at}, with the memo"
                    );
                    assert_eq!(
                        ident_end(&source, at).map(|e| e - at),
                        ident_len(rest),
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        template_end(&source, at, &mut RunMemo::new())
                            .ok()
                            .map(|e| e - at),
                        template_len(rest),
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        template_at(&source, at, &mut kept_template, &mut kept_probe)
                            .map(|e| e - at),
                        template_len(rest),
                        "{source:?} at {at}, with the memo"
                    );
                    assert_eq!(
                        prefix_field_end(&source, at, &mut RunMemo::new()).map(|e| e - at),
                        prefix_field_len(rest),
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        prefix_field_end(&source, at, &mut kept_prefix).map(|e| e - at),
                        prefix_field_len(rest),
                        "{source:?} at {at}, with the memo"
                    );
                    // A start in a run of backslashes, on one or on the stop byte it
                    // ends in, is one the lexer never makes: a word takes every
                    // backslash it meets, and a pair of them (`\\`) is read from
                    // the word's start, which `rest` has lost. The proved scan
                    // reads them from the source's, as `stops_word` says.
                    if at > 0
                        && source.as_bytes()[at - 1] == b'\\'
                        && (source.as_bytes()[at] == b'\\'
                            || b"\"()[]|=<>!,`".contains(&source.as_bytes()[at]))
                    {
                        continue;
                    }
                    let mut lexer = Search::lexer(rest);
                    let Some(Ok(token)) = lexer.next() else {
                        continue;
                    };
                    let (slice, end) = (lexer.slice(), lexer.span().end);
                    for flags in 0..64_u32 {
                        let bit = |k: u32| flags >> k & 1 == 1;
                        let ctx = TokenContext {
                            class: class(bit(0)),
                            spelling: Spelling {
                                signs: bit(1),
                                call_words: bit(2),
                                narrow_words: bit(3),
                                ..Spelling::default()
                            },
                            after_operator: bit(4),
                        };
                        let flat = Ctx {
                            not_search: bit(0),
                            after_operator: bit(4),
                            after_equals: false,
                            at_start: bit(5),
                            signs: bit(1),
                            prefix_fields: false,
                            call_words: bit(2),
                            narrow_words: bit(3),
                        };
                        let reference = search_lexed(token, slice, end, ctx);
                        let proved = |run: &mut WordRun| {
                            if word_stops(source.as_bytes(), at) {
                                search_at(&source, at)
                                    .map(|(t, l)| (search_kind_at(t, &source, at, at + l), l))
                            } else {
                                Some(word_token(&source, at, flat, run))
                            }
                        };
                        assert_eq!(
                            proved(&mut WordRun::new()),
                            Some(reference),
                            "{source:?} at {at}, flags {flags:b}"
                        );
                        assert_eq!(
                            proved(&mut kept_runs[flags as usize]),
                            Some(reference),
                            "{source:?} at {at}, flags {flags:b}, with the memo"
                        );
                    }
                }
            }
        }
    }

    /// The template scan with its memos is the reference at every start of every short text
    /// with markers in it: the sweep above is too short to hold one (`<<A>>` is five bytes).
    /// A start inside a run the memo knows, at its end, past a marker and past a name that
    /// opens none is answered from the memo or read once.
    #[test]
    fn the_template_memos_are_the_reference_across_markers() {
        let alphabet = ['<', '>', 'A', '1', '.', 'a', ' '];
        for len in 1..=8_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let (mut template, mut probe) = (NoTemplate::new(), RunMemo::new());
                for (at, _) in source.char_indices() {
                    assert_eq!(
                        template_at(&source, at, &mut template, &mut probe).map(|e| e - at),
                        template_len(source.split_at(at).1),
                        "{source:?} at {at}"
                    );
                }
            }
        }
    }

    /// The tick scan with its memos is the scan as it was, at every start of every text over
    /// the characters that make comments and macros (`` ` ``, `(`, `)`, a name, a space, `"`),
    /// runs of backticks of every length up to the longest the text holds included.
    #[test]
    fn the_tick_scan_is_the_reference_with_and_without_its_memo() {
        let alphabet = ['`', '(', ')', 'a', ' ', '"'];
        for len in 1..=9_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let mut kept = TickMemo::new();
                for (at, _) in source.match_indices('`') {
                    let reference =
                        scan_tick(source.split_at(at).1).map(|(t, l)| (t == Tick::Comment, l));
                    let alone = scan_tick_at(&source, at, &mut TickMemo::new());
                    let with_memo = scan_tick_at(&source, at, &mut kept);
                    assert_eq!(
                        alone.map(|(c, e)| (c, e - at)),
                        reference,
                        "{source:?} at {at}"
                    );
                    assert_eq!(
                        with_memo.map(|(c, e)| (c, e - at)),
                        reference,
                        "{source:?} at {at}, with the memo"
                    );
                }
            }
        }
    }

    /// Backticks that start nothing are read once, not from each start: a comment that never
    /// closes (the scan to the end of the text was repeated from each run of three), a macro
    /// whose arguments never close (`` `a( `` repeated) and a name run with no backtick after.
    #[test]
    fn backticks_that_open_nothing_are_read_once() {
        for (head, unit, tail) in [
            ("", "``` a `` b ", ""),
            ("", "`a(", ""),
            ("", "`a(b", "`"),
            ("", "`a", ""),
            ("| eval x=", "`a(", ""),
            ("| eval x=", "```` ``", ""),
            ("| foreach ", "`a(x ", ""),
        ] {
            for repeats in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}{}{tail}", unit.repeat(repeats));
                let started = std::time::Instant::now();
                let lexemes = lex(&source);
                assert!(
                    started.elapsed().as_secs() < 10,
                    "{head}{unit:?} x {repeats}: {:?}",
                    started.elapsed()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// The bytes `blank_at` reads are ASCII's six white space characters, for every `char`, alone
    /// and with a character after it. Splunk 10.6 takes none outside ASCII (#5018).
    #[test]
    fn blank_at_is_ascii_white_space() {
        let mut buf = [0_u8; 8];
        for c in '\0'..=char::MAX {
            let n = c.encode_utf8(&mut buf).len();
            buf[n] = b'a';
            let blank = " \t\n\u{b}\u{c}\r".contains(c);
            assert_eq!(is_blank(c), blank, "{c:?}");
            assert_eq!(is_white_space_at(&buf[..n], 0), blank, "{c:?}");
            assert_eq!(is_white_space_at(&buf[..=n], 0), blank, "{c:?}");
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
                    let (found, end, first, reach) = compound_scan(&source, at);
                    assert!(end <= reach && reach <= source.len(), "{source:?} at {at}");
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

    /// A command that takes names cuts a word at each quote in it
    /// (`narrow_words`); any other command keeps the word whole.
    #[test]
    fn a_command_that_takes_names_cuts_a_word_at_its_quotes() {
        let cut = [
            (K::IDENT, "a"),
            (K::SEARCH_WORD_TOKEN, "'"),
            (K::IDENT, "b"),
            (K::SEARCH_WORD_TOKEN, "'"),
            (K::IDENT, "c"),
        ];
        for command in [
            "fields",
            "sort",
            "dedup",
            "rename",
            "inputlookup",
            "table",
            "rex",
            "fillnull",
            "mvexpand",
            "makemv",
            "join",
            "lookup",
            "outputlookup",
            "foreach",
            "spath",
            "tojson",
            "tail",
        ] {
            let source = format!("| {command} a'b'c");
            assert_eq!(kinds(&source)[2..], cut, "{command}");
        }
        assert_eq!(kinds("| zzz a'b'c")[2..], [(K::SEARCH_WORD_TOKEN, "a'b'c")]);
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

    /// The word scans of a token that stops inside a run of word characters are read once:
    /// a word of a command that takes names stops at each `'` (`| fields 'a\'a\'…`), a word of
    /// `fields` at each `+` (`a+a+…`), and an expression's number before a `.` (`1.1.1.…`),
    /// whose `foreach` template scan reads the whole run. Each token read the rest of the run
    /// again (quadratic in it) before #2639.
    #[test]
    fn a_word_cut_inside_its_run_is_read_once() {
        for (head, unit, tail) in [
            ("| fields '", "a\\'", "a'c"),
            ("| table '", "a\\'", "a'c"),
            ("| fields a", "+a", ""),
            ("| eval x=", "1.", "1"),
        ] {
            for pairs in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}{}{tail}", unit.repeat(pairs));
                let started = std::time::Instant::now();
                let lexemes = lex(&source);
                assert!(
                    started.elapsed().as_secs() < 10,
                    "{head}{pairs}: {:?}",
                    started.elapsed()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// The guard on a compound scan's start (`search_token`: no backslash before it) never
    /// refuses a scan the lexer made before it: the only difference between the lexer with and
    /// without the guard is such a refusal, so none happening is the proof that the guard changes
    /// no lexing. The refusals are counted (`count_compound_refusal`); every text of up to six
    /// characters of the alphabets below, and long random texts of fragments, lex with none.
    #[test]
    fn the_guard_on_a_compound_start_never_refuses_a_scan() {
        let alphabets: [&[char]; 3] = [
            &['\\', '=', '"', '\'', ' ', '`', '|', 'a'],
            &['\\', '=', '"', '<', '!', '\n', '[', 'a'],
            &['\\', '=', '"', '\'', '\t', '`', '/', '*'],
        ];
        COMPOUND_REFUSALS.with(|n| n.set(0));
        for alphabet in alphabets {
            for len in 1..=6_u32 {
                for n in 0..alphabet.len().pow(len) {
                    let source: String = (0..len)
                        .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                        .collect();
                    for head in [
                        "",
                        "| inputlookup x=",
                        "index=a b=",
                        "| eval y=if(c=",
                        "x=`c` ",
                    ] {
                        let text = format!("{head}{source}");
                        let _ = lex(&text);
                        assert_eq!(COMPOUND_REFUSALS.with(std::cell::Cell::get), 0, "{text:?}");
                    }
                }
            }
        }
        let fragments = [
            "\\",
            "=",
            "\"",
            "'",
            " ",
            "`c`",
            "``",
            "|",
            "a",
            "x=",
            "!=",
            ">=",
            "<",
            "\n",
            "\\\"",
            "\\\\",
            "\"b\"",
            "'b'",
            " /* ",
            "index=",
            "| eval ",
            "| where ",
            "| search ",
            "(",
            ")",
            ",",
            "é",
            "\u{3000}",
            "[",
            "]",
            "== ",
            "q\"",
        ];
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..3_000 {
            let count = 1 + usize::try_from(next() % 400).unwrap_or(1);
            let text: String = (0..count)
                .map(|_| fragments[usize::try_from(next() % fragments.len() as u64).unwrap_or(0)])
                .collect();
            let _ = lex(&text);
            assert_eq!(COMPOUND_REFUSALS.with(std::cell::Cell::get), 0, "{text:?}");
        }
    }

    /// `a=` repeated, then a quoted part: no compound starts from the first `=`, and none
    /// from any `=` after it before the quoted part, so the scan is not repeated (it was from
    /// each `=`: quadratic before #2639).
    /// The counter the bounds below hold counts the bytes the compound scans read, exactly: one
    /// that counted nothing would pass every bound.
    #[test]
    fn a_compound_scan_counts_the_bytes_it_reads() {
        for (source, reads) in [
            ("| inputlookup x=a=\"b\"", 5),
            ("| inputlookup x=a=a=a=\"b\" ", 10),
            ("| inputlookup x='a\"b' z=q\" ", 14),
        ] {
            COMPOUND_READS.with(|n| n.set(0));
            let _ = lex(source);
            assert_eq!(COMPOUND_READS.with(std::cell::Cell::get), reads, "{source}");
        }
    }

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

    /// A compound scan can start strictly inside a quoted unit that an earlier scan read, because a
    /// string token of one quote kind can end inside a unit of the other (`x='a"b' z=q"`: the scan
    /// from after `x=` reads `'a` and the unit `"b' z=q"`, the `'a"b'` string ends at the `"` unit's
    /// body, and the `=` of `z=` starts a second scan inside it). The proof bounds those reads whatever
    /// the shape (`lemma_compound_cost`: the guard on the start, `lemma_tail`); this holds the true
    /// count, failed parts included, mirrored by `count_compound_reads`, to four bytes of the
    /// source's on chains of those shapes as a runtime check of it: both
    /// quote kinds ending inside units of the other, with escapes, with and without a closing
    /// quote at the end, and each at 1 000, 10 000 and 20 000 repeats.
    #[test]
    fn compound_scans_started_inside_a_quoted_unit_are_read_a_constant_number_of_times() {
        for (head, unit, tail) in [
            ("| inputlookup ", "x='a\"b' z=q\" ", ""),
            ("| inputlookup ", "x='a\"b' z=q\"", ""),
            ("| inputlookup ", "x='a\"b' z=q\" ", "\""),
            ("| inputlookup ", "x='a\"b' z='c\"d' ", ""),
            ("| inputlookup ", "x='a\"b' z='c\"d' ", "'"),
            ("| inputlookup ", "x=\"a'b\" z=q' ", ""),
            ("| inputlookup ", "x=\"a'b\" z=\"c'd\" ", "\""),
            ("| inputlookup ", "x='a\\\"b' z=q\" ", ""),
            ("| inputlookup ", "x=a'b\\\"c' z=\"", ""),
            ("| inputlookup x=", "'a\"b' z=", ""),
            ("| inputlookup x=", "'a\"b' z=k=", "\""),
            ("| inputlookup x=", "'a\"b'=\"c'd\"=", "\""),
            ("| lookup x ", "'a\"b' z=q\" ", ""),
            ("| collect index=", "'a\"b' z=q\"", ""),
        ] {
            for repeats in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}{}{tail}", unit.repeat(repeats));
                COMPOUND_READS.with(|n| n.set(0));
                let started = std::time::Instant::now();
                let lexemes = lex(&source);
                let reads = COMPOUND_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 4 * source.len(),
                    "{head}{unit:?} x {repeats}: {reads} reads, {} bytes",
                    source.len()
                );
                assert!(
                    started.elapsed().as_secs() < 10,
                    "{head}{unit:?} x {repeats}: {:?}",
                    started.elapsed()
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

    /// The lexemes of every short text with backticks in it, behind each mode that reads them
    /// differently (a search, an expression, a directive's raw text, a nested search, a list,
    /// an open string), are the lexemes the lexer gave when logos read backticks through its
    /// own callback, before `tick_token` took them over (#2735): a hash of every lexeme's kind
    /// and range, FNV-1a over 449 000 texts. It was computed with the lexer of the commit
    /// before that change (`fe7f290fc`, #2734); a change that reads backticks in another
    /// order, after `template_at` or `compound_at` say, changes it. A deliberate change of
    /// what the lexer returns is the only reason to compute it again: #5018 did, when a comment
    /// came to end at three backticks and a macro to take blanks at its ends, as in Splunk; and
    /// #5313, when a directive's text came to go on past blanks and macros to its `)`; and
    /// #5186, when the parentheses of a pattern of `rex` came to be read as words. Only the
    /// texts behind `| rex field=a ` changed then: without that prefix the hash is the same
    /// before and after (`0x2b41_fb07_57d1_8693`).
    #[test]
    fn backticks_lex_as_they_did_when_logos_read_them() {
        const EXPECTED: u64 = 0xd838_8a04_d3bd_7016;
        const PREFIXES: [&str; 12] = [
            "",
            "| eval x=",
            "| where ",
            "| foreach f [eval y=",
            "| fields ",
            "x TERM(",
            "| stats count(",
            "| rex field=a ",
            "| tstats count where ",
            "| eval x=\"",
            "`m( ",
            "``` ",
        ];
        let alphabet = ['`', '(', ')', 'a', ' ', '"', '|', 'é'];
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        let mut feed = |value: u64| {
            for byte in value.to_le_bytes() {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        for len in 1..=5_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for prefix in PREFIXES {
                    for lexeme in lex(&format!("{prefix}{source}")) {
                        feed(u64::from(lexeme.kind.0));
                        feed(u64::from(u32::from(lexeme.range.start())));
                        feed(u64::from(u32::from(lexeme.range.end())));
                    }
                    feed(u64::MAX);
                }
            }
        }
        assert_eq!(hash, EXPECTED, "{hash:#x}");
    }

    /// The part memo is sound: one memo carried across the increasing starts of a text gives each
    /// start the text the reference scan gives. The scan over every short text elsewhere uses a
    /// fresh memo for each call, so only the whole-lexer tests would reach a hit; here the shapes
    /// that make one (a part that never closes, `\"` after it, a line break after a backslash) are
    /// every text of up to six characters, and a few long ones repeated.
    #[test]
    fn the_part_memo_carried_across_starts_gives_the_reference_text() {
        let alphabet = ['\\', '"', 'a', ' ', ')', '\n'];
        let mut sources: Vec<String> = Vec::new();
        for len in 1..=6_u32 {
            for n in 0..alphabet.len().pow(len) {
                sources.push(
                    (0..len)
                        .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                        .collect(),
                );
            }
        }
        for unit in [
            "TERM(\\\"a ",
            "CASE(x\\\"a ",
            "\"a\\\n",
            "\\\"\\\"a\\\" ",
            "(a\"b\\\"c ",
        ] {
            sources.push(unit.repeat(8));
            sources.push(format!("{}\"x", unit.repeat(5)));
        }
        for source in &sources {
            let mut part = PartMemo::new();
            for (at, _) in source.char_indices() {
                assert_eq!(
                    term_text_end(source, at, usize::MAX, &mut part) - at,
                    term_text_len_up_to(source.split_at(at).1, usize::MAX),
                    "{source:?} at {at}, with the memo"
                );
            }
        }
    }

    /// A quoted part of a directive's raw text that does not close is read to where it stops, once:
    /// outside a quote a backslash is an ordinary character, so in `TERM(\"a ` the text is `\`, the
    /// `"` opens a part that no later quote closes (each is `\"`), and every later directive of the
    /// same shape starts inside that tail (it was read again from each: quadratic, 1.8 billion reads
    /// for 20 000 directives). The part memo makes the failure known to every `"` the scan stepped
    /// over. The test-only `TERM_TAIL_READS` (a runtime guard that duplicates the proved count) counts the bytes the scans read, and this holds it to
    /// four to a byte of the source on directives repeated whose part is escaped to the end of the
    /// text, cut by a line break after a backslash, or closes.
    #[test]
    fn an_unclosed_quoted_part_in_raw_text_is_read_once() {
        for (head, unit, tail) in [
            ("", "TERM(\"a\\\n", ""),
            ("", "TERM(\"\\\" ", ""),
            ("", "TERM(\\\"a ", "\"x"),
            ("", "TERM(\\\"a ", ""),
            ("", "CASE(x\\\"a ", ""),
            ("| search ", "TERM(\\\"a ", ""),
            ("| where a=", "TERM(\\\"a ", ""),
            ("", "TERM(\\\"\\\"a\\\" ", ""),
            ("", "TERM(a\"", ""),
            ("", "TERM(\"b TERM(\\\"b ", ""),
            ("| search ", "CASE(\"x\\\n", ""),
        ] {
            for repeats in [1_000_usize, 10_000, 20_000] {
                let source = format!("{head}{}{tail}", unit.repeat(repeats));
                TERM_TAIL_READS.with(|n| n.set(0));
                let started = std::time::Instant::now();
                let lexemes = lex(&source);
                let reads = TERM_TAIL_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 4 * source.len(),
                    "{unit:?} x {repeats}: {reads} reads, {} bytes",
                    source.len()
                );
                assert!(
                    started.elapsed().as_secs() < 10,
                    "{unit:?} x {repeats}: {:?}",
                    started.elapsed()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// The part that does not close is counted from its `"` to the byte its scan stopped at: the
    /// end of the text, or the backslash with nothing after it to escape, which is read too.
    #[test]
    fn an_unclosed_quoted_part_counts_the_bytes_it_reads() {
        for (source, expected) in [
            ("TERM(\"ab", 3),
            ("TERM(\"ab\\", 4),
            ("TERM(\"ab\\\n", 5),
            ("TERM(\"ab\")", 0),
        ] {
            TERM_TAIL_READS.with(|n| n.set(0));
            lex(source);
            assert_eq!(
                TERM_TAIL_READS.with(std::cell::Cell::get),
                expected,
                "{source:?}"
            );
        }
    }

    /// The dynamic name and token name scans (`dynamic_end`, `token_name_end`) read each byte of a
    /// run a constant number of times, whatever shape of text would make them read a run again
    /// from many starts if they did (#2748). The proof bounds the bytes they read at seven and
    /// four to a byte of the source (`lemma_reads_total`); `NAME_READS` mirrors what the proof
    /// counts, and holds it to four on the shapes that read a long run from many starts if any
    /// does: a run after a `{` or a `$` that is a thousand units long (`long`: the counter must see
    /// most of it, so that the shape is not vacuous), and the same with the closing `}` or `$`
    /// that makes the run the token. With the dynamic name memo off (`dynamic_end` never answering
    /// from it) the count on `a{` repeated a thousand times is 9008 for 2011 bytes, and this fails.
    #[test]
    fn the_name_runs_the_scans_read_are_read_a_constant_number_of_times() {
        for (head, unit, tail, long) in [
            ("", "1.", "1", false),
            ("", "a.", "a", false),
            ("", "a:", "a", false),
            ("", "${", "", false),
            ("", "a{", "", false),
            ("", "a{b.", "", false),
            ("", "a{b.", "}", false),
            ("", "$a.b", "", false),
            ("", "$a:b.", "$", false),
            ("", "1a", "", false),
            ("", "a_", "a", false),
            ("", "$", "", false),
            ("a{", "b.", "", true),
            ("a{", "b.", "}", false),
            ("{", "b.", "", true),
            ("a{", "_1", "", true),
            ("$", "a.", "", true),
            ("$", "a.", "$", false),
            ("$a", ":a", "", true),
            ("1", "a", "{b.c", true),
        ] {
            for repeats in [1_000_usize, 10_000, 20_000] {
                let source = format!("| eval x=f({head}{}{tail}", unit.repeat(repeats));
                NAME_READS.with(|n| n.set(0));
                let started = std::time::Instant::now();
                let lexemes = lex(&source);
                let reads = NAME_READS.with(std::cell::Cell::get);
                assert!(
                    reads <= 4 * source.len(),
                    "{head}{unit:?} x {repeats}: {reads} reads, {} bytes",
                    source.len()
                );
                assert!(
                    !long || reads >= repeats,
                    "{head}{unit:?} x {repeats}: {reads} reads, the run is not read"
                );
                assert!(
                    started.elapsed().as_secs() < 10,
                    "{head}{unit:?} x {repeats}: {:?}",
                    started.elapsed()
                );
                assert_eq!(
                    lexemes.last().map_or(0, |l| usize::from(l.range.end())),
                    source.len()
                );
            }
        }
    }

    /// What `expr_kind` made of a token before `Dynamic` and `TokenName` moved out of `Expr`.
    fn kind_before(token: ExprAsBefore) -> K {
        match token {
            ExprAsBefore::Dynamic => K::DYNAMIC_NAME,
            ExprAsBefore::TokenName => K::TOKEN_NAME,
            ExprAsBefore::Whitespace => K::WHITESPACE,
            ExprAsBefore::Ident => K::IDENT,
            ExprAsBefore::Number => K::NUMBER_TOKEN,
            ExprAsBefore::Pipe => K::PIPE,
            ExprAsBefore::LBracket => K::L_BRACKET,
            ExprAsBefore::RBracket => K::R_BRACKET,
            ExprAsBefore::LParen => K::L_PAREN,
            ExprAsBefore::RParen => K::R_PAREN,
            ExprAsBefore::Comma => K::COMMA,
            ExprAsBefore::Eq => K::EQ,
            ExprAsBefore::Eq2 => K::EQ2,
            ExprAsBefore::Ne => K::NE,
            ExprAsBefore::Lt => K::LT,
            ExprAsBefore::Gt => K::GT,
            ExprAsBefore::Le => K::LE,
            ExprAsBefore::Ge => K::GE,
            ExprAsBefore::Bang => K::BANG,
            ExprAsBefore::Plus => K::PLUS,
            ExprAsBefore::Minus => K::MINUS,
            ExprAsBefore::Star => K::STAR,
            ExprAsBefore::Slash => K::SLASH,
            ExprAsBefore::Percent => K::PERCENT,
            ExprAsBefore::Dot => K::DOT,
        }
    }

    /// The expression token logos read at `pos` before #2748: its kind and length.
    fn expr_before(source: &str, pos: usize) -> Option<(K, usize)> {
        let mut lexer = ExprAsBefore::lexer(source.get(pos..).unwrap_or(""));
        match lexer.next() {
            Some(Ok(token)) => Some((kind_before(token), lexer.span().end)),
            _ => None,
        }
    }

    /// The number at the start of `s`, which starts with a digit, as the lexer's scan should read
    /// it (#5291): its length, and whether it is a number. Written apart from `number_ref`: the
    /// form of a number first, then what takes the rest with it.
    fn number_reference(s: &str) -> (usize, bool) {
        let b = s.as_bytes();
        let at = |i: usize| b.get(i).copied().unwrap_or(0);
        let digits = |i: usize| i + b[i..].iter().take_while(|c| c.is_ascii_digit()).count();
        let spoilt = |i: usize| {
            let rest = b[i..]
                .iter()
                .take_while(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'.'));
            (i + rest.count(), false)
        };
        let mut end = digits(0);
        if at(end) == b'.' && at(end + 1) == b'.' {
            return spoilt(end);
        }
        let mut closed = false;
        if at(end) == b'.' && (at(end + 1).is_ascii_digit() || matches!(at(end + 1), b'e' | b'E')) {
            end = digits(end + 1);
            closed = true;
        }
        if matches!(at(end), b'e' | b'E') {
            let power = end + 1 + usize::from(matches!(at(end + 1), b'+' | b'-'));
            if !at(power).is_ascii_digit() {
                return spoilt(power);
            }
            end = digits(power);
            closed = true;
            if matches!(at(end), b'e' | b'E') {
                return spoilt(end);
            }
        }
        if closed && at(end) == b'.' && (at(end + 1).is_ascii_digit() || at(end + 1) == b'.') {
            return spoilt(end);
        }
        (end, true)
    }

    /// The expression token at every start of `source`, as the driver reads it now: the proved
    /// scans (`expr_found`), through the memos of the starts before it, which are every start in
    /// turn, not only the starts of tokens, so that the memos answer for starts the lexer does not
    /// make. It is the token logos read at that start before the two moved out of it, or its
    /// absence, but for a number that goes on since #5291: there it is the longer number of
    /// `number_reference`, where an `e`, a point or both follow what logos read.
    fn check_expr_found_against_before(source: &str) {
        let mut names = Names::new();
        for pos in 0..source.len() {
            if !source.is_char_boundary(pos) {
                continue;
            }
            let found = expr_found(source, pos, &mut names);
            let before = expr_before(source, pos);
            if found != before
                && let Some((K::NUMBER_TOKEN, was)) = before
            {
                let read = number_reference(source.get(pos..).unwrap()).0;
                assert_eq!(found, Some((K::NUMBER_TOKEN, read)), "{source:?} at {pos}");
                assert!(read > was, "{source:?} at {pos}");
                let next = source.as_bytes()[pos + was];
                assert!(matches!(next, b'.' | b'e' | b'E'), "{source:?} at {pos}");
                continue;
            }
            assert_eq!(found, before, "{source:?} at {pos}");
        }
    }

    /// `number_end` is `number_reference` (#5291) at every digit of every text of up to six
    /// characters of the alphabet that makes or spoils a number, and it reads at most four bytes
    /// more than the number holds.
    #[test]
    fn the_number_scan_is_its_reference() {
        let alphabet = ['1', '.', 'e', 'E', '+', '-', 'a', '_', ' '];
        for len in 1..=6_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for (pos, _) in source.match_indices('1') {
                    let (read, number) = number_reference(source.get(pos..).unwrap());
                    assert_eq!(
                        number_end(&source, pos),
                        (pos + read, number),
                        "{source:?} at {pos}"
                    );
                }
                check_expr_found_against_before(&source);
            }
        }
    }

    /// A number is one token, whether it is one or not.
    #[test]
    fn a_number_is_one_token() {
        for (written, number) in [
            ("1e5", true),
            ("1E+5", true),
            ("1.5e-3", true),
            ("1.e5", true),
            ("5e3", true),
            ("007", true),
            ("1.5", true),
            ("1.2.3", false),
            ("1.2.3.4", false),
            ("1..2", false),
            ("5..", false),
            ("1e", false),
            ("1e+", false),
            ("1ex", false),
            ("5.eb", false),
            ("5e5e", false),
            ("1e5e5", false),
            ("1e5.5", false),
            ("1.5..2", false),
        ] {
            let source = format!("| where a={written} ");
            let tokens = kinds(&source);
            assert!(
                tokens.contains(&(K::NUMBER_TOKEN, written)),
                "{written}: {tokens:?}"
            );
            assert_eq!(number_end(written, 0), (written.len(), number), "{written}");
        }
        // The point neither a digit nor an exponent follows is the parser's.
        for (source, number) in [
            ("1.", "1"),
            ("5.b", "5"),
            ("1e5.b", "1e5"),
            ("1.5.x", "1.5"),
        ] {
            assert_eq!(number_end(source, 0), (number.len(), true), "{source}");
        }
    }

    /// `expr_found` is the longest match of the `Expr` that logos read before `Dynamic` and
    /// `TokenName` moved out of it (#2748), at every start of every text of up to six characters
    /// of the alphabet that makes or breaks a name token, then of long random texts, and of the
    /// hostile shapes of the read-count test, through the memos.
    #[test]
    fn the_name_scans_and_the_reduced_expr_are_the_expr_logos_read_before() {
        let alphabet = ['a', '1', '_', '.', ':', '{', '}', '$', '(', '=', ' '];
        for len in 1..=6_u32 {
            for n in 0..alphabet.len().pow(len) {
                let mut source = String::new();
                for i in 0..len {
                    source.push(alphabet[n / alphabet.len().pow(i) % alphabet.len()]);
                }
                check_expr_found_against_before(&source);
            }
        }
        let pieces = [
            "a", "ab", "b1", "_", "1", "12", ".", ":", "{", "}", "{a}", "{a.b}", "$", "$a$",
            "$a.b:c$", "$a", "(", ")", "=", " ", "x{y}z", "1{a}", "{1}", "1.5", "\u{e9}",
            "{\u{e9}}",
        ];
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..3_000 {
            let mut source = String::new();
            for _ in 0..(20 + next() % 180) {
                source.push_str(pieces[usize::try_from(next()).unwrap_or(0) % pieces.len()]);
            }
            check_expr_found_against_before(&source);
        }
        for (head, unit, tail, _long) in [
            ("", "1.", "1", false),
            ("", "a.", "a", false),
            ("", "a:", "a", false),
            ("", "${", "", false),
            ("", "a{", "", false),
            ("", "a{b.", "", false),
            ("", "a{b.", "}", false),
            ("", "$a.b", "", false),
            ("", "$a:b.", "$", false),
            ("", "1a", "", false),
            ("", "a_", "a", false),
            ("", "$", "", false),
            ("a{", "b.", "", true),
            ("a{", "b.", "}", false),
            ("{", "b.", "", true),
            ("a{", "_1", "", true),
            ("$", "a.", "", true),
            ("$", "a.", "$", false),
            ("$a", ":a", "", true),
            ("1", "a", "{b.c", true),
        ] {
            for repeats in [50_usize, 200] {
                let source = format!("{head}{}{tail}", unit.repeat(repeats));
                check_expr_found_against_before(&source);
            }
        }
    }

    /// Whether `source` may hold a number that is read otherwise than before #5291: digits, then
    /// two points, or a point, digits, a point and a digit or a point. Such a text is left out of
    /// the frozen hashes below; `the_number_scan_is_its_reference` holds what it lexes to now.
    fn reads_a_number_anew(source: &str) -> bool {
        let b = source.as_bytes();
        let digits = |mut i: usize| {
            while b.get(i).is_some_and(u8::is_ascii_digit) {
                i += 1;
            }
            i
        };
        let dot = |i: usize| b.get(i) == Some(&b'.');
        (0..b.len()).filter(|&i| b[i].is_ascii_digit()).any(|i| {
            let whole = digits(i);
            let fraction = digits(whole + 1);
            dot(whole)
                && (dot(whole + 1)
                    || fraction > whole + 1
                        && dot(fraction)
                        && b.get(fraction + 1)
                            .is_some_and(|c| c.is_ascii_digit() || *c == b'.'))
        })
    }

    /// The expression lexer's name tokens (`a{b}c`, `$name$`) and the tokens around them lex as
    /// they did when logos read them (#2748): a hash of every lexeme's kind and range, FNV-1a,
    /// over every text of up to six characters of the alphabet that makes or breaks one (a name
    /// character, a digit, `_`, `.`, `:`, `{`, `}`, `$`, `(`, `=`, a space) behind a prefix that
    /// opens an expression. It was computed with the lexer of the commit before the two moved out
    /// of logos (`f915c0077`); a deliberate change of what the lexer returns is the only reason to
    /// compute it again. It was computed again for #5291, over the texts that hold no number read
    /// otherwise since (`reads_a_number_anew`), with the lexer of the commit before that change
    /// (`5c47019c5`): every other text lexes as it did.
    #[test]
    fn name_tokens_lex_as_they_did_when_logos_read_them() {
        const EXPECTED: [u64; 2] = [0x7e09_7fb5_e35e_ac5c, 0xd6ed_d9e2_02fb_4a84];
        const PREFIXES: [(&str, u32); 2] = [("| eval x=f(", 6), ("| where ", 5)];
        let alphabet = ['a', '1', '_', '.', ':', '{', '}', '$', '(', '=', ' '];
        let mut got = [0_u64; 2];
        for (index, (prefix, longest)) in PREFIXES.into_iter().enumerate() {
            let mut hash = 0xcbf2_9ce4_8422_2325_u64;
            let mut feed = |value: u64| {
                for byte in value.to_le_bytes() {
                    hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
                }
            };
            for len in 1..=longest {
                for n in 0..alphabet.len().pow(len) {
                    let mut source = String::from(prefix);
                    for i in 0..len {
                        source.push(alphabet[n / alphabet.len().pow(i) % alphabet.len()]);
                    }
                    if reads_a_number_anew(&source) {
                        continue;
                    }
                    for lexeme in lex(&source) {
                        feed(u64::from(lexeme.kind.0));
                        feed(u64::from(u32::from(lexeme.range.start())));
                        feed(u64::from(u32::from(lexeme.range.end())));
                    }
                    feed(u64::MAX);
                }
            }
            got[index] = hash;
        }
        assert_eq!(got, EXPECTED, "{got:#x?}");
    }

    /// The same as `name_tokens_lex_as_they_did_when_logos_read_them`, over long random texts:
    /// names, dots, braces and dollar signs in runs, so that a name token, a failed one and a
    /// number cut short of one follow each other (a xorshift generator with a fixed seed). A
    /// piece that would make a number read otherwise since #5291 is left out
    /// (`reads_a_number_anew`), and the hash was computed again then, as above.
    #[test]
    fn long_random_texts_lex_as_they_did_when_logos_read_the_name_tokens() {
        const EXPECTED: u64 = 0x165f_b943_6daa_db3c;
        let pieces = [
            "a", "ab", "b1", "_", "1", "12", ".", ":", "{", "}", "{a}", "{a.b}", "$", "$a$",
            "$a.b:c$", "$a", "(", ")", "=", " ", ",", "x{y}z", "1{a}", "\"", "|", "\u{e9}",
        ];
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        let mut feed = |value: u64| {
            for byte in value.to_le_bytes() {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        for round in 0..4_000_usize {
            let mut source = String::from(if round % 2 == 0 {
                "| eval x=f("
            } else {
                "| where "
            });
            let count = 20 + usize::try_from(next() % 180).unwrap_or(0);
            for _ in 0..count {
                let piece = pieces[usize::try_from(next()).unwrap_or(0) % pieces.len()];
                let before = source.len();
                source.push_str(piece);
                if reads_a_number_anew(&source) {
                    source.truncate(before);
                }
            }
            for lexeme in lex(&source) {
                feed(u64::from(lexeme.kind.0));
                feed(u64::from(u32::from(lexeme.range.start())));
                feed(u64::from(u32::from(lexeme.range.end())));
            }
            feed(u64::MAX);
        }
        assert_eq!(hash, EXPECTED, "{hash:#x}");
    }

    /// The lexemes of every short text behind each directive that takes raw text (`TERM(`,
    /// `CASE(`, in a search, after `where`, after `=`), over the characters that end the text,
    /// start a quoted part, a call word, a comment or a macro, are the lexemes the lexer gave
    /// when it read the raw text before looking for a call word and decided a macro's
    /// win with a capped scan of the text (#2737): a hash of every lexeme's kind and range,
    /// FNV-1a. It was computed with the lexer of the commit before that change (`7a6b4eecf`);
    /// a change of the order of the raw-text checks changes it, and a deliberate change of what
    /// the lexer returns is the only reason to compute it again. It was computed again for
    /// #4030, which keeps a `"` a backslash escapes in its search word: every lexeme that
    /// changed is of a text with a backslash before a quote, which a diff of the lexemes of
    /// every text of the sweep, old lexer against new, showed (46,213 of 2,171,617 changed). Computed
    /// again for #5018: comments, macros and a backslash before a line feed are read as in Splunk,
    /// and for #5020, which keeps a backtick a backslash escapes in its word or its macro's
    /// arguments: the lexemes of the texts without such a backtick are what they were.
    /// Computed again for #5099, which keeps a stop byte a backslash escapes in its word: the
    /// texts with no backslash before a parenthesis, a bracket or a `|` hash as they did.
    /// Computed again for #5313: a directive's text goes on past blanks and macros to its `)`, ends
    /// at a bracket, and keeps what a backslash escapes, as in Splunk.
    #[test]
    fn raw_text_lexes_as_it_did_before_the_call_word_check_moved() {
        const EXPECTED: u64 = 0x356d_c472_c172_63ef;
        const PREFIXES: [&str; 8] = [
            "TERM(",
            "CASE(",
            "x TERM(",
            "| search CASE(",
            "| where a=TERM(",
            "TERM( ",
            "| stats count(",
            "TERM(`m(1)` ",
        ];
        let alphabet = ['`', '(', ')', 'a', '_', ' ', '"', '|', '\\', '[', ']', '\n'];
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        let mut feed = |value: u64| {
            for byte in value.to_le_bytes() {
                hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
            }
        };
        for len in 1..=5_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for prefix in PREFIXES {
                    for lexeme in lex(&format!("{prefix}{source}")) {
                        feed(u64::from(lexeme.kind.0));
                        feed(u64::from(u32::from(lexeme.range.start())));
                        feed(u64::from(u32::from(lexeme.range.end())));
                    }
                    feed(u64::MAX);
                }
            }
        }
        assert_eq!(hash, EXPECTED, "{hash:#x}");
    }
}
