//! The ES|QL lexer: logos for the tokens of expressions, and the modes the
//! tree-sitter grammar's context-aware lexing and its C scanner gave it.
//!
//! tree-sitter lexed what the parser could accept next: index patterns after
//! `FROM`, name patterns after `KEEP`, raw text after an unknown command. A
//! pre-lexed token stream has no parser to ask, so the lexer follows the
//! pipeline itself: a command's first word picks the mode of its operands
//! (`mode_of`), `|` starts a command, `(` and `)` push and pop the mode (a
//! subquery, a `FORK` branch, `EXPLAIN (…)`). Words are not keywords here:
//! every word is [`K::WORD`] and the parser decides.
//!
//! The scanner's job is `block_comment`: Elasticsearch nests `/* */`, and
//! the scanner simulated its lexer's readings of a nested opener. The lexer
//! tiles the source, whitespace and comments included, and never skips.

use crate::syntax::SyntaxKind as K;
use logos::Logos;
use opentide_parse::{ByteSet, Escape, Lexeme, QuoteRule, Skip, push_lexeme, quote_end};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    lemma_tiles_push, lexeme_span, quoted_ref as kernel_quoted_ref, tiled, tiles,
};
#[cfg(verus_keep_ghost)]
use opentide_spec::Work;
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    CommentReading, comment_end, comment_run, comment_step, lead_width, lemma_ascii_char,
    lemma_char_end, lemma_char_within, lemma_owes_total, lemma_paid_step, owes, push_reading,
};
use vstd::prelude::*;
use vstd::slice::slice_subrange;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8_valid_utf8, is_char_boundary, is_char_boundary_start_end_of_seq, valid_utf8,
};

/// The tokens of expressions (and the punctuation every mode shares).
#[derive(Logos, Clone, Copy, Debug, PartialEq, Eq)]
enum Tok {
    #[regex(r"[a-zA-Z][a-zA-Z0-9_]*|[_@][a-zA-Z0-9_]+")]
    Word,
    #[regex(r"[0-9]+(\.[0-9]*)?([eE][+-]?[0-9]+)?|\.[0-9]+([eE][+-]?[0-9]+)?")]
    Number,
    #[regex(r"\?\??([a-zA-Z_][a-zA-Z0-9_]*|[0-9]+)?")]
    Param,
    #[token("|")]
    Pipe,
    #[token(",")]
    Comma,
    #[token(";")]
    Semi,
    #[token(".")]
    Dot,
    #[token(":")]
    Colon,
    #[token("::")]
    ColonColon,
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
}

impl Tok {
    fn kind(self) -> K {
        match self {
            Self::Word => K::WORD,
            Self::Number => K::NUMBER_LIT,
            Self::Param => K::PARAM,
            Self::Pipe => K::PIPE,
            Self::Comma => K::COMMA,
            Self::Semi => K::SEMI,
            Self::Dot => K::DOT,
            Self::Colon => K::COLON,
            Self::ColonColon => K::COLON_COLON,
            Self::Eq => K::EQ,
            Self::EqEq => K::EQ_EQ,
            Self::NotEq => K::NOT_EQ,
            Self::Lt => K::LT,
            Self::LtEq => K::LT_EQ,
            Self::Gt => K::GT,
            Self::GtEq => K::GT_EQ,
            Self::Plus => K::PLUS,
            Self::Minus => K::MINUS,
            Self::Star => K::STAR_TOKEN,
            Self::Slash => K::SLASH,
            Self::Percent => K::PERCENT,
            Self::LParen => K::L_PAREN,
            Self::RParen => K::R_PAREN,
            Self::LBrack => K::L_BRACK,
            Self::RBrack => K::R_BRACK,
            Self::LBrace => K::L_BRACE,
            Self::RBrace => K::R_BRACE,
        }
    }
}

/// How the operands of a command are lexed.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    /// Where a query starts (a source command): its first word is read whole.
    StartQuery,
    /// After `|` (a processing command): its first word is read whole.
    StartCommand,
    /// Expressions.
    Expr,
    /// Name patterns: a word may hold `*`.
    Names,
    /// Index patterns, clusters and selectors.
    Source,
    /// An `ENRICH` policy name.
    Policy,
    /// The text of a command the grammar does not know.
    Unknown,
    /// The same inside parentheses, where a `)` may end the command: each
    /// parenthesis is a token of its own.
    UnknownNested,
    /// `PROMQL` text.
    Promql,
    /// After `LOOKUP`, `LEFT`, `RIGHT` or `FULL`: `JOIN` comes next.
    JoinKw,
}

/// What a command needs of the lexer beyond its mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cmd {
    Other,
    /// `LOOKUP JOIN idx ON …`: the sources end at `ON`.
    Join,
    /// `ENRICH policy ON field WITH …`.
    Enrich,
    /// `FILLNULL value ON names`.
    FillNull,
    /// `FORK`: every `(` opens a branch of processing commands.
    Fork,
    /// `EXPLAIN`: its `(` opens a query.
    Explain,
}

#[derive(Clone, Copy, Debug)]
struct Frame {
    mode: Mode,
    cmd: Cmd,
    /// The parentheses of the command's own operands open here (`FILLNULL f(x)`): not
    /// those of a subquery, which starts a frame of its own.
    parens: u16,
}

const START_QUERY: Frame = Frame {
    mode: Mode::StartQuery,
    cmd: Cmd::Other,
    parens: 0,
};

const START_COMMAND: Frame = Frame {
    mode: Mode::StartCommand,
    cmd: Cmd::Other,
    parens: 0,
};

/// The mode and flavour of the operands of the command that starts with
/// `word` (lower case), at the start of a query (`query`, and `top` when it
/// is the file's, where `SET` may precede it) or after a pipe; `None` for a
/// command the grammar does not know there.
fn mode_of(word: &str, query: bool, top: bool) -> Option<Frame> {
    let frame = |mode, cmd| {
        Some(Frame {
            mode,
            cmd,
            parens: 0,
        })
    };
    let expr = |cmd| frame(Mode::Expr, cmd);
    if query {
        return match word {
            "from" | "ts" => frame(Mode::Source, Cmd::Other),
            "promql" => frame(Mode::Promql, Cmd::Other),
            "explain" => expr(Cmd::Explain),
            "row" | "show" => expr(Cmd::Other),
            "set" if top => expr(Cmd::Other),
            _ => None,
        };
    }
    match word {
        "keep" | "drop" | "rename" => frame(Mode::Names, Cmd::Other),
        "enrich" => frame(Mode::Policy, Cmd::Enrich),
        "lookup" | "left" | "right" | "full" => frame(Mode::JoinKw, Cmd::Other),
        "fork" => expr(Cmd::Fork),
        "fillnull" => expr(Cmd::FillNull),
        "where" | "eval" | "sort" | "limit" | "stats" | "inline" | "inlinestats" | "dissect"
        | "grok" | "mv_expand" | "change_point" | "completion" | "rerank" | "sample" | "fuse"
        | "uri_parts" | "registered_domain" | "user_agent" | "ip_location" | "metrics_info"
        | "ts_info" | "ts_collapse" | "dedup" | "mmr" | "dense_vector" | "highlight" => {
            expr(Cmd::Other)
        }
        _ => None,
    }
}

/// The length of the text at the start of `rest` made of characters `ok`
/// takes: the scan as it was before it was proved (#2639), kept as the tests'
/// reference for `take_text`.
#[cfg(test)]
fn take(rest: &str, ok: impl Fn(char) -> bool) -> usize {
    rest.find(|c| !ok(c)).unwrap_or(rest.len())
}

/// An index pattern: runs of characters other than ``:"=|,[]/()`` and
/// Elasticsearch's white space, where a `/` joins the next character unless that is `*` or `/`. The
/// scan as it was before it was proved (#2639), kept as the tests' reference
/// for `source_text_at`.
#[cfg(test)]
fn source_text(rest: &str) -> usize {
    let plain = |c: char| !matches!(c, ' ' | '\t' | '\n' | '\r') && !":\"=|,[]/()".contains(c);
    let mut end = 0;
    let mut chars = rest.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if plain(c) {
            end = i + c.len_utf8();
        } else if c == '/'
            && let Some(&(_, next)) = chars.peek()
            && !matches!(next, '*' | '/')
        {
            chars.next();
            end = i + 1 + next.len_utf8();
        } else {
            break;
        }
    }
    end
}

/// Half of a two-character delimiter a reading has seen.
#[verus_verify]
#[derive(Clone, Copy)]
enum Half {
    None,
    Slash,
    Star,
}

/// Whether two halves are the same.
#[verus_spec(r => ensures r == (a == b))]
fn same_half(a: Half, b: Half) -> bool {
    matches!(
        (a, b),
        (Half::None, Half::None) | (Half::Slash, Half::Slash) | (Half::Star, Half::Star)
    )
}

/// The scanner's cap: a reading past it is dropped.
#[verus_verify]
const MAX_READINGS: usize = 64;

/// Adds a reading unless the cap is reached or a reading of higher
/// preference already holds it; `false` when the cap dropped it.
#[verus_spec(kept =>
    ensures
        final(out)@ == if old(out)@.len() < MAX_READINGS && !old(out)@.contains(reading) {
            old(out)@.push(reading)
        } else {
            old(out)@
        },
        kept == (old(out)@.len() < MAX_READINGS || old(out)@.contains(reading)),
)]
fn push(out: &mut Vec<(u16, Half)>, reading: (u16, Half)) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= out@.len(),
            out@ == old(out)@,
            forall|m: int| 0 <= m < i ==> #[trigger] out@[m] != reading,
        decreases out@.len() - i,
    ))]
    while i < out.len() {
        if out[i].0 == reading.0 && same_half(out[i].1, reading.1) {
            proof! {
                assert(out@[i as int] == reading);
            }
            return true;
        }
        i += 1;
    }
    proof! {
        assert(!out@.contains(reading));
    }
    if out.len() >= MAX_READINGS {
        return false;
    }
    out.push(reading);
    true
}

/// The body of a triple-quoted string from `from`: `triple_ref`, and where it
/// stopped when it found none, the end of the line (`line_stop`).
#[verus_spec(r =>
    requires
        from <= b@.len(),
    ensures
        match r {
            Ok(e) => triple_ref(b@, from as int) == Some(e as int) && from + 3 <= e <= b@.len()
                && b@[e - 1] == 0x22u8,
            Err(l) => triple_ref(b@, from as int) is None && l == line_stop(b@, from as int),
        },
)]
fn triple_body(b: &[u8], from: usize) -> Result<usize, usize> {
    let len = b.len();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= i <= len,
            triple_ref(b@, i as int) == triple_ref(b@, from as int),
            line_stop(b@, i as int) == line_stop(b@, from as int),
        decreases len - i,
    ))]
    while i < len {
        if b[i] == b'\r' || b[i] == b'\n' {
            return Err(i);
        }
        if len - i >= 3 && b[i] == b'"' && b[i + 1] == b'"' && b[i + 2] == b'"' {
            let mut quotes = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    len == b@.len(),
                    i + 3 <= len,
                    0 <= quotes <= 2,
                    i + 3 + quotes <= len,
                    triple_at(b@, i as int),
                    quote_run(b@, (i + 3) as int, 2) == quotes + quote_run(
                        b@,
                        (i + 3 + quotes) as int,
                        (2 - quotes) as nat,
                    ),
                    forall|k: int| i + 3 <= k < i + 3 + quotes ==> b@[k] == 0x22u8,
                decreases 2 - quotes,
            ))]
            while quotes < 2 && i + 3 + quotes < len && b[i + 3 + quotes] == b'"' {
                quotes += 1;
            }
            return Ok(i + 3 + quotes);
        }
        i += 1;
    }
    Err(len)
}

/// ES|QL's `"` string for the toolkit's quote scanner (#2918): a line break
/// stops it where it stands, and a backslash takes any byte but a line feed
/// (bits 0x0A and 0x0D: `0x2400`; 0x0A alone: `0x400`).
#[verus_verify]
pub(crate) const RULE: QuoteRule = QuoteRule {
    delim: 0x22,
    escape: Escape::Backslash,
    stops: ByteSet(0x2400),
    unescaped: ByteSet(0x400),
};

/// The string scan as it was before it was proved (#2639), kept as the tests' reference: a string
/// literal at the start of `rest` (which begins with `"`): a
/// triple-quoted one on one line, or a double-quoted one with escapes. With
/// none, the offset the double-quoted reading failed at: a line break, a
/// backslash before one or last in `rest` (it has nothing to escape), or the
/// end of `rest`. Every later `"` before it is one the reading took as an
/// escape (`\"`), and the reading from it is that one's from the next byte on,
/// so it fails at the same offset (`Scans::string_miss`).
#[cfg(test)]
fn string(rest: &str) -> Result<usize, usize> {
    let bytes = rest.as_bytes();
    if rest.starts_with("\"\"\"") {
        // The body holds no line break and no run of three quotes.
        let mut i = 3;
        while i < bytes.len() && bytes[i] != b'\r' && bytes[i] != b'\n' {
            if bytes[i..].starts_with(b"\"\"\"") {
                let quotes = bytes[i + 3..]
                    .iter()
                    .take(2)
                    .take_while(|&&b| b == b'"')
                    .count();
                return Ok(i + 3 + quotes);
            }
            i += 1;
        }
    }
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        match b {
            b'"' => return Ok(i + 1),
            b'\\' if bytes.get(i + 1).is_some_and(|&n| n != b'\n') => i += 2,
            b'\\' | b'\r' | b'\n' => return Err(i),
            _ => i += 1,
        }
    }
    Err(bytes.len())
}

/// A quoted identifier at the start of `rest` (which begins with a backtick):
/// one or more characters, a doubled backtick standing for one; the longest
/// reading wins, so a backtick that could close it ends it. The scan as it was
/// before it was proved (#2639), kept as the tests' reference for
/// `quoted_identifier_at`.
#[cfg(test)]
fn quoted_identifier(rest: &str) -> Option<usize> {
    let bytes = rest.as_bytes();
    let (mut i, mut count, mut end) = (1, 0, None);
    while i < bytes.len() {
        if bytes[i] == b'`' {
            if count > 0 {
                end = Some(i + 1);
            }
            if bytes.get(i + 1) != Some(&b'`') {
                break;
            }
            i += 2;
        } else {
            // `i` steps whole characters, or a backtick pair.
            i += crate::cut(rest, i, rest.len())
                .chars()
                .next()
                .map_or(1, char::len_utf8);
        }
        count += 1;
    }
    end
}

/// Where the pipeline is: the mode of the operands and the frames of the
/// parentheses around it. `follow` moves it on after every token; `token`
/// reads only its mode.
struct Modes<'s> {
    source: &'s str,
    /// The end of the last token.
    pos: usize,
    frame: Frame,
    stack: Vec<Frame>,
    /// Tokens since the mode began (a policy or a join target has at least one
    /// before the `ON` that ends it).
    seen: usize,
    /// Whether the last token that is not trivia was the word `in`.
    after_in: bool,
}

impl Modes<'_> {
    /// Updates the mode for `kind` (the text is `text`) and returns the kind
    /// the lexeme gets.
    fn follow(&mut self, kind: K, text: &str) -> K {
        if matches!(kind, K::WHITESPACE | K::COMMENT) {
            return kind;
        }
        let word = |w: &str| text.eq_ignore_ascii_case(w);
        let was_in = std::mem::take(&mut self.after_in);
        self.seen += 1;
        let (mode, cmd) = (self.frame.mode, self.frame.cmd);
        let mut kind = kind;
        match kind {
            K::PIPE => self.set(START_COMMAND),
            // The text's own parentheses are text; the first `)` that closes
            // none of them closes the subquery or the branch.
            K::L_PAREN if mode == Mode::UnknownNested => {
                kind = K::UNKNOWN_WORD;
                self.frame.parens = self.frame.parens.saturating_add(1);
            }
            K::R_PAREN if mode == Mode::UnknownNested && self.frame.parens > 0 => {
                kind = K::UNKNOWN_WORD;
                self.frame.parens -= 1;
            }
            K::SEMI if self.stack.is_empty() => self.set(START_QUERY),
            K::L_PAREN => self.open(was_in),
            K::R_PAREN => {
                if let Some(frame) = self.stack.pop() {
                    self.set(frame);
                }
            }
            // `text_token` reads a command word only in a start mode.
            K::COMMAND_WORD => {
                match mode_of(
                    &text.to_ascii_lowercase(),
                    mode == Mode::StartQuery,
                    self.stack.is_empty(),
                ) {
                    Some(frame) => {
                        kind = K::WORD;
                        self.set(frame);
                    }
                    None => self.set(Frame {
                        mode: if self.stack.is_empty() {
                            Mode::Unknown
                        } else {
                            Mode::UnknownNested
                        },
                        cmd: Cmd::Other,
                        parens: 0,
                    }),
                }
            }
            // After its mode and the colon a policy may have either name: `ENRICH _any:on`.
            K::POLICY_PART
                if self.seen > 1
                    && (word("on") || word("with"))
                    && !crate::cut(self.source, 0, self.pos - text.len()).ends_with(':') =>
            {
                kind = K::WORD;
                self.set(Frame {
                    mode: Mode::Names,
                    cmd,
                    parens: 0,
                });
            }
            K::SOURCE_TEXT if cmd == Cmd::Join && word("on") => {
                kind = K::WORD;
                self.set(Frame {
                    mode: Mode::Expr,
                    cmd: Cmd::Other,
                    parens: 0,
                });
            }
            K::WORD => match mode {
                Mode::JoinKw => {
                    let join = word("join");
                    self.set(Frame {
                        mode: if join { Mode::Source } else { Mode::Expr },
                        cmd: if join { Cmd::Join } else { Cmd::Other },
                        parens: 0,
                    });
                }
                Mode::Expr if cmd == Cmd::FillNull && word("on") => {
                    // At the command's own level: in a subquery too (#3604), not
                    // inside its operands' parentheses.
                    if self.frame.parens == 0 {
                        self.set(Frame {
                            mode: Mode::Names,
                            cmd,
                            parens: 0,
                        });
                    }
                }
                Mode::Expr => self.after_in = word("in"),
                _ => {}
            },
            _ => {}
        }
        kind
    }

    fn set(&mut self, frame: Frame) {
        self.frame = frame;
        self.seen = 0;
    }

    /// `(`: a subquery (in a source list, after `IN`, or at a `FORK` or
    /// `EXPLAIN`) starts a command; any other parenthesis keeps the mode.
    fn open(&mut self, after_in: bool) {
        let query = match (self.frame.mode, self.frame.cmd) {
            (Mode::Source, _) | (_, Cmd::Explain) => true,
            (_, Cmd::Fork) => {
                self.stack.push(self.frame);
                self.set(START_COMMAND);
                return;
            }
            (Mode::Expr, _) if after_in => {
                let rest = crate::cut(self.source, self.pos, self.source.len()).trim_start();
                let word = rest
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or_default();
                ["from", "ts", "row"]
                    .iter()
                    .any(|w| word.eq_ignore_ascii_case(w))
            }
            _ => false,
        };
        self.stack.push(self.frame);
        if query {
            self.set(START_QUERY);
        } else {
            self.frame.parens = self.frame.parens.saturating_add(1);
        }
    }
}

/// The modes at the start of `source`. Trusted, with `mode` and `follow`:
/// the modes are outside the proof, which claims nothing of them
/// (docs/internal/proofs.md).
#[verus_verify(external_body)]
fn new_modes(source: &str) -> Modes<'_> {
    Modes {
        source,
        pos: 0,
        frame: START_QUERY,
        stack: Vec::new(),
        seen: 0,
        after_in: false,
    }
}

/// The mode the next token is read in.
#[verus_verify(external_body)]
fn mode(modes: &Modes<'_>) -> Mode {
    modes.frame.mode
}

/// Moves the modes past the token `pos..end` and returns the kind the lexeme
/// gets.
#[verus_verify(external_body)]
fn follow(modes: &mut Modes<'_>, kind: K, pos: usize, end: usize) -> K {
    let text = crate::cut(modes.source, pos, end);
    modes.pos = end;
    modes.follow(kind, text)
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

/// `elastic_white_at`, read.
#[verus_spec(r => ensures r == elastic_white_at(b@, i as int))]
fn is_white_space_at(b: &[u8], i: usize) -> bool {
    i < b.len() && (b[i] == 0x20 || b[i] == 0x09 || b[i] == 0x0A || b[i] == 0x0D)
}

/// Whether `c` is one of the bytes of `set`.
#[verus_spec(r => ensures r == set@.contains(c))]
fn in_set(set: &[u8], c: u8) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] set@[k] != c,
        decreases set.len() - i,
    ))]
    while i < set.len() {
        if set[i] == c {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the character at char boundary `i` of `b` belongs to an index
/// pattern: not white space, and none of ``:"=|,[]/()``.
#[verus_spec(r => ensures r == source_plain_at(b@, i as int))]
fn plain_at(b: &[u8], i: usize) -> bool {
    i < b.len()
        && !matches!(
            b[i],
            b':' | b'"' | b'=' | b'|' | b',' | b'[' | b']' | b'/' | b'(' | b')'
        )
        && !is_white_space_at(b, i)
}

/// The lexemes of `source`: they tile it, trivia included. The bytes its
/// scans read are counted in `reads`, at most 413 for each byte of the
/// source (`lemma_reads_total`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        tiled(r@, source.spec_bytes()),
        final(reads)@ <= old(reads)@ + 413 * source.spec_bytes().len(),
)]
fn lex_reading(source: &str) -> Vec<Lexeme> {
    let n = text_len(source);
    let mut modes = new_modes(source);
    let mut scans = Scans::new(source);
    let mut out: Vec<Lexeme> = Vec::new();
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
            work_ok(scans, n as int, pos as int),
            out@.len() == spans.len(),
            forall|k: int| 0 <= k < spans.len() ==> lexeme_span(#[trigger] out@[k]) == spans[k],
            tiles(spans, source.spec_bytes(), pos as int),
        decreases n - pos,
    ))]
    while pos < n {
        let (kind, len) = token(source, pos, mode(&modes), &mut scans);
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
        lemma_reads_total(scans, source.spec_bytes(), n as int);
        *reads = Ghost(reads@ + total_reads(scans));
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

/// The end of the first `*/` at or after `from`. It reads at most one byte
/// per offset it looks at, so at most `e` for `Some(e)` and the length of
/// `bytes` for `None` (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        from <= bytes@.len(),
    ensures
        match r {
            Some(e) => from + 2 <= e <= bytes@.len() && closes_at(bytes@, e - 2) && forall|j: int|
                from <= j < e - 2 ==> !#[trigger] closes_at(bytes@, j),
            None => forall|j: int| from <= j ==> !#[trigger] closes_at(bytes@, j),
        },
        final(reads)@ <= old(reads)@ + match r {
            Some(e) => e as int,
            None => bytes@.len() as int,
        },
)]
fn first_close(bytes: &[u8], from: usize) -> Option<usize> {
    let len = bytes.len();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            from <= i <= len,
            forall|j: int| from <= j < i ==> !#[trigger] closes_at(bytes@, j),
            reads@ <= old(reads)@ + i,
        decreases bytes@.len() - i,
    ))]
    while i < len && len - i >= 2 {
        proof! { *reads = Ghost(reads@ + 1); }
        if bytes[i] == b'*' && bytes[i + 1] == b'/' {
            return Some(i + 2);
        }
        i += 1;
    }
    None
}

/// A nested block comment at the start of `rest` (which begins `/*`), as
/// the old C scanner read it: the length of the comment, or `None` when it
/// is never closed (the `/` is then an operator). The scanner kept every
/// reading of the text Elasticsearch's lexer could take (a depth, and half
/// of a two-character delimiter seen), in the order of its preference
/// (close, then open a nested comment, then plain text); the first reading
/// to close the outermost comment records its end, drops the readings of
/// lower preference, and the higher ones may still find a longer comment.
///
/// The second value says whether the end is Elasticsearch's: `false` when
/// the budget ran out, the cap dropped a reading, or a reading's depth
/// reached `u16::MAX`.
///
/// Proved (#2667): `Some(e)` ends on a `*/` after the opener, and `None`
/// means no `*/` follows it at all; when the second value is `true`, the end
/// is `opentide_spec::comment_end`'s, ANTLR's reading with no bound on the depth, the
/// readings or the work; each byte costs the budget one unit per reading (at
/// most [`MAX_READINGS`]), the budget never grows, and the work (a reading
/// stepped over a byte) is at most the budget spent (`comment_scan`).
///
/// It also counts the bytes it reads (`reads`), one per byte its readings
/// stepped over and one per offset `first_close` looked at: at most the
/// budget it spent and the end it returns (the length of `rest` when it
/// finds none), and at most twice the length of `rest`.
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        rest@.len() >= 2,
    ensures
        match r.0 {
            Some(e) => 4 <= e <= rest@.len() && closes_at(rest@, e - 2),
            None => forall|j: int| 2 <= j ==> !#[trigger] closes_at(rest@, j),
        },
        r.1 ==> comment_end(rest@, 0) == ends(r.0),
        *final(budget) <= *old(budget),
        final(reads)@ <= old(reads)@ + (*old(budget) - *final(budget)) + match r.0 {
            Some(e) => e as int,
            None => rest@.len() as int,
        },
        final(reads)@ <= old(reads)@ + 2 * rest@.len(),
)]
fn block_comment(rest: &[u8], budget: &mut usize) -> (Option<usize>, bool) {
    proof_decl! { let tracked mut steps: Ghost<nat> = Ghost(0); }
    proof_with! { Tracked(&mut steps), Tracked(reads) }
    comment_scan(rest, budget)
}

/// [`block_comment`] with its work counted in `steps`: one per reading
/// stepped over one byte. Each step spends a unit of the budget, so the steps
/// taken are at most the budget spent (#2667): a call never works past the
/// budget it is given. A byte read is at least one step (a reading is always
/// left while the scan goes on).
#[expect(
    clippy::too_many_lines,
    reason = "the loop invariants and the steps between its lines are the proof (#2667)"
)]
#[verus_spec(r =>
    with
        Tracked(steps): Tracked<&mut Ghost<nat>>,
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        rest@.len() >= 2,
    ensures
        match r.0 {
            Some(e) => 4 <= e <= rest@.len() && closes_at(rest@, e - 2),
            None => forall|j: int| 2 <= j ==> !#[trigger] closes_at(rest@, j),
        },
        r.1 ==> comment_end(rest@, 0) == ends(r.0),
        final(steps)@ + *final(budget) <= old(steps)@ + *old(budget),
        final(reads)@ <= old(reads)@ + (*old(budget) - *final(budget)) + match r.0 {
            Some(e) => e as int,
            None => rest@.len() as int,
        },
        final(reads)@ <= old(reads)@ + 2 * rest@.len(),
)]
fn comment_scan(rest: &[u8], budget: &mut usize) -> (Option<usize>, bool) {
    // The budget spent: one unit per reading per byte.
    proof_decl! { let ghost mut spent: nat = 0; }
    let mut readings: Vec<(u16, Half)> = Vec::new();
    readings.push((1u16, Half::None));
    let mut next: Vec<(u16, Half)> = Vec::with_capacity(MAX_READINGS);
    let mut end: Option<usize> = None;
    // No reading dropped, and none past `u16::MAX` deep.
    let mut exact = true;
    let len = rest.len();
    let mut i = 2;
    proof! {
        assert(spec_readings(readings@) =~= seq![(1int, 0u8)]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == rest@.len(),
            2 <= i <= rest@.len(),
            readings@.len() <= MAX_READINGS,
            spent + *budget == *old(budget),
            steps@ <= old(steps)@ + spent,
            // One byte read per iteration, each of which spends a unit at least.
            reads@ <= old(reads)@ + spent,
            reads@ <= old(reads)@ + (i - 2),
            exact ==> comment_end(rest@, 0) == comment_run(
                rest@,
                i as int,
                spec_readings(readings@),
                ends(end),
            ),
            forall|k: int|
                0 <= k < readings@.len() ==> 1 <= (#[trigger] readings@[k]).0 && (readings@[k].1
                    == Half::Star ==> i >= 3 && rest@[i - 1] == 42u8),
            match end {
                Some(e) => 4 <= e <= rest@.len() && closes_at(rest@, e - 2),
                None => true,
            },
        decreases rest@.len() - i,
    ))]
    while i < len && !readings.is_empty() {
        let c = rest[i];
        // The scanner reads on to the end of the text after a close, for a
        // longer comment: `/*` repeated would read quadratically. Past the
        // budget (a multiple of the source) the first close is the end.
        if *budget < readings.len() {
            if let Some(e) = end {
                return (Some(e), false);
            }
            proof_with! { Tracked(reads) }
            let close = first_close(rest, 2);
            return (close, false);
        }
        proof! { *reads = Ghost(reads@ + 1); }
        *budget -= readings.len();
        proof! {
            spent = spent + readings@.len();
        }
        next.clear();
        let mut closed = false;
        let mut k = 0;
        proof_decl! { let ghost end_before = end; }
        proof_decl! { let ghost base = steps@; }
        proof! {
            assert(spec_readings(next@) =~= Seq::<CommentReading>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= k <= readings@.len(),
                readings@.len() <= MAX_READINGS,
                spent + *budget == *old(budget),
                base + readings@.len() <= old(steps)@ + spent,
                // One step per reading stepped over this byte.
                steps@ <= base + k + if closed {
                    1int
                } else {
                    0int
                },
                closed ==> k < readings@.len(),
                !closed ==> end == end_before,
                exact ==> comment_end(rest@, 0) == comment_run(
                    rest@,
                    i as int,
                    spec_readings(readings@),
                    ends(end_before),
                ),
                // ANTLR's reading of this byte, up to reading `k`.
                exact && !closed ==> comment_step(spec_readings(readings@), c, 0, Seq::empty())
                    == comment_step(spec_readings(readings@), c, k as int, spec_readings(next@)),
                exact && closed ==> comment_step(spec_readings(readings@), c, 0, Seq::empty()) == (
                    spec_readings(next@),
                    true,
                ) && end == Some((i + 1) as usize),
                len == rest@.len(),
                2 <= i < rest@.len(),
                c == rest@[i as int],
                next@.len() <= MAX_READINGS,
                forall|m: int|
                    0 <= m < readings@.len() ==> 1 <= (#[trigger] readings@[m]).0 && (readings@[m].1
                        == Half::Star ==> i >= 3 && rest@[i - 1] == 42u8),
                forall|m: int|
                    0 <= m < next@.len() ==> 1 <= (#[trigger] next@[m]).0 && (next@[m].1
                        == Half::Star ==> c == 42u8),
                match end {
                    Some(e) => 4 <= e <= rest@.len() && closes_at(rest@, e - 2),
                    None => true,
                },
            decreases
                    readings@.len() - k + if closed {
                        0int
                    } else {
                        1int
                    },
        ))]
        while !closed && k < readings.len() {
            proof! { *steps = Ghost(steps@ + 1); }
            let (depth, half) = readings[k];
            proof_decl! { let ghost was = next@; }
            proof! {
                assert(spec_readings(readings@)[k as int] == reading(readings@[k as int]));
            }
            match half {
                Half::Star => {
                    if c == b'/' {
                        if depth == 1 {
                            end = Some(i + 1);
                            closed = true;
                        } else {
                            exact = push(&mut next, (depth - 1, Half::None)) && exact;
                            proof! {
                                lemma_push_reading(was, ((depth - 1) as u16, Half::None));
                            };
                        }
                    }
                }
                Half::Slash => {
                    if c == b'*' {
                        if depth < u16::MAX {
                            exact = push(&mut next, (depth + 1, Half::None)) && exact;
                            proof! {
                                lemma_push_reading(was, ((depth + 1) as u16, Half::None));
                            };
                        } else {
                            exact = false;
                        }
                    }
                }
                Half::None => {
                    if c == b'*' {
                        exact = push(&mut next, (depth, Half::Star)) && exact;
                        proof! {
                            lemma_push_reading(was, (depth, Half::Star));
                        };
                    } else if c == b'/' {
                        exact = push(&mut next, (depth, Half::Slash)) && exact;
                        proof! {
                            lemma_push_reading(was, (depth, Half::Slash));
                        };
                    }
                    proof_decl! { let ghost before = next@; }
                    exact = push(&mut next, (depth, Half::None)) && exact;
                    proof! {
                        lemma_push_reading(before, (depth, Half::None));
                    };
                }
            }
            if !closed {
                k += 1;
            }
        }
        proof! {
            if exact {
                let (stepped, shut) = comment_step(spec_readings(readings@), c, 0, Seq::empty());
                assert(stepped == spec_readings(next@) && shut == closed);
                assert(comment_run(rest@, i as int, spec_readings(readings@), ends(end_before))
                    == comment_run(rest@, i + 1, spec_readings(next@), ends(end)));
            }
        }
        std::mem::swap(&mut readings, &mut next);
        i += 1;
    }
    // The outermost plain reading lives until the first `*/` closes it, so
    // with every reading kept no close means no `*/`. From 32 nested openers
    // on, the cap dropped that reading, the lowest in preference, and the
    // comment never closed (#2590): it closes at the first `*/`, as past the
    // budget, and the end is no longer ANTLR's.
    match end {
        Some(e) => (Some(e), exact),
        None => {
            proof_with! { Tracked(reads) }
            let first = first_close(rest, 2);
            (first, exact && first.is_none())
        }
    }
}

/// What the memo of the triple-quoted scans says of the source: from each
/// `"""` in `lo..hi` the scan finds no close (`triple_fails`), `hi` being the
/// end of the line a failed scan read. The ghosts count the bytes the scans
/// read (`reads`), where the reading has got to (`front`), and `gate`, a byte
/// that is no quote just before `front`: where the last scan stopped reading.
#[verus_verify]
#[derive(Clone, Copy)]
struct Triple {
    lo: usize,
    hi: usize,
    #[cfg(verus_keep_ghost_body)]
    reads: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    front: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    gate: Ghost<int>,
}

#[verus_verify]
impl Triple {
    /// The memo that says nothing.
    #[verus_spec(r =>
        ensures
            forall|b: Seq<u8>, last: int| 0 <= last ==> #[trigger] triple_ok(r, b, last),
    )]
    fn new() -> Self {
        proof_with! { reads: Ghost(0), front: Ghost(0), gate: Ghost(0) }
        let r = Triple { lo: 0, hi: 0 };
        proof! {
            assert forall|b: Seq<u8>, last: int| 0 <= last implies #[trigger] triple_ok(
                r,
                b,
                last,
            ) by {
                reveal(triple_fails);
            }
        }
        r
    }
}

/// The triple-quoted scan at the `"""` at `start` of `s`, unless its memo
/// skips it: the index after its closing quotes, or none, and the bytes it
/// read. A scan that fails records the line it read (`triple_fails`), so a
/// later `"""` on it is not scanned again; the memo stays true for every
/// later token end.
#[verus_spec(r =>
    with
        Tracked(last): Tracked<Ghost<int>>
    requires
        triple_ok(*old(triple), s.spec_bytes(), last@),
        last@ <= start,
        triple_at(s.spec_bytes(), start as int),
    ensures
        opt(r.0) == triple_ref(s.spec_bytes(), start + 3),
        r.0 matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ) && triple_ok(*final(triple), s.spec_bytes(), e as int),
        r.0 is None ==> forall|l: int|
            l >= last@ && l >= start + 1 ==> #[trigger] triple_ok(
                *final(triple),
                s.spec_bytes(),
                l,
            ),
        r.1 == if old(triple).lo <= start < old(triple).hi {
            0
        } else {
            triple_read(s.spec_bytes(), start as int)
        },
        final(triple).reads@ == old(triple).reads@ + r.1,
)]
fn triple_scan(s: &str, start: usize, triple: &mut Triple) -> (Option<usize>, usize) {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost bs = b@; }
    proof! {
        reveal(triple_fails);
    }
    if triple.lo <= start && start < triple.hi {
        proof! {
            assert forall|l: int| l >= last@ && l >= start + 1 implies #[trigger] triple_ok(
                *triple,
                bs,
                l,
            ) by {
                lemma_triple_ok_last(*triple, bs, last@, l);
            }
        }
        return (None, 0);
    }
    proof! {
        triple_not_skipped(*triple, bs, start as int, last@);
    }
    match triple_body(b, start + 3) {
        Ok(end) => {
            proof! {
                encode_utf8_valid_utf8(s@);
                lemma_ascii_char(bs, end as int - 1);
            }
            let stop = if end < len && b[end] != b'"' {
                end + 1
            } else {
                end
            };
            proof! { triple.reads = Ghost(triple.reads@ + (stop - start)); }
            proof! { triple.front = Ghost(stop as int); }
            proof! { triple.gate = Ghost(end as int); }
            (Some(end), stop - start)
        }
        Err(line) => {
            proof! {
                lemma_line_stop(bs, start + 3);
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
            let stop = if line < len { line + 1 } else { line };
            proof! { triple.reads = Ghost(triple.reads@ + (stop - start)); }
            proof! { triple.front = Ghost(stop as int); }
            proof! { triple.gate = Ghost(line as int); }
            triple.lo = start;
            triple.hi = line;
            (None, stop - start)
        }
    }
}

/// The scan of the string at the `"` at `start` of `s`: the index after its
/// closing quote, or none. It is `string_ref` whatever the memos say of the
/// source, and the memos stay true: the `"""` string first, through its own
/// memo (`Triple`), which records the line a failed scan read; then the
/// double-quoted reading, the toolkit's (`opentide_parse::quote_end` under
/// [`RULE`], #2918), whose memo records where a reading failed. A `"""`
/// string moves the double-quoted memo on past it (`Skip::pass`). The
/// triple-quoted scans' reads never pass their `front`; the double-quoted
/// readings are paid with two bytes a scan and what they move their memo's
/// front (`calls`: the readings made, never more than where the last one's
/// token ended). The driver calls it at increasing starts (`last() <= start`,
/// which `token` proves, as it does the reads' bound). The end is after a `"`,
/// which is ASCII, so a char boundary.
#[verus_spec(r =>
    with
        Tracked(calls): Tracked<&mut Ghost<int>>
    requires
        old(memo).wf(s.spec_bytes(), RULE),
        triple_ok(*old(triple), s.spec_bytes(), old(memo).last()),
        start < s.spec_bytes().len(),
        s.spec_bytes()[start as int] == 0x22u8,
        old(memo).last() <= start,
        0 <= old(calls)@ <= old(memo).last(),
        old(memo).work().reads <= 2 * old(calls)@ + old(memo).work().front,
    ensures
        final(memo).wf(s.spec_bytes(), RULE),
        triple_ok(*final(triple), s.spec_bytes(), final(memo).last()),
        opt(r) == match string_ref(s.spec_bytes(), start as int) {
            Ok(e) => Some(e),
            Err(_) => None,
        },
        r matches Some(e) ==> start < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(memo).last() == match r {
            Some(e) => e as int,
            None => start as int + 1,
        },
        final(triple).reads@ == old(triple).reads@ + tq_read(
            *old(triple),
            s.spec_bytes(),
            start as int,
        ),
        0 <= final(calls)@ <= final(memo).last(),
        final(memo).work().reads <= 2 * final(calls)@ + final(memo).work().front,
)]
fn string_at(s: &str, start: usize, memo: &mut Skip, triple: &mut Triple) -> Option<usize> {
    let b = s.as_bytes();
    let len = b.len();
    proof_decl! { let ghost bs = b@; }
    proof_decl! { let ghost last0 = memo.last(); }
    proof! {
        lemma_rule();
        lemma_esql_kernel(bs, start as int + 1);
        memo.lemma_wf(bs, RULE);
    }
    if len - start > 2 && b[start + 1] == b'"' && b[start + 2] == b'"' {
        proof_with! { Tracked(Ghost(memo.last())) }
        let (found, _) = triple_scan(s, start, triple);
        if let Some(end) = found {
            proof_with! { Ghost(end as int) }
            memo.pass();
            return Some(end);
        }
    }
    proof_decl! { let ghost tri = *triple; }
    let r = quote_end(s, start, RULE, memo);
    proof! { *calls = Ghost(calls@ + 1); }
    proof! {
        if triple_ok(tri, bs, last0) {
            lemma_triple_ok_last(tri, bs, last0, memo.last());
        } else {
            // A triple-quoted scan ran and found none: the memo holds past `start`.
            assert(memo.last() >= start + 1);
            assert(triple_ok(tri, bs, memo.last()));
        }
    }
    r
}

/// The expression token at `pos` of `s`, logos's longest match (`Tok`): its
/// kind, whether it is a word or a `*` (a name pattern goes on after one),
/// whether it is a `*`, and its length. Trusted: logos is outside the proof;
/// every token `Tok` matches is non-empty ASCII text (docs/internal/proofs.md).
///
/// Trusted too: logos reads at most four bytes past the token it returns,
/// where a longer match failed and it fell back (`1e+x` reads `1`, `e`, `+`
/// and `x` and returns `1`; the longest such overrun in `Tok`'s regexes is
/// two bytes and the byte that ends it, the number regex's `1e+x`: three in
/// all, and four is deliberate slack), and at most four for a character
/// no token starts with (`reads`).
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    ensures
        old(reads)@ <= final(reads)@,
        r matches Some(t) ==> 0 < t.3 && pos + t.3 <= s.spec_bytes().len() && forall|j: int|
            pos <= j < pos + t.3 ==> #[trigger] s.spec_bytes()[j] < 0x80u8,
        final(reads)@ <= old(reads)@ + match r {
            Some(t) => t.3 as int + 4,
            None => 4,
        },
)]
fn tok_at(s: &str, pos: usize) -> Option<(K, bool, bool, usize)> {
    let mut lexer = Tok::lexer(s.get(pos..).unwrap_or(""));
    match lexer.next() {
        Some(Ok(tok)) => Some((
            tok.kind(),
            matches!(tok, Tok::Word | Tok::Star),
            tok == Tok::Star,
            lexer.span().end,
        )),
        _ => None,
    }
}

/// Where the text from `pos` that a scan takes ends: every character but an
/// ASCII byte of `stop` and, when `ws`, white space, each taken whole. The
/// end is a char boundary. It reads at most four bytes per character taken,
/// and four more where it stops (`reads`).
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        end == text_ref(s.spec_bytes(), pos as int, stop@, ws),
        old(reads)@ <= final(reads)@,
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        final(reads)@ <= old(reads)@ + 4 * (end - pos) + 4,
)]
fn take_text(s: &str, pos: usize, stop: &[u8], ws: bool) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            text_ref(b@, i as int, stop@, ws) == text_ref(b@, pos as int, stop@, ws),
            old(reads)@ <= reads@,
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
        invariant_except_break
            old(reads)@ <= reads@,
            reads@ <= old(reads)@ + 4 * (i - pos),
        ensures
            i == text_ref(b@, pos as int, stop@, ws),
            old(reads)@ <= reads@,
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            reads@ <= old(reads)@ + 4 * (i - pos) + 4,
        decreases n - i,
    ))]
    while i < n {
        proof! { *reads = Ghost(reads@ + 4); }
        let byte = b[i];
        if (byte < 0x80 && in_set(stop, byte)) || (ws && is_white_space_at(b, i)) {
            break;
        }
        proof! {
            lemma_step(s, i as int);
        }
        i += lead_width_of(byte);
    }
    i
}

/// Where the white space from `pos` ends: every white-space character, each
/// taken whole. The end is a char boundary. It reads at most three bytes per
/// character taken, and three more where it stops (`reads`).
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        end == spaces_ref(s.spec_bytes(), pos as int),
        old(reads)@ <= final(reads)@,
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        final(reads)@ <= old(reads)@ + 3 * (end - pos) + 3,
)]
fn take_spaces(s: &str, pos: usize) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spaces_ref(b@, i as int) == spaces_ref(b@, pos as int),
            old(reads)@ <= reads@,
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            reads@ <= old(reads)@ + 3 * (i - pos),
        decreases n - i,
    ))]
    while i < n && is_white_space_at(b, i) {
        proof! { *reads = Ghost(reads@ + 3); }
        proof! {
            lemma_step(s, i as int);
        }
        i += lead_width_of(b[i]);
    }
    proof! { *reads = Ghost(reads@ + 3); }
    i
}

/// Where the index pattern from `pos` ends (`source_text`): plain characters,
/// and a `/` that joins the character after it unless that is `*` or `/`. It
/// reads at most twelve bytes per step it takes, and twelve more where it
/// stops (`reads`).
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        end == source_ref(s.spec_bytes(), pos as int),
        old(reads)@ <= final(reads)@,
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        final(reads)@ <= old(reads)@ + 12 * (end - pos) + 12,
)]
// Inlined into the lexer's loop: PromQL's scan calls it too, and left as a call every source's
// text costs more instructions.
#[inline]
fn source_text_at(s: &str, pos: usize) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            source_ref(b@, i as int) == source_ref(b@, pos as int),
            old(reads)@ <= reads@,
            n == s.spec_bytes().len(),
            b@ == s.spec_bytes(),
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
        invariant_except_break
            old(reads)@ <= reads@,
            reads@ <= old(reads)@ + 12 * (i - pos),
        ensures
            i == source_ref(b@, pos as int),
            old(reads)@ <= reads@,
            pos <= i <= n,
            is_char_boundary(s.spec_bytes(), i as int),
            reads@ <= old(reads)@ + 12 * (i - pos) + 12,
        decreases n - i,
    ))]
    while i < n {
        proof! { *reads = Ghost(reads@ + 12); }
        if plain_at(b, i) {
            proof! {
                lemma_step(s, i as int);
            }
            i += lead_width_of(b[i]);
        } else if b[i] == b'/' && i + 1 < n && b[i + 1] != b'*' && b[i + 1] != b'/' {
            proof! {
                encode_utf8_valid_utf8(s@);
                lemma_ascii_char(s.spec_bytes(), i as int);
                lemma_step(s, i + 1);
            }
            i += 1 + lead_width_of(b[i + 1]);
        } else {
            break;
        }
    }
    i
}

/// The end of the quoted identifier at the backtick at `pos`
/// (`quoted_identifier`): one or more characters, a doubled backtick
/// standing for one; the longest reading wins, so a backtick that could
/// close it ends it.
///
/// `last` is one past the source's last backtick (`last_backtick`): from
/// there on the reading meets no backtick, so it can end nothing, and the
/// scan stops. Without it the reading would run on to the end of the text
/// after its last backtick, again at the backtick that ends it, and so on.
/// It reads at most two bytes per character it steps over, so at most
/// `2 * (end - pos) + 12` bytes, and 12 when it finds no end (`reads`).
#[expect(
    clippy::too_many_lines,
    reason = "one scan, with the proof of its end and of its reads"
)]
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        s.spec_bytes()[pos as int] == 0x60u8,
        last <= s.spec_bytes().len(),
        forall|k: int| last <= k < s.spec_bytes().len() ==> #[trigger] s.spec_bytes()[k] != 0x60u8,
        last > 0 ==> s.spec_bytes()[last - 1] == 0x60u8,
    ensures
        opt(r) == backquoted_ref(s.spec_bytes(), pos + 1, false, None),
        old(reads)@ <= final(reads)@,
        r matches Some(e) ==> pos < e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        final(reads)@ <= old(reads)@ + 2 * (match r {
            Some(e) => e - pos,
            None => 0,
        }) + 12,
)]
fn quoted_identifier_at(s: &str, pos: usize, last: usize) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof_decl! { let ghost bytes = s.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(s@);
        lemma_ascii_char(bytes, pos as int);
        // The backtick at `pos` is before `last`.
        assert(pos < last) by {
            if pos >= last {
                assert(bytes[pos as int] != 0x60u8);
            }
        }
        lemma_ascii_char(bytes, last as int - 1);
    }
    let mut i = pos + 1;
    let mut any = false;
    let mut stopped = false;
    let mut end: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            old(reads)@ <= reads@,
            n == bytes.len(),
            bytes == s.spec_bytes(),
            b@ == bytes,
            valid_utf8(bytes),
            last <= n,
            pos < last,
            bytes[last - 1] == 0x60u8,
            is_char_boundary(bytes, last - 1),
            forall|k: int| last <= k < n ==> #[trigger] bytes[k] != 0x60u8,
            pos < i <= last + 3,
            is_char_boundary(bytes, i as int),
            end matches Some(e) ==> pos < e <= n && is_char_boundary(bytes, e as int),
            !stopped ==> (end matches Some(e) ==> e < i && bytes[e as int] == 0x60u8 && (i <= e + 1
                || i < last)),
            !stopped && end is None && i > pos + 1 ==> forall|k: int|
                pos + 3 <= k < i ==> #[trigger] bytes[k] != 0x60u8,
            !stopped ==> (any == (i > pos + 1)),
            !stopped ==> backquoted_ref(bytes, pos + 1, false, None) == backquoted_ref(
                bytes,
                i as int,
                any,
                opt(end),
            ),
            stopped ==> backquoted_ref(bytes, pos + 1, false, None) == opt(end),
            !stopped ==> reads@ <= old(reads)@ + 2 * (i - pos - 1),
            stopped ==> reads@ <= old(reads)@ + 2 * (match end {
                Some(e) => e - pos,
                None => 0,
            }) + 2,
        decreases
                last - i + if stopped {
                    0int
                } else {
                    1int
                },
    ))]
    while !stopped && i < last {
        proof! { *reads = Ghost(reads@ + 2); }
        if b[i] == b'`' {
            proof! {
                lemma_ascii_char(bytes, i as int);
            }
            if any {
                end = Some(i + 1);
            }
            if i + 1 < n && b[i + 1] == b'`' {
                proof! {
                    lemma_ascii_char(bytes, (i + 1) as int);
                }
                i += 2;
            } else {
                stopped = true;
            }
        } else {
            proof! {
                lemma_step(s, i as int);
                // The character does not reach the last backtick.
                assert(i != last - 1);
                lemma_char_within(bytes, i as int, last as int - 1);
                // Nor holds a backtick: a backtick is a character of its own.
                assert forall|k: int| i < k < i + lead_width(bytes[i as int]) implies bytes[k]
                    != 0x60u8 by {
                    if k < n && bytes[k] == 0x60u8 {
                        lemma_ascii_char(bytes, k);
                        lemma_char_within(bytes, i as int, k);
                    }
                }
                if end is None {
                    assert forall|k: int|
                        pos + 3 <= k < i + lead_width(bytes[i as int]) implies bytes[k]
                        != 0x60u8 by {
                        if k < i {
                            assert(i > pos + 1);
                        }
                    }
                }
            }
            i += lead_width_of(b[i]);
        }
        any = true;
    }
    proof! {
        if !stopped {
            lemma_backquoted_rest(bytes, i as int, any, opt(end));
        }
    }
    end
}

/// What the scans remember between tokens: the string memos, whether a `/*`
/// found no close (the plain-text reading closes at any `*/` after it, so
/// none follows, and a later `/*` would not close either: without it, `/*`
/// repeated is read quadratically), what the readings of block comments may
/// still cost (reading steps), one past the source's last backtick, and, as
/// ghosts, the bytes the scans have read: `local`, an `opentide_spec::Work`, by every scan but the
/// strings' (their memos count their own, `Skip::reads` and `Triple::reads`)
/// and the block comments' (`block`, with `calls`, the scans started, and
/// `budget0`, the budget they started with).
#[verus_verify]
struct Scans {
    string_miss: Skip,
    /// The double-quoted readings `string_miss` has made (a ghost).
    #[cfg(verus_keep_ghost_body)]
    str_calls: Ghost<int>,
    triple_miss: Triple,
    no_block_close: bool,
    budget: usize,
    last_tick: usize,
    /// A `'…` of PromQL found no close: no later one closes either.
    no_single_close: bool,
    /// The bytes the scan that found none has read (a ghost).
    #[cfg(verus_keep_ghost_body)]
    single: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    local: Ghost<Work>,
    #[cfg(verus_keep_ghost_body)]
    block: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    calls: Ghost<int>,
    #[cfg(verus_keep_ghost_body)]
    budget0: Ghost<int>,
}

#[verus_verify]
impl Scans {
    /// The scans of `s`, which remember nothing yet, and the last backtick
    /// they stop short of.
    #[verus_spec(r =>
        ensures
            scans_ok(r, s.spec_bytes(), 0),
            work_ok(r, s.spec_bytes().len() as int, 0),
    )]
    fn new(s: &str) -> Self {
        let b = s.as_bytes();
        let len = b.len();
        let mut last = len;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                len == b@.len(),
                last <= len,
                forall|k: int| last <= k < len ==> #[trigger] b@[k] != 0x60u8,
            decreases last,
        ))]
        while last > 0 && b[last - 1] != b'`' {
            last -= 1;
        }
        let budget = if len > (usize::MAX - 200_000) / 16 {
            usize::MAX
        } else {
            len * 16 + 200_000
        };
        proof_with! { str_calls: Ghost(0), single: Ghost(0), local: Ghost(Work { reads: len as int, front: len as int }), block: Ghost(0), calls: Ghost(0), budget0: Ghost(budget as int) }
        let r = Scans {
            string_miss: Skip::new(),
            triple_miss: Triple::new(),
            no_block_close: false,
            budget,
            last_tick: last,
            no_single_close: false,
        };
        proof! {
            assert(r.string_miss.wf(b@, RULE));
            assert(forall|b2: Seq<u8>, l: int|
                0 <= l ==> #[trigger] triple_ok(r.triple_miss, b2, l));
        }
        r
    }
}

/// The block comment at `pos`, where `/*` starts and no earlier one found no
/// close: its length, or none when it never closes (then `no_block_close`).
/// The bytes it reads are those of `block_comment`, and the scans started and
/// the budget spent are counted for `work_ok`, which holds again at the end
/// of the comment (at `pos` when there is none).
#[verus_spec(r =>
    requires
        pos + 2 <= s.spec_bytes().len(),
        s.spec_bytes()[pos as int] == 0x2Fu8,
        s.spec_bytes()[pos as int + 1] == 0x2Au8,
        !old(scans).no_block_close,
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
        block_ok(*old(scans), s.spec_bytes().len() as int, pos as int),
    ensures
        r matches Some(len) ==> closes_at(s.spec_bytes(), pos + len - 2),
        r is None ==> forall|j: int| pos + 2 <= j ==> !#[trigger] closes_at(s.spec_bytes(), j),
        r matches Some(len) ==> 4 <= len <= s.spec_bytes().len() - pos && is_char_boundary(
            s.spec_bytes(),
            pos + len,
        ),
        scans_ok(*final(scans), s.spec_bytes(), pos as int),
        block_ok(
            *final(scans),
            s.spec_bytes().len() as int,
            pos + match r {
                Some(len) => len as int,
                None => 0int,
            },
        ),
        final(scans).local == old(scans).local,
)]
fn block_at(s: &str, pos: usize, scans: &mut Scans) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    // Past the budget, the first `*/`'s end, as the grammar reads it.
    let rest = slice_subrange(b, pos, n);
    proof_decl! { let ghost before = *scans; }
    proof_with! { Tracked(&mut scans.block) }
    let (found, _) = block_comment(rest, &mut scans.budget);
    proof! { scans.calls = Ghost(scans.calls@ + 1); }
    proof! {
        // The scan's bytes read, by the budget it spent and the end it found, and by `2 * rest`.
        assert(rest@.len() == n - pos);
        assert(scans.block@ <= before.block@ + 2 * (n - pos));
        assert(scans.block@ <= 2 * n * scans.calls@) by (nonlinear_arith)
            requires
                scans.block@ <= before.block@ + 2 * (n - pos),
                before.block@ <= 2 * n * before.calls@,
                scans.calls@ == before.calls@ + 1,
                pos <= n,
        ;
    }
    match found {
        Some(len) => {
            proof! {
                assert(b@[pos + len - 1] == rest@[len - 1]);
                lemma_ascii_char(b@, pos + len - 1);
            }
            Some(len)
        }
        None => {
            proof! {
                assert forall|j: int| pos + 2 <= j implies !#[trigger] closes_at(b@, j) by {
                    assert(!closes_at(rest@, j - pos));
                }
            }
            scans.no_block_close = true;
            None
        }
    }
}

/// The token at `pos` of `s` in `mode`: its kind and length. Every token is
/// at least one byte long and ends on a char boundary inside the source,
/// whatever the mode, the scans' memos stay true, and the scans read at most
/// forty-eight bytes per byte of the token besides what the memos count
/// (`work_ok`).
#[expect(clippy::collapsible_if, reason = "Verus does not take let chains")]
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        scans_ok(*old(scans), s.spec_bytes(), pos as int),
        work_ok(*old(scans), s.spec_bytes().len() as int, pos as int),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        scans_ok(*final(scans), s.spec_bytes(), pos + r.1),
        work_ok(*final(scans), s.spec_bytes().len() as int, pos + r.1),
)]
fn token(s: &str, pos: usize, mode: Mode, scans: &mut Scans) -> (K, usize) {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        encode_utf8_valid_utf8(s@);
        is_char_boundary_start_end_of_seq(s.spec_bytes());
    }
    proof_decl! { let ghost w0 = scans.local@; }
    proof_decl! { let tracked mut taken: Ghost<int> = Ghost(w0.reads); }
    proof_with! { Tracked(&mut taken) }
    let spaces = take_spaces(s, pos);
    proof! { scans.local = Ghost(Work { reads: taken@, front: w0.front }); }
    if spaces > pos {
        proof! {
            lemma_local_step(w0, scans.local@, pos as int, spaces as int, n as int);
        }
        return (K::WHITESPACE, spaces - pos);
    }
    // The four bytes the next four checks look at.

    proof! { scans.local = Ghost(Work { reads: scans.local@.reads + 4, front: w0.front }); }
    if n - pos >= 2 && b[pos] == b'/' && b[pos + 1] == b'/' {
        let mut i = pos + 2;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == s.spec_bytes().len(),
                b@ == s.spec_bytes(),
                pos + 2 <= i <= n,
            decreases n - i,
        ))]
        while i < n && b[i] != b'\r' && b[i] != b'\n' {
            i += 1;
        }
        proof! {
            if i < n {
                lemma_ascii_char(b@, i as int);
            }
        }
        proof! { scans.local = Ghost(Work { reads: scans.local@.reads + (i - pos) as int, front: w0.front }); }
        proof! {
            lemma_local_step(w0, scans.local@, pos as int, i as int, n as int);
        }
        return (K::COMMENT, i - pos);
    }
    if n - pos >= 2 && b[pos] == b'/' && b[pos + 1] == b'*' && !scans.no_block_close {
        if let Some(len) = block_at(s, pos, scans) {
            proof! {
                lemma_local_step(w0, scans.local@, pos as int, (pos + len) as int, n as int);
            }
            return (K::COMMENT, len);
        }
    }
    if b[pos] == b'"' {
        // The scan is `string_at`, proved; a string it finds ends where it says.
        proof_with! { Tracked(&mut scans.str_calls) }
        let end = string_at(s, pos, &mut scans.string_miss, &mut scans.triple_miss);
        if let Some(end) = end {
            proof! {
                lemma_local_step(w0, scans.local@, pos as int, end as int, n as int);
            }
            return (K::STRING_LIT, end - pos);
        }
    }
    proof! {
        // Past a failed string scan, whose memo's `last` is the next byte.
        assert(scans_ok(*scans, s.spec_bytes(), pos as int + 1));
    }
    let r = text_token(s, pos, mode, scans);
    proof! {
        lemma_local_step(w0, scans.local@, pos as int, (pos + r.1) as int, n as int);
    }
    r
}

/// The end of the `'…'` at the quote at `pos`: past the first quote after it that no backslash
/// takes. It reads each byte once, and the rest of the source when it never closes (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        s.spec_bytes()[pos as int] == 0x27u8,
    ensures
        opt(r) == single_ref(s.spec_bytes(), pos + 1),
        r matches Some(e) ==> pos + 2 <= e <= s.spec_bytes().len() && is_char_boundary(
            s.spec_bytes(),
            e as int,
        ),
        old(reads)@ <= final(reads)@ <= old(reads)@ + match r {
            Some(e) => e - pos,
            None => s.spec_bytes().len() - pos,
        },
)]
fn single_quoted_at(s: &str, pos: usize) -> Option<usize> {
    let b = s.as_bytes();
    let n = b.len();
    let mut i = pos + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == b@.len(),
            b@ == s.spec_bytes(),
            pos < i <= n,
            single_ref(b@, i as int) == single_ref(b@, pos + 1),
            old(reads)@ <= reads@ <= old(reads)@ + (i - pos),
        decreases n - i,
    ))]
    while i < n {
        proof! { *reads = Ghost(reads@ + 1); }
        if b[i] == b'\'' {
            proof! {
                encode_utf8_valid_utf8(s@);
                lemma_ascii_char(b@, i as int);
            }
            return Some(i + 1);
        }
        if b[i] == b'\\' {
            if n - i < 2 {
                return None;
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    None
}

/// Past the `[`, `]`, `=`, `,` and `:` at `pos`. It reads each once, and the byte after them.
#[verus_spec(end =>
    requires
        pos <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
)]
fn promql_marks_end(s: &str, pos: usize) -> usize {
    let b = s.as_bytes();
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    let mut end = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b@ == s.spec_bytes(),
            valid_utf8(b@),
            pos <= end <= b@.len(),
            is_char_boundary(b@, end as int),
        decreases b@.len() - end,
    ))]
    while end < b.len() && matches!(b[end], b'[' | b']' | b'=' | b',' | b':') {
        proof! {
            lemma_step(s, end as int);
        }
        end += 1;
    }
    end
}

/// Where the token of a PromQL query at `pos` ends, as Elasticsearch's lexer cuts it
/// (`PROMQL_MODE`): the longest of a `#` comment to the end of its line, a `'…'`, a quoted
/// identifier and a source's text, or one character. The `[`, `]`, `=`, `,` and `:` after it, each
/// a token of its own there, are taken with it, and a source's text after them: the grammar reads
/// any run of them alike. A `|`, a `(`, a `)` and a `"` are none
/// (`pos`): a quoted one is the string's, the name's or the comment's.
#[verus_spec(end =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        scans_ok(*old(scans), s.spec_bytes(), pos as int + 1),
    ensures
        pos <= end <= s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), end as int),
        scans_ok(*final(scans), s.spec_bytes(), pos as int + 1),
        same_but_single(*final(scans), *old(scans)),
        old(reads)@ <= final(reads)@,
        end == pos ==> final(reads)@ == old(reads)@,
        final(reads)@ <= old(reads)@ + 26 * (end - pos) + 15,
)]
// Out of line: only a PromQL query comes here, and every token goes through the lexer's loop.
#[inline(never)]
fn promql_text_at(s: &str, pos: usize, scans: &mut Scans) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    let first = b[pos];
    if first == b'|' || first == b'(' || first == b')' || first == b'"' {
        return pos;
    }
    if first == b'#' {
        let mut i = pos + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == s.spec_bytes().len(),
                b@ == s.spec_bytes(),
                pos < i <= n,
            decreases n - i,
        ))]
        while i < n && b[i] != b'\r' && b[i] != b'\n' {
            i += 1;
        }
        proof! {
            if i < n {
                lemma_ascii_char(b@, i as int);
            } else {
                is_char_boundary_start_end_of_seq(b@);
            }
            *reads = Ghost(reads@ + (i - pos) + 1);
        }
        // A `/` before the line break joins it, and the source's text is then the longer.
        proof_with! { Tracked(reads) }
        let text = source_text_at(s, pos);
        return if text > i { text } else { i };
    }
    proof_with! { Tracked(reads) }
    let mut end = source_text_at(s, pos);
    if first == b'`' {
        proof_with! { Tracked(reads) }
        let name = quoted_identifier_at(s, pos, scans.last_tick);
        match name {
            Some(e) if e > end => end = e,
            _ => {}
        }
    }
    if first == b'\'' && !scans.no_single_close {
        proof_decl! { let tracked mut read: Ghost<int> = Ghost(0); }
        proof_with! { Tracked(&mut read) }
        let quoted = single_quoted_at(s, pos);
        match quoted {
            Some(e) => {
                proof! { *reads = Ghost(reads@ + read@); }
                if e > end {
                    end = e;
                }
            }
            None => {
                proof! {
                    scans.single = Ghost(read@);
                    assert forall|k: int|
                        pos + 1 <= k < b@.len() && #[trigger] b@[k] == 0x27u8 implies single_ref(
                        b@,
                        k + 1,
                    ) is None by {
                        lemma_single_none(b@, pos + 1, k);
                    }
                }
                scans.no_single_close = true;
            }
        }
    }
    if end == pos {
        proof! {
            lemma_step(s, pos as int);
        }
        end = pos + lead_width_of(first);
    }
    let start = end;
    end = promql_marks_end(s, end);
    proof! { *reads = Ghost(reads@ + (end - start) + 1); }
    if end > start && end < n && !matches!(b[end], b'#' | b'\'' | b'`' | b'|' | b'(' | b')' | b'"')
    {
        proof_with! { Tracked(reads) }
        let text = source_text_at(s, end);
        end = promql_marks_end(s, text);
        proof! { *reads = Ghost(reads@ + (end - text) + 1); }
    }
    end
}

/// The token at `pos` of `s` in `mode` that is no white space, comment or
/// string: the mode's text, a quoted identifier or an expression token. It
/// reads at most 26 bytes per byte of the token and 15 more.
#[verus_spec(r =>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
        scans_ok(*old(scans), s.spec_bytes(), pos as int + 1),
        block_ok(*old(scans), s.spec_bytes().len() as int, pos as int),
    ensures
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        scans_ok(*final(scans), s.spec_bytes(), pos + r.1),
        block_ok(*final(scans), s.spec_bytes().len() as int, pos + r.1),
        old(scans).local@.reads <= final(scans).local@.reads,
        final(scans).local@.reads <= old(scans).local@.reads + 26 * r.1 + 15,
        final(scans).local@.front == old(scans).local@.front,
)]
fn text_token(s: &str, pos: usize, mode: Mode, scans: &mut Scans) -> (K, usize) {
    let b = s.as_bytes();
    proof_decl! { let ghost w0 = scans.local@; }
    proof_decl! { let tracked mut taken: Ghost<int> = Ghost(w0.reads); }
    let (text_kind, end) = match mode {
        Mode::StartQuery | Mode::StartCommand => {
            proof_with! { Tracked(&mut taken) }
            let end = take_text(s, pos, b"[]()/|\"", true);
            (K::COMMAND_WORD, end)
        }
        Mode::Source => {
            proof_with! { Tracked(&mut taken) }
            let end = source_text_at(s, pos);
            (K::SOURCE_TEXT, end)
        }
        Mode::Policy => {
            proof_with! { Tracked(&mut taken) }
            let end = take_text(s, pos, b" \t\r\n\\/?\"<>|,#:()", false);
            (K::POLICY_PART, end)
        }
        Mode::Unknown => {
            proof_with! { Tracked(&mut taken) }
            let end = take_text(s, pos, b"|\"", true);
            (K::UNKNOWN_WORD, end)
        }
        Mode::UnknownNested => {
            proof_with! { Tracked(&mut taken) }
            let end = take_text(s, pos, b"|()\"", true);
            (K::UNKNOWN_WORD, end)
        }
        Mode::Promql => {
            proof_with! { Tracked(&mut taken) }
            let end = promql_text_at(s, pos, scans);
            (K::PROMQL_WORD, end)
        }
        Mode::Expr | Mode::Names | Mode::JoinKw => (K::ERROR_TOKEN, pos),
    };
    if end > pos {
        proof! { scans.local = Ghost(Work { reads: taken@, front: w0.front }); }
        return (text_kind, end - pos);
    }
    if b[pos] == b'`' {
        proof_with! { Tracked(&mut taken) }
        let call_1 = quoted_identifier_at(s, pos, scans.last_tick);
        if let Some(end) = call_1 {
            proof! { scans.local = Ghost(Work { reads: taken@, front: w0.front }); }
            return (K::QUOTED_IDENT, end - pos);
        }
    }
    proof_with! { Tracked(&mut taken) }
    let r = expression_token(s, pos, matches!(mode, Mode::Names));
    proof! { scans.local = Ghost(Work { reads: taken@, front: w0.front }); }
    r
}

/// The expression token at `pos` of `s` (`tok_at`), or a character no token
/// takes; in a name pattern (`names`) a word or `*` goes on over letters,
/// digits, `_` and `*`, and `@*` or `_*` starts one. It reads at most twice the token's bytes and four
/// more (`reads`).
#[verus_spec(r =>
    with
        Tracked(reads): Tracked<&mut Ghost<int>>
    requires
        pos < s.spec_bytes().len(),
        is_char_boundary(s.spec_bytes(), pos as int),
    ensures
        old(reads)@ <= final(reads)@,
        0 < r.1 <= s.spec_bytes().len() - pos,
        is_char_boundary(s.spec_bytes(), pos + r.1),
        final(reads)@ <= old(reads)@ + 2 * r.1 + 4,
)]
fn expression_token(s: &str, pos: usize, names: bool) -> (K, usize) {
    let b = s.as_bytes();
    let n = b.len();
    proof! {
        encode_utf8_valid_utf8(s@);
    }
    // `@*` and `_*` start a name pattern, though neither `@` nor `_` alone is
    // a name (`UNQUOTED_ID_PATTERN` of Elasticsearch's lexer, #4951).
    let marked = names && n - pos >= 2 && (b[pos] == b'@' || b[pos] == b'_') && b[pos + 1] == b'*';
    let call_1 = if marked {
        Some((K::WORD, true, false, 2))
    } else {
        proof_with! { Tracked(reads) }
        tok_at(s, pos)
    };
    match call_1 {
        Some((kind, word_or_star, star, len)) => {
            proof! {
                lemma_ascii_char(b@, pos + len - 1);
            }
            let mut end = pos + len;
            if names && word_or_star {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        old(reads)@ <= reads@,
                        n == s.spec_bytes().len(),
                        b@ == s.spec_bytes(),
                        valid_utf8(b@),
                        pos < end <= n,
                        is_char_boundary(b@, end as int),
                        reads@ <= old(reads)@ + len + 4 + (end - pos - len),
                    decreases n - end,
                ))]
                while end < n
                    && (b[end] == b'_'
                        || b[end] == b'*'
                        || (b'0' <= b[end] && b[end] <= b'9')
                        || (b'a' <= b[end] && b[end] <= b'z')
                        || (b'A' <= b[end] && b[end] <= b'Z'))
                {
                    proof! {
                        lemma_ascii_char(b@, end as int);
                    }
                    proof! { *reads = Ghost(reads@ + 1); }
                    end += 1;
                }
            }
            let kind = if names && star { K::WORD } else { kind };
            (kind, end - pos)
        }
        None => {
            proof! {
                lemma_step(s, pos as int);
            }
            (K::ERROR_TOKEN, lead_width_of(b[pos]))
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `bytes` holds a `*/` at `j`.
pub open spec fn closes_at(bytes: Seq<u8>, j: int) -> bool {
    0 <= j && j + 1 < bytes.len() && bytes[j] == 42u8 && bytes[j + 1] == 47u8
}

/// A reading's phase as `comment_step` numbers it.
spec fn phase(half: Half) -> u8 {
    match half {
        Half::None => 0u8,
        Half::Star => 1u8,
        Half::Slash => 2u8,
    }
}

/// A reading as `comment_step` reads it.
spec fn reading(r: (u16, Half)) -> CommentReading {
    (r.0 as int, phase(r.1))
}

/// The readings as `comment_step` reads them.
spec fn spec_readings(rs: Seq<(u16, Half)>) -> Seq<CommentReading> {
    rs.map_values(|r: (u16, Half)| reading(r))
}

/// An end as `opentide_spec::comment_end` reads it.
spec fn ends(end: Option<usize>) -> Option<int> {
    match end {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// [`push`], when it keeps the reading, is `push_reading` of the readings.
proof fn lemma_push_reading(next: Seq<(u16, Half)>, r: (u16, Half))
    ensures
        next.len() < MAX_READINGS || next.contains(r) ==> spec_readings(
            if next.len() < MAX_READINGS && !next.contains(r) {
                next.push(r)
            } else {
                next
            },
        ) == push_reading(spec_readings(next), reading(r)),
{
    assert(spec_readings(next.push(r)) =~= spec_readings(next).push(reading(r)));
    if spec_readings(next).contains(reading(r)) {
        let w = choose|w: int|
            0 <= w < spec_readings(next).len() && spec_readings(next)[w] == reading(r);
        assert(reading(next[w]) == reading(r));
        assert(next[w] == r);
    }
    if next.contains(r) {
        let w = choose|w: int| 0 <= w < next.len() && next[w] == r;
        assert(spec_readings(next)[w] == reading(r));
    }
}

// The memo of the string scan and the scan it saves are proved with Verus
// (#2639, `.agents/skills/verus/SKILL.md`), over the source's bytes:
// `string_at` is the reference scan `string_ref` whatever its memos hold, and
// leaves them true (the double-quoted reading is the toolkit's
// `opentide_parse::quote_end`, #2918); every end it returns is after an ASCII quote,
// inside the source and on a char boundary. The driver holds one memo, starts
// it at `Skip::new()` and writes it through `string_at` alone, so it lexes as
// it would without the memo.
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

/// Where the double-quoted reading of a string from `i`, after its opening
/// quote, ends: `Ok` after the closing `"`, a backslash taking the byte after
/// it unless that is a line feed or the end; `Err` with the offset it failed
/// at: a line break, a backslash before a line feed or the end, or the end.
pub open spec fn dq_ref(b: Seq<u8>, i: int) -> Result<int, int>
    decreases b.len() - i,
{
    if i >= b.len() {
        Err(b.len() as int)
    } else if i < 0 {
        Err(i)
    } else if b[i] == 0x22u8 {
        Ok(i + 1)
    } else if b[i] == 0x5Cu8 && i + 1 < b.len() && b[i + 1] != 0x0Au8 {
        dq_ref(b, i + 2)
    } else if b[i] == 0x5Cu8 || line_break(b[i]) {
        Err(i)
    } else {
        dq_ref(b, i + 1)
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

/// Whether `"""` starts at `i`.
pub open spec fn triple_at(b: Seq<u8>, i: int) -> bool {
    0 <= i && i + 2 < b.len() && b[i] == 0x22u8 && b[i + 1] == 0x22u8 && b[i + 2] == 0x22u8
}

/// Where a triple-quoted string whose body starts at `i` ends, if it does:
/// at the first `"""` before a line break or the end, and up to two quotes
/// after it belong to the string.
pub open spec fn triple_ref(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i >= b.len() || i < 0 || line_break(b[i]) {
        None
    } else if triple_at(b, i) {
        Some(i + 3 + quote_run(b, i + 3, 2))
    } else {
        triple_ref(b, i + 1)
    }
}

/// The reference string scan at the `"` at `at`, without a memo: the
/// triple-quoted string when one starts and ends on the line, else the
/// double-quoted one. `Err` is the offset the double-quoted reading failed at.
pub open spec fn string_ref(b: Seq<u8>, at: int) -> Result<int, int> {
    if triple_at(b, at) && triple_ref(b, at + 3) is Some {
        Ok(triple_ref(b, at + 3)->Some_0)
    } else {
        dq_ref(b, at + 1)
    }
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
proof fn lemma_line_stop(b: Seq<u8>, i: int)
    requires
        0 <= i <= b.len(),
    ensures
        i <= line_stop(b, i) <= b.len(),
        line_stop(b, i) < b.len() ==> line_break(b[line_stop(b, i)]),
        forall|k: int| i <= k < line_stop(b, i) ==> !line_break(#[trigger] b[k]),
    decreases b.len() - i,
{
    if i < b.len() && !line_break(b[i]) {
        lemma_line_stop(b, i + 1);
    }
}

/// A triple-quoted scan that finds no close from `i` finds none from any `j`
/// between `i` and the end of its line: it read every `"""` there.
proof fn lemma_triple_none_from(b: Seq<u8>, i: int, j: int)
    requires
        0 <= i <= j <= line_stop(b, i),
        triple_ref(b, i) is None,
    ensures
        triple_ref(b, j) is None,
    decreases b.len() - i,
{
    if i < b.len() && !line_break(b[i]) && j > i {
        lemma_triple_none_from(b, i + 1, j);
    }
}

/// No triple-quoted scan from a `"""` in `lo..hi` closes.
#[verifier::opaque]
spec fn triple_fails(b: Seq<u8>, lo: int, hi: int) -> bool {
    forall|k: int| lo <= k < hi && #[trigger] triple_at(b, k) ==> triple_ref(b, k + 3) is None
}

/// What the memo says of the source is true, and its counts are in step, with
/// `last` the string memo's last token end: the bytes read are at most where
/// the reading has got to, which is inside the source and either no further
/// than `last`, or one past the `gate`, which no scan not skipped starts at or
/// before.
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

/// The bytes the triple-quoted scan from the `"""` at `start` reads, from
/// `start`: to its end and the byte after it when that is no quote (the
/// closing quotes are counted to five), or to its line break.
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

/// [`RULE`] is one the kernel scans by: a line break stops a string, and a
/// backslash cannot take a line feed.
proof fn lemma_rule()
    ensures
        RULE.wf(),
        forall|c: u8| #[trigger] RULE.stops@.contains(c) == line_break(c),
        forall|c: u8| #[trigger] RULE.unescaped@.contains(c) == (c == 0x0Au8),
{
    assert forall|c: u8| #[trigger] RULE.stops@.contains(c) == line_break(c) by {
        let i = c as u128;
        assert(i < 128 ==> (((0x2400u128 >> i) & 1u128 == 1u128) <==> (i == 10 || i == 13)))
            by (bit_vector);
    }
    assert forall|c: u8| #[trigger] RULE.unescaped@.contains(c) == (c == 0x0Au8) by {
        let i = c as u128;
        assert(i < 128 ==> (((0x400u128 >> i) & 1u128 == 1u128) <==> i == 10)) by (bit_vector);
    }
}

/// The kernel's scan under [`RULE`] is `dq_ref`, step for step.
proof fn lemma_esql_kernel(b: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        kernel_quoted_ref(b, RULE, i) == dq_ref(b, i),
    decreases b.len() - i,
{
    lemma_rule();
    if i < b.len() {
        if b[i] == 0x5Cu8 {
            if i + 1 < b.len() && b[i + 1] != 0x0Au8 {
                lemma_esql_kernel(b, i + 2);
            }
        } else if !line_break(b[i]) && b[i] != 0x22u8 {
            lemma_esql_kernel(b, i + 1);
        }
    }
}

/// The bytes the triple-quoted scan at the `"` at `start` reads: none when
/// its memo skips it or no `"""` starts there, else `triple_read`.
spec fn tq_read(t: Triple, b: Seq<u8>, start: int) -> int {
    if t.lo <= start < t.hi || !triple_at(b, start) {
        0
    } else {
        triple_read(b, start)
    }
}

// The driver is proved with Verus too (#2639). `token` is every scanner of
// the lexer, over the source's bytes: whatever mode the pipeline is in, the
// token it returns is at least one byte long and ends on a char boundary
// inside the source, and `lex`'s loop moves from token to token, so the
// lexemes tile the source. The modes (`Modes`, `follow`) pick which scanner
// reads and are outside the proof, which claims nothing of them. One call is
// trusted: logos's longest match of the expression tokens, each of which is
// ASCII text (`tok_at`).
/// White space is Elasticsearch's four characters and no more: `WS` and
/// `UNQUOTED_SOURCE_PART` in its `EsqlBaseLexer` name space, tab, line feed and
/// carriage return. A no-break space is an error, or part of an index's name
/// (#4808, `crates/testdata/oracles/esql/`).
pub open spec fn elastic_white_at(b: Seq<u8>, i: int) -> bool {
    0 <= i < b.len() && (b[i] == 0x20 || b[i] == 0x09 || b[i] == 0x0A || b[i] == 0x0D)
}

/// Whether the character at `i` belongs to an index pattern on its own: not
/// white space, and none of `:"=|,[]/()`.
pub open spec fn source_plain_at(b: Seq<u8>, i: int) -> bool {
    &&& 0 <= i < b.len()
    &&& !(b[i] == 0x3A || b[i] == 0x22 || b[i] == 0x3D || b[i] == 0x7C || b[i] == 0x2C || b[i]
        == 0x5B || b[i] == 0x5D || b[i] == 0x2F || b[i] == 0x28 || b[i] == 0x29)
    &&& !elastic_white_at(b, i)
}

/// Where the text from `i` ends: at the first ASCII byte of `stop`, at the
/// first white space when `ws`, or at the end.
pub open spec fn text_ref(b: Seq<u8>, i: int, stop: Seq<u8>, ws: bool) -> int
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if !(0 <= i < b.len()) || (b[i] < 0x80 && stop.contains(b[i])) || (ws && elastic_white_at(
        b,
        i,
    )) {
        i
    } else {
        text_ref(b, i + lead_width(b[i]), stop, ws)
    }
}

/// Where the white space from `i` ends.
pub open spec fn spaces_ref(b: Seq<u8>, i: int) -> int
    decreases b.len() - i,
{
    if elastic_white_at(b, i) {
        spaces_ref(b, i + lead_width(b[i]))
    } else {
        i
    }
}

/// Where the index pattern from `i` ends: plain characters, and a `/` with
/// the character after it, whatever it is but `*` and `/`, which start a comment.
pub open spec fn source_ref(b: Seq<u8>, i: int) -> int
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if source_plain_at(b, i) {
        source_ref(b, i + lead_width(b[i]))
    } else if 0 <= i < b.len() && b[i] == 0x2F && i + 1 < b.len() && b[i + 1] != 0x2A && b[i + 1]
        != 0x2F {
        source_ref(b, i + 1 + lead_width(b[i + 1]))
    } else {
        i
    }
}

/// The end of the longest quoted identifier read on from `i`, `end` the
/// longest so far and `any` whether it has a character yet: a backtick ends
/// one that has, and one written twice is a character.
pub open spec fn backquoted_ref(b: Seq<u8>, i: int, any: bool, end: Option<int>) -> Option<int>
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if !(0 <= i < b.len()) {
        end
    } else if b[i] == 0x60 {
        let end = if any {
            Some(i + 1)
        } else {
            end
        };
        if i + 1 < b.len() && b[i + 1] == 0x60 {
            backquoted_ref(b, i + 2, true, end)
        } else {
            end
        }
    } else {
        backquoted_ref(b, i + lead_width(b[i]), true, end)
    }
}

/// Past the last backtick, the reading finds no other end.
proof fn lemma_backquoted_rest(b: Seq<u8>, i: int, any: bool, end: Option<int>)
    requires
        0 <= i,
        forall|k: int| i <= k < b.len() ==> #[trigger] b[k] != 0x60u8,
    ensures
        backquoted_ref(b, i, any, end) == end,
    decreases
            if i < b.len() {
                b.len() - i
            } else {
                0
            },
{
    if i < b.len() {
        lemma_backquoted_rest(b, i + lead_width(b[i]), true, end);
    }
}

// The modes, opaque: `token` reads their mode, `follow` moves them on.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExModes<'s>(Modes<'s>);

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

/// The scans' memos are true of the source, and the next token starts at or
/// after the last string scan's end (`pos`).
spec fn scans_ok(m: Scans, b: Seq<u8>, pos: int) -> bool {
    &&& m.string_miss.wf(b, RULE)
    &&& triple_ok(m.triple_miss, b, m.string_miss.last())
    &&& m.string_miss.last() <= pos
    &&& 0 <= m.str_calls@ <= m.string_miss.last()
    &&& m.string_miss.work().reads <= 2 * m.str_calls@ + m.string_miss.work().front
    &&& m.last_tick <= b.len()
    &&& forall|k: int| m.last_tick <= k < b.len() ==> #[trigger] b[k] != 0x60u8
    &&& m.last_tick > 0 ==> b[m.last_tick - 1] == 0x60u8
    &&& m.no_single_close ==> forall|k: int|
        pos <= k < b.len() && #[trigger] b[k] == 0x27u8 ==> single_ref(b, k + 1) is None
    &&& 0 <= m.single@ <= if m.no_single_close {
        b.len() as int
    } else {
        0
    }
}

/// Whether nothing but the memo of PromQL's quotes changed.
spec fn same_but_single(m: Scans, old: Scans) -> bool {
    &&& m.string_miss == old.string_miss
    &&& m.str_calls == old.str_calls
    &&& m.triple_miss == old.triple_miss
    &&& m.no_block_close == old.no_block_close
    &&& m.budget == old.budget
    &&& m.last_tick == old.last_tick
    &&& m.local == old.local
    &&& m.block == old.block
    &&& m.calls == old.calls
    &&& m.budget0 == old.budget0
}

/// Where a `'…'` of PromQL whose text goes on at `i` ends (`PROMQL_SINGLE_QUOTED_STRING` of
/// Elasticsearch's lexer): past the first quote no backslash takes. `None` when it never closes.
pub open spec fn single_ref(b: Seq<u8>, i: int) -> Option<int>
    decreases b.len() - i,
{
    if i < 0 || i >= b.len() {
        None
    } else if b[i] == 0x27u8 {
        Some(i + 1)
    } else if b[i] == 0x5Cu8 {
        if i + 1 < b.len() {
            single_ref(b, i + 2)
        } else {
            None
        }
    } else {
        single_ref(b, i + 1)
    }
}

/// A quote after one that never closes is taken by a backslash, so it never closes either.
proof fn lemma_single_none(b: Seq<u8>, i: int, k: int)
    requires
        0 <= i <= k < b.len(),
        b[k] == 0x27u8,
        single_ref(b, i) is None,
    ensures
        single_ref(b, k + 1) is None,
    decreases b.len() - i,
{
    if b[i] == 0x5Cu8 {
        if k >= i + 2 {
            lemma_single_none(b, i + 2, k);
        }
    } else {
        lemma_single_none(b, i + 1, k);
    }
}

/// The scans but the strings' and the block comments' have read at most 48
/// bytes per byte before `pos`, and `n` for the last backtick, of a source of
/// `n` bytes (`opentide_spec::owes`, with the front at `n`: the last backtick's scan).
spec fn local_ok(m: Scans, n: int, pos: int) -> bool {
    owes(48, 1, m.local@, pos, n)
}

/// A token of `start..end` that read at most 48 bytes for each byte of it, and moved
/// no front, keeps the local scans within bound.
proof fn lemma_local_step(w0: Work, w1: Work, start: int, end: int, n: int)
    requires
        0 <= start < end <= n,
        owes(48, 1, w0, start, n),
        w1.front == w0.front,
        w0.reads <= w1.reads <= w0.reads + 48 * (end - start),
    ensures
        owes(48, 1, w1, end, n),
{
    lemma_paid_step(48, 1, w0, w1, start, end, n);
}

/// The block comments have read at most the budget they spent, the bytes
/// lexed and, when one found no close, `n` more (it is the last), and at most
/// `2n` a scan, each of which but that one ends a lexeme of four bytes at
/// least: with the token at `pos` next, of a source of `n` bytes.
spec fn block_ok(m: Scans, n: int, pos: int) -> bool {
    &&& 0 <= m.budget <= m.budget0@ <= 16 * n + 200000
    &&& m.block@ <= m.budget0@ - m.budget + pos + if m.no_block_close {
        n
    } else {
        0int
    }
    &&& m.block@ <= 2 * n * m.calls@
    &&& 4 * m.calls@ <= pos + 8 + if m.no_block_close {
        4int
    } else {
        0int
    }
}

/// Both bounds on the bytes read, with the token at `pos` next.
spec fn work_ok(m: Scans, n: int, pos: int) -> bool {
    local_ok(m, n, pos) && block_ok(m, n, pos)
}

/// Every byte the scans read, at most `413` per byte of the source: the
/// triple-quoted strings' at most `n` (their memo's `reads` is no more than its
/// `front`, inside the source), the double-quoted readings' at most `3 n`
/// (two a reading, one a byte at most, and their memo's front), the others' as `work_ok` says (48 per byte), PromQL's quote that never closes at most `n`, and the block
/// comments' at most `356 n` (`n (n + 12) / 2` up to 700 bytes, `18 n +
/// 200000` after).
spec fn total_reads(m: Scans) -> int {
    m.local@.reads + m.block@ + m.string_miss.work().reads + m.triple_miss.reads@ + m.single@
}

proof fn lemma_reads_total(m: Scans, b: Seq<u8>, n: int)
    requires
        n == b.len(),
        n >= 0,
        scans_ok(m, b, n),
        work_ok(m, n, n),
    ensures
        total_reads(m) <= 413 * n,
{
    m.string_miss.lemma_wf(b, RULE);
    lemma_owes_total(48, 1, m.local@, n);
    // The block comments: the budget bound, or the product of scans and length.
    if n <= 700 {
        assert(m.block@ <= 356 * n) by (nonlinear_arith)
            requires
                n <= 700,
                n >= 0,
                m.block@ <= 2 * n * m.calls@,
                4 * m.calls@ <= n + 12,
        ;
    } else {
        assert(m.block@ <= 356 * n) by (nonlinear_arith)
            requires
                n > 700,
                m.block@ <= m.budget0@ - m.budget + n + n,
                m.budget0@ <= 16 * n + 200000,
                m.budget >= 0,
        ;
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// `(kind, text)` of the lexemes of `source` that are not whitespace.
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

    /// Elasticsearch's white space.
    fn is_white(c: char) -> bool {
        matches!(c, ' ' | '\t' | '\n' | '\r')
    }

    /// White space is Elasticsearch's four characters, for every `char`, alone and with a
    /// character after it.
    #[test]
    fn white_space_is_elasticsearchs() {
        let mut buf = [0_u8; 8];
        for c in '\0'..=char::MAX {
            let n = c.encode_utf8(&mut buf).len();
            buf[n] = b'a';
            assert_eq!(is_white_space_at(&buf[..n], 0), is_white(c), "{c:?}");
            assert_eq!(is_white_space_at(&buf[..=n], 0), is_white(c), "{c:?}");
        }
    }

    /// The proved text scans are the scans as they were (`take`, `source_text`,
    /// `quoted_identifier`), from every character of every text of up to six characters of
    /// white space (ASCII and not), the scans' stop characters, a letter and `é`.
    #[test]
    fn the_proved_text_scans_are_the_reference() {
        let alphabet = [
            ' ', '\u{3000}', '\n', '/', '*', '"', '|', ':', '`', '(', '<', 'a', 'é',
        ];
        type Mode = (&'static [u8], bool, fn(char) -> bool);
        let modes: [Mode; 4] = [
            (b"[]()/|\"", true, |c| {
                !is_white(c) && !"[]()/|\"".contains(c)
            }),
            (b" \t\r\n\\/?\"<>|,#:()", false, |c| {
                !" \t\r\n\\/?\"<>|,#:()".contains(c)
            }),
            (b"|\"", true, |c| !is_white(c) && !"|\"".contains(c)),
            (b"|()\"", true, |c| !is_white(c) && !"|()\"".contains(c)),
        ];
        for len in 1..=6_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for (at, c) in source.char_indices() {
                    let rest = source.split_at(at).1;
                    assert_eq!(
                        take_spaces(&source, at) - at,
                        take(rest, is_white),
                        "{source:?} at {at}"
                    );
                    for (k, (stop, ws, ok)) in modes.iter().enumerate() {
                        assert_eq!(
                            take_text(&source, at, stop, *ws) - at,
                            take(rest, ok),
                            "{source:?} at {at}, mode {k}"
                        );
                    }
                    assert_eq!(
                        source_text_at(&source, at) - at,
                        source_text(rest),
                        "{source:?} at {at}"
                    );
                    if c == '`' {
                        assert_eq!(
                            quoted_identifier_at(
                                &source,
                                at,
                                source.rfind('`').map_or(0, |last| last + 1)
                            )
                            .map(|e| e - at),
                            quoted_identifier(rest),
                            "{source:?} at {at}"
                        );
                    }
                }
            }
        }
    }

    /// What `string_miss` rests on: where a reading failed (`Err(failed)`), no `"` before that
    /// offset closes a string either. Every text of up to eight bytes of quotes, backslashes,
    /// line breaks and a letter.
    #[test]
    fn a_failed_reading_leaves_no_later_string_before_it() {
        let alphabet = ['"', '\\', 'a', '\n', '\r'];
        let mut failed_before_a_quote = 0;
        for len in 1..=8_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for (at, _) in source.match_indices('"') {
                    let Err(failed) = string(crate::cut(&source, at, source.len())) else {
                        continue;
                    };
                    for (later, _) in source
                        .match_indices('"')
                        .filter(|&(l, _)| at < l && l < at + failed)
                    {
                        failed_before_a_quote += 1;
                        assert!(
                            string(crate::cut(&source, later, source.len())).is_err(),
                            "{source:?}: {at}, {later}"
                        );
                    }
                }
            }
        }
        assert!(failed_before_a_quote > 1_000, "{failed_before_a_quote}");
        // A backslash that ends the text, or one before a line break, is where the reading failed.
        assert_eq!(string("\"a\\"), Err(2));
        assert_eq!(string("\"a\\\n"), Err(2));
        assert_eq!(string("\"a\n"), Err(2));
        assert_eq!(string("\"a"), Err(2));
    }

    /// The proved scan is the reference (the scan as it was, `string`), alone and with one memo
    /// kept across every quote of the text, as the driver keeps it. Every text of up to eight
    /// bytes of quotes, backslashes, line breaks and a letter.
    #[test]
    fn the_proved_string_scan_is_the_reference_with_and_without_its_memo() {
        let alphabet = ['"', '\\', 'a', '\n', '\r'];
        for len in 1..=8_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                let (mut kept, mut kept_triple) = (Skip::new(), Triple::new());
                for (at, _) in source.match_indices('"') {
                    let reference = string(crate::cut(&source, at, source.len()))
                        .ok()
                        .map(|l| at + l);
                    let alone = string_at(&source, at, &mut Skip::new(), &mut Triple::new());
                    let with_memo = string_at(&source, at, &mut kept, &mut kept_triple);
                    assert_eq!(alone, reference, "{source:?} at {at}");
                    assert_eq!(with_memo, reference, "{source:?} at {at}, with the memo");
                }
            }
        }
    }

    /// `\"` repeated, then a backslash and a line feed: the reading from the first `"` fails at
    /// the end of the line, and so would the reading from each `\"` after it. The lexer reads
    /// the line once (it read it once per quote, quadratically, before #2639): at this size the
    /// quadratic reading would not end in minutes. The work is bounded by the proof of `lex`
    /// (`lemma_reads_total`); this holds the input to a lex that ends and tiles the source, and
    /// counts the reading's bytes at run time: `string_at` at every quote in turn, one memo
    /// kept as the driver keeps it, spans (`Skip::spans`) no more than the source's length.
    #[test]
    fn a_string_cut_by_a_line_break_is_read_once() {
        for pairs in [1_000_usize, 10_000, 200_000] {
            let source = format!("FROM a | WHERE x == \"{}\\\n", "\\\"".repeat(pairs));
            let lexemes = lex(&source);
            let end = lexemes.last().map_or(0, |l| usize::from(l.range.end()));
            assert_eq!(end, source.len(), "{pairs}");
            let (mut memo, mut triple) = (Skip::new(), Triple::new());
            for (at, _) in source.match_indices('"') {
                let end = string_at(&source, at, &mut memo, &mut triple);
                assert_eq!(end, None, "{pairs} at {at}");
            }
            assert!(
                memo.spans() <= source.len(),
                "{pairs}: {} bytes spanned of {}",
                memo.spans(),
                source.len()
            );
        }
    }

    #[test]
    fn nested_comments_follow_elasticsearchs_lexer() {
        for (source, comment) in [
            ("/* a /* b */ c */ x", "/* a /* b */ c */"),
            ("/* a /* b */ x", "/* a /* b */"),
            ("/* a */ */", "/* a */"),
            ("// a\nx", "// a"),
        ] {
            assert_eq!(kinds(source)[0], (K::COMMENT, comment), "{source}");
        }
        // Never closed: the `/` is an operator and the comment's text is lexed on.
        assert_eq!(kinds("FROM a | EVAL /* a /* b")[4], (K::SLASH, "/"));
        assert_eq!(
            kinds("FROM a | EVAL /* a */ */").last(),
            Some(&(K::SLASH, "/"))
        );
    }

    /// From 32 nested openers on, the cap of 64 readings dropped the outermost
    /// plain one: the comment never closed, its `/` was an operator, and no
    /// later `/*` was read as a comment either (#2590).
    #[test]
    fn many_nested_openers_close_at_the_first_close() {
        for n in [32, 64, 200] {
            let comment = format!("/* {}*/", "x/* ".repeat(n));
            let source = format!("FROM a | EVAL {comment} x | EVAL /* c */ y");
            let kinds = kinds(&source);
            assert_eq!(kinds[4], (K::COMMENT, comment.as_str()), "{n}");
            assert!(kinds.contains(&(K::COMMENT, "/* c */")), "{n}: {kinds:?}");
            assert!(!kinds.iter().any(|&(k, _)| k == K::SLASH), "{n}");
            assert!(crate::parses(&source), "{n}");
        }
    }

    /// The second value says whether the end is Elasticsearch's (#2667):
    /// `false` past the budget or the cap, where the end is the first `*/`.
    #[test]
    fn a_comment_s_end_says_whether_it_is_elasticsearch_s() {
        let text = b"/* a /* b */ c */";
        assert_eq!(block_comment(text, &mut 1_000), (Some(text.len()), true));
        assert_eq!(block_comment(text, &mut 0), (Some(12), false));
        let deep = format!("/* {}*/", "x/* ".repeat(32));
        assert_eq!(
            block_comment(deep.as_bytes(), &mut { usize::MAX }),
            (Some(deep.len()), false)
        );
        assert_eq!(block_comment(b"/* a", &mut 1_000), (None, true));
    }

    #[test]
    fn strings_and_quoted_identifiers() {
        let k = |s: &str| {
            let source = format!("FROM a | EVAL {s}");
            let (kind, text) = kinds(&source)[4];
            (kind, text.to_owned())
        };
        for (text, kind) in [
            (r#""a\"b\\""#, K::STRING_LIT),
            (r#""""a "b" c""""#, K::STRING_LIT),
            ("`a``b`", K::QUOTED_IDENT),
        ] {
            assert_eq!(k(text), (kind, text.to_owned()));
        }
        assert_eq!(k(r#"""x"#), (K::STRING_LIT, r#""""#.to_owned()));
        assert_eq!(k("\"abc\n").0, K::ERROR_TOKEN);
        assert_eq!(k("`a``"), (K::QUOTED_IDENT, "`a`".to_owned()));
        assert_eq!(k("``").0, K::ERROR_TOKEN);
    }

    #[test]
    fn numbers_and_parameters() {
        for text in ["1", "1.", "1.5e+3", ".5", "2e10"] {
            assert_eq!(
                kinds(&format!("FROM a | eval {text}"))[4],
                (K::NUMBER_LIT, text)
            );
        }
        let parts = kinds("FROM a | eval 1e");
        assert_eq!((parts[4], parts[5]), ((K::NUMBER_LIT, "1"), (K::WORD, "e")));
        assert_eq!(kinds("FROM a | eval ??a, ?1, ?")[4].0, K::PARAM);
    }

    /// #5359: a `/` joins whatever follows it but `*` and `/`, which start a comment
    /// (`'/' ~[*/]` in Elasticsearch's `UNQUOTED_SOURCE_PART`), so a blank, a line
    /// break or a `|` after it is part of the index pattern, as Elastic's parser
    /// reads it.
    #[test]
    fn a_slash_of_a_source_takes_the_character_after_it() {
        for (source, expected) in [
            ("FROM a */\n| LIMIT 1", &["a", "*/\n", "|"][..]),
            ("FROM a/ | LIMIT 1", &["a/ ", "|"]),
            ("FROM a/| LIMIT 1", &["a/|", "LIMIT"]),
            ("FROM a//c\n| LIMIT 1", &["a", "//c", "|"]),
            ("FROM a/* c */| LIMIT 1", &["a", "/* c */", "|"]),
        ] {
            let texts: Vec<&str> = kinds(source).iter().map(|&(_, t)| t).collect();
            assert_eq!(&texts[1..=expected.len()], expected, "{source:?}");
        }
    }

    #[test]
    fn a_command_picks_the_mode_of_its_operands() {
        // Index patterns, clusters, selectors and METADATA fields are source text.
        let k = kinds("FROM c*:logs-*::data,a/b METADATA _id | KEEP a*b, `c`.d* | LIMIT 1");
        let texts: Vec<_> = k.iter().map(|(_, t)| *t).collect();
        assert_eq!(
            texts[..9],
            [
                "FROM", "c*", ":", "logs-*", "::", "data", ",", "a/b", "METADATA"
            ]
        );
        assert_eq!(
            (k[1].0, k[3].0, k[7].0, k[9].0),
            (
                K::SOURCE_TEXT,
                K::SOURCE_TEXT,
                K::SOURCE_TEXT,
                K::SOURCE_TEXT
            )
        );
        // A name pattern may hold `*`; in an expression it is an operator.
        assert!(k.contains(&(K::WORD, "a*b")) && k.contains(&(K::WORD, "d*")));
        // So may one that starts with `@` or `_`, right after it (#4951).
        for name in ["@*", "_*", "@*stamp", "_*_*", "@t*", "@timestamp"] {
            for command in ["KEEP", "DROP"] {
                let query = format!("FROM a | {command} {name}");
                assert_eq!(kinds(&query).last(), Some(&(K::WORD, name)), "{query}");
            }
        }
        // Neither is a name alone, nor a pattern in an expression.
        for query in ["FROM a | KEEP @", "FROM a | KEEP _", "FROM a | EVAL b = @*"] {
            assert!(
                kinds(query).iter().any(|k| k.0 == K::ERROR_TOKEN),
                "{query}"
            );
        }
        assert_eq!(
            kinds("FROM a | EVAL a*b")[4..]
                .iter()
                .map(|k| k.0)
                .collect::<Vec<_>>(),
            [K::WORD, K::STAR_TOKEN, K::WORD]
        );
        // An unknown command and PROMQL are text up to the pipe.
        assert_eq!(
            kinds("FROM a | WEHRE x == 1")[3..]
                .iter()
                .map(|k| k.0)
                .collect::<Vec<_>>(),
            [
                K::COMMAND_WORD,
                K::UNKNOWN_WORD,
                K::UNKNOWN_WORD,
                K::UNKNOWN_WORD
            ]
        );
        assert_eq!(
            kinds("PROMQL rate(a[5m]) | LIMIT 1")[1],
            (K::PROMQL_WORD, "rate")
        );
    }

    /// #5359: PromQL's own strings and comments hold a `|` and a parenthesis, and the longest of
    /// what may start at a character is read, as Elasticsearch's lexer does.
    #[test]
    fn a_quote_and_a_comment_of_promql_are_one_token() {
        let words = |source: &str| -> Vec<String> {
            kinds(source)
                .into_iter()
                .skip(1)
                .map(|(k, text)| {
                    assert_ne!(k, K::ERROR_TOKEN, "{source}");
                    text.to_string()
                })
                .collect()
        };
        for (source, expected) in [
            ("PROMQL a='(|'", &["a=", "'(|'"][..]),
            (r"PROMQL a='it\'s)' b", &["a=", r"'it\'s)'", "b"]),
            ("PROMQL 'é\\é'(", &["'é\\é'", "("]),
            // The text of a source is longer than the quote.
            ("PROMQL 'x''('", &["'x''", "(", "'"]),
            ("PROMQL 'x' '('", &["'x'", "'('"]),
            // No quote closes it.
            ("PROMQL a='( b", &["a=", "'", "(", "b"]),
            (r"PROMQL ='\' (", &["=", r"'\'", "("]),
            ("PROMQL a # ( |\nb", &["a", "# ( |", "b"]),
            ("PROMQL a#(", &["a#", "("]),
            ("PROMQL a #x/\n'(' ", &["a", "#x/\n'", "(", "'"]),
            ("PROMQL a # x/\nb", &["a", "# x/", "b"]),
            ("PROMQL `a(`", &["`a(`"]),
            // The marks after a text, and one text after them, are taken with it.
            ("PROMQL a[5m]", &["a[5m]"]),
            ("PROMQL a=b=c d", &["a=b=", "c", "d"]),
            ("PROMQL a=#(\nb", &["a=", "#(", "b"]),
            ("PROMQL a=`(`", &["a=", "`(`"]),
            ("PROMQL a=|", &["a=", "|"]),
        ] {
            assert_eq!(words(source), expected, "{source}");
        }
    }

    /// `single_quoted_at` against the characters read one by one, from every quote of every text
    /// of up to seven characters.
    #[test]
    fn a_single_quoted_text_ends_where_the_reference_does() {
        let alphabet = ['\'', '\\', 'a', 'é', '\n'];
        for len in 1..=7_u32 {
            for n in 0..alphabet.len().pow(len) {
                let source: String = (0..len)
                    .map(|i| alphabet[n / alphabet.len().pow(i) % alphabet.len()])
                    .collect();
                for (at, _) in source.match_indices('\'') {
                    let mut chars = source.char_indices().skip_while(|&(i, _)| i <= at);
                    let mut end = None;
                    while let Some((i, c)) = chars.next() {
                        if c == '\'' {
                            end = Some(i + 1);
                            break;
                        }
                        if c == '\\' {
                            chars.next();
                        }
                    }
                    assert_eq!(single_quoted_at(&source, at), end, "{source:?} at {at}");
                }
            }
        }
    }

    #[test]
    fn a_command_is_known_only_where_the_grammar_expects_it() {
        // `WHERE` starts no query, and `FROM` is no processing command: both are unknown text.
        let k = kinds("WHERE x==1");
        assert_eq!((k[0].0, k[1]), (K::COMMAND_WORD, (K::UNKNOWN_WORD, "x==1")));
        assert_eq!(kinds("FROM a | FROM b")[3].0, K::COMMAND_WORD);
        assert_eq!(kinds("SET a = 1; FROM a")[0].0, K::WORD);
        assert_eq!(kinds("FROM a, (SET b)")[4].0, K::COMMAND_WORD);
    }

    /// The first `)` after an unknown command's text that closes none of the
    /// text's own parentheses closes the subquery it is in, with a space
    /// before it or not (#4810); at the top level it is the command's text.
    #[test]
    fn a_parenthesis_closes_an_unknown_command_s_subquery() {
        for text in ["x == 1", "f(x)", "f(x, (y))", "\"a)\""] {
            let query = format!("FROM a | FORK (WHER {text}) (KEEP y)");
            let got = kinds(&query);
            let close = got.iter().rposition(|k| k.0 == K::R_PAREN).unwrap();
            assert_eq!(got[close - 3].1, "(", "{text}: {got:?}");
            assert_eq!(got[close - 2], (K::WORD, "KEEP"), "{text}: {got:?}");
            assert_eq!(got[close - 4], (K::R_PAREN, ")"), "{text}: {got:?}");
        }
        let got = kinds("FROM a, (FROM b | FOO x ) | WHERE y");
        assert_eq!(
            &got[8..],
            [
                (K::UNKNOWN_WORD, "x"),
                (K::R_PAREN, ")"),
                (K::PIPE, "|"),
                (K::WORD, "WHERE"),
                (K::WORD, "y")
            ]
        );
        let got = kinds("FOO x ) | WHERE y");
        assert_eq!(&got[1..3], [(K::UNKNOWN_WORD, "x"), (K::UNKNOWN_WORD, ")")]);
        // `(` is text there too, and a pipe forgets one that is open.
        let got = kinds("FROM a, (FROM b | FOO x ( | WHERE y)");
        assert_eq!(got[9], (K::UNKNOWN_WORD, "("));
    }

    /// A `;` ends a query only at the top: inside parentheses the mode goes on.
    #[test]
    fn a_semicolon_in_parentheses_starts_no_query() {
        let k = kinds("FROM a | EVAL f(x; y)");
        assert_eq!(k[k.len() - 2], (K::WORD, "y"));
        assert_eq!(kinds("SET a = 1; FROM a")[5], (K::WORD, "FROM"));
    }

    /// The first word of a policy is its name, even `on` or `with`.
    #[test]
    fn a_policy_named_on_is_a_policy_name() {
        let k = kinds("FROM a | ENRICH on ON b");
        assert_eq!(k[4], (K::POLICY_PART, "on"));
        assert_eq!(k[5], (K::WORD, "ON"));
        assert_eq!(kinds("FROM a | ENRICH with")[4], (K::POLICY_PART, "with"));
    }

    #[test]
    fn modes_follow_subqueries_policies_and_joins() {
        // A subquery is a query again, then the list goes on.
        let k = kinds("FROM a, (FROM b | WHERE x) METADATA _id");
        assert_eq!(k.last(), Some(&(K::SOURCE_TEXT, "_id")));
        assert_eq!(k[7], (K::WORD, "WHERE"));
        // `IN (FROM ...)` is a subquery; `IN (a, b)` is not.
        assert_eq!(kinds("FROM a | EVAL x IN (FROM b)")[7], (K::WORD, "FROM"));
        assert_eq!(kinds("FROM a | EVAL x IN (a, from)")[7], (K::WORD, "a"));
        assert_eq!(
            kinds("FROM a | WHERE x IN (from_a)")[7],
            (K::WORD, "from_a")
        );
        // Without `IN`, a parenthesis opens an expression, whatever word follows.
        assert_eq!(kinds("FROM a | WHERE (from > 1)")[6], (K::GT, ">"));
        // ENRICH reads a policy name, then name patterns.
        let k = kinds("FROM a | ENRICH ctx:on_policy ON a* WITH n = f*");
        assert_eq!(
            (k[4].0, k[6].0, k[7].0, k[8].0),
            (K::POLICY_PART, K::POLICY_PART, K::WORD, K::WORD)
        );
        assert_eq!(k.last(), Some(&(K::WORD, "f*")));
        // LOOKUP JOIN reads sources up to ON.
        let k = kinds("FROM a | LOOKUP JOIN idx-*  AS q ON a == b");
        assert_eq!(
            (k[4].0, k[5].0, k[6].0, k[8].0),
            (K::WORD, K::SOURCE_TEXT, K::SOURCE_TEXT, K::WORD)
        );
        assert_eq!(k[9], (K::WORD, "a"));
        // FORK branches are commands.
        let k = kinds("FROM a | FORK (WHERE x | LIMIT 1) (KEEP y*)");
        assert_eq!(k.last().map(|k| k.0), Some(K::R_PAREN));
        assert!(k.contains(&(K::WORD, "y*")));
    }
}
