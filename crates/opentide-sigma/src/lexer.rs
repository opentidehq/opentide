//! The lexer: YAML's tokens, cut by hand because YAML lexes by context.
//!
//! What a character means depends on where it stands, so the lexer keeps three small pieces of
//! state, and only those:
//!
//! - `flow`, the depth of `[ ]` and `{ }`: inside them a plain scalar ends at `,[]{}`;
//! - `ind`, the column of the last block indicator (a `-`, or a key's first character): the
//!   indentation its value must be deeper than, which is what ends a multi-line plain scalar
//!   and a block scalar's body;
//! - the line's start, for the columns.
//!
//! Whitespace, line breaks and comments are trivia tokens, never skipped: the lexemes tile the
//! source. A multi-line plain scalar, a quoted scalar and a block scalar's body are one token
//! each. An unclosed quote is one `UNCLOSED_QUOTED` token to the end of the text, so it is
//! scanned once whatever follows. Both kinds of quoted scalar are scanned by the toolkit's
//! kernel (`opentide_parse::quote_end`), through a memo each: a double-quoted one under
//! [`DQ`] (a backslash takes the byte after it), a single-quoted one under [`SQ`], which has no
//! escape but `''` (`Escape::Doubled`: `'C:\'` is a whole string). An unclosed one takes the
//! rest of the text, which is where the kernel's `Doubled` scan stopped.
//!
//! The lexemes tile the source (`tiled`) because [`input`] passes them through
//! `opentide_parse::tile` before the parser's `Input` is built at a verified `Input::new`
//! (#4120): the scans below are held by the corpus and the tests, and `tile` leaves what they
//! got right as it is, so a flaw in them is a test failing, never a tree that misses bytes.
//!
//! The pieces of a field key (`Image|endswith`) and of a condition are cut later, by
//! [`splice`], from the scalars the first parse found in those positions: only the parser knows
//! the key path.
//!
//! Verus: proved in #4120

use crate::syntax::SyntaxKind as K;
use opentide_parse::{ByteSet, Escape, Grammar, Input, Lexeme, QuoteRule, Skip, quote_end, tile};
use rowan::{TextRange, TextSize};
use vstd::prelude::*;

/// `"…"`: a backslash takes the byte after it, a line break does not end the string.
const DQ: QuoteRule = QuoteRule {
    delim: b'"',
    escape: Escape::Backslash,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// `'…'`: a `''` pair is a quote, a backslash is a byte of the string.
const SQ: QuoteRule = QuoteRule {
    delim: b'\'',
    escape: Escape::Doubled,
    stops: ByteSet(0),
    unescaped: ByteSet(0),
};

/// A byte offset as rowan's size (clamped past 4 GiB, as the toolkit does).
fn size(n: usize) -> TextSize {
    TextSize::from(u32::try_from(n).unwrap_or(u32::MAX))
}

/// `start..end` as a range, never inverted.
pub(crate) fn range(start: usize, end: usize) -> TextRange {
    TextRange::new(size(start), size(end.max(start)))
}

fn lexeme(kind: K, start: usize, end: usize) -> Lexeme {
    Lexeme {
        kind: kind.raw(),
        range: range(start, end),
    }
}

/// Why a plain scalar's line ended.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stop {
    /// A line break or the end of the text.
    Eol,
    /// ` #`: a comment follows.
    Comment,
    /// `:` followed by a blank (a key's colon).
    Colon,
    /// `,[]{}` inside a flow collection.
    Indicator,
}

struct Lexer<'s> {
    text: &'s str,
    b: &'s [u8],
    out: Vec<Lexeme>,
    i: usize,
    /// Where the current line starts (after a byte-order mark, for the first).
    line_start: usize,
    /// The columns' cache: `col_val` characters lie between `line_start` and `col_pos`.
    col_pos: usize,
    col_val: usize,
    flow: u32,
    /// The column of the last block indicator, -1 before any (and after a document marker).
    ind: i64,
    /// A block scalar's body (`start..end`) the main loop emits when it gets there.
    body: Option<(usize, usize)>,
    dq: Skip,
    sq: Skip,
}

fn is_blank(c: u8) -> bool {
    matches!(c, b' ' | b'\t')
}

fn is_eol(c: u8) -> bool {
    matches!(c, b'\r' | b'\n')
}

fn is_flow_indicator(c: u8) -> bool {
    matches!(c, b',' | b'[' | b']' | b'{' | b'}')
}

impl<'s> Lexer<'s> {
    fn new(text: &'s str) -> Self {
        Self {
            text,
            b: text.as_bytes(),
            out: Vec::new(),
            i: 0,
            line_start: 0,
            col_pos: 0,
            col_val: 0,
            flow: 0,
            ind: -1,
            body: None,
            dq: Skip::new(),
            sq: Skip::new(),
        }
    }

    fn n(&self) -> usize {
        self.b.len()
    }

    fn at(&self, j: usize) -> Option<u8> {
        self.b.get(j).copied()
    }

    /// Whether `j` is a blank, a line break or the end.
    fn blank_or_end(&self, j: usize) -> bool {
        self.at(j).is_none_or(|c| is_blank(c) || is_eol(c))
    }

    fn push(&mut self, kind: K, start: usize, end: usize) {
        self.out.push(lexeme(kind, start, end));
    }

    /// Moves to `end` (a token's end), keeping the line's start when the token held breaks.
    fn advance(&mut self, end: usize) {
        let end = end.min(self.n());
        if let Some(rest) = self.b.get(self.i..end)
            && let Some(last) = rest.iter().rposition(|&c| is_eol(c))
        {
            self.line_start = self.i + last + 1;
            self.col_pos = self.line_start;
            self.col_val = 0;
        }
        self.i = end;
    }

    /// The column of `at`, in characters, on the current line. The calls on one line come in
    /// order; `at` is before `col_pos` only for a quoted scalar that began on a line above, or its
    /// anchors and tags, whose column is 0 (`advance` starts the last line's count there).
    fn col(&mut self, at: usize) -> i64 {
        let between = self
            .text
            .get(self.col_pos..at)
            .map_or(0, |s| s.chars().count());
        self.col_val += between;
        self.col_pos = at;
        i64::try_from(self.col_val).unwrap_or(i64::MAX)
    }

    fn run(&mut self) {
        if self.text.starts_with('\u{feff}') {
            self.push(K::WHITESPACE, 0, 3);
            self.i = 3;
            self.line_start = 3;
            self.col_pos = 3;
        }
        while self.i < self.n() {
            if let Some((start, end)) = self.body
                && self.i == start
            {
                self.body = None;
                self.push(K::BLOCK_BODY, start, end);
                self.advance(end);
                continue;
            }
            self.token();
        }
    }

    fn token(&mut self) {
        let i = self.i;
        let Some(c) = self.at(i) else { return };
        match c {
            b'\r' | b'\n' => self.newline(),
            b' ' | b'\t' => self.blanks(),
            b'#' => {
                let end = self.line_end(i);
                self.push(K::COMMENT, i, end);
                self.i = end;
            }
            b'-' => self.dash(),
            b'.' if self.marker(b"...") => self.document_marker(K::DOC_END),
            b'?' if self.flow == 0 && self.blank_or_end(i + 1) => {
                self.ind = self.col(i);
                self.single(K::QUESTION);
            }
            b':' if self.blank_or_end(i + 1)
                || (self.flow > 0 && (self.flow_indicator_at(i + 1) || self.after_quoted(i))) =>
            {
                self.mark_empty_key(i);
                self.single(K::COLON);
            }
            b',' => self.single(K::COMMA),
            b'[' | b'{' => {
                self.flow = self.flow.saturating_add(1);
                self.single(if c == b'[' { K::L_BRACK } else { K::L_BRACE });
            }
            b']' | b'}' => {
                self.flow = self.flow.saturating_sub(1);
                self.single(if c == b']' { K::R_BRACK } else { K::R_BRACE });
            }
            b'&' => self.property(K::ANCHOR),
            b'*' => self.property(K::ALIAS),
            b'!' => self.tag(),
            b'\'' | b'"' => self.quoted(c),
            b'|' | b'>' if self.flow == 0 => self.block_header(),
            b'%' if i == self.line_start && self.flow == 0 => {
                let end = self.line_end(i);
                self.push(K::DIRECTIVE, i, end);
                self.i = end;
            }
            b'|' | b'>' | b'%' | b'@' | b'`' => self.error_char(),
            _ => self.plain(),
        }
    }

    /// Whether a quoted scalar ends at `i`: in a flow collection its colon needs no blank after
    /// it (`{"User":b}`, as in JSON), where a plain key's does.
    fn after_quoted(&self, i: usize) -> bool {
        self.out.last().is_some_and(|l| {
            (l.kind == K::SQUOTED.raw() || l.kind == K::DQUOTED.raw())
                && usize::from(l.range.end()) == i
        })
    }

    fn flow_indicator_at(&self, j: usize) -> bool {
        self.at(j).is_some_and(is_flow_indicator)
    }

    /// Whether the text at the current offset is the three-character `marker`, at the start of
    /// a line and followed by a blank or the end.
    fn marker(&self, marker: &[u8]) -> bool {
        self.i == self.line_start
            && self.b.get(self.i..self.i + 3) == Some(marker)
            && self.blank_or_end(self.i + 3)
    }

    fn line_end(&self, from: usize) -> usize {
        self.b
            .get(from..)
            .and_then(|rest| rest.iter().position(|&c| is_eol(c)))
            .map_or(self.n(), |p| from + p)
    }

    fn single(&mut self, kind: K) {
        self.push(kind, self.i, self.i + 1);
        self.i += 1;
    }

    fn error_char(&mut self) {
        let len = self
            .text
            .get(self.i..)
            .and_then(|s| s.chars().next())
            .map_or(1, char::len_utf8);
        self.push(K::ERROR_TOKEN, self.i, self.i + len);
        self.i += len;
    }

    fn newline(&mut self) {
        let i = self.i;
        let len = if self.at(i) == Some(b'\r') && self.at(i + 1) == Some(b'\n') {
            2
        } else {
            1
        };
        self.push(K::NEWLINE, i, i + len);
        self.i += len;
        self.line_start = self.i;
        self.col_pos = self.i;
        self.col_val = 0;
    }

    /// A run of blanks. A tab among the blanks that indent a line is an error (YAML forbids it)
    /// unless the line is blank or only a comment, or inside a flow collection.
    fn blanks(&mut self) {
        let i = self.i;
        let mut j = i;
        while self.at(j).is_some_and(is_blank) {
            j += 1;
        }
        let indent = i == self.line_start;
        let tab = self.b.get(i..j).is_some_and(|run| run.contains(&b'\t'));
        let content = self.at(j).is_some_and(|c| !is_eol(c) && c != b'#');
        let kind = if indent && tab && content && self.flow == 0 {
            K::ERROR_TOKEN
        } else {
            K::WHITESPACE
        };
        self.push(kind, i, j);
        self.i = j;
    }

    fn document_marker(&mut self, kind: K) {
        self.push(kind, self.i, self.i + 3);
        self.i += 3;
        self.flow = 0;
        self.ind = -1;
    }

    fn dash(&mut self) {
        let i = self.i;
        if self.marker(b"---") {
            self.document_marker(K::DOC_START);
        } else if self.flow == 0 && self.blank_or_end(i + 1) {
            self.ind = self.col(i);
            self.single(K::DASH);
        } else {
            self.plain();
        }
    }

    /// `&anchor` and `*alias`: the name runs to a blank or a flow indicator.
    fn property(&mut self, kind: K) {
        let i = self.i;
        // From the sigil itself, which the scan takes like a byte of the name.
        let mut j = i;
        while self
            .at(j)
            .is_some_and(|c| !is_blank(c) && !is_eol(c) && !is_flow_indicator(c))
        {
            j += 1;
        }
        if j == i + 1 {
            self.error_char();
            return;
        }
        self.push(kind, i, j);
        self.i = j;
        if kind == K::ALIAS {
            self.mark_key(i, j);
        }
    }

    /// `!tag`, `!!str`, `!<verbatim>`.
    fn tag(&mut self) {
        let i = self.i;
        let mut j = i + 1;
        if self.at(j) == Some(b'<') {
            while self.at(j).is_some_and(|c| c != b'>' && !is_eol(c)) {
                j += 1;
            }
            // Its `>`, when it has one: a `!<` left open ends with its line,
            // and the line break is still one (#5468).
            if self.at(j) == Some(b'>') {
                j += 1;
            }
        } else {
            while self.at(j).is_some_and(|c| {
                !(is_blank(c) || is_eol(c) || (self.flow > 0 && is_flow_indicator(c)))
            }) {
                j += 1;
            }
        }
        self.push(K::TAG, i, j);
        self.i = j;
    }

    /// After a scalar-like token `start..end`: if a colon follows on the line, it was a key,
    /// and its column is the indentation of its value.
    fn mark_key(&mut self, start: usize, end: usize) {
        if self.flow > 0 {
            return;
        }
        let mut j = end;
        while self.at(j).is_some_and(is_blank) {
            j += 1;
        }
        if self.at(j) == Some(b':') && self.blank_or_end(j + 1) {
            // The key's anchors and tags, on its line, belong to it: the mapping's column is the
            // first of them (`&a Image: x` and a continuation indented past the `&`).
            let mut from = start;
            for lexeme in self.out.iter().rev().skip(1) {
                if lexeme.kind == K::WHITESPACE.raw() {
                    continue;
                }
                if lexeme.kind != K::ANCHOR.raw() && lexeme.kind != K::TAG.raw() {
                    break;
                }
                from = usize::from(lexeme.range.start());
            }
            self.ind = self.col(from);
        }
    }

    /// Before a colon at `colon`: when no key stands before it (`: x`, and the value line of an
    /// explicit key, `? a` and then `: x`), its column is the indentation of its value, or that of
    /// the anchors and tags before it.
    fn mark_empty_key(&mut self, colon: usize) {
        if self.flow > 0 {
            return;
        }
        let mut from = colon;
        for lexeme in self.out.iter().rev() {
            if lexeme.kind == K::ANCHOR.raw() || lexeme.kind == K::TAG.raw() {
                from = usize::from(lexeme.range.start());
            } else if [K::NEWLINE, K::DASH, K::QUESTION, K::COLON]
                .map(K::raw)
                .contains(&lexeme.kind)
            {
                break;
            } else if lexeme.kind != K::WHITESPACE.raw() {
                return;
            }
        }
        self.ind = self.col(from);
    }

    fn quoted(&mut self, quote: u8) {
        let start = self.i;
        let end = if quote == b'"' {
            quote_end(self.text, start, DQ, &mut self.dq)
        } else {
            quote_end(self.text, start, SQ, &mut self.sq)
        };
        match end {
            Some(end) => {
                let kind = if quote == b'"' {
                    K::DQUOTED
                } else {
                    K::SQUOTED
                };
                self.push(kind, start, end);
                self.advance(end);
                self.mark_key(start, end);
            }
            None => {
                let end = self.n();
                self.push(K::UNCLOSED_QUOTED, start, end);
                self.advance(end);
            }
        }
    }

    /// One line of a plain scalar from `from`: where its text ends (before trailing blanks)
    /// and why the line ended.
    fn segment(&self, from: usize, flow: bool) -> (usize, Stop) {
        let (mut j, mut end) = (from, from);
        loop {
            let Some(c) = self.at(j) else {
                return (end, Stop::Eol);
            };
            match c {
                b'\r' | b'\n' => return (end, Stop::Eol),
                b' ' | b'\t' => {
                    let mut k = j;
                    while self.at(k).is_some_and(is_blank) {
                        k += 1;
                    }
                    match self.at(k) {
                        None => return (end, Stop::Eol),
                        Some(d) if is_eol(d) => return (end, Stop::Eol),
                        Some(b'#') => return (end, Stop::Comment),
                        Some(_) => j = k,
                    }
                }
                b':' if self.blank_or_end(j + 1) || (flow && self.flow_indicator_at(j + 1)) => {
                    return (end, Stop::Colon);
                }
                c if flow && is_flow_indicator(c) => return (end, Stop::Indicator),
                _ => {
                    j += 1;
                    end = j;
                }
            }
        }
    }

    /// The first line after `from` (the end of a line's text) that is not blank: where its
    /// content starts and how many spaces indent it. `None` at the end of the text.
    fn next_content(&self, from: usize) -> Option<(usize, usize)> {
        let mut j = from;
        while self.at(j).is_some_and(is_blank) {
            j += 1;
        }
        loop {
            // `j` is at a line break (or the end): move past it. The `\n` of a `\r\n` is a blank
            // line of its own.
            j += 1;
            let line = j;
            while self.at(j) == Some(b' ') {
                j += 1;
            }
            let indent = j - line;
            while self.at(j) == Some(b'\t') {
                j += 1;
            }
            match self.at(j) {
                None => return None,
                Some(c) if is_eol(c) => {}
                Some(_) => return Some((j, indent)),
            }
        }
    }

    /// Whether the line whose content starts at `cs` (indented `indent`) goes on the plain
    /// scalar the lexer is in, whose parent block is indented `parent`.
    fn continues(&self, cs: usize, indent: usize, flow: bool, parent: i64) -> bool {
        let Some(c) = self.at(cs) else { return false };
        if c == b'#' {
            return false;
        }
        if indent == 0
            && (self.b.get(cs..cs + 3) == Some(b"---") || self.b.get(cs..cs + 3) == Some(b"..."))
            && self.blank_or_end(cs + 3)
        {
            return false;
        }
        if flow {
            return !is_flow_indicator(c);
        }
        i64::try_from(indent).unwrap_or(i64::MAX) > parent
    }

    /// A plain scalar, which may go on over the following lines.
    fn plain(&mut self) {
        let start = self.i;
        let flow = self.flow > 0;
        let parent = self.ind;
        let (mut end, mut stop) = self.segment(start, flow);
        if end == start {
            // A character the segment refuses at once: take it as an error, never loop.
            self.error_char();
            return;
        }
        while stop == Stop::Eol {
            let Some((cs, indent)) = self.next_content(end) else {
                break;
            };
            if !self.continues(cs, indent, flow, parent) {
                break;
            }
            let (e2, s2) = self.segment(cs, flow);
            if s2 == Stop::Colon || e2 == cs {
                break;
            }
            end = e2;
            stop = s2;
        }
        self.push(K::PLAIN, start, end);
        self.advance(end);
        self.mark_key(start, end);
    }

    /// `|` or `>`, its indicators, and, when only blanks or a comment follow on the line, the
    /// body's extent.
    fn block_header(&mut self) {
        let start = self.i;
        let mut j = start + 1;
        let mut explicit = None;
        let mut seen = 0;
        while seen < 2 {
            match self.at(j) {
                Some(b'+' | b'-') => {}
                Some(d @ b'1'..=b'9') => explicit = Some(usize::from(d - b'0')),
                _ => break,
            }
            j += 1;
            seen += 1;
        }
        self.push(K::BLOCK_HEADER, start, j);
        self.i = j;
        let mut k = j;
        while self.at(k).is_some_and(is_blank) {
            k += 1;
        }
        if self.at(k) == Some(b'#') && k > j {
            k = self.line_end(k);
        }
        let Some(c) = self.at(k) else { return };
        if !is_eol(c) {
            return;
        }
        let body_start = if c == b'\r' && self.at(k + 1) == Some(b'\n') {
            k + 2
        } else {
            k + 1
        };
        if let Some(end) = self.body_end(body_start, explicit) {
            self.body = Some((body_start, end));
        }
    }

    /// Where a block scalar's body, starting at `start`, ends: after its last non-blank line.
    /// `None` when it has no content line.
    fn body_end(&self, start: usize, explicit: Option<usize>) -> Option<usize> {
        let parent = self.ind;
        let mut content: Option<i64> = explicit
            .and_then(|d| i64::try_from(d).ok())
            .map(|d| parent.max(0) + d);
        let mut pos = start;
        let mut last = None;
        while pos < self.n() {
            let mut k = pos;
            while self.at(k) == Some(b' ') {
                k += 1;
            }
            let indent = i64::try_from(k - pos).unwrap_or(i64::MAX);
            let eol = self.line_end(k);
            let blank = k >= eol;
            if !blank {
                let need = match content {
                    Some(c) => c,
                    None if indent > parent => {
                        content = Some(indent);
                        indent
                    }
                    None => break,
                };
                let marker = k == pos
                    && (self.b.get(k..k + 3) == Some(b"---")
                        || self.b.get(k..k + 3) == Some(b"..."))
                    && self.blank_or_end(k + 3);
                if indent < need || marker {
                    break;
                }
                last = Some(eol);
            }
            // Past the line break: the `\n` of a `\r\n` is a blank line of its own.
            pos = (eol + 1).min(self.n());
        }
        last
    }
}

/// Lexes `source` into lexemes, which tile it: the lexer's own scans, before [`input`] gates them.
pub(crate) fn lex(source: &str) -> Vec<Lexeme> {
    let mut lexer = Lexer::new(source);
    lexer.run();
    lexer.out
}

/// The kind of the one lexeme `tile` makes of a source whose lexemes do not tile it: an error
/// token. Trusted: it claims nothing, a kind never moves a lexeme's span
/// (`docs/internal/proofs.md`, the trusted base).
#[verus_verify(external_body)]
fn error_token() -> rowan::SyntaxKind {
    K::ERROR_TOKEN.raw()
}

/// The parser's input: `lexemes` (the first lexing's, or `splice`'s) of `source`, which `tile`
/// makes tile it, so `Input::new`'s precondition is proved here and not only checked in debug
/// builds. Lexemes that tile come back unchanged (`tile`'s contract); a lexer that does not
/// tile gets the source as one error token, and the tests hold `lex` and `splice` to the first.
#[verus_verify]
pub(crate) fn input(source: &str, lexemes: Vec<Lexeme>, grammar: Grammar) -> Input<'_> {
    Input::new(source, tile(source, lexemes, error_token()), grammar)
}

#[cfg(test)]
thread_local! {
    /// How many times `gated` found lexemes the gate had to replace, on this thread.
    static REPAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many lexemes the gate has changed on this thread since [`reset_repairs`]: none, while
/// the scans tile.
#[cfg(test)]
pub(crate) fn repairs() -> usize {
    REPAIRS.get()
}

/// Starts [`repairs`] from zero.
#[cfg(test)]
pub(crate) fn reset_repairs() {
    REPAIRS.set(0);
}

/// [`input`], which in a test also counts the lexemes the gate changed (`repairs`).
pub(crate) fn gated(source: &str, lexemes: Vec<Lexeme>, grammar: Grammar) -> Input<'_> {
    #[cfg(test)]
    let before = lexemes.clone();
    let built = input(source, lexemes, grammar);
    #[cfg(test)]
    if before.as_slice() != built.lexemes() {
        REPAIRS.set(REPAIRS.get() + 1);
    }
    built
}

/// What a scalar token the first parse found is cut into.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SplitKind {
    /// A mapping key of a search identifier: `Image|endswith`.
    Key,
    /// A condition: a plain scalar, a quoted one, or a block scalar's body.
    Condition,
}

/// A scalar lexeme to cut into pieces.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Split {
    pub range: TextRange,
    pub kind: SplitKind,
}

/// `lexemes` with each of `splits` (in source order, each the range of one lexeme) replaced by
/// its pieces. The result tiles the source as `lexemes` do (and [`input`] holds it to that).
pub(crate) fn splice(source: &str, lexemes: &[Lexeme], splits: &[Split]) -> Vec<Lexeme> {
    let b = source.as_bytes();
    let mut out = Vec::with_capacity(lexemes.len() + splits.len() * 4);
    let mut next = splits.iter().peekable();
    for l in lexemes {
        match next.peek() {
            Some(split) if split.range == l.range => {
                let (s, e) = (usize::from(l.range.start()), usize::from(l.range.end()));
                let quoted = l.kind == K::SQUOTED.raw() || l.kind == K::DQUOTED.raw();
                let (s_in, e_in) = if quoted { (s + 1, e - 1) } else { (s, e) };
                if quoted {
                    out.push(lexeme(K::QUOTE, s, s_in));
                }
                let split_kind: fn(&mut Vec<Lexeme>, &[u8], usize, usize) = match split.kind {
                    SplitKind::Key => split_key,
                    SplitKind::Condition => split_condition,
                };
                if quoted {
                    let double = l.kind == K::DQUOTED.raw();
                    split_quoted(&mut out, source, s_in, e_in, double, split_kind);
                } else {
                    split_kind(&mut out, b, s_in, e_in);
                }
                if quoted {
                    out.push(lexeme(K::QUOTE, e_in, e));
                }
                next.next();
            }
            _ => out.push(*l),
        }
    }
    out
}

/// `Image|endswith|windash` as `FIELD_NAME PIPE MODIFIER PIPE MODIFIER`; an empty piece has no
/// token.
fn split_key(out: &mut Vec<Lexeme>, b: &[u8], start: usize, end: usize) {
    let mut pos = start;
    let mut first = true;
    let text = b.get(start..end).unwrap_or_default();
    for (offset, _) in text.iter().enumerate().filter(|&(_, &c)| c == b'|') {
        let pipe = start + offset;
        if pipe > pos {
            out.push(lexeme(
                if first { K::FIELD_NAME } else { K::MODIFIER },
                pos,
                pipe,
            ));
        }
        out.push(lexeme(K::PIPE, pipe, pipe + 1));
        first = false;
        pos = pipe + 1;
    }
    if end > pos {
        out.push(lexeme(
            if first { K::FIELD_NAME } else { K::MODIFIER },
            pos,
            end,
        ));
    }
}

/// Whether `c` separates the pieces of a condition: a blank, a parenthesis, a pipe, a comparison.
fn is_structural(c: u8) -> bool {
    matches!(
        c,
        b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b'|' | b'<' | b'>' | b'='
    )
}

/// Whether `c` is a character of a condition word (a search identifier, a pattern, a keyword).
///
/// A condition's words are pySigma's `Word(alphanums + "_-")`, and a pattern's the same plus `*`
/// (sigma-1.0, "Condition grammar": the letters and digits are ASCII), so `a.b`, `é` and `a!` are
/// not one word. After the pipe of a Sigma 1 aggregation nothing is read further (`count(a.b)`),
/// and a word is every character no other token takes (`piped`).
fn is_word(c: u8, piped: bool) -> bool {
    if piped {
        !is_structural(c) && !matches!(c, b',' | b'\'' | b'"' | b'\\' | b'!')
    } else {
        c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-' | b'*')
    }
}

/// Where the run of bytes `pred` takes, from `from`, ends (at most `end`).
fn run_of(b: &[u8], from: usize, end: usize, pred: impl Fn(u8) -> bool) -> usize {
    let mut j = from;
    while j < end && b.get(j).copied().is_some_and(&pred) {
        j += 1;
    }
    j
}

/// A condition's text as tokens: words, `( ) | < <= > >= =`, trivia, and runs of what no
/// token takes.
fn split_condition(out: &mut Vec<Lexeme>, b: &[u8], start: usize, end: usize) {
    let mut i = start;
    let mut piped = false;
    while i < end {
        let c = b.get(i).copied().unwrap_or(b' ');
        let (kind, j) = match c {
            b' ' | b'\t' => (K::WHITESPACE, run_of(b, i, end, is_blank)),
            b'\r' if b.get(i + 1) == Some(&b'\n') && i + 1 < end => (K::NEWLINE, i + 2),
            b'\r' | b'\n' => (K::NEWLINE, i + 1),
            b'(' => (K::L_PAREN, i + 1),
            b')' => (K::R_PAREN, i + 1),
            b'|' => {
                piped = true;
                (K::PIPE, i + 1)
            }
            b'<' | b'>' => {
                let eq = b.get(i + 1) == Some(&b'=') && i + 1 < end;
                let kind = match (c, eq) {
                    (b'<', false) => K::LT,
                    (b'<', true) => K::LT_EQ,
                    (_, false) => K::GT,
                    (_, true) => K::GT_EQ,
                };
                (kind, i + 1 + usize::from(eq))
            }
            b'=' => (K::EQ, run_of(b, i, end, |c| c == b'=')),
            c if is_word(c, piped) => (K::NAME, run_of(b, i, end, |c| is_word(c, piped))),
            // Whatever no token takes. Bytes of a multi-byte character are all at or past 0x80
            // and none is a word or structural byte, so a run never stops inside one.
            _ => (
                K::COND_JUNK,
                run_of(b, i, end, |c| !is_word(c, piped) && !is_structural(c)),
            ),
        };
        out.push(lexeme(kind, i, j));
        i = j;
    }
}

/// A quoted condition's or field key's inside as tokens (`split`), its escapes read first:
/// `"sel and \x41"` is the words `sel`, `and` and `A`, the last written with four characters,
/// and `"Image\x7cendswith"` is `Image`, a pipe and `endswith`. YAML reads the escapes before
/// Sigma reads the words, so the tokens are cut from the text as Sigma sees it and each covers
/// the source characters it came from; the tree stays the source.
fn split_quoted(
    out: &mut Vec<Lexeme>,
    source: &str,
    start: usize,
    end: usize,
    double: bool,
    split: fn(&mut Vec<Lexeme>, &[u8], usize, usize),
) {
    let body = source.get(start..end).unwrap_or_default();
    // Without an escape the body is its own text.
    if !(if double {
        body.contains('\\')
    } else {
        body.contains("''")
    }) {
        split(out, source.as_bytes(), start, end);
        return;
    }
    let mut at = Vec::with_capacity(body.len() + 1);
    let text = if double {
        read_escapes(body, Some(&mut at))
    } else {
        read_quotes(body, Some(&mut at))
    };
    if text.is_empty() {
        // Escaped line breaks alone: they stand for nothing, and the tokens still tile the body.
        out.push(lexeme(K::WHITESPACE, start, end));
        return;
    }
    // An escaped line break stands for nothing, so the character before it covers it; before the
    // first character, that one does.
    if let Some(first) = at.first_mut() {
        *first = 0;
    }
    let mut pieces = Vec::new();
    split(&mut pieces, text.as_bytes(), 0, text.len());
    for piece in pieces {
        let (s, e) = (
            usize::from(piece.range.start()),
            usize::from(piece.range.end()),
        );
        let (Some(&from), Some(&to)) = (at.get(s), at.get(e)) else {
            continue;
        };
        out.push(Lexeme {
            kind: piece.kind,
            range: range(start + from, start + to),
        });
    }
}

/// Why YAML refuses an escape of a double-quoted scalar.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EscapeFault {
    /// No escape of YAML's: `\q`.
    Unknown,
    /// `\x`, `\u` or `\U` before fewer hexadecimal digits than it takes, which is this many.
    Digits(usize),
    /// `\u` or `\U` before a number that is no Unicode character: a surrogate, or past U+10FFFF.
    NoCharacter,
}

impl EscapeFault {
    /// The syntax error's message.
    pub(crate) fn message(self) -> &'static str {
        match self {
            Self::Unknown => {
                "unknown escape in a double-quoted string (a backslash is written `\\\\`, or in single quotes)"
            }
            Self::Digits(2) => "expected 2 hexadecimal digits after `\\x`",
            Self::Digits(4) => "expected 4 hexadecimal digits after `\\u`",
            Self::Digits(_) => "expected 8 hexadecimal digits after `\\U`",
            Self::NoCharacter => "the escape's number is no Unicode character",
        }
    }
}

/// The line break `rest` starts with and its width: as PyYAML's `scan_line_break` reads it, `\r\n`,
/// `\r`, `\n` and U+0085 are a line feed, U+2028 and U+2029 themselves.
fn line_break(rest: &str) -> Option<(char, usize)> {
    match rest.chars().next()? {
        '\r' if rest.starts_with("\r\n") => Some(('\n', 2)),
        c @ ('\r' | '\n' | '\u{85}') => Some(('\n', c.len_utf8())),
        c @ ('\u{2028}' | '\u{2029}') => Some((c, c.len_utf8())),
        _ => None,
    }
}

/// The escape `rest` starts with, a backslash its first byte: the character it stands for (`None`
/// for an escaped line break, which stands for nothing) and its width, or why YAML refuses it and
/// the width of what is wrong. The escapes are PyYAML's (`ESCAPE_REPLACEMENTS`, `ESCAPE_CODES`), and
/// a surrogate is refused as libyaml (`SigmaRule.from_yaml`'s loader) refuses it: PyYAML's Python
/// scanner makes a string that no UTF-8 can hold of it.
fn escape_at(rest: &str) -> Result<(Option<char>, usize), (EscapeFault, usize)> {
    let after = rest.get(1..).unwrap_or_default();
    let Some(marker) = after.chars().next() else {
        return Err((EscapeFault::Unknown, rest.len()));
    };
    if let Some((_, width)) = line_break(after) {
        return Ok((None, 1 + width));
    }
    let digits = match marker {
        '0' => return Ok((Some('\0'), 2)),
        'a' => return Ok((Some('\u{7}'), 2)),
        'b' => return Ok((Some('\u{8}'), 2)),
        't' | '\t' => return Ok((Some('\t'), 2)),
        'n' => return Ok((Some('\n'), 2)),
        'v' => return Ok((Some('\u{b}'), 2)),
        'f' => return Ok((Some('\u{c}'), 2)),
        'r' => return Ok((Some('\r'), 2)),
        'e' => return Ok((Some('\u{1b}'), 2)),
        ' ' | '"' | '\\' | '/' => return Ok((Some(marker), 2)),
        'N' => return Ok((Some('\u{85}'), 2)),
        '_' => return Ok((Some('\u{a0}'), 2)),
        'L' => return Ok((Some('\u{2028}'), 2)),
        'P' => return Ok((Some('\u{2029}'), 2)),
        'x' => 2,
        'u' => 4,
        'U' => 8,
        _ => return Err((EscapeFault::Unknown, 1 + marker.len_utf8())),
    };
    let hex = after.get(1..).unwrap_or_default();
    let found = hex
        .bytes()
        .take(digits)
        .take_while(u8::is_ascii_hexdigit)
        .count();
    let width = 2 + found;
    if found < digits {
        return Err((EscapeFault::Digits(digits), width));
    }
    hex.get(..digits)
        .and_then(|hex| u32::from_str_radix(hex, 16).ok())
        .and_then(char::from_u32)
        .map(|c| (Some(c), width))
        .ok_or((EscapeFault::NoCharacter, width))
}

/// The first escape YAML refuses in the double-quoted scalar `body`: where it is, and why.
pub(crate) fn bad_escape(body: &str) -> Option<(std::ops::Range<usize>, EscapeFault)> {
    let mut i = 0;
    loop {
        i += body.get(i..)?.find('\\')?;
        match escape_at(body.get(i..)?) {
            Ok((_, width)) => i += width,
            Err((fault, width)) => return Some((i..i + width, fault)),
        }
    }
}

/// A double-quoted scalar's body with its escapes read, every one of YAML 1.1's (`escape_at`). An
/// escaped line break stands for nothing, and the blanks and line breaks after it for those line
/// breaks alone, as PyYAML folds it. An escape YAML refuses, a syntax error of its own
/// ([`bad_escape`]), is kept as written. With `at`, where each byte of the result stands in `body`,
/// and one more entry, `body`'s length.
pub(crate) fn read_escapes(body: &str, mut at: Option<&mut Vec<usize>>) -> String {
    let mut out = String::with_capacity(body.len());
    let mut put = |c: char, from: usize| {
        if let Some(at) = at.as_deref_mut() {
            at.extend(std::iter::repeat_n(from, c.len_utf8()));
        }
        out.push(c);
    };
    let mut i = 0;
    while let Some(c) = body.get(i..).and_then(|rest| rest.chars().next()) {
        let escape = if c == '\\' {
            escape_at(body.get(i..).unwrap_or_default()).ok()
        } else {
            None
        };
        match escape {
            Some((Some(decoded), width)) => {
                put(decoded, i);
                i += width;
            }
            Some((None, width)) => {
                i += width;
                loop {
                    let rest = body.get(i..).unwrap_or_default();
                    i += rest.bytes().take_while(|&b| is_blank(b)).count();
                    let Some((c, width)) = body.get(i..).and_then(line_break) else {
                        break;
                    };
                    put(c, i);
                    i += width;
                }
            }
            None => {
                put(c, i);
                i += c.len_utf8();
            }
        }
    }
    if let Some(at) = at {
        at.push(body.len());
    }
    out
}

/// A single-quoted scalar's body with its `''` read as one quote; with `at` as in
/// [`read_escapes`].
pub(crate) fn read_quotes(body: &str, mut at: Option<&mut Vec<usize>>) -> String {
    let mut out = String::with_capacity(body.len());
    let mut i = 0;
    while let Some(rest) = body.get(i..).filter(|r| !r.is_empty()) {
        let c = rest.chars().next().unwrap_or('\'');
        let width = if rest.starts_with("''") {
            2
        } else {
            c.len_utf8()
        };
        if let Some(at) = at.as_deref_mut() {
            at.extend(std::iter::repeat_n(i, c.len_utf8()));
        }
        out.push(c);
        i += width;
    }
    if let Some(at) = at {
        at.push(body.len());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{EscapeFault, K, bad_escape, lex, read_escapes, split_condition, split_key};

    /// The lexemes of `source`, each its kind and text.
    fn lexed(source: &str) -> Vec<(K, &str)> {
        lex(source)
            .into_iter()
            .map(|l| {
                let range: std::ops::Range<usize> = l.range.into();
                (
                    K::from_raw(l.kind),
                    source.get(range).unwrap_or("<not a char boundary>"),
                )
            })
            .collect()
    }

    /// `split_condition`'s pieces of `text[..end]`, each its kind and text.
    fn condition(text: &str, end: usize) -> Vec<(K, &str)> {
        let mut out = Vec::new();
        split_condition(&mut out, text.as_bytes(), 0, end);
        out.into_iter()
            .map(|l| {
                let range: std::ops::Range<usize> = l.range.into();
                (
                    K::from_raw(l.kind),
                    text.get(range).unwrap_or("<past the text>"),
                )
            })
            .collect()
    }

    #[test]
    fn a_field_key_is_cut_at_its_pipes_and_an_empty_piece_has_no_token() {
        let key = |text: &'static str| -> Vec<(K, &'static str)> {
            let mut out = Vec::new();
            split_key(&mut out, text.as_bytes(), 0, text.len());
            out.into_iter()
                .map(|l| {
                    let range: std::ops::Range<usize> = l.range.into();
                    (K::from_raw(l.kind), text.get(range).unwrap_or("?"))
                })
                .collect()
        };
        assert_eq!(
            key("a|b|c"),
            [
                (K::FIELD_NAME, "a"),
                (K::PIPE, "|"),
                (K::MODIFIER, "b"),
                (K::PIPE, "|"),
                (K::MODIFIER, "c")
            ]
        );
        assert_eq!(key("a|"), [(K::FIELD_NAME, "a"), (K::PIPE, "|")]);
        assert_eq!(key("|b"), [(K::PIPE, "|"), (K::MODIFIER, "b")]);
        assert_eq!(key(""), []);
    }

    #[test]
    fn a_multi_line_token_moves_the_line_start_past_its_last_break() {
        // The dash's column is counted from the start of the scalar's last line (4), so the
        // plain scalar after it goes on over a line indented 5 and stops at one indented 4.
        assert_eq!(
            lexed("\"a\nbc\" - x\n     y\n    z\n"),
            [
                (K::DQUOTED, "\"a\nbc\""),
                (K::WHITESPACE, " "),
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "x\n     y"),
                (K::NEWLINE, "\n"),
                (K::WHITESPACE, "    "),
                (K::PLAIN, "z"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_colon_before_a_flow_indicator_is_a_colon_only_in_a_flow() {
        assert_eq!(
            lexed("[a:]"),
            [
                (K::L_BRACK, "["),
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::R_BRACK, "]"),
            ]
        );
        assert_eq!(
            lexed("{a:,b}"),
            [
                (K::L_BRACE, "{"),
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::COMMA, ","),
                (K::PLAIN, "b"),
                (K::R_BRACE, "}"),
            ]
        );
    }

    #[test]
    fn a_directive_starts_a_line_outside_a_flow() {
        assert_eq!(
            lexed("%YAML 1.2\n---\n"),
            [
                (K::DIRECTIVE, "%YAML 1.2"),
                (K::NEWLINE, "\n"),
                (K::DOC_START, "---"),
                (K::NEWLINE, "\n"),
            ]
        );
        // After a dash, and at a line's start inside a flow, a `%` is an error.
        assert_eq!(
            lexed("- %x"),
            [
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::ERROR_TOKEN, "%"),
                (K::PLAIN, "x"),
            ]
        );
        assert_eq!(
            lexed("[\n%x]"),
            [
                (K::L_BRACK, "["),
                (K::NEWLINE, "\n"),
                (K::ERROR_TOKEN, "%"),
                (K::PLAIN, "x"),
                (K::R_BRACK, "]"),
            ]
        );
    }

    #[test]
    fn a_line_break_is_two_bytes_only_as_cr_lf() {
        assert_eq!(
            lexed("a:\rb:\n\nc:\r\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::NEWLINE, "\r"),
                (K::PLAIN, "b"),
                (K::COLON, ":"),
                (K::NEWLINE, "\n"),
                (K::NEWLINE, "\n"),
                (K::PLAIN, "c"),
                (K::COLON, ":"),
                (K::NEWLINE, "\r\n"),
            ]
        );
    }

    #[test]
    fn a_tab_indents_a_blank_or_comment_line_without_an_error() {
        assert_eq!(
            lexed("a:\n\t# c\n\t\n\tb\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::NEWLINE, "\n"),
                (K::WHITESPACE, "\t"),
                (K::COMMENT, "# c"),
                (K::NEWLINE, "\n"),
                (K::WHITESPACE, "\t"),
                (K::NEWLINE, "\n"),
                (K::ERROR_TOKEN, "\t"),
                (K::PLAIN, "b"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_tag_stops_at_a_flow_indicator_only_in_a_flow() {
        assert_eq!(
            lexed("!a,b c"),
            [(K::TAG, "!a,b"), (K::WHITESPACE, " "), (K::PLAIN, "c")]
        );
        assert_eq!(
            lexed("[!a,b]"),
            [
                (K::L_BRACK, "["),
                (K::TAG, "!a"),
                (K::COMMA, ","),
                (K::PLAIN, "b"),
                (K::R_BRACK, "]"),
            ]
        );
    }

    #[test]
    fn a_key_in_a_flow_leaves_the_indentation_after_it_alone() {
        // `foo` is at the top level: a line indented by one goes on with it, as if `a` (at
        // column 1, in the flow) were not there.
        assert_eq!(
            lexed("{a: 1}\nfoo\n bar"),
            [
                (K::L_BRACE, "{"),
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "1"),
                (K::R_BRACE, "}"),
                (K::NEWLINE, "\n"),
                (K::PLAIN, "foo\n bar"),
            ]
        );
    }

    #[test]
    fn a_quoted_key_that_began_on_a_line_above_is_at_column_zero() {
        // Its value goes on over a line indented by one, though the key starts at column 2.
        for key in ["\"a\nb\"", "&x \"a\nb\""] {
            assert_eq!(
                lexed(&format!("  {key}: c\n d")).last(),
                Some(&(K::PLAIN, "c\n d")),
                "{key:?}"
            );
        }
    }

    #[test]
    fn a_colon_glued_to_a_flows_bracket_is_text() {
        // Only a quoted scalar's colon needs no blank after it.
        assert_eq!(
            lexed("[[a]:b, 'c':d]"),
            [
                (K::L_BRACK, "["),
                (K::L_BRACK, "["),
                (K::PLAIN, "a"),
                (K::R_BRACK, "]"),
                (K::PLAIN, ":b"),
                (K::COMMA, ","),
                (K::WHITESPACE, " "),
                (K::SQUOTED, "'c'"),
                (K::COLON, ":"),
                (K::PLAIN, "d"),
                (K::R_BRACK, "]"),
            ]
        );
    }

    #[test]
    fn a_plain_scalar_goes_on_past_every_kind_of_blank_line() {
        // Each break before the last line, and that line's own indentation, which decides
        // whether it goes on (`b` is deeper than the key `k`, at the margin it is not).
        for breaks in ["\n", "\r", "\r\n", "\n\n", "\n\r", "\r\n\r\n", "\n \t\r\n"] {
            let on = format!("a{breaks} b");
            assert_eq!(
                lexed(&format!("k: {on}")),
                [
                    (K::PLAIN, "k"),
                    (K::COLON, ":"),
                    (K::WHITESPACE, " "),
                    (K::PLAIN, on.as_str()),
                ],
                "{breaks:?}"
            );
            assert_eq!(
                lexed(&format!("k: a{breaks}b")).get(3),
                Some(&(K::PLAIN, "a")),
                "{breaks:?}"
            );
        }
    }

    #[test]
    fn a_block_header_takes_at_most_two_indicators() {
        assert_eq!(lexed("|+-1"), [(K::BLOCK_HEADER, "|+-"), (K::PLAIN, "1")]);
    }

    #[test]
    fn a_hexadecimal_escape_takes_no_sign() {
        assert_eq!(super::read_escapes(r"\x+1", None), r"\x+1");
        assert_eq!(super::read_escapes(r"\u+041", None), r"\u+041");
        assert_eq!(super::read_escapes(r"\x41\u0042", None), "AB");
    }

    /// `body` with its escapes read, and where each byte of the result stands.
    fn read(body: &str) -> (String, Vec<usize>) {
        let mut at = Vec::new();
        let text = read_escapes(body, Some(&mut at));
        assert_eq!(read_escapes(body, None), text, "{body:?}");
        (text, at)
    }

    /// The escapes of one character, each with what PyYAML reads it as.
    const NAMED: [(char, char); 18] = [
        ('0', '\0'),
        ('a', '\u{7}'),
        ('b', '\u{8}'),
        ('t', '\t'),
        ('\t', '\t'),
        ('n', '\n'),
        ('v', '\u{b}'),
        ('f', '\u{c}'),
        ('r', '\r'),
        ('e', '\u{1b}'),
        (' ', ' '),
        ('"', '"'),
        ('\\', '\\'),
        ('/', '/'),
        ('N', '\u{85}'),
        ('_', '\u{a0}'),
        ('L', '\u{2028}'),
        ('P', '\u{2029}'),
    ];

    #[test]
    fn every_named_escape_is_the_character_it_stands_for() {
        for (marker, c) in NAMED {
            let body = format!("x\\{marker}y");
            let mut at = vec![0];
            at.extend(vec![1; c.len_utf8()]);
            at.extend([3, 4]);
            assert_eq!(read(&body), (format!("x{c}y"), at), "{marker:?}");
            assert_eq!(bad_escape(&body), None, "{marker:?}");
        }
    }

    #[test]
    fn every_other_escape_is_unknown() {
        let known = |c: char| {
            NAMED.iter().any(|&(marker, _)| marker == c)
                || matches!(c, 'x' | 'u' | 'U' | '\n' | '\r' | '\u{85}')
        };
        for c in ('\u{1}'..='\u{ff}')
            .chain(['€', '😀'])
            .filter(|&c| !known(c))
        {
            let body = format!("x\\{c}y");
            assert_eq!(
                bad_escape(&body),
                Some((1..2 + c.len_utf8(), EscapeFault::Unknown)),
                "{c:?}"
            );
            // It is kept as written.
            assert_eq!(read(&body).0, body, "{c:?}");
        }
        assert_eq!(bad_escape("a\\"), Some((1..2, EscapeFault::Unknown)));
        assert_eq!(read("a\\"), ("a\\".to_owned(), vec![0, 1, 2]));
    }

    #[test]
    fn a_numbered_escape_takes_all_its_digits_and_no_more() {
        for (body, text, at) in [
            (r"\x413", "A3", vec![0, 4, 5]),
            (r"\xe9.", "é.", vec![0, 0, 4, 5]),
            (r"\xE9", "é", vec![0, 0, 4]),
            (r"\u00413", "A3", vec![0, 6, 7]),
            (r"\u20aC", "€", vec![0, 0, 0, 6]),
            (r"\U000000413", "A3", vec![0, 10, 11]),
            (r"-\U0001F600", "-😀", vec![0, 1, 1, 1, 1, 11]),
            // The characters around the surrogates, and the last one.
            (r"\uD7FF", "\u{d7ff}", vec![0, 0, 0, 6]),
            (r"\uE000", "\u{e000}", vec![0, 0, 0, 6]),
            (r"\U0010FFFF", "\u{10ffff}", vec![0, 0, 0, 0, 10]),
            // A decoded backslash starts no escape.
            (r"\x5cn", r"\n", vec![0, 4, 5]),
            (r"\\n", r"\n", vec![0, 2, 3]),
        ] {
            assert_eq!(read(body), (text.to_owned(), at), "{body}");
            assert_eq!(bad_escape(body), None, "{body}");
        }
    }

    #[test]
    fn a_numbered_escape_without_its_digits_or_a_character_is_refused() {
        use EscapeFault::{Digits, NoCharacter};
        for (body, at, fault) in [
            (r"a\x", 1..3, Digits(2)),
            (r"a\x4", 1..4, Digits(2)),
            (r"a\x4g", 1..4, Digits(2)),
            (r"a\x+1", 1..3, Digits(2)),
            (r"a\x4é", 1..4, Digits(2)),
            (r"a\u004", 1..6, Digits(4)),
            (r"a\u004g", 1..6, Digits(4)),
            (r"a\U0000004", 1..10, Digits(8)),
            (r"a\U0000004g", 1..10, Digits(8)),
            (r"a\uD800b", 1..7, NoCharacter),
            (r"a\uDFFFb", 1..7, NoCharacter),
            (r"a\uD83D\uDE00", 1..7, NoCharacter),
            (r"a\U0000D800b", 1..11, NoCharacter),
            (r"a\U00110000b", 1..11, NoCharacter),
            (r"a\UFFFFFFFFb", 1..11, NoCharacter),
            // The first one, past the good ones before it.
            (r"\\\x41é\q\x", 8..10, EscapeFault::Unknown),
        ] {
            assert_eq!(bad_escape(body), Some((at, fault)), "{body}");
        }
        assert_eq!(read(r"a\uD800b").0, r"a\uD800b");
    }

    #[test]
    fn an_escaped_line_break_folds_as_pyyaml_folds_it() {
        for (body, text, at) in [
            ("a\\\nb", "ab", vec![0, 3, 4]),
            ("a\\\n \t b", "ab", vec![0, 6, 7]),
            ("a\\\r\n  b", "ab", vec![0, 6, 7]),
            ("a\\\r  b", "ab", vec![0, 5, 6]),
            ("a\\\u{85} b", "ab", vec![0, 5, 6]),
            ("a\\\u{2028} b", "ab", vec![0, 6, 7]),
            ("a\\\u{2029}b", "ab", vec![0, 5, 6]),
            // The blanks before the backslash stay, and those an escape spells after it.
            ("a \\\n  b", "a b", vec![0, 1, 6, 7]),
            ("a\\\n  \\  b", "a  b", vec![0, 5, 7, 8, 9]),
            // Each line break after it is one, and the blanks around them are none.
            ("a\\\n\nb", "a\nb", vec![0, 3, 4, 5]),
            ("a\\\n  \t \n  b", "a\nb", vec![0, 7, 10, 11]),
            ("a\\\r\n\r\n b", "a\nb", vec![0, 4, 7, 8]),
            ("a\\\r\r b", "a\nb", vec![0, 3, 5, 6]),
            (
                "\\\n\u{2028}\u{2029}\u{85}b",
                "\u{2028}\u{2029}\nb",
                vec![2, 2, 2, 5, 5, 5, 8, 10, 11],
            ),
            // At either end, and alone.
            ("\\\n  b", "b", vec![4, 5]),
            ("a\\\n  ", "a", vec![0, 5]),
            ("\\\n ", "", vec![3]),
        ] {
            assert_eq!(read(body), (text.to_owned(), at), "{body:?}");
            assert_eq!(bad_escape(body), None, "{body:?}");
        }
    }

    #[test]
    fn each_fault_has_its_message() {
        for (fault, message) in [
            (
                EscapeFault::Unknown,
                "unknown escape in a double-quoted string (a backslash is written `\\\\`, or in single quotes)",
            ),
            (
                EscapeFault::Digits(2),
                "expected 2 hexadecimal digits after `\\x`",
            ),
            (
                EscapeFault::Digits(4),
                "expected 4 hexadecimal digits after `\\u`",
            ),
            (
                EscapeFault::Digits(8),
                "expected 8 hexadecimal digits after `\\U`",
            ),
            (
                EscapeFault::NoCharacter,
                "the escape's number is no Unicode character",
            ),
        ] {
            assert_eq!(fault.message(), message);
        }
    }

    #[test]
    fn a_sigil_without_a_name_is_an_error() {
        assert_eq!(
            lexed("- & *\n- &a *b\n"),
            [
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::ERROR_TOKEN, "&"),
                (K::WHITESPACE, " "),
                (K::ERROR_TOKEN, "*"),
                (K::NEWLINE, "\n"),
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::ANCHOR, "&a"),
                (K::WHITESPACE, " "),
                (K::ALIAS, "*b"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_top_level_plain_scalar_goes_on_at_the_margin() {
        assert_eq!(lexed("a\nb\n"), [(K::PLAIN, "a\nb"), (K::NEWLINE, "\n")]);
        // An indented `---` is text of the scalar, a `---` at the margin a marker.
        assert_eq!(
            lexed("- a\n  --- b\n---\n"),
            [
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "a\n  --- b"),
                (K::NEWLINE, "\n"),
                (K::DOC_START, "---"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_block_body_starts_after_its_headers_line_break() {
        assert_eq!(
            lexed("a: |\n\n  x\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::NEWLINE, "\n"),
                (K::BLOCK_BODY, "\n  x"),
                (K::NEWLINE, "\n"),
            ]
        );
        assert_eq!(
            lexed("a: |\r  x\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::NEWLINE, "\r"),
                (K::BLOCK_BODY, "  x"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_condition_reads_cr_lf_as_one_break_inside_its_range() {
        // The break at offset 1: an end moved back from it underflows, never loops.
        assert_eq!(
            condition("a\r\nb", 4),
            [(K::NAME, "a"), (K::NEWLINE, "\r\n"), (K::NAME, "b")]
        );
        // The range ends between the `\r` and the `\n`: the break is the `\r` alone.
        assert_eq!(
            condition("abc\r\n", 4),
            [(K::NAME, "abc"), (K::NEWLINE, "\r")]
        );
    }

    #[test]
    fn a_question_mark_is_an_explicit_key_only_in_a_block_before_a_blank() {
        assert_eq!(lexed("?x"), [(K::PLAIN, "?x")]);
        assert_eq!(
            lexed("[? a]"),
            [(K::L_BRACK, "["), (K::PLAIN, "? a"), (K::R_BRACK, "]")]
        );
    }

    #[test]
    fn a_colon_right_after_a_quote_or_before_a_bracket_is_text_in_a_block() {
        assert_eq!(lexed("\"a\":x"), [(K::DQUOTED, "\"a\""), (K::PLAIN, ":x")]);
        assert_eq!(
            lexed("a: :]"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::PLAIN, ":]"),
            ]
        );
    }

    #[test]
    fn a_block_header_has_a_body_only_before_a_line_break_or_a_comment() {
        // `#` right after the header is no comment, and text after a blank no body.
        assert_eq!(
            lexed("a: |#\n  x\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::COMMENT, "#"),
                (K::NEWLINE, "\n"),
                (K::WHITESPACE, "  "),
                (K::PLAIN, "x"),
                (K::NEWLINE, "\n"),
            ]
        );
        assert_eq!(
            lexed("a: | x\n  y\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "x\n  y"),
                (K::NEWLINE, "\n"),
            ]
        );
        // A comment after a blank leaves the body to the next lines.
        let body = lexed("a: | #c\n  x\n");
        assert!(body.contains(&(K::COMMENT, "#c")), "{body:?}");
        assert!(
            body.iter()
                .any(|(k, t)| *k == K::BLOCK_BODY && t.contains('x')),
            "{body:?}"
        );
    }

    #[test]
    fn a_comparison_takes_an_equals_sign_only_right_after_it_and_in_range() {
        assert_eq!(
            condition("a<b", 3),
            [(K::NAME, "a"), (K::LT, "<"), (K::NAME, "b")]
        );
        assert_eq!(
            condition("a<=b", 4),
            [(K::NAME, "a"), (K::LT_EQ, "<="), (K::NAME, "b")]
        );
        // The `=` past the condition's end is not the comparison's.
        assert_eq!(condition("a<=", 2), [(K::NAME, "a"), (K::LT, "<")]);
    }

    #[test]
    fn a_run_of_junk_stops_at_a_word_or_a_structural_byte() {
        assert_eq!(
            condition("a !! b", 6),
            [
                (K::NAME, "a"),
                (K::WHITESPACE, " "),
                (K::COND_JUNK, "!!"),
                (K::WHITESPACE, " "),
                (K::NAME, "b"),
            ]
        );
        assert_eq!(condition("!b", 2), [(K::COND_JUNK, "!"), (K::NAME, "b")]);
    }

    #[test]
    fn a_single_quoted_body_reads_a_doubled_quote_as_one() {
        assert_eq!(super::read_quotes("a''b", None), "a'b");
        assert_eq!(super::read_quotes("ab", None), "ab");
        assert_eq!(super::read_quotes("", None), "");
    }

    #[test]
    fn a_colon_without_a_blank_after_it_starts_a_plain_scalar() {
        assert_eq!(
            lexed("a: :x\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::PLAIN, ":x"),
                (K::NEWLINE, "\n"),
            ]
        );
        // In a flow collection, a quoted key's colon needs no blank.
        assert_eq!(
            lexed("{\"a\":b}\n"),
            [
                (K::L_BRACE, "{"),
                (K::DQUOTED, "\"a\""),
                (K::COLON, ":"),
                (K::PLAIN, "b"),
                (K::R_BRACE, "}"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_dash_is_an_entry_only_in_a_block_and_before_a_blank() {
        assert_eq!(lexed("-x\n"), [(K::PLAIN, "-x"), (K::NEWLINE, "\n")]);
        assert_eq!(
            lexed("[- a]\n"),
            [
                (K::L_BRACK, "["),
                (K::PLAIN, "- a"),
                (K::R_BRACK, "]"),
                (K::NEWLINE, "\n"),
            ]
        );
        assert_eq!(
            lexed("- a\n"),
            [
                (K::DASH, "-"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "a"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_verbatim_tag_runs_to_its_closing_angle_bracket() {
        assert_eq!(
            lexed("a: !<tag:x> b\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::TAG, "!<tag:x>"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "b"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    /// #5468: the line break after a `!<` that no `>` closes was taken into the
    /// tag, `\n` or the `\r` of `\r\n`, so the next line did not start a line.
    #[test]
    fn a_verbatim_tag_left_open_ends_with_its_line() {
        for end in ["\n", "\r\n", "\r"] {
            assert_eq!(
                lexed(&format!("!<a{end}- b")),
                [
                    (K::TAG, "!<a"),
                    (K::NEWLINE, end),
                    (K::DASH, "-"),
                    (K::WHITESPACE, " "),
                    (K::PLAIN, "b"),
                ]
            );
        }
        assert_eq!(lexed("!<"), [(K::TAG, "!<")]);
    }

    /// The text of the one plain scalar after `a: `.
    fn value(source: &str) -> Vec<(K, &str)> {
        lexed(source).into_iter().skip(3).collect()
    }

    #[test]
    fn a_plain_scalar_goes_on_over_indented_lines() {
        assert_eq!(
            value("a: b\n  c\n"),
            [(K::PLAIN, "b\n  c"), (K::NEWLINE, "\n")]
        );
        // Blanks, a tab among them, at the end of the line.
        assert_eq!(
            value("a: b \t \n  c\n"),
            [(K::PLAIN, "b \t \n  c"), (K::NEWLINE, "\n")]
        );
        // A blank line inside it.
        assert_eq!(
            value("a: b\n\n  c\n"),
            [(K::PLAIN, "b\n\n  c"), (K::NEWLINE, "\n")]
        );
        // A tab after the indentation's spaces.
        assert_eq!(
            value("a: b\n \tc\n"),
            [(K::PLAIN, "b\n \tc"), (K::NEWLINE, "\n")]
        );
        // A line indented by a tab alone is not indented: the scalar ends.
        assert_eq!(
            value("a: b\n\tc\n"),
            [
                (K::PLAIN, "b"),
                (K::NEWLINE, "\n"),
                (K::ERROR_TOKEN, "\t"),
                (K::PLAIN, "c"),
                (K::NEWLINE, "\n"),
            ]
        );
    }

    #[test]
    fn a_plain_scalar_in_a_flow_goes_on_over_a_line_that_starts_with_text() {
        assert!(lexed("a: [b\n  c]\n").contains(&(K::PLAIN, "b\n  c")));
        // A line that starts with a flow indicator ends it.
        assert!(lexed("a: [b\n  ]\n").contains(&(K::PLAIN, "b")));
    }

    #[test]
    fn a_key_with_blanks_before_its_colon_sets_the_column_of_its_value() {
        // `a`'s column (2) bounds its value: the next line at 2 is no continuation of `b`.
        let key = lexed("x:\n  a : b\n  c\n");
        assert!(key.contains(&(K::PLAIN, "b")), "{key:?}");
        assert!(!key.contains(&(K::PLAIN, "b\n  c")), "{key:?}");
    }

    #[test]
    fn a_document_marker_ends_a_block_scalar_at_the_margin() {
        for (source, marker, kind) in [
            ("--- |\nfoo\n---\nbar\n", "---", K::DOC_START),
            ("--- |\nfoo\n...\nbar\n", "...", K::DOC_END),
        ] {
            assert_eq!(
                lexed(source),
                [
                    (K::DOC_START, "---"),
                    (K::WHITESPACE, " "),
                    (K::BLOCK_HEADER, "|"),
                    (K::NEWLINE, "\n"),
                    (K::BLOCK_BODY, "foo"),
                    (K::NEWLINE, "\n"),
                    (kind, marker),
                    (K::NEWLINE, "\n"),
                    (K::PLAIN, "bar"),
                    (K::NEWLINE, "\n"),
                ],
                "{source:?}"
            );
        }
    }

    #[test]
    fn a_block_body_is_indented_deeper_than_its_key() {
        assert_eq!(
            lexed("a: |\nb: 1\n"),
            [
                (K::PLAIN, "a"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::BLOCK_HEADER, "|"),
                (K::NEWLINE, "\n"),
                (K::PLAIN, "b"),
                (K::COLON, ":"),
                (K::WHITESPACE, " "),
                (K::PLAIN, "1"),
                (K::NEWLINE, "\n"),
            ]
        );
        assert_eq!(
            lexed("a: |\n b\n").get(4..),
            Some(
                [
                    (K::NEWLINE, "\n"),
                    (K::BLOCK_BODY, " b"),
                    (K::NEWLINE, "\n")
                ]
                .as_slice()
            )
        );
    }

    /// #5053: with no key before its colon, a value's text is deeper than the colon, so a line at
    /// the colon's column is no part of it. PyYAML reads the explicit keys here so.
    #[test]
    fn a_value_with_no_key_before_its_colon_is_indented_deeper_than_the_colon() {
        let body = |source: &str| {
            let tokens = lexed(source);
            let found = tokens.iter().find(|(k, _)| *k == K::BLOCK_BODY);
            found.map(|(_, text)| (*text).to_owned())
        };
        for source in [
            ": |\n# note",
            "&a !!str : |\n# note",
            "- : |\n  # note",
            "? a\n: |\n# note",
            "? - a\n: |\n# note",
            // The colon is the first of a mapping in the value of another.
            "? a\n: : |\n  # note",
            "? a\n: !!str : |\n  # note",
            "? - a\n: &x : |\n  # note",
        ] {
            assert_eq!(body(source), None, "{source:?}");
            assert_eq!(lexed(source).last(), Some(&(K::COMMENT, "# note")));
        }
        assert_eq!(body(": |\n x\n# note").as_deref(), Some(" x"));
        // The list in the key is deeper than the text, and the colon is not.
        assert_eq!(body("? - a\n: |\n x\n# note").as_deref(), Some(" x"));
        assert_eq!(body("  ? a\n  : |\n   x\n  b: 1").as_deref(), Some("   x"));
        // A key before the colon: the key's column counts, not the colon's.
        assert_eq!(body("a : |\n x\n").as_deref(), Some(" x"));
        assert_eq!(body("&a 'b' : |\n x\n").as_deref(), Some(" x"));
    }

    #[test]
    fn an_indentation_indicator_sets_the_bodys_indentation() {
        assert_eq!(
            lexed("--- |2\n  a\n b\n").get(4..6),
            Some([(K::BLOCK_BODY, "  a"), (K::NEWLINE, "\n")].as_slice())
        );
        assert_eq!(
            lexed("--- |1\n  a\n b\n").get(4..6),
            Some([(K::BLOCK_BODY, "  a\n b"), (K::NEWLINE, "\n")].as_slice())
        );
    }

    #[test]
    fn three_dashes_or_dots_before_text_are_no_marker() {
        for (source, body) in [
            ("--- |\nfoo\n...x\n", "foo\n...x"),
            ("--- |\nfoo\n---x\n", "foo\n---x"),
        ] {
            assert_eq!(
                lexed(source).get(4..),
                Some([(K::BLOCK_BODY, body), (K::NEWLINE, "\n")].as_slice()),
                "{source:?}"
            );
        }
    }

    #[test]
    fn a_block_body_reads_every_kind_of_line_break() {
        for (source, body, last) in [
            ("--- |\n a\n\r b\n", " a\n\r b", "\n"),
            ("--- |\n a\r b\n", " a\r b", "\n"),
            ("--- |\r\n a\r\n b\r\n", " a\r\n b", "\r\n"),
        ] {
            let lexemes = lexed(source);
            assert_eq!(
                lexemes.get(4..),
                Some([(K::BLOCK_BODY, body), (K::NEWLINE, last)].as_slice()),
                "{source:?}"
            );
        }
    }

    #[test]
    fn a_condition_piece_stays_inside_its_scalar() {
        // `}` would be junk, but it is past the end of the condition.
        assert_eq!(condition("a!}", 2), [(K::NAME, "a"), (K::COND_JUNK, "!")]);
        assert_eq!(condition("a<=", 2), [(K::NAME, "a"), (K::LT, "<")]);
        assert_eq!(condition("a<=", 3), [(K::NAME, "a"), (K::LT_EQ, "<=")]);
        // The `=` before a `<` is its own piece.
        assert_eq!(
            condition("a =<1", 5),
            [
                (K::NAME, "a"),
                (K::WHITESPACE, " "),
                (K::EQ, "="),
                (K::LT, "<"),
                (K::NAME, "1"),
            ]
        );
        assert_eq!(condition(">=2", 3), [(K::GT_EQ, ">="), (K::NAME, "2")]);
    }
}
