//! The KQL parser on `opentide-parse` (#1230): recursive descent, with the
//! expressions by precedence climbing. `kql.ungram` is the shape of the
//! tree it builds.
//!
//! A word is a keyword only where the grammar takes one (the lexer reads
//! every word as the kind its text names): where a name is wanted, any
//! word is one, and the parser relabels it `IDENT` ([`P::bump_as`]).
//!
//! Proved (docs/internal/proofs.md): the parser accepts exactly the queries
//! `crate::grammar`, the grammar as a specification, does, but for a parse that
//! hits a limit, given which quoted names are read as an index ([`parse`]). Each
//! function's contract names the rule it reads. Not proved
//! yet, and trusted to be functions of the tokens: a pipeline's source and its
//! operators (`source`, `stage`, `table_literal`).

pub(crate) mod expr;
pub(crate) mod reserved;
mod statement;
mod tabular;
#[cfg(test)]
mod tests;

use self::reserved::Place;
#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::input;
#[cfg(verus_keep_ghost)]
use crate::lexer::lexemes_of;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Grammar, Marker, Parse, Parser, TokenSet, build};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, group_follows, kinds_of, lemma_tokens_in, limited, touching, unread,
};
use rowan::TextSize;
use vstd::prelude::*;

/// The deepest nesting of expressions and sub-pipelines the parser takes
/// (tree-sitter took 35 on a 1 MB stack). Past it: one error and the rest
/// of the input in one error node.
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 256;

#[verus_spec(ensures
    GRAMMAR.eof.0 == K::EOF.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::COMMENT]),
    max_depth: MAX_DEPTH,
};

/// Parses `source` into a lossless tree and its syntax errors.
///
/// A keyword is a name where the grammar wants one, and the lexer cannot tell
/// whether `['x']` after it is a quoted name (`project ['x']`) or an index
/// (`where step ['x']`, `step` a column). It reads a quoted name; where the
/// parser then finds one right after an expression, the text is lexed again
/// with an index there and parsed again (rare: a keyword used as a column and
/// indexed), as the old grammar read it. After a value it reads an index, and
/// where the parser wants a name there (`mv-expand kind=array ['x']`) the text
/// is lexed again with a name.
///
/// It lexes five times at most, so a query with more such places than the passes
/// find is refused though Kusto takes it (#5430). The theorem speaks of the last
/// pass, for some places: it does not say that none is left.
#[verus_spec(r =>
    ensures
        exists|index_at: Seq<TextSize>|
            verdict(r, g::tokens(source@, #[trigger] lexemes_of(source@, index_at))),
)]
pub(crate) fn parse(source: &str) -> Parse {
    count_parse();
    let mut index_at = Vec::new();
    let mut again = 4u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases again))]
    loop {
        let (parse, found) = parse_at(source, &index_at);
        if again == 0 || found.is_empty() || parse.errors.is_empty() {
            return parse;
        }
        merge(&mut index_at, found);
        again -= 1;
    }
}

/// Parses `source` with the brackets at `index_at` read the other way: its tree, and the
/// places it wants read again.
#[verus_spec(r =>
    ensures
        verdict(r.0, g::tokens(source@, lexemes_of(source@, index_at@))),
)]
fn parse_at(source: &str, index_at: &[TextSize]) -> (Parse, Vec<TextSize>) {
    let grammar = GRAMMAR;
    let input = input(source, index_at, grammar);
    proof! {
        reveal(lexed);
        lemma_tokens_in(source@, lexemes_of(source@, index_at@), g::unread());
    }
    let mut p = P::new(Parser::new(&input));
    statement::source_file(&mut p);
    let P(parser, flood) = p;
    (build(&input, parser.finish()), flood.index_at)
}

/// Adds `found` to `index_at`, sorted, so that the lexer finds a place by binary search: a
/// query with many of them is not re-lexed in quadratic time. Claims nothing: the proof holds
/// for any places.
#[verus_verify(external_body)]
fn merge(index_at: &mut Vec<TextSize>, found: Vec<TextSize>) {
    index_at.extend(found);
    index_at.sort_unstable();
    index_at.dedup();
}

/// Counts a parse of this thread. Claims nothing: a test reads the count.
#[verus_verify(external_body)]
fn count_parse() {
    PARSES.with(|n| n.set(n.get() + 1));
}

thread_local! {
    /// The parses this thread ran: what the parse-once memo's test counts.
    static PARSES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The last text parsed through [`parse_once`], and its parse.
    static LAST: std::cell::RefCell<Option<(String, Parse)>> = const { std::cell::RefCell::new(None) };
}

/// [`parse`], memoised for the last text: an analysis, its hover, its
/// completions and its column pass on one text parse it once (an editor asks
/// for them in a row on the same document). The green tree is shared, not
/// copied.
pub(crate) fn parse_once(source: &str) -> Parse {
    if let Some(hit) = LAST.with(|last| {
        last.borrow()
            .as_ref()
            .filter(|(text, _)| text == source)
            .map(|(_, parse)| parse.clone())
    }) {
        return hit;
    }
    let parse = parse(source);
    LAST.with(|last| *last.borrow_mut() = Some((source.to_owned(), parse.clone())));
    parse
}

/// How many times this thread has parsed a text (not counting memo hits).
pub(crate) fn parse_count() -> u64 {
    PARSES.with(std::cell::Cell::get)
}

/// The toolkit's parser, spoken in this language's kinds.
#[verus_verify]
pub struct P<'i>(pub Parser<'i>, pub Flood);

/// What keeps a run of unexpected tokens to one error: the tokens consumed
/// so far, and how many had been when the last error was recorded.
#[verus_verify]
pub struct Flood {
    /// The tokens consumed so far.
    pub consumed: u64,
    /// How many had been at the last error.
    pub last_error: Option<u64>,
    /// Where a quoted name stands right after an expression, or an index where
    /// a name is wanted ([`parse`]): the places the lexer reads again.
    pub index_at: Vec<TextSize>,
}

#[verus_verify]
impl Flood {
    /// Has the lexer read the token at `range` again. Trusted to touch nothing
    /// else: rowan's ranges are outside the proof.
    // unproved(library): it hands rowan's offset on to the lexer
    #[verus_verify(external_body)]
    #[verus_spec(ensures final(self).last_error == old(self).last_error)]
    fn reread(&mut self, range: Option<rowan::TextRange>) {
        self.index_at.extend(range.map(|range| range.start()));
    }
}

/// The first `|` and the first `,` that stand directly in a group, as
/// [`P::paren_is_tabular`] finds them.
#[verus_verify]
#[derive(Clone, Copy)]
struct Marks {
    pipe: Option<usize>,
    comma: Option<usize>,
}

/// The message for a `kind` that is not there. Claims nothing: no proof reads a
/// message.
#[verus_verify(external_body)]
fn missing(kind: K) -> String {
    kind.describe()
}

/// Whether a hyphen is in `text`. Claims nothing: it only picks the message of an
/// error.
#[verus_verify(external_body)]
fn hyphenated(text: &str) -> bool {
    text.contains('-')
}

/// Whether `text` has only the characters of a name. Trusted, as the texts are.
// unproved(library): `str::bytes` with `all` has no contract in vstd; stated in
// full, and held by `the_trusted_reads_of_a_text_are_as_stated`
#[inline]
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::plain(text@))]
fn plain(text: &str) -> bool {
    text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

#[verus_verify]
impl<'i> P<'i> {
    #[verus_spec(r => ensures r.0 == parser, r.1.last_error is None)]
    fn new(parser: Parser<'i>) -> Self {
        let flood = Flood {
            consumed: 0,
            last_error: None,
            index_at: Vec::new(),
        };
        Self(parser, flood)
    }
}

#[verus_verify]
impl P<'_> {
    /// Records `message`, unless it continues a run of errors ([`P::flooding`]):
    /// `- - - a`, `,,,,` and `++++` are one error, not one per token (the
    /// first says where the query went wrong, the rest only repeat it).
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    fn report(&mut self, message: &str) {
        if !self.flooding() {
            self.0.error(message);
        }
    }

    /// Whether an error here continues the run of the last one (it came at
    /// most two tokens later); either way, the run now ends here.
    #[verus_spec(r =>
        requires
            ready(*old(self)),
        ensures
            final(self).0 == old(self).0,
            r ==> bad(old(self)@),
    )]
    fn flooding(&mut self) -> bool {
        let flooding = match self.1.last_error {
            Some(at) => self.1.consumed <= at.saturating_add(2),
            None => false,
        };
        self.1.last_error = Some(self.1.consumed);
        flooding
    }

    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            forall|k: K|
                #![trigger g::on(self@.toks, self@.pos + n, k)]
                read(k) ==> self@.cut() || g::on(self@.toks, self@.pos + n, k) == (r == k),
            read(r) ==> self@.live() && self@.pos + n < self@.toks.len() && g::on(self@.toks, self@.pos + n, r),
            g::wordy(r.code()) ==> read(r),
            self@.cut() || self@.pos + n < self@.toks.len() && g::wordy(self@.toks[self@.pos + n].kind.0) == g::wordy(r.code())
                || self@.pos + n >= self@.toks.len() && !g::wordy(r.code()),
            r != K::EOF ==> self@.pos + n < self@.toks.len(),
            r == K::EOF ==> self@.cut() || self@.pos + n >= self@.toks.len(),
    )]
    pub(crate) fn nth(&self, n: usize) -> K {
        let kind = K::from_raw(self.0.nth(n));
        proof! {
            lemma_kinds();
            reveal(lexed);
            let raw = self@.kind(n as int).0;
            if self@.pos + n < self@.toks.len() && K::foreign(raw) {
                lemma_foreign(raw);
            }
        }
        kind
    }

    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            forall|k: K|
                #![trigger g::on(self@.toks, self@.pos, k)]
                read(k) ==> self@.cut() || g::on(self@.toks, self@.pos, k) == (r == k),
            read(r) ==> self@.live() && self@.pos < self@.toks.len() && g::on(self@.toks, self@.pos, r),
            g::wordy(r.code()) ==> read(r),
            self@.cut() || self@.pos < self@.toks.len() && g::wordy(self@.toks[self@.pos].kind.0) == g::wordy(r.code())
                || self@.pos >= self@.toks.len() && !g::wordy(r.code()),
    )]
    pub(crate) fn current(&self) -> K {
        self.nth(0)
    }

    #[verus_spec(r =>
        requires
            ready(*old(self)),
            read(kind),
        ensures
            ready(*final(self)),
            final(self)@.quiet(old(self)@),
            r ==> final(self)@.live() && g::on(old(self)@.toks, old(self)@.pos, kind),
            !r ==> final(self)@.halted || !g::on(old(self)@.toks, old(self)@.pos, kind),
    )]
    pub(crate) fn at(&mut self, kind: K) -> bool {
        self.0.at(kind.raw())
    }

    #[verus_spec(requires ready(*self))]
    pub(crate) fn current_range(&self) -> Option<rowan::TextRange> {
        self.0.current_range()
    }

    /// Whether the token `n` ahead and the one after it touch: no blank or
    /// comment between them.
    #[verus_spec(r =>
        requires
            ready(*self),
            n < 0xffff,
        ensures
            self@.cut() || r == touching(self@.toks, self@.pos + n),
    )]
    pub(crate) fn touches(&self, n: usize) -> bool {
        self.0.touches(n)
    }

    /// Notes a quoted name right after an expression: the old grammar read
    /// it as an index ([`parse`]).
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@ == old(self)@,
    )]
    pub(crate) fn quoted_name_after_value(&mut self) {
        if matches!(self.current(), K::QUOTED_IDENT) {
            self.1.reread(self.current_range());
        }
    }

    /// Whether an operator's name with a hyphen (`top-nested`) is here, which
    /// Kusto reads as one word and as no name (#5314).
    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            r ==> self@.live(),
    )]
    pub(crate) fn at_hyphen_keyword(&self) -> bool {
        self.current().is_word() && hyphenated(self.0.current_text())
    }

    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            !r ==> self@.live(),
            r ==> self@.cut() || self@.pos == self@.toks.len(),
    )]
    pub(crate) fn at_eof(&self) -> bool {
        proof! { reveal(lexed); }
        self.0.at_eof()
    }

    #[verus_spec(r =>
        requires
            ready(*old(self)),
            read(kind),
        ensures
            ready(*final(self)),
            r ==> old(self)@.live() && final(self)@.steps(old(self)@) && g::on(old(self)@.toks, old(self)@.pos, kind),
            !r ==> final(self)@.quiet(old(self)@) && (final(self)@.halted || !g::on(old(self)@.toks, old(self)@.pos, kind)),
    )]
    pub(crate) fn eat(&mut self, kind: K) -> bool {
        let found = self.0.eat(kind.raw());
        if found {
            self.1.consumed = self.1.consumed.saturating_add(1);
        }
        found
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.steps(old(self)@),
    )]
    pub(crate) fn bump(&mut self) {
        self.1.consumed = self.1.consumed.saturating_add(1);
        self.0.bump();
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.steps(old(self)@),
    )]
    pub(crate) fn bump_as(&mut self, kind: K) {
        self.1.consumed = self.1.consumed.saturating_add(1);
        self.0.bump_as(kind.raw());
    }

    /// Consumes `kind`, or records "expected ..." without consuming.
    #[verus_spec(r =>
        requires
            ready(*old(self)),
            read(kind),
        ensures
            ready(*final(self)),
            r ==> old(self)@.live() && final(self)@.steps(old(self)@) && g::on(old(self)@.toks, old(self)@.pos, kind),
            !r ==> final(self)@.pos == old(self)@.pos && broke(final(self)@, old(self)@) && (
            final(self)@.cut() || !g::on(old(self)@.toks, old(self)@.pos, kind)),
    )]
    pub(crate) fn expect(&mut self, kind: K) -> bool {
        let found = self.eat(kind);
        if !found {
            self.expected(&missing(kind));
        }
        found
    }

    /// Records "expected *what*" ([`P::report`]'s way): an error whose
    /// message says what was expected, which `diagnose` then leaves as it is.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    pub(crate) fn expected(&mut self, what: &str) {
        self.note_open_name();
        if !self.flooding() {
            self.0.expected(what);
        }
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    pub(crate) fn error(&mut self, message: &str) {
        self.report(message);
    }

    /// Records `message` (unless [`P::report`] would not) and wraps the tokens
    /// up to one in `stop` in an error node.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
    )]
    pub(crate) fn err_until(&mut self, message: &str, stop: TokenSet) {
        self.note_open_name();
        if self.flooding() {
            let m = self.0.start();
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.0.wf(),
                    self@.follows(old(self)@),
                    self@.level(old(self)@),
                    bad(old(self)@),
                decreases self@.left(),
            ))]
            while !self.0.at_eof() && !stop.contains(self.0.current()) {
                self.0.bump();
            }
            m.complete(&mut self.0, K::ERROR.raw());
        } else {
            self.0.err_until(message, stop);
        }
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.opened(old(self)@),
    )]
    pub(crate) fn start(&mut self) -> Marker {
        self.0.start()
    }

    /// Lets go of a node `start` opened: what it took stays in the node
    /// around it.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@ == old(self)@,
    )]
    pub(crate) fn abandon(&mut self, marker: Marker) {
        marker.abandon(&mut self.0);
    }

    #[verus_spec(r =>
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.follows(old(self)@),
            r ==> final(self)@.pos == old(self)@.pos && final(self)@.kept(old(self)@),
            r ==> final(self)@.depth == old(self)@.depth + 1,
            !r ==> final(self)@.cut() && final(self)@.ended(),
    )]
    pub(crate) fn enter(&mut self) -> bool {
        self.0.enter()
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.follows(old(self)@),
            final(self)@.pos == old(self)@.pos,
            final(self)@.errors == old(self)@.errors,
            final(self)@.halted == old(self)@.halted,
            final(self)@.depth == if old(self)@.depth > 0 {
                old(self)@.depth - 1
            } else {
                0
            },
    )]
    pub(crate) fn exit(&mut self) {
        self.0.exit();
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@ == old(self)@,
    )]
    pub(crate) fn done(&mut self, marker: Marker, kind: K) -> CompletedMarker {
        marker.complete(&mut self.0, kind.raw())
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.opened(old(self)@),
    )]
    pub(crate) fn precede(&mut self, done: CompletedMarker) -> Marker {
        done.precede(&mut self.0)
    }

    /// The text of the token `n` ahead.
    #[verus_spec(r =>
        requires
            self.0.wf(),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            self@.cut() || r@ == g::text(self@.toks, self@.pos + n),
    )]
    pub(crate) fn nth_text(&self, n: usize) -> &str {
        self.0.nth_text(n)
    }

    /// Whether the token `n` ahead is a word that can be a name: an
    /// identifier, or a keyword spelled like one (`has` is a column when no
    /// operator can come, `!has` never is).
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r ==> self@.live() && self@.pos + n < self@.toks.len(),
            self@.cut() || r == g::name(self@.toks, self@.pos + n),
    )]
    pub(crate) fn name_at(&self, n: usize) -> bool {
        let kind = self.nth(n);
        matches!(kind, K::IDENT) || (kind.is_word() && plain(self.0.nth_text(n)))
    }

    /// Whether the token `n` ahead can be a name, bracketed or not: Kusto
    /// takes `['f']` wherever a query names something, as it takes `f`
    /// (#4879). Not a type, a chart or an option's own name, which are words.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r ==> self@.live() && self@.pos + n < self@.toks.len(),
            self@.cut() || r == g::any_name(self@.toks, self@.pos + n),
    )]
    pub(crate) fn any_name_at(&self, n: usize) -> bool {
        self.name_at(n) || matches!(self.nth(n), K::QUOTED_IDENT)
    }

    /// Whether a call starts at the token `n` ahead: `f(`, `['f'](`.
    #[verus_spec(r =>
        requires
            ready(*self),
            n < 0xffff,
        ensures
            r ==> self@.live(),
            self@.cut() || r == (g::any_name(self@.toks, self@.pos + n) && g::on(
                self@.toks,
                self@.pos + n + 1,
                K::L_PAREN,
            )),
    )]
    pub(crate) fn call_at(&self, n: usize) -> bool {
        matches!(self.nth(n + 1), K::L_PAREN) && self.any_name_at(n)
    }

    /// Consumes the name at the front, for which [`P::any_name_at`] holds.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.steps(old(self)@),
    )]
    pub(crate) fn bump_any_name(&mut self) {
        if matches!(self.current(), K::QUOTED_IDENT) {
            self.bump();
        } else {
            self.bump_as(K::IDENT);
        }
    }

    /// Whether a bracketed name starts here as the three tokens the lexer
    /// makes of it after a value or a dot, where a `[` is an index.
    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            r ==> self@.live(),
            self@.cut() || r == g::open_name(self@.toks, self@.pos),
    )]
    pub(crate) fn at_open_name(&self) -> bool {
        matches!(self.current(), K::L_BRACKET)
            && matches!(self.nth(1), K::STRING)
            && matches!(self.nth(2), K::R_BRACKET)
    }

    /// Consumes the three tokens of [`P::at_open_name`], when it holds.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.follows(old(self)@),
            final(self)@.level(old(self)@),
    )]
    pub(crate) fn eat_open_name(&mut self) -> bool {
        let found = self.at_open_name();
        if found {
            self.bump();
            self.bump();
            self.bump();
        }
        found
    }

    /// Reports the bracketed name of [`P::at_open_name`], which the lexer
    /// then reads again as a name ([`parse`]).
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    pub(crate) fn reread_name(&mut self) {
        self.expected("a name");
    }

    /// Notes where an error is a bracketed name the lexer read as an index.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@ == old(self)@,
    )]
    fn note_open_name(&mut self) {
        if self.at_open_name() {
            self.1.reread(self.current_range());
        }
    }

    /// Consumes a word as an identifier, or records "expected a name".
    #[verus_spec(r =>
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            named(final(self)@, old(self)@, r, g::name(old(self)@.toks, old(self)@.pos)),
    )]
    pub(crate) fn expect_name(&mut self) -> bool {
        if self.name_at(0) {
            self.bump_as(K::IDENT);
            true
        } else {
            self.expected("a name");
            false
        }
    }

    /// Reports the word at the front when Kusto keeps it for itself at
    /// `place`. Consumes nothing: the caller reads the name either way.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.follows(old(self)@),
            final(self)@.level(old(self)@),
            final(self)@.pos == old(self)@.pos,
            bad(old(self)@) || final(self)@.cut() || final(self)@.failed() == g::reserved(old(self)@.toks, old(self)@.pos, place),
    )]
    pub(crate) fn refuse_reserved(&mut self, place: Place) {
        // The word first: few are reserved, and every name comes through here.
        if (matches!(self.current(), K::BOOLEAN) || reserved::at(place, self.nth_text(0)))
            && self.name_at(0)
        {
            self.keyword_error();
        }
    }

    /// Reports the word at the front as a keyword that is no name here.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            broke(final(self)@, old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    pub(crate) fn keyword_error(&mut self) {
        if !self.flooding() {
            let message = reserved::keyword_message(self.nth_text(0));
            self.0.error_with_advice(message);
        }
    }

    /// Consumes a name, bracketed or not, or records "expected a name", and
    /// reports a word Kusto keeps for itself there.
    #[verus_spec(r =>
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            named(final(self)@, old(self)@, r, g::named(old(self)@.toks, old(self)@.pos, place)),
    )]
    pub(crate) fn expect_name_at(&mut self, place: Place) -> bool {
        if matches!(self.current(), K::QUOTED_IDENT) {
            self.bump();
            return true;
        }
        self.refuse_reserved(place);
        self.expect_name()
    }

    /// Whether the value that ends before the token `n` ahead goes on: an
    /// operator, a member or an index follows it.
    #[verus_spec(r =>
        requires
            ready(*self),
            n < 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            self@.cut() || r == g::goes_on(self@.toks, self@.pos + n),
    )]
    pub(crate) fn value_goes_on(&self, n: usize) -> bool {
        proof! { self.0.lemma_length(); }
        match self.nth(n) {
            K::DOT
            | K::L_BRACKET
            | K::COLON
            | K::PLUS
            | K::MINUS
            | K::STAR
            | K::SLASH
            | K::PERCENT
            | K::CMP_OP
            | K::SET_OP
            | K::BETWEEN_OP
            | K::MATCHES_KW
            | K::AND_KW
            | K::OR_KW => true,
            K::IN_KW => matches!(self.nth(n + 1), K::L_PAREN),
            _ => false,
        }
    }

    /// The index, past `n`, of the token after the group that opens at `n`
    /// (`(`, `[` or `{`): `n + 1` for any other token; the end of the input
    /// for a group that never closes.
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + n <= self@.toks.len(),
        ensures
            n <= r,
            self@.pos + r <= self@.toks.len(),
            self@.cut() || self@.pos + r == g::after_group(self@.toks, self@.pos + n),
    )]
    pub(crate) fn after_group(&self, n: usize) -> usize {
        proof! { self.0.lemma_length(); }
        let mut depth = 0usize;
        let mut at = n;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*self),
                n <= at,
                depth <= at - n,
                self@.pos + at <= self@.toks.len(),
                self@.toks.len() <= usize::MAX,
                self@.cut() || g::group_end(self@.toks, self@.pos + at, depth as int) == g::after_group(self@.toks, self@.pos + n),
            decreases self@.toks.len() - self@.pos - at,
        ))]
        loop {
            let kind = self.nth(at);
            if matches!(kind, K::EOF) {
                return at;
            }
            if matches!(kind, K::L_PAREN | K::L_BRACKET | K::L_BRACE) {
                depth += 1;
            } else if matches!(kind, K::R_PAREN | K::R_BRACKET | K::R_BRACE) {
                if depth <= 1 {
                    return at + 1;
                }
                depth -= 1;
            } else if depth == 0 {
                return at + 1;
            }
            at += 1;
        }
    }

    /// The index, past `n`, of the token after the name at `n`.
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + n < self@.toks.len(),
        ensures
            n < r,
            self@.pos + r <= self@.toks.len(),
            self@.cut() || self@.pos + r == g::past_name(self@.toks, self@.pos + n),
    )]
    fn past_name(&self, n: usize) -> usize {
        proof! { self.0.lemma_length(); }
        n + 1
    }

    /// One pass over the group that opens at `n` with `run` of `(`: for the `(`
    /// at `n + k` (k < run), the index after its group once a bracket has closed
    /// it, and its marks; and where the pass stopped, past the `)` of the outer
    /// group, or at the end of the input. A group that never closes ends there.
    #[expect(
        clippy::too_many_lines,
        reason = "one scan, and the proof steps between its lines"
    )]
    #[verus_spec(r =>
        requires
            ready(*self),
            1 <= run,
            self@.pos + n + run <= self@.toks.len(),
            parens(self@.toks, self@.pos, n as int, run as int),
        ensures
            r.0@.len() == run,
            r.1@.len() == run,
            self@.cut() || all_settled(
                self@.toks,
                self@.pos,
                n as int,
                run as int,
                r.2 as int,
                r.0@,
                r.1@,
            ),
    )]
    fn scan_parens(&self, n: usize, run: usize) -> (Vec<Option<usize>>, Vec<Marks>, usize) {
        proof! {
            self.0.lemma_length();
            lemma_kinds();
        }
        proof_decl! {
            let ghost t = self@.toks;
            let ghost base = self@.pos;
        }
        let mut ends: Vec<Option<usize>> = vec![None; run];
        // The first `|` and the first `,` at each group's top level, in one
        // allocation (the parser's allocation budget counts each).
        let unmarked = Marks {
            pipe: None,
            comma: None,
        };
        let mut marks = vec![unmarked; run];
        // Where each group that is open here opens.
        let mut open: Vec<usize> = Vec::new();
        let mut at = n;
        proof! {
            lemma_scan_start(t, base, n as int, run as int, ends@, marks@);
            assert(open@ =~= Seq::<usize>::empty());
        }
        proof! {
            lemma_scan_start(t, base, n as int, run as int, ends@, marks@);
            assert(open@ =~= Seq::<usize>::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                ready(*self),
                t == self@.toks,
                base == self@.pos,
                t.len() <= usize::MAX,
                lexed(t),
                1 <= run,
                base + n + run <= t.len(),
                parens(t, base, n as int, run as int),
                n <= at,
                base + at <= t.len(),
                ends@.len() == run,
                marks@.len() == run,
                forall|j: int| 0 <= j < open@.len() ==> n <= #[trigger] open@[j] < at,
                at > n ==> self@.cut() || open@.len() > 0,
                self@.cut() || scanned(t, base, n as int, run as int, at as int, open@, ends@, marks@),
            ensures
                ends@.len() == run,
                marks@.len() == run,
                self@.cut() || all_settled(t, base, n as int, run as int, at as int, ends@, marks@),
            decreases t.len() - base - at,
        ))]
        loop {
            proof_decl! {
                let ghost was_open = open@;
                let ghost was_ends = ends@;
                let ghost was_marks = marks@;
            }
            let kind = self.nth(at);
            match kind {
                K::EOF => {
                    proof! {
                        if !self@.cut() {
                            lemma_scan_end(t, base, n as int, run as int, open@, at as int, ends@, marks@);
                        }
                    }
                    break;
                }
                K::L_PAREN | K::L_BRACKET | K::L_BRACE => {
                    open.push(at);
                    proof! {
                        if !self@.cut() {
                            lemma_scan_open(t, base, n as int, run as int, at, was_open, ends@, marks@);
                        }
                    }
                }
                K::R_PAREN | K::R_BRACKET | K::R_BRACE => {
                    if let Some(opened) = open.pop() {
                        let k = opened - n;
                        if k < run {
                            ends[k] = Some(at + 1);
                        }
                    }
                    proof! {
                        if !self@.cut() {
                            // The first token is a `(`: this closer is a later one.
                            assert(g::on(t, base + n + 0, K::L_PAREN));
                            lemma_scan_close(t, base, n as int, run as int, at, was_open, was_ends, marks@);
                        }
                    }
                    if open.is_empty() {
                        at += 1;
                        break;
                    }
                }
                _ => {
                    let pipe = matches!(kind, K::PIPE);
                    if (pipe || matches!(kind, K::COMMA)) && !open.is_empty() {
                        let opened = open[open.len() - 1];
                        if opened - n < run {
                            let mut mark = marks[opened - n];
                            if pipe && mark.pipe.is_none() {
                                mark.pipe = Some(at);
                            } else if !pipe && mark.comma.is_none() {
                                mark.comma = Some(at);
                            }
                            marks[opened - n] = mark;
                        }
                    }
                    proof! {
                        if !self@.cut() {
                            assert(g::on(t, base + n + 0, K::L_PAREN));
                            reveal(marked);
                            assert(marks@ =~= marked(t, base, n as int, run as int, at, open@.last(), was_marks));
                            lemma_scan_other(t, base, n as int, run as int, at, open@, ends@, was_marks);
                        }
                    }
                }
            }
            at += 1;
        }
        (ends, marks, at)
    }

    /// Whether the group that opens at `n` (a `(`) is `( tabular_expression )`
    /// rather than `( expression )`. Both read `(b)`, `(f(1))` and `((b))`,
    /// and the grammar this one replaces took them as tabular: a pipe in the
    /// group, a source operator, or exactly one lone name, call or such group.
    ///
    /// A group that holds only another group (`((b))`) is read through, level
    /// by level, from one scan of the outer group: a deep nest of `(` costs
    /// one pass and no recursion (one pass per level burnt the parser's fuel
    /// on 3,000 levels, and recursed once per level).
    ///
    /// A group that never closes reaches the end of the input, so the pipes
    /// of the pipeline around it fall inside it: `in (4688, 4689` then
    /// `| project Account` on the next line. Before its first pipe, such a
    /// group that reads as a list of values ([`P::value_list`]) is a list
    /// that misses its `)`; any other is still a sub-query (`(T | where`,
    /// `(database("d").T | …`, `(['My Table'] | …`, `((S | …) | …`).
    ///
    /// The rule is `g::table_group`, which says it group by group.
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + n <= self@.toks.len(),
        ensures
            r ==> self@.live() && self@.pos + n < self@.toks.len(),
            self@.cut() || r == g::table_group(self@.toks, self@.pos + n),
    )]
    pub(crate) fn paren_is_tabular(&self, n: usize) -> bool {
        proof! {
            self.0.lemma_length();
            lemma_kinds();
            reveal(g::table_group);
        }
        proof_decl! {
            let ghost t = self@.toks;
            let ghost base = self@.pos;
        }
        if !matches!(self.nth(n), K::L_PAREN) {
            return false;
        }
        let mut run = 1usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*self),
                t == self@.toks,
                base == self@.pos,
                self@.live(),
                t.len() <= usize::MAX,
                1 <= run,
                base + n + run <= t.len(),
                forall|k: int| 0 <= k < run ==> #[trigger] g::on(t, base + n + k, K::L_PAREN),
            ensures
                self@.cut() || !g::on(t, base + n + run, K::L_PAREN),
            decreases t.len() - base - n - run,
        ))]
        loop {
            if !matches!(self.nth(n + run), K::L_PAREN) {
                break;
            }
            run += 1;
        }
        let (ends, marks, end) = self.scan_parens(n, run);
        let mut k = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*self),
                t == self@.toks,
                base == self@.pos,
                self@.live(),
                t.len() <= usize::MAX,
                k < run,
                base + n + run <= t.len(),
                ends@.len() == run,
                marks@.len() == run,
                forall|i: int| 0 <= i < run ==> #[trigger] g::on(t, base + n + i, K::L_PAREN),
                self@.cut() || !g::on(t, base + n + run, K::L_PAREN),
                self@.cut() || all_settled(t, base, n as int, run as int, end as int, ends@, marks@),
                self@.cut() || g::table_group(t, base + n) == g::table_group(t, base + n + k),
            decreases run - k,
        ))]
        loop {
            proof! {
                reveal(g::table_group);
                assert(g::on(t, base + n + k, K::L_PAREN));
                assert(self@.cut() || settled(t, base, n + k, end as int, ends@[k as int], marks@[k as int]));
                // The group ends past its `(`, so the `)` there is no underflow.
                lemma_group_end(t, base + n + k + 1, 1);
            }
            let Marks { pipe, comma } = marks[k];
            let closed = ends[k];
            if let Some(pipe) = pipe {
                let comma = matches!(comma, Some(comma) if comma < pipe);
                return closed.is_some() || !self.value_list(n + k + 1, comma);
            }
            // Where the group's `)` is.
            let close = closed.unwrap_or(end).saturating_sub(1);
            if k + 1 < run {
                // `((`: tabular when the inner group is all of the outer one
                // and is tabular itself.
                proof! {
                    assert(g::on(t, base + n + (k + 1), K::L_PAREN));
                    assert(self@.cut() || settled(t, base, n + (k + 1), end as int, ends@[k + 1], marks@[k + 1]));
                }
                if ends[k + 1].unwrap_or(end) != close {
                    return false;
                }
                k += 1;
                continue;
            }
            return self.tabular_item(n + k + 1, close);
        }
    }

    /// Whether the group that opens at `n` (a `(`) is a table and can be no
    /// value: it holds a pipe or a source operator, where `(b)` and `(f(1))`
    /// may be either. The rule is `g::query_group`.
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + n <= self@.toks.len(),
        ensures
            self@.cut() || r == g::query_group(self@.toks, self@.pos + n),
    )]
    pub(crate) fn paren_is_query(&self, n: usize) -> bool {
        proof! {
            self.0.lemma_length();
            reveal(g::query_group);
            reveal(g::table_group);
        }
        if !self.paren_is_tabular(n) {
            return false;
        }
        let mut from = n + 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*self),
                n < from,
                self@.pos + from <= self@.toks.len(),
                self@.toks.len() <= usize::MAX,
                self@.cut() || g::past_parens(self@.toks, self@.pos + from) == g::past_parens(
                    self@.toks,
                    self@.pos + n + 1,
                ),
            ensures
                self@.cut() || !g::on(self@.toks, self@.pos + from, K::L_PAREN),
            decreases self@.toks.len() - self@.pos - from,
        ))]
        loop {
            if !matches!(self.nth(from), K::L_PAREN) {
                break;
            }
            from += 1;
        }
        if !self.any_name_at(from) {
            return true;
        }
        let end = self.past_name(from);
        let after = if matches!(self.nth(end), K::L_PAREN) {
            self.after_group(end)
        } else {
            end
        };
        !matches!(self.nth(after), K::R_PAREN)
    }

    /// Whether the group content that starts at `from` reads as a list of
    /// values: it starts with a literal (`4688`, `"x"`, `true`, `-1`), or
    /// it has a top-level `,` (`comma`) and starts with no source operator
    /// (`union A, B` and `print a, b` are tabular).
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + from <= self@.toks.len(),
        ensures
            self@.cut() || r == g::value_list(self@.toks, self@.pos + from, comma),
    )]
    fn value_list(&self, from: usize, comma: bool) -> bool {
        match self.nth(from) {
            K::STRING
            | K::NUMBER
            | K::TIMESPAN
            | K::TYPED_LITERAL
            | K::BOOLEAN
            | K::NULL_KW
            | K::MINUS
            | K::DYNAMIC_KW => true,
            K::PRINT_KW
            | K::UNION_KW
            | K::DATATABLE_KW
            | K::EXTERNALDATA_KW
            | K::EXTERNAL_DATA_KW
            | K::SEARCH_KW
            | K::FIND_KW
            | K::RANGE_KW
            | K::MATERIALIZE_KW
            | K::L_PAREN => false,
            _ => comma,
        }
    }

    /// Whether the tokens `from..close` are one tabular source: a name, a
    /// call or a source operator (a group is [`P::paren_is_tabular`]'s).
    #[verus_spec(r =>
        requires
            ready(*self),
            self@.pos + from <= self@.toks.len(),
        ensures
            self@.cut() || r == g::tabular_item(self@.toks, self@.pos + from, self@.pos + close),
    )]
    fn tabular_item(&self, from: usize, close: usize) -> bool {
        proof! { self.0.lemma_length(); }
        let kind = self.nth(from);
        match kind {
            K::PRINT_KW
            | K::UNION_KW
            | K::DATATABLE_KW
            | K::EXTERNALDATA_KW
            | K::EXTERNAL_DATA_KW
            | K::SEARCH_KW
            | K::FIND_KW => true,
            K::MATERIALIZE_KW => matches!(self.nth(from + 1), K::L_PAREN),
            K::BOOLEAN | K::NULL_KW => false,
            _ => {
                if matches!(kind, K::RANGE_KW) && self.any_name_at(from + 1) {
                    let after = self.past_name(from + 1);
                    if matches!(self.nth(after), K::FROM_KW) {
                        return true;
                    }
                }
                if matches!(kind, K::DYNAMIC_KW | K::TOSCALAR_KW)
                    && matches!(self.nth(from + 1), K::L_PAREN)
                    || !self.any_name_at(from)
                {
                    return false;
                }
                let end = self.past_name(from);
                end == close
                    || (matches!(self.nth(end), K::L_PAREN) && self.after_group(end) == close)
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

impl View for P<'_> {
    type V = Cursor;

    open spec fn view(&self) -> Cursor {
        self.0@
    }
}

} // verus!

// The contract: what the code above is proved against, with `crate::grammar`.
// Ghost only, erased from a normal build.
verus! {

broadcast use group_follows;

/// Whether a token of the input can be a `kind`.
pub(crate) open spec fn read(kind: K) -> bool {
    kind.code() < K::ERROR.code() && kind.code() != K::EOF.code()
}

/// What the errors of [`parse`] say of the tokens `t`.
pub open spec fn verdict(parse: Parse, t: Seq<Tok>) -> bool {
    if parse.errors@.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        g::accepts(t)
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !g::accepts(t) || limited(kinds_of(parse.errors@))
    }
}

/// No token has the kind that stands for the end.
#[verifier::opaque]
pub(crate) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// Whether what the parser does from here says nothing of the grammar: an error
/// is recorded, or a limit cuts the parse short. An error hides those that
/// follow it closely (`Flood`), so that only the first one is a verdict.
pub(crate) open spec fn bad(c: Cursor) -> bool {
    c.cut() || c.failed()
}

/// What every rule needs, and keeps. An error is hidden only after another.
pub(crate) open spec fn ready(p: P<'_>) -> bool {
    &&& p.0.wf()
    &&& p@.eof.0 == K::EOF.code()
    &&& lexed(p@.toks)
    &&& p.1.last_error is Some ==> bad(p@)
}

/// An error is recorded, now or before, or the parse is cut short.
pub(crate) open spec fn broke(new: Cursor, old: Cursor) -> bool {
    new.follows(old) && new.level(old) && bad(new)
}

/// What the parser is after reading a rule from `old`, which is never empty: at
/// the `end` the grammar gives it, or with an error when the grammar has no
/// reading. A parse that has gone `bad` leaves both open.
pub(crate) open spec fn reads(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& bad(old) || new.cut() || if new.failed() {
        end is None
    } else {
        end == Some(new.pos) && old.pos < new.pos
    }
}

/// [`reads`] where `found`; else nothing is there for the grammar, and the
/// caller may still have to say so.
pub(crate) open spec fn tries(new: Cursor, old: Cursor, found: bool, end: Option<int>) -> bool {
    if found {
        reads(new, old, end)
    } else {
        new.follows(old) && new.level(old) && (bad(old) || new.cut() || end is None)
    }
}

/// In a rule that `begun` starts and that ends at `whole`: with no error, it
/// ends where `rest` does, what is left of it.
pub(crate) open spec fn within(
    new: Cursor,
    begun: Cursor,
    whole: Option<int>,
    rest: Option<int>,
) -> bool {
    &&& new.follows(begun)
    &&& new.level(begun)
    &&& bad(begun) || new.cut() || if new.failed() {
        whole is None
    } else {
        whole == rest
    }
}

/// A name consumed where one `is` there, and an error where none is.
pub(crate) open spec fn named(new: Cursor, old: Cursor, found: bool, is_name: bool) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& bad(old) || new.cut() || new.failed() == !is_name
    &&& bad(new) || new.pos == old.pos + 1
    &&& found ==> new.left() < old.left()
}

// ---- The scan that tells a table in parentheses from a value
/// A mark the scan has made, at `base + mark`; else what the rest of the text
/// still holds.
spec fn found(base: int, mark: Option<usize>, rest: Option<int>) -> Option<int> {
    match mark {
        Some(m) => Some(base + m),
        None => rest,
    }
}

/// What is known of the group at `o` with `depth` brackets open at `i`: its end,
/// whether it closes and its first `|` and `,` are the rest of the text's, but
/// for the marks made so far.
spec fn pending(t: Seq<Tok>, base: int, o: int, i: int, depth: int, mark: Marks) -> bool {
    &&& g::after_group(t, o) == g::group_end(t, i, depth)
    &&& g::closed_group(t, o) == g::closed_inside(t, i, depth)
    &&& g::first_in_group(t, o, K::PIPE) == found(
        base,
        mark.pipe,
        g::first_inside(t, i, depth, K::PIPE),
    )
    &&& g::first_in_group(t, o, K::COMMA) == found(
        base,
        mark.comma,
        g::first_inside(t, i, depth, K::COMMA),
    )
}

/// What is known of the group at `base + o` once the scan has ended at `end`:
/// `closed` is the index after it, when a bracket closed it.
spec fn settled(
    t: Seq<Tok>,
    base: int,
    o: int,
    end: int,
    closed: Option<usize>,
    mark: Marks,
) -> bool {
    let after = match closed {
        Some(e) => e as int,
        None => end,
    };
    &&& g::after_group(t, base + o) == base + after
    &&& g::closed_group(t, base + o) == closed is Some
    &&& g::first_in_group(t, base + o, K::PIPE) == found(base, mark.pipe, None)
    &&& g::first_in_group(t, base + o, K::COMMA) == found(base, mark.comma, None)
}

/// The stack of the scan at `at`, from the `(` at `n` that starts a run of
/// `run` of them: those of the run still open are its first entries, in order.
spec fn stacked(open: Seq<usize>, n: int, run: int, at: int) -> bool {
    &&& at <= n + run ==> open.len() == at - n
    &&& forall|j: int| 0 <= j < open.len() && #[trigger] open[j] < n + run ==> open[j] == n + j
}

/// What the scan knows at `at` of the run's `k`th `(`, which is at `o`: nothing
/// before it gets there, [`pending`] while its group is open, [`settled`] after.
#[verifier::opaque]
spec fn record(
    t: Seq<Tok>,
    base: int,
    o: int,
    at: int,
    open: Seq<usize>,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
    k: int,
) -> bool {
    if o >= at {
        ends[k] is None && marks[k] == Marks { pipe: None::<usize>, comma: None::<usize> }
    } else if k < open.len() && open[k] == o {
        ends[k] is None && pending(t, base, base + o, base + at, open.len() - k, marks[k])
    } else {
        ends[k] is Some && settled(t, base, o, at, ends[k], marks[k])
    }
}

/// Where the scan of a run stands before it reads the token at `at`: [`stacked`],
/// and a [`record`] for each `(` of the run.
#[verifier::opaque]
spec fn scanned(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    at: int,
    open: Seq<usize>,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
) -> bool {
    &&& ends.len() == run
    &&& marks.len() == run
    &&& stacked(open, n, run, at)
    &&& forall|k: int| 0 <= k < run ==> #[trigger] record(t, base, n + k, at, open, ends, marks, k)
}

/// The scan's final records, one [`settled`] for each `(` of the run.
spec fn all_settled(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    end: int,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
) -> bool {
    forall|k: int| 0 <= k < run ==> #[trigger] settled(t, base, n + k, end, ends[k], marks[k])
}

/// Whether the tokens from `base + n` on start with `run` of `(`.
spec fn parens(t: Seq<Tok>, base: int, n: int, run: int) -> bool {
    forall|k: int| 0 <= k < run ==> #[trigger] g::on(t, base + n + k, K::L_PAREN)
}

/// The ends after a bracket closes the group opened at `opened`, `after` it: one
/// of the run's is recorded.
spec fn ended(ends: Seq<Option<usize>>, n: int, run: int, opened: usize, after: int) -> Seq<
    Option<usize>,
> {
    if opened - n < run {
        ends.update(opened - n, Some(after as usize))
    } else {
        ends
    }
}

/// The marks after the token at `at`, in the innermost group, opened at
/// `opened`: one of the run's takes its first `|` and its first `,`.
#[verifier::opaque]
spec fn marked(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    at: usize,
    opened: usize,
    marks: Seq<Marks>,
) -> Seq<Marks> {
    let mark = marks[opened - n];
    let pipe = if mark.pipe is None && g::on(t, base + at, K::PIPE) {
        Some(at)
    } else {
        mark.pipe
    };
    let comma = if mark.comma is None && g::on(t, base + at, K::COMMA) {
        Some(at)
    } else {
        mark.comma
    };
    if opened - n < run {
        marks.update(opened - n, Marks { pipe, comma })
    } else {
        marks
    }
}

/// Before the first token of the run, nothing is open and nothing is recorded.
proof fn lemma_scan_start(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
)
    requires
        ends.len() == run,
        marks.len() == run,
        forall|k: int| 0 <= k < run ==> #[trigger] ends[k] is None,
        forall|k: int| 0 <= k < run ==> #[trigger] marks[k] == (Marks { pipe: None, comma: None }),
    ensures
        scanned(t, base, n, run, n, Seq::empty(), ends, marks),
{
    reveal(scanned);
    reveal(record);
}

/// A bracket that opens goes on the stack; one of the run starts its record.
proof fn lemma_scan_open(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    at: usize,
    open: Seq<usize>,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
)
    requires
        scanned(t, base, n, run, at as int, open, ends, marks),
        0 <= base,
        0 <= n <= at,
        base + at < t.len(),
        g::opens(t, base + at),
    ensures
        scanned(t, base, n, run, at + 1, open.push(at), ends, marks),
{
    reveal(scanned);
    reveal(record);
    let more = open.push(at);
    assert forall|k: int| 0 <= k < run implies #[trigger] record(
        t,
        base,
        n + k,
        at + 1,
        more,
        ends,
        marks,
        k,
    ) by {
        assert(record(t, base, n + k, at as int, open, ends, marks, k));
    }
}

/// A bracket that closes takes the innermost group off the stack, and that
/// group's record is final.
proof fn lemma_scan_close(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    at: usize,
    open: Seq<usize>,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
)
    requires
        scanned(t, base, n, run, at as int, open, ends, marks),
        parens(t, base, n, run),
        0 <= base,
        0 <= n < at,
        base + at < t.len(),
        at < usize::MAX,
        g::closes(t, base + at),
        open.len() > 0,
        n <= open.last() < at,
    ensures
        scanned(
            t,
            base,
            n,
            run,
            at + 1,
            open.drop_last(),
            ended(ends, n, run, open.last(), at + 1),
            marks,
        ),
        open.len() == 1 ==> all_settled(
            t,
            base,
            n,
            run,
            at + 1,
            ended(ends, n, run, open.last(), at + 1),
            marks,
        ),
{
    reveal(scanned);
    reveal(record);
    let less = open.drop_last();
    let done = ended(ends, n, run, open.last(), at + 1);
    // The closer is past the run of `(`.
    if at < n + run {
        assert(g::on(t, base + n + (at - n), K::L_PAREN));
    }
    assert forall|k: int| 0 <= k < run implies #[trigger] record(
        t,
        base,
        n + k,
        at + 1,
        less,
        done,
        marks,
        k,
    ) by {
        assert(record(t, base, n + k, at as int, open, ends, marks, k));
    }
    if open.len() == 1 {
        assert forall|k: int| 0 <= k < run implies #[trigger] settled(
            t,
            base,
            n + k,
            at + 1,
            done[k],
            marks[k],
        ) by {
            assert(record(t, base, n + k, at + 1, less, done, marks, k));
        }
    }
}

/// Any other token changes the marks of the innermost group only, when it is
/// the first `|` or `,` there.
proof fn lemma_scan_other(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    at: usize,
    open: Seq<usize>,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
)
    requires
        scanned(t, base, n, run, at as int, open, ends, marks),
        parens(t, base, n, run),
        0 <= base,
        0 <= n < at,
        base + at < t.len(),
        !g::opens(t, base + at),
        !g::closes(t, base + at),
        open.len() > 0,
        n <= open.last() < at,
    ensures
        scanned(
            t,
            base,
            n,
            run,
            at + 1,
            open,
            ends,
            marked(t, base, n, run, at, open.last(), marks),
        ),
{
    reveal(scanned);
    reveal(record);
    reveal(marked);
    let new_marks = marked(t, base, n, run, at, open.last(), marks);
    if at < n + run {
        assert(g::on(t, base + n + (at - n), K::L_PAREN));
    }
    assert forall|k: int| 0 <= k < run implies #[trigger] record(
        t,
        base,
        n + k,
        at + 1,
        open,
        ends,
        new_marks,
        k,
    ) by {
        assert(record(t, base, n + k, at as int, open, ends, marks, k));
    }
}

/// At the end of the text every record is final.
proof fn lemma_scan_end(
    t: Seq<Tok>,
    base: int,
    n: int,
    run: int,
    open: Seq<usize>,
    at: int,
    ends: Seq<Option<usize>>,
    marks: Seq<Marks>,
)
    requires
        scanned(t, base, n, run, at, open, ends, marks),
        parens(t, base, n, run),
        base + at == t.len(),
    ensures
        all_settled(t, base, n, run, at, ends, marks),
{
    reveal(scanned);
    reveal(record);
    assert forall|k: int| 0 <= k < run implies #[trigger] settled(
        t,
        base,
        n + k,
        at,
        ends[k],
        marks[k],
    ) by {
        assert(g::on(t, base + n + k, K::L_PAREN));
        assert(record(t, base, n + k, at, open, ends, marks, k));
    }
}

/// A group ends no earlier than where it is read from.
proof fn lemma_group_end(t: Seq<Tok>, i: int, depth: int)
    ensures
        g::group_end(t, i, depth) >= i,
    decreases g::left(t, i),
{
    if 0 <= i < t.len() {
        lemma_group_end(t, i + 1, depth + 1);
        lemma_group_end(t, i + 1, depth - 1);
        lemma_group_end(t, i + 1, depth);
    }
}

/// A number that is no kind's is not a word's: each number from the first
/// keyword's to the last one's is a kind's.
pub(crate) proof fn lemma_foreign(raw: u16)
    requires
        K::foreign(raw),
    ensures
        !g::wordy(raw),
{
    let words = seq![
        K::LET_KW,
        K::DYNAMIC_KW,
        K::SEARCH_KW,
        K::FIND_KW,
        K::IN_KW,
        K::WHERE_KW,
        K::MATERIALIZE_KW,
        K::TOSCALAR_KW,
        K::DATATABLE_KW,
        K::EXTERNALDATA_KW,
        K::EXTERNAL_DATA_KW,
        K::WITH_KW,
        K::RANGE_KW,
        K::FROM_KW,
        K::TO_KW,
        K::STEP_KW,
        K::KIND_KW,
        K::BAGEXPANSION_KW,
        K::WITH_ITEMINDEX_KW,
        K::FILTER_KW,
        K::PROJECT_KW,
        K::PROJECT_AWAY_KW,
        K::PROJECT_RENAME_KW,
        K::PROJECT_KEEP_KW,
        K::PROJECT_REORDER_KW,
        K::EXTEND_KW,
        K::SUMMARIZE_KW,
        K::BY_KW,
        K::JOIN_KW,
        K::ON_KW,
        K::UNION_KW,
        K::PARSE_KW,
        K::PARSE_WHERE_KW,
        K::PARSE_KV_KW,
        K::LOOKUP_KW,
        K::TAKE_KW,
        K::LIMIT_KW,
        K::TOP_KW,
        K::COUNT_KW,
        K::MV_EXPAND_KW,
        K::MVEXPAND_KW,
        K::MV_APPLY_KW,
        K::TYPEOF_KW,
        K::MAKE_SERIES_KW,
        K::DEFAULT_KW,
        K::EVALUATE_KW,
        K::SORT_KW,
        K::ORDER_KW,
        K::DISTINCT_KW,
        K::RENDER_KW,
        K::PRINT_KW,
        K::TOP_NESTED_KW,
        K::OF_KW,
        K::OTHERS_KW,
        K::SAMPLE_DISTINCT_KW,
        K::FORK_KW,
        K::FACET_KW,
        K::PARTITION_KW,
        K::SCAN_KW,
        K::DECLARE_KW,
        K::OPTIONAL_KW,
        K::OUTPUT_KW,
        K::ALL_KW,
        K::NONE_KW,
        K::LAST_KW,
        K::FIRST_KW,
        K::NULLS_KW,
        K::ASC_KW,
        K::DESC_KW,
        K::GRANNY_ASC_KW,
        K::GRANNY_DESC_KW,
        K::INVOKE_KW,
        K::SERIALIZE_KW,
        K::AS_KW,
        K::GETSCHEMA_KW,
        K::SAMPLE_KW,
        K::CONSUME_KW,
        K::REDUCE_KW,
        K::MAKE_GRAPH_KW,
        K::GRAPH_MATCH_KW,
        K::GRAPH_SHORTEST_PATHS_KW,
        K::GRAPH_TO_TABLE_KW,
        K::GRAPH_MARK_COMPONENTS_KW,
        K::TOP_HITTERS_KW,
        K::AND_KW,
        K::OR_KW,
        K::NOT_KW,
        K::MATCHES_KW,
        K::REGEX_KW,
    ];
    assert(K::IDENT.code() != raw && K::BOOLEAN.code() != raw && K::NULL_KW.code() != raw);
    assert(K::CMP_OP.code() != raw && K::SET_OP.code() != raw && K::BETWEEN_OP.code() != raw);
    if K::LET_KW.code() <= raw <= K::REGEX_KW.code() {
        assert(words[raw - K::LET_KW.code()].code() == raw);
    }
}

/// Two kinds with one number are one kind.
pub(crate) proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!
