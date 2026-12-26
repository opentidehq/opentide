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
//! hits a limit ([`parse`]). Each function's contract names the rule it reads.
//!
//! The lexer cuts a bracketed name (`['a b']`) as one token or as three, by the
//! token before it. The grammar and the parser take both, everywhere. Not proved
//! yet, and trusted to be functions of the tokens: a pipeline's source and its
//! operators (`source`, `stage`, `table_literal`), and the look-ahead that
//! tells a table in parentheses from a value (`table_group`, `query_group`).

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
use opentide_parse::{
    CompletedMarker, ErrorKind, Grammar, Marker, Parse, Parser, SyntaxError, TokenSet, build,
};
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
/// The lexer cuts `['x']` as one `QUOTED_IDENT` where a name may stand, and as
/// `[`, a string and `]` after a value, where a `[` is an index. It cannot know
/// which it is after a keyword used as a column (`where step ['x']`), nor after
/// an option's value (`mv-expand kind=array ['x']`). The parser takes both cuts
/// ([`P::bump_any_name`], `postfix`), so the first pass's verdict is the
/// verdict, whatever the number of such places.
///
/// A second pass gives the tree its usual shape: the text is lexed again with
/// the places the first one noted cut the other way. It is returned when it says
/// what the first one said. There are two passes at most.
#[verus_spec(r =>
    ensures
        verdict(r, g::tokens(source@, lexemes_of(source@, Seq::<TextSize>::empty()))),
)]
pub(crate) fn parse(source: &str) -> Parse {
    count(false);
    let (first, second) = passes(source);
    let Some(second) = second else {
        return first;
    };
    // With errors on both sides, the second one's are a verdict only when the
    // first one's refused the text, and did not merely hit a limit.
    let clean = first.errors.is_empty();
    if second.errors.is_empty() == clean && (clean || !hit_limit(&first.errors)) {
        second
    } else {
        first
    }
}

/// The first pass over `source`, and the second where the first noted places.
#[verus_spec(r =>
    ensures
        verdict(r.0, g::tokens(source@, lexemes_of(source@, Seq::<TextSize>::empty()))),
        r.1 matches Some(second) ==> exists|places: Seq<TextSize>|
            verdict(second, g::tokens(source@, #[trigger] lexemes_of(source@, places))),
)]
pub(crate) fn passes(source: &str) -> (Parse, Option<Parse>) {
    let none = Vec::new();
    let (first, places) = parse_at(source, &none);
    proof! { assert(none@ =~= Seq::<TextSize>::empty()); }
    if places.is_empty() {
        return (first, None);
    }
    // In the order the tokens were taken, so sorted, as the lexer searches them.
    let (second, _) = parse_at(source, &places);
    (first, Some(second))
}

/// Parses `source` with the brackets at `places` cut the other way: its tree, and the
/// places the other cut would give the usual shape.
#[verus_spec(r =>
    ensures
        verdict(r.0, g::tokens(source@, lexemes_of(source@, places@))),
)]
fn parse_at(source: &str, places: &[TextSize]) -> (Parse, Vec<TextSize>) {
    count(true);
    let grammar = GRAMMAR;
    let input = input(source, places, grammar);
    proof! {
        reveal(lexed);
        lemma_tokens_in(source@, lexemes_of(source@, places@), g::unread());
    }
    let mut p = P::new(Parser::new(&input));
    statement::source_file(&mut p);
    let P(parser, flood) = p;
    (build(&input, parser.finish()), flood.places)
}

/// Whether one of `errors` is a limit hit and not the grammar's error.
// unproved(library): the toolkit's error is opaque to the proofs; stated in full,
// and held by `a_parse_that_hits_a_limit_keeps_its_first_pass`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == limited(kinds_of(errors@)))]
fn hit_limit(errors: &[SyntaxError]) -> bool {
    errors.iter().any(|error| error.kind != ErrorKind::Syntax)
}

/// Counts a parse of this thread, or a `pass` of one. Claims nothing: tests
/// read the counts.
// unproved(library): the counts are thread-local, which Verus does not read
#[verus_verify(external_body)]
fn count(pass: bool) {
    let counter = if pass { &PASSES } else { &PARSES };
    counter.with(|n| n.set(n.get() + 1));
}

thread_local! {
    /// The parses this thread ran: what the parse-once memo's test counts.
    static PARSES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The passes of those parses, one or two each: what the work test counts.
    static PASSES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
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

/// How many passes this thread's parses have run: one each, two where the first
/// noted places.
pub(crate) fn pass_count() -> u64 {
    PASSES.with(std::cell::Cell::get)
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
    /// Where a bracketed name was taken in the cut a second pass changes
    /// ([`parse`]): one `QUOTED_IDENT` as an index, or three tokens as a name.
    /// In the order the tokens were taken.
    pub places: Vec<TextSize>,
}

#[verus_verify]
impl Flood {
    /// Notes the place of the token at `range` for the second pass. Trusted to
    /// touch nothing else: rowan's ranges are outside the proof.
    // unproved(library): it hands rowan's offset on to the lexer
    #[verus_verify(external_body)]
    #[verus_spec(ensures final(self).last_error == old(self).last_error)]
    fn note(&mut self, range: Option<rowan::TextRange>) {
        self.places.extend(range.map(|range| range.start()));
    }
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

/// Whether the string `text` keeps to one line where it has to: a `"` or `'`
/// string with a line break in it is no name, as the lexer reads it too.
/// Trusted, as the texts are.
// unproved(library): `str::starts_with` and `str::contains` over several
// characters have no contract in vstd; stated in full, and held by
// `the_trusted_reads_of_a_text_are_as_stated`
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::one_line(text@))]
pub(crate) fn one_line(text: &str) -> bool {
    !(text.starts_with(['"', '\'']) && text.contains(['\r', '\n']))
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
            places: Vec::new(),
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

    /// Whether a bracketed name starts at the token `n` ahead as the three
    /// tokens the lexer makes of it after a value or a dot, where a `[` is an
    /// index.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r ==> self@.live() && self@.pos + n + 3 <= self@.toks.len(),
            self@.cut() || r == g::open_name(self@.toks, self@.pos + n),
    )]
    pub(crate) fn open_name_at(&self, n: usize) -> bool {
        proof! { self.0.lemma_length(); }
        matches!(self.nth(n), K::L_BRACKET)
            && matches!(self.nth(n + 1), K::STRING)
            && matches!(self.nth(n + 2), K::R_BRACKET)
            && one_line(self.nth_text(n + 1))
    }

    /// Whether the token `n` ahead starts a name, bracketed or not: Kusto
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
        // The `[` last: most names are one token.
        self.name_at(n) || matches!(self.nth(n), K::QUOTED_IDENT) || self.open_name_at(n)
    }

    /// How many tokens the name at the token `n` ahead takes: three for one
    /// the lexer cut in three, else one.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r == 1 || r == 3,
            r == 3 ==> self@.pos + n + 3 <= self@.toks.len(),
            self@.cut() || self@.pos + n + r == g::past_name(self@.toks, self@.pos + n),
    )]
    pub(crate) fn name_width(&self, n: usize) -> usize {
        if self.open_name_at(n) { 3 } else { 1 }
    }

    /// What the name at the token `n` ahead is written with: a bracketed one in
    /// three tokens, its string.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            self@.cut() || r@ == g::name_text(self@.toks, self@.pos + n),
    )]
    pub(crate) fn name_text(&self, n: usize) -> &str {
        proof! { self.0.lemma_length(); }
        if self.open_name_at(n) {
            self.nth_text(n + 1)
        } else {
            self.nth_text(n)
        }
    }

    /// Whether a call starts at the token `n` ahead: `f(`, `['f'](`.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            r ==> self@.live() && self@.pos + n + 1 < self@.toks.len(),
            self@.cut() || r == (g::any_name(self@.toks, self@.pos + n) && g::on(
                self@.toks,
                g::past_name(self@.toks, self@.pos + n),
                K::L_PAREN,
            )),
    )]
    pub(crate) fn call_at(&self, n: usize) -> bool {
        proof! { self.0.lemma_length(); }
        // The name first: its width says where the `(` is.
        self.any_name_at(n) && matches!(self.nth(n + self.name_width(n)), K::L_PAREN)
    }

    /// Consumes the name at the front, for which [`P::any_name_at`] holds: one
    /// token, or three, which the second pass reads as one.
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            passed(final(self)@, old(self)@),
    )]
    pub(crate) fn bump_any_name(&mut self) {
        if matches!(self.current(), K::QUOTED_IDENT) {
            self.bump();
        } else if self.open_name_at(0) {
            self.note();
            self.bump();
            self.bump();
            self.bump();
        } else {
            self.bump_as(K::IDENT);
        }
    }

    /// Notes the bracketed name at the front, which the second pass cuts the
    /// other way ([`parse`]).
    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@ == old(self)@,
    )]
    pub(crate) fn note(&mut self) {
        let range = self.current_range();
        self.1.note(range);
    }

    /// Consumes a word as an identifier, or records "expected a name".
    #[verus_spec(r =>
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            named(final(self)@, old(self)@, r, g::name(old(self)@.toks, old(self)@.pos), old(self)@.pos + 1),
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
            named(final(self)@, old(self)@, r, g::named(old(self)@.toks, old(self)@.pos, place), g::past_name(old(self)@.toks, old(self)@.pos)),
    )]
    pub(crate) fn expect_name_at(&mut self, place: Place) -> bool {
        if matches!(self.current(), K::QUOTED_IDENT) || self.open_name_at(0) {
            self.bump_any_name();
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
            | K::OR_KW
            | K::QUOTED_IDENT => true,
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
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            self@.cut() || r == g::table_group(self@.toks, self@.pos + n),
    )]
    pub(crate) fn paren_is_tabular(&self, n: usize) -> bool {
        if self.nth(n) != K::L_PAREN {
            return false;
        }
        let mut run = 1;
        while self.nth(n + run) == K::L_PAREN {
            run += 1;
        }
        // For the `(` at `n + k` (k < run): the index after its group, and
        // whether a `|` stands at its top level.
        let mut ends: Vec<Option<usize>> = vec![None; run];
        // The first `|` and the first `,` at each group's top level, in one
        // allocation (the parser's allocation budget counts each).
        let mut marks: Vec<(Option<usize>, Option<usize>)> = vec![(None, None); run];
        let mut open: Vec<usize> = Vec::new();
        let mut at = n;
        let end = loop {
            match self.nth(at) {
                K::EOF => break at,
                K::L_PAREN | K::L_BRACKET | K::L_BRACE => open.push(at),
                K::R_PAREN | K::R_BRACKET | K::R_BRACE => {
                    if let Some(opened) = open.pop()
                        && let Some(slot) = ends.get_mut(opened - n)
                    {
                        *slot = Some(at + 1);
                    }
                    if open.is_empty() {
                        break at + 1;
                    }
                }
                K::PIPE => {
                    if let Some((pipe, _)) = open.last().and_then(|&o| marks.get_mut(o - n)) {
                        pipe.get_or_insert(at);
                    }
                }
                K::COMMA => {
                    if let Some((_, comma)) = open.last().and_then(|&o| marks.get_mut(o - n)) {
                        comma.get_or_insert(at);
                    }
                }
                _ => {}
            }
            at += 1;
        };
        // A group that never closes ends at the end of the input.
        let end_of = |k: usize| ends[k].unwrap_or(end);
        let mut k = 0;
        loop {
            if let (Some(pipe), comma) = marks[k] {
                return ends[k].is_some()
                    || !self.value_list(n + k + 1, comma.filter(|&comma| comma < pipe));
            }
            let close = end_of(k).saturating_sub(1);
            if k + 1 < run {
                // `((`: tabular when the inner group is all of the outer one
                // and is tabular itself.
                if end_of(k + 1) != close {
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
    /// may be either.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            self@.cut() || r == g::query_group(self@.toks, self@.pos + n),
    )]
    pub(crate) fn paren_is_query(&self, n: usize) -> bool {
        if !self.paren_is_tabular(n) {
            return false;
        }
        let mut from = n + 1;
        while self.nth(from) == K::L_PAREN {
            from += 1;
        }
        let named = from + self.name_width(from);
        let after = if self.nth(named) == K::L_PAREN {
            self.after_group(named)
        } else {
            named
        };
        !self.any_name_at(from) || self.nth(after) != K::R_PAREN
    }

    /// Whether the group content that starts at `from` reads as a list of
    /// values: it starts with a literal (`4688`, `"x"`, `true`, `-1`), or
    /// it has a top-level `,` (`comma`) and starts with no source operator
    /// (`union A, B` and `print a, b` are tabular).
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn value_list(&self, from: usize, comma: Option<usize>) -> bool {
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
            _ => comma.is_some(),
        }
    }

    /// Whether the tokens `from..close` are one tabular source: a name, a
    /// call or a source operator (a group is [`P::paren_is_tabular`]'s).
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn tabular_item(&self, from: usize, close: usize) -> bool {
        match self.nth(from) {
            K::PRINT_KW
            | K::UNION_KW
            | K::DATATABLE_KW
            | K::EXTERNALDATA_KW
            | K::EXTERNAL_DATA_KW
            | K::SEARCH_KW
            | K::FIND_KW => true,
            K::MATERIALIZE_KW => self.nth(from + 1) == K::L_PAREN,
            K::RANGE_KW
                if self.any_name_at(from + 1)
                    && self.nth(from + 1 + self.name_width(from + 1)) == K::FROM_KW =>
            {
                true
            }
            K::DYNAMIC_KW | K::TOSCALAR_KW if self.nth(from + 1) == K::L_PAREN => false,
            K::BOOLEAN | K::NULL_KW => false,
            _ if self.any_name_at(from) => {
                let named = from + self.name_width(from);
                named == close
                    || (self.nth(named) == K::L_PAREN && self.after_group(named) == close)
            }
            _ => false,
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

/// A name consumed where one `is` there, to its `end`, and an error where none is.
pub(crate) open spec fn named(
    new: Cursor,
    old: Cursor,
    found: bool,
    is_name: bool,
    end: int,
) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& bad(old) || new.cut() || new.failed() == !is_name
    &&& bad(new) || new.pos == end
    &&& found ==> new.left() < old.left()
}

/// Past the name at the front, one token or three, with no error of the
/// grammar's: nothing is taken only at the end.
pub(crate) open spec fn passed(new: Cursor, old: Cursor) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& old.live() ==> new.left() < old.left()
    &&& new.cut() || new.errors == old.errors && new.pos == if old.live() {
        g::past_name(old.toks, old.pos)
    } else {
        old.pos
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
