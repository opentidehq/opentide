//! The YARA-L parser on `opentide-parse` (#1227): recursive descent, with the
//! expressions by precedence climbing. `yaral.ungram` is the shape of the tree
//! it builds.
//!
//! The lexer reads every reserved word as its keyword and the contextual ones
//! (`every`, `first`, `cross`, `join`, `left`, `right`, `graph_*`) as names;
//! where the grammar takes a contextual word the parser re-kinds it
//! ([`P::bump_word`]), and where it wants a name it takes any word
//! ([`P::bump_name`]).
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the
//! texts that `crate::grammar`, the grammar as a specification, accepts, but
//! for a parse that hits a limit and says so ([`parse`]). Each function's
//! contract names the rule it reads.

mod expr;
mod section;
#[cfg(test)]
mod tests;

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::lex;
use crate::syntax::SyntaxKind as K;
use opentide_parse::{
    CompletedMarker, Grammar, Input, Lexeme, Marker, Parse, Parser, TokenSet, build,
};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_of,
    unread,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The deepest nesting of expressions the parser takes: a thousand
/// parentheses (the floor of `deep_queries`) and the statement around them.
/// Past it: one error and the rest of the input in one error node.
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 1_100;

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

/// The operator levels, from the loosest. No operator is of the level between
/// `AND` and `COMPARISON`, that of `not`, which takes a comparison.
#[verus_verify]
pub const OR: u8 = 1;
#[verus_verify]
pub const AND: u8 = 2;
#[verus_verify]
pub const COMPARISON: u8 = 4;
#[verus_verify]
pub const ADDITIVE: u8 = 5;
#[verus_verify]
pub const MULTIPLICATIVE: u8 = 6;
/// A sign's operand: no binary operator is as tight. The grammar names it; the
/// parser reads one in `expr::prefix`.
#[cfg(verus_keep_ghost)]
#[verus_verify]
pub const UNARY: u8 = 7;

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`);
/// that they tile it is `lex`'s own contract.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lex(source)
}

/// Parses `source` into a lossless tree and its syntax errors, which say
/// whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r => ensures verdict(r, g::tokens(source@, lexemes_of(source@))))]
pub(crate) fn parse(source: &str) -> Parse {
    let input = Input::new(source, lexemes(source), GRAMMAR);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    parsed(&input)
}

/// Parses `input`: its errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, tokens_of(*input)),
)]
fn parsed(input: &Input<'_>) -> Parse {
    let mut p = P(Parser::new(input));
    section::source_file(&mut p);
    build(input, p.0.finish())
}

/// The message for a `kind` that is not there. Claims nothing: no proof reads a
/// message.
#[verus_verify(external_body)]
fn missing(kind: K) -> String {
    format!("expected {}", kind.describe())
}

/// Whether `text` is `word`, in any case. Trusted: Verus has no contract for
/// the comparison.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::is(text@, word@))]
pub(crate) fn is(text: &str, word: &str) -> bool {
    text.eq_ignore_ascii_case(word)
}

/// The toolkit's parser, spoken in this language's kinds.
#[verus_verify]
pub struct P<'i>(pub Parser<'i>);

#[verus_verify]
impl P<'_> {
    /// The kind of the token `n` ahead.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff || self@.pos + n <= self@.toks.len(),
        ensures
            forall|k: K|
                #![trigger g::on(self@.toks, self@.pos + n, k)]
                read(k) ==> self@.cut() || g::on(self@.toks, self@.pos + n, k) == (r == k),
            read(r) ==> self@.live() && g::on(self@.toks, self@.pos + n, r),
    )]
    pub(crate) fn nth(&self, n: usize) -> K {
        let kind = K::from_raw(self.0.nth(n));
        proof! {
            lemma_kinds();
        }
        kind
    }

    /// The kind of the current token.
    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            forall|k: K|
                #![trigger g::on(self@.toks, self@.pos, k)]
                read(k) ==> self@.cut() || g::on(self@.toks, self@.pos, k) == (r == k),
            read(r) ==> self@.live() && g::on(self@.toks, self@.pos, r),
            g::wordy(r.code()) ==> read(r),
            self@.cut() || g::a_word(self@.toks, self@.pos) == g::wordy(r.code()),
    )]
    pub(crate) fn current(&self) -> K {
        let kind = K::from_raw(self.0.current());
        proof! {
            lemma_kinds();
            if self@.live() && K::foreign(self@.kind(0).0) {
                lemma_foreign(self@.kind(0).0);
            }
        }
        kind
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

    #[verus_spec(r =>
        requires
            ready(*self),
        ensures
            !r ==> self@.live(),
            r ==> self@.cut() || self@.ended() || self@.kind(0) == self@.eof,
    )]
    pub(crate) fn at_eof(&self) -> bool {
        self.0.at_eof()
    }

    #[verus_spec(r =>
        requires
            ready(*old(self)),
            read(kind),
        ensures
            ready(*final(self)),
            r ==> old(self)@.live() && final(self)@.steps(old(self)@) && g::on(
                old(self)@.toks,
                old(self)@.pos,
                kind,
            ),
            !r ==> final(self)@.quiet(old(self)@) && (final(self)@.halted || !g::on(
                old(self)@.toks,
                old(self)@.pos,
                kind,
            )),
    )]
    pub(crate) fn eat(&mut self, kind: K) -> bool {
        self.0.eat(kind.raw())
    }

    /// How many tokens are consumed.
    #[verus_spec(r => ensures r == self@.pos)]
    pub(crate) fn position(&self) -> usize {
        self.0.position()
    }

    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@.steps(old(self)@))]
    pub(crate) fn bump(&mut self) {
        self.0.bump();
    }

    /// Consumes `kind`, or records "expected ..." without consuming.
    #[verus_spec(r =>
        requires
            ready(*old(self)),
            read(kind),
        ensures
            ready(*final(self)),
            r ==> old(self)@.live() && final(self)@.steps(old(self)@) && g::on(
                old(self)@.toks,
                old(self)@.pos,
                kind,
            ),
            !r ==> final(self)@.pos == old(self)@.pos && final(self)@.fails(old(self)@) && (
            final(self)@.cut() || !g::on(old(self)@.toks, old(self)@.pos, kind)),
    )]
    pub(crate) fn expect(&mut self, kind: K) -> bool {
        let found = self.0.eat(kind.raw());
        if !found {
            self.0.error(missing(kind));
        }
        found
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.fails(old(self)@),
            final(self)@.pos == old(self)@.pos,
    )]
    pub(crate) fn error(&mut self, message: &str) {
        self.0.error(message);
    }

    #[verus_spec(
        requires
            ready(*old(self)),
        ensures
            ready(*final(self)),
            final(self)@.fails(old(self)@),
            final(self)@.ended() || final(self)@.kind(0) == final(self)@.eof || stop@.contains(
                final(self)@.kind(0).0,
            ),
    )]
    pub(crate) fn err_until(&mut self, message: &str, stop: TokenSet) {
        self.0.err_until(message, stop);
    }

    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@.opened(old(self)@))]
    pub(crate) fn start(&mut self) -> Marker {
        self.0.start()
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

    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@ == old(self)@)]
    pub(crate) fn done(&mut self, marker: Marker, kind: K) -> CompletedMarker {
        marker.complete(&mut self.0, kind.raw())
    }

    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@ == old(self)@)]
    pub(crate) fn abandon(&mut self, marker: Marker) {
        marker.abandon(&mut self.0);
    }

    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@.opened(old(self)@))]
    pub(crate) fn precede(&mut self, done: CompletedMarker) -> Marker {
        done.precede(&mut self.0)
    }

    /// Whether the token `n` ahead is the contextual word `word`, in any case.
    #[verus_spec(r =>
        requires
            ready(*self),
            n <= 0xffff,
        ensures
            r ==> self@.live(),
            self@.cut() || r == g::word(self@.toks, self@.pos + n, word@),
    )]
    pub(crate) fn at_word(&self, n: usize, word: &str) -> bool {
        matches!(self.nth(n), K::IDENT) && is(self.0.nth_text(n), word)
    }

    /// Consumes any word (a name, or a keyword spelled like one) as a name.
    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@.steps(old(self)@))]
    pub(crate) fn bump_name(&mut self) {
        self.0.bump_as(K::IDENT.raw());
    }

    /// Consumes the contextual word at the cursor as the keyword `kind`.
    #[verus_spec(requires ready(*old(self)), ensures ready(*final(self)), final(self)@.steps(old(self)@))]
    pub(crate) fn bump_word(&mut self, kind: K) {
        self.0.bump_as(kind.raw());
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

/// The lexemes of `source`: what `lexemes` returns.
pub(crate) uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// What the errors of `parse` say of the tokens `t`.
pub(crate) open spec fn verdict(parse: Parse, t: Seq<Tok>) -> bool {
    if parse.errors@.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        g::accepts(t)
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !g::accepts(t) || limited(kinds_of(parse.errors@))
    }
}

/// No token has the kind that stands for the end.
pub(crate) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// Whether a token of the input can be a `kind`.
pub(crate) open spec fn read(kind: K) -> bool {
    kind.code() < K::ERROR.code() && kind.code() != K::EOF.code()
}

/// What every rule needs, and keeps.
pub(crate) open spec fn ready(p: P<'_>) -> bool {
    p.0.wf() && p@.eof.0 == K::EOF.code()
}

/// [`Cursor::reads`], of a rule that is never empty.
pub(crate) open spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& new.cut() || (end matches Some(e) ==> old.pos < e)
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
    &&& new.cut() || if new.errors == begun.errors {
        whole == rest
    } else {
        new.errors.len() > begun.errors.len() && whole is None
    }
}

/// A number that is no kind's is not a word's: each number up to the last
/// reserved word's is a kind's.
pub(crate) proof fn lemma_foreign(raw: u16)
    requires
        K::foreign(raw),
    ensures
        !g::wordy(raw),
{
    let words = seq![
        K::RULE_KW,
        K::META_KW,
        K::SETUP_KW,
        K::EVENTS_KW,
        K::MATCH_KW,
        K::OUTCOME_KW,
        K::CONDITION_KW,
        K::OPTIONS_KW,
        K::EXPORT_KW,
        K::DEDUP_KW,
        K::ORDER_KW,
        K::LIMIT_KW,
        K::SELECT_KW,
        K::UNSELECT_KW,
        K::STAGE_KW,
        K::AND_KW,
        K::OR_KW,
        K::NOT_KW,
        K::NOCASE_KW,
        K::IN_KW,
        K::REGEX_KW,
        K::CIDR_KW,
        K::ANY_KW,
        K::ALL_KW,
        K::OVER_KW,
        K::BY_KW,
        K::BEFORE_KW,
        K::AFTER_KW,
        K::IF_KW,
        K::OF_KW,
        K::TRUE_KW,
        K::FALSE_KW,
        K::ASC_KW,
        K::DESC_KW,
        K::WINDOW_START_KW,
        K::WINDOW_END_KW,
    ];
    assert(K::IDENT.code() != raw);
    if raw < 36 {
        assert(words[raw as int].code() == raw);
    }
}

/// Two kinds with one number are one kind.
pub(crate) proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!
