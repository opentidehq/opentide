//! Kibana KQL's grammar, as functions over [`opentide_parse::Parser`]. It
//! follows `grammars/tree-sitter-opentide-kuery/grammar.js` (Kibana's
//! `grammar.peggy`): `or` < `and` < `not`; a run of `and` (or `or`) is one
//! flat node, so a 20 000-term chain is not 20 000 levels deep.
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the queries that
//! `crate::grammar`, the grammar as a specification, accepts, but for a parse that hits a limit
//! and says so ([`read`]). Each function's contract names the rule it reads.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, errors_in, group_follows, kinds_of, lemma_tokens_in, limited, replayable,
    tiled, tokens_in, tokens_of, unread,
};
use opentide_parse::{
    Event, Grammar, Input, LastParse, Lexeme, Parse, Parser, TokenSet, build, debug_errors,
    debug_tree,
};
use std::rc::Rc;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Nesting (`(`, `field:(`, `field:{`) deeper than this is one error. The
/// tree-sitter engine took 10 000 levels; the floor every language keeps is
/// `deep_queries`' `NESTING_CEILING` (1,000), and a level is at most three
/// nodes, far under `MAX_TREE_DEPTH`.
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 1_024;

/// Error messages the analysis maps to its own text.
#[verus_verify]
pub(crate) const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
pub(crate) const MISSING_BRACE: &str = "missing `}`";
#[verus_verify]
pub(crate) const MISSING_VALUE: &str = "missing a value";
#[verus_verify]
pub(crate) const UNEXPECTED: &str = "unexpected";

/// The toolkit's kinds for Kibana KQL.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::Eof.code(),
    unread(GRAMMAR) == g::unread(),
)]
const GRAMMAR: Grammar = Grammar {
    eof: K::Eof.raw(),
    error: K::Error.raw(),
    trivia: K::set(&[K::Whitespace]),
    max_depth: MAX_DEPTH,
};

/// What an unquoted literal may start with: any word, a keyword too.
#[verus_spec(ensures WORDISH@ =~= g::wordish())]
const WORDISH: TokenSet = K::set(&[K::Word, K::OrKw, K::AndKw, K::NotKw]);
/// What goes on with an unquoted literal: Kibana's grammar has no `not` there.
#[verus_spec(ensures WORDY@ =~= g::wordy())]
const WORDY: TokenSet = K::set(&[K::Word, K::NotKw]);
#[verus_spec(ensures RANGE_OPS@ =~= g::range_ops())]
pub(crate) const RANGE_OPS: TokenSet = K::set(&[K::Lt, K::Lte, K::Gt, K::Gte]);
#[verus_spec(ensures !LITERAL@.contains(K::Eof.code()))]
const LITERAL: TokenSet = K::set(&[K::Word, K::QuotedString]);
/// Where [`close`]'s recovery stops, for each closing token.
#[verus_spec(ensures !PAREN@.contains(K::Eof.code()))]
const PAREN: TokenSet = K::set(&[K::RParen]);
#[verus_spec(ensures !BRACE@.contains(K::Eof.code()))]
const BRACE: TokenSet = K::set(&[K::RBrace]);

/// A tree and its parse.
pub(crate) type Parsed = (SyntaxNode, Parse);

/// The masked parse of `source`, shared by [`crate::analyze`],
/// [`crate::fields`] and [`crate::ecs_diagnostics`]: an editor asks all three
/// for the same text, and the last parse on this thread is kept (one per
/// text, epic #1219's one-parse memo).
pub(crate) fn parse_memo(source: &str) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    LAST.with(|last| last.get(source, |source| parse(source, true)))
}

/// [`parse_memo`] for a Kibana that reads a trailing `not` as text when
/// `trailing_not` (9.6's `TrailingNot`, #3253); its own memo, so the two
/// readings of one text are both kept.
pub(crate) fn parse_memo_on(source: &str, trailing_not: bool) -> Rc<Parsed> {
    thread_local! {
        static LAST: LastParse<Parsed> = const { LastParse::new() };
    }
    // A text the default reading accepts reads the same with the flag: the
    // flag only turns a trailing `not` that is an error into text (#3253),
    // so the second parse is for a broken query alone.
    let default = parse_memo(source);
    if !trailing_not || default.1.errors.is_empty() {
        return default;
    }
    LAST.with(|last| {
        last.get(source, |source| {
            let parse = read(source, true, true);
            (SyntaxNode::new_root(parse.green.clone()), parse)
        })
    })
}

/// Parses `source` (with Kibana's trailing-keyword masking when `mask`).
pub(crate) fn parse(source: &str, mask: bool) -> (SyntaxNode, Parse) {
    let parse = read(source, mask, false);
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// Whether [`parse`] reports no error. Every error the grammar records is
/// one of the tree's, so a text with one is rejected without building the
/// tree (ADR 0014 §4). A text with none is built, as a backstop for the
/// errors only the build finds (a tree too deep, unbalanced events); the
/// grammar's own depth limit fires before either today.
pub(crate) fn accepts(source: &str, mask: bool) -> bool {
    let input = Input::new(source, lexemes(source, mask), GRAMMAR);
    let events = events(&input, false);
    !events.iter().any(|e| matches!(e, Event::Error { .. }))
        && built(&input, events).errors.is_empty()
}

#[cfg(test)]
thread_local! {
    /// The trees built on this thread: [`trees_built`].
    static TREES_BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many trees this thread has built (ADR 0014 §7).
#[cfg(test)]
pub(crate) fn trees_built() -> usize {
    TREES_BUILT.get()
}

#[inline]
#[verus_spec(r =>
    ensures
        replayable(events@) ==> kinds_of(r.errors@) == errors_in(events@),
)]
fn built(input: &Input<'_>, events: Vec<Event>) -> Parse {
    #[cfg(test)]
    TREES_BUILT.set(TREES_BUILT.get() + 1);
    build(input, events)
}

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@, mask),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str, mask: bool) -> Vec<Lexeme> {
    lex(source, mask)
}

/// Reads `source`: its errors say whether the grammar accepts the tokens of its lexemes. A
/// trailing `not` is text when `trailing_not` ([`negates`]).
#[verus_spec(r =>
    ensures
        verdict(
            kinds_of(r.errors@),
            tokens_in(source@, lexemes_of(source@, mask), g::unread()),
            trailing_not,
        ),
)]
fn read(source: &str, mask: bool, trailing_not: bool) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source, mask), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@, mask), g::unread());
    }
    let events = events(&input, trailing_not);
    built(&input, events)
}

/// The grammar's events over `input`, before the tree is built: their errors say whether the
/// grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::Eof.code(),
        lexed(tokens_of(*input)),
    ensures
        replayable(r@),
        verdict(errors_in(r@), tokens_of(*input), tn),
)]
fn events(input: &Input<'_>, tn: bool) -> Vec<Event> {
    let mut p = Parser::new(input);
    let root = p.start();
    if !p.at_eof() {
        or_query(&mut p, tn);
    }
    // What follows a complete query cannot continue it (KQL has no implicit
    // `and`): skip a token, and read on as tree-sitter's recovery does.
    p.at(K::Eof.raw());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            p@.toks == tokens_of(*input),
            p@.cut() || g::accepts(p@.toks, tn) == (p@.errors.len() == 0 && p@.pos == p@.toks.len()),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if on(&p, 0, K::LParen) || on(&p, 0, K::QuotedString) || on_any(&p, 0, WORDISH) {
            or_query(&mut p, tn);
        }
    }
    root.complete(&mut p, K::SourceFile.raw());
    p.finish()
}

// ---- Helpers -------------------------------------------------------------------------------

/// Whether the current token is a `kind`; a miss adds it to the next error's expected set.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() != K::Eof.code(),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> final(p)@.live() && g::on(old(p)@.toks, old(p)@.pos, kind),
        !r ==> final(p)@.cut() || !g::on(old(p)@.toks, old(p)@.pos, kind),
)]
pub(crate) fn at(p: &mut Parser<'_>, kind: K) -> bool {
    p.at(kind.raw())
}

/// Whether the `n`th token ahead is a `kind`. A miss is not recorded as expected.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        kind.code() != K::Eof.code(),
    ensures
        r ==> p@.live() && g::on(p@.toks, p@.pos + n, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + n, kind),
)]
fn on(p: &Parser<'_>, n: usize, kind: K) -> bool {
    p.nth(n).0 == kind.raw().0
}

/// Whether the kind of the `n`th token ahead is in `set`. A miss is not recorded as expected.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        !set@.contains(K::Eof.code()),
    ensures
        r ==> p@.live() && g::on_any(p@.toks, p@.pos + n, set@),
        !r ==> p@.cut() || !g::on_any(p@.toks, p@.pos + n, set@),
)]
fn on_any(p: &Parser<'_>, n: usize, set: TokenSet) -> bool {
    set.contains(p.nth(n))
}

#[cold]
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        final(p)@.pos == old(p)@.pos,
)]
fn err(p: &mut Parser<'_>, message: &'static str) {
    p.error(message);
}

// ---- Queries -------------------------------------------------------------------------------

/// `and_query (or and_query)*`, one flat node when there is an `or`. With `tn`, a trailing `not`
/// is text ([`negates`]).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::or_query(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 3nat,
)]
fn or_query(p: &mut Parser<'_>, tn: bool) {
    let m = p.start();
    and_query(p, tn);
    if !at(p, K::OrKw) {
        m.abandon(p);
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            goes_on(
                p@,
                old(p)@,
                g::or_query(old(p)@.toks, old(p)@.pos, tn),
                g::ors(p@.toks, p@.pos, tn),
            ),
        ensures
            eats(p@, old(p)@, g::or_query(old(p)@.toks, old(p)@.pos, tn)),
        decreases p@.left(),
    ))]
    while at(p, K::OrKw) {
        p.bump();
        and_query(p, tn);
    }
    m.complete(p, K::OrQuery.raw());
}

/// `not_query (and not_query)*`, one flat node when there is an `and`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::and_query(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 2nat,
)]
fn and_query(p: &mut Parser<'_>, tn: bool) {
    let m = p.start();
    not_query(p, tn);
    if !at(p, K::AndKw) {
        m.abandon(p);
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            goes_on(
                p@,
                old(p)@,
                g::and_query(old(p)@.toks, old(p)@.pos, tn),
                g::ands(p@.toks, p@.pos, tn),
            ),
        ensures
            eats(p@, old(p)@, g::and_query(old(p)@.toks, old(p)@.pos, tn)),
        decreases p@.left(),
    ))]
    while at(p, K::AndKw) {
        p.bump();
        not_query(p, tn);
    }
    m.complete(p, K::AndQuery.raw());
}

/// Whether the current token is a `not` that negates what follows.
///
/// With `tn` it is not one in Kibana 9.6's `TrailingNot` (elastic/kibana@main `grammar.peggy`): a
/// `not` that white space follows and no clause does (the end, a `)` or a `}` next) is text, the
/// value `not`. Before 9.6 the query fails there. The lexer's mask already makes a `not` with no
/// white space after it a word, so a `not` keyword before one of the three had white space after
/// it. The token after is read only once the current one is a `not` keyword.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> final(p)@.live(),
        final(p)@.cut() || r == g::negates(old(p)@.toks, old(p)@.pos, tn),
)]
fn negates(p: &mut Parser<'_>, tn: bool) -> bool {
    at(p, K::NotKw) && !(tn && trailing_not(p))
}

/// Whether the end, a `)` or a `}` is after the current token.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::trailing(p@.toks, p@.pos),
)]
fn trailing_not(p: &Parser<'_>) -> bool {
    let next = p.nth(1).0;
    next == K::Eof.raw().0 || next == K::RParen.raw().0 || next == K::RBrace.raw().0
}

/// `not? sub_query`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::not_query(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 1nat,
)]
fn not_query(p: &mut Parser<'_>, tn: bool) {
    if negates(p, tn) {
        let m = p.start();
        p.bump();
        sub_query(p, tn);
        m.complete(p, K::NotQuery.raw());
    } else {
        sub_query(p, tn);
    }
}

/// A group, or a literal that may turn out to be a field.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::sub_query(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 0nat,
)]
fn sub_query(p: &mut Parser<'_>, tn: bool) {
    if at(p, K::LParen) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        or_query(p, tn);
        close(p, K::RParen, MISSING_PAREN);
        m.complete(p, K::Group.raw());
        p.exit();
        return;
    }
    let outer = p.start();
    let field = p.start();
    if !literal(p) {
        field.abandon(p);
        outer.abandon(p);
        err(p, MISSING_VALUE);
        return;
    }
    if at(p, K::Colon) {
        field.complete(p, K::Field.raw());
        p.bump();
        if at(p, K::LBrace) {
            if p.enter() {
                p.bump();
                or_query(p, tn);
                close(p, K::RBrace, MISSING_BRACE);
                p.exit();
            }
            outer.complete(p, K::NestedQuery.raw());
        } else {
            value(p, tn);
            outer.complete(p, K::FieldValueExpression.raw());
        }
    } else if p.at_set(RANGE_OPS) {
        field.complete(p, K::Field.raw());
        p.bump();
        if !literal(p) {
            err(p, MISSING_VALUE);
        }
        outer.complete(p, K::RangeExpression.raw());
    } else {
        field.abandon(p);
        outer.complete(p, K::ValueExpression.raw());
    }
}

/// `)` or `}`; anything else before it is one error node.
#[verus_spec(
    requires
        ready(*old(p)),
        kind.code() != K::Eof.code(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), kind)),
)]
pub(crate) fn close(p: &mut Parser<'_>, kind: K, missing: &'static str) {
    if at(p, kind) {
        p.bump();
        return;
    }
    if p.at_eof() {
        err(p, missing);
        return;
    }
    let stop = match kind {
        K::RBrace => BRACE,
        _ => PAREN,
    };
    p.err_until(UNEXPECTED, stop);
    if at(p, kind) {
        p.bump();
    } else {
        err(p, missing);
    }
}

// ---- Values --------------------------------------------------------------------------------

/// A quoted string, or a run of words (`and`/`or` end it, `not` does not:
/// Kibana's grammar has no keyword there). `false` when there is none, for
/// the caller to report.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        r ==> eats(final(p)@, old(p)@, g::literal(old(p)@.toks, old(p)@.pos)),
        !r ==> final(p)@.follows(old(p)@) && final(p)@.level(old(p)@) && (final(p)@.cut() || g::literal(
            old(p)@.toks,
            old(p)@.pos,
        ) is None),
)]
fn literal(p: &mut Parser<'_>) -> bool {
    // What fits here, for an error's expected set: a word or a quoted string
    // (`and`, `or` and `not` are words here, so they are not named).
    p.at_set(LITERAL);
    // A character no token takes (a lone `\`, an unclosed `"`) is an error
    // node; the literal may follow it.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || p@.errors == old(p)@.errors && p@.pos == old(p)@.pos || p@.errors.len()
                > old(p)@.errors.len() && g::literal(old(p)@.toks, old(p)@.pos) is None,
        decreases p@.left(),
    ))]
    while on(p, 0, K::ErrorToken) {
        p.err_and_bump(UNEXPECTED);
    }
    if on(p, 0, K::QuotedString) {
        p.bump();
        return true;
    }
    if !on_any(p, 0, WORDISH) {
        return false;
    }
    let m = p.start();
    p.bump_as(K::Word.raw());
    // A further word continues the value: valid, but not worth naming in an
    // error's expected set, so the lookahead is not recorded.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || if p@.errors == old(p)@.errors {
                p@.pos > old(p)@.pos && g::literal(old(p)@.toks, old(p)@.pos) == Some(
                    g::words(p@.toks, p@.pos),
                )
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::literal(old(p)@.toks, old(p)@.pos) is None
            },
        decreases p@.left(),
    ))]
    while on_any(p, 0, WORDY) {
        p.bump_as(K::Word.raw());
    }
    m.complete(p, K::UnquotedLiteral.raw());
    true
}

/// After `field:`, or inside its list: a `( list )` or a literal.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::value(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 0nat,
)]
fn value(p: &mut Parser<'_>, tn: bool) {
    if at(p, K::LParen) {
        if !p.enter() {
            return;
        }
        let m = p.start();
        p.bump();
        or_list(p, tn);
        close(p, K::RParen, MISSING_PAREN);
        m.complete(p, K::ValueList.raw());
        p.exit();
    } else if !literal(p) {
        err(p, MISSING_VALUE);
    }
}

/// `and_list (or and_list)*`, as [`or_query`].
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::or_list(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 3nat,
)]
fn or_list(p: &mut Parser<'_>, tn: bool) {
    let m = p.start();
    and_list(p, tn);
    if !at(p, K::OrKw) {
        m.abandon(p);
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            goes_on(
                p@,
                old(p)@,
                g::or_list(old(p)@.toks, old(p)@.pos, tn),
                g::list_ors(p@.toks, p@.pos, tn),
            ),
        ensures
            eats(p@, old(p)@, g::or_list(old(p)@.toks, old(p)@.pos, tn)),
        decreases p@.left(),
    ))]
    while at(p, K::OrKw) {
        p.bump();
        and_list(p, tn);
    }
    m.complete(p, K::OrList.raw());
}

/// `not_list (and not_list)*`, as [`and_query`].
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::and_list(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 2nat,
)]
fn and_list(p: &mut Parser<'_>, tn: bool) {
    let m = p.start();
    not_list(p, tn);
    if !at(p, K::AndKw) {
        m.abandon(p);
        return;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            goes_on(
                p@,
                old(p)@,
                g::and_list(old(p)@.toks, old(p)@.pos, tn),
                g::list_ands(p@.toks, p@.pos, tn),
            ),
        ensures
            eats(p@, old(p)@, g::and_list(old(p)@.toks, old(p)@.pos, tn)),
        decreases p@.left(),
    ))]
    while at(p, K::AndKw) {
        p.bump();
        not_list(p, tn);
    }
    m.complete(p, K::AndList.raw());
}

/// `not? value`.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::not_list(old(p)@.toks, old(p)@.pos, tn)),
    decreases old(p)@.left(), 1nat,
)]
fn not_list(p: &mut Parser<'_>, tn: bool) {
    if negates(p, tn) {
        let m = p.start();
        p.bump();
        value(p, tn);
        m.complete(p, K::NotList.raw());
    } else {
        value(p, tn);
    }
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>, mask: bool) -> Seq<Lexeme>;

/// What the errors of a parse say of the tokens `t`.
spec fn verdict(errors: Seq<opentide_parse::ErrorKind>, t: Seq<Tok>, tn: bool) -> bool {
    if errors.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        g::accepts(t, tn)
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !g::accepts(t, tn) || limited(errors)
    }
}

/// No token has the kind that stands for the end.
pub(crate) open spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::Eof.code()
}

/// What every rule needs, and keeps.
pub(crate) open spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::Eof.code() && lexed(p@.toks)
}

/// `new` is what the parser is after reading a rule from `old`, which ends at
/// `end`, past a token at least.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& new.cut() || end is None || new.pos > old.pos
}

/// Inside a chain that started at `old`, whose rule reads to `whole` from there: the chain goes on
/// to `rest` from `new`, or the rule has no reading and an error says so.
spec fn goes_on(new: Cursor, old: Cursor, whole: Option<int>, rest: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.level(old)
    &&& new.cut() || if new.errors == old.errors {
        new.pos > old.pos && whole == rest
    } else {
        new.errors.len() > old.errors.len() && whole is None
    }
}

} // verus!

/// The tree of `source` and its errors as indented text, for the snapshot
/// tests (`tests/trees.rs`).
pub(crate) fn debug(source: &str) -> String {
    let (root, parse) = parse(source, true);
    debug_parsed(&root, &parse)
}

/// [`debug`] of a tree and its parse.
pub(crate) fn debug_parsed(root: &SyntaxNode, parse: &Parse) -> String {
    let mut out = debug_tree(root, |k| format!("{k:?}"));
    out.push_str(&debug_errors(&parse.errors, |k| {
        K::from_raw(k).describe().to_owned()
    }));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Kuery;
    use opentide_parse::{ErrorKind, MAX_TREE_DEPTH};

    /// Queries of the corpus and the external sets, written here: an engine
    /// crate reads no file, its tests in `src/` included (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        r#"process.name:"cmd.exe""#,
        r#"host.os.type:(not )"#,
        r#""process.name:cmd.exe"#,
        r#"not(user.name:SYSTEM)"#,
        r#"message:"failed login""#,
        r#"(a:1 or b:2) and c:3"#,
        r#"event.category:process and(event.type:start)"#,
        r#"process.name:(cmd.exe or"#,
        r#"powershell"#,
        r#"process.name:(cmd.exe or "power shell.exe")"#,
        r#"process.name:cmd.exe or )"#,
        r#"event.category:process and event.type:start"#,
        r#"host.os.type:(windows or linux)"#,
        r#"event.code >= "#,
        r#"event.code >= 4624 and event.code < 4700"#,
        r#"user.name:* and not user.name:SYSTEM"#,
        r#"process.args:{ name:"-enc" and value:* }"#,
        r#"destination.ip:"10.0.0.0/8" or destination.port:(22 or 3389)"#,
        r#"file.path:C\:\\Windows\\* and file.extension:exe"#,
        r#"a:1 and b:2 or c:3 and not d:4"#,
        r#"title:alert^2 AND -status:[200 TO 299}"#,
        r#"process.name:cmd* AND file.name:a?c"#,
        r#"name:jon~1 OR /joh?n/"#,
        r#"a:1 and"#,
        r#"not"#,
        r#"(a:1"#,
    ];

    /// The samples, each cut at every
    /// character: valid and broken queries alike.
    fn texts() -> Vec<String> {
        let mut out: Vec<String> = SAMPLES.iter().map(|s| (*s).to_owned()).collect();
        let cut: Vec<String> = out
            .iter()
            .filter(|t| t.len() < 400)
            .flat_map(|t| {
                t.char_indices()
                    .map(|(i, _)| t.get(..i).unwrap().to_owned())
                    .collect::<Vec<_>>()
            })
            .collect();
        out.extend(cut);
        out
    }

    /// `accepts` is `parse`'s verdict, on every text and at the grammar's
    /// nesting limit (its own depth error, an error event, fires there before
    /// the build could find a tree too deep).
    #[test]
    fn accepts_is_the_parse_without_errors() {
        let mut sources = texts();
        for depth in [MAX_DEPTH - 1, MAX_DEPTH, MAX_DEPTH + 1] {
            let depth = depth as usize;
            sources.push(format!("{}a:1{}", "(".repeat(depth), ")".repeat(depth)));
        }
        let (mut accepted, mut rejected) = (0, 0);
        for source in &sources {
            let expected = parse(source, false).1.errors.is_empty();
            assert_eq!(accepts(source, false), expected, "{source:?}");
            if expected {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
        assert!(
            accepted > 100 && rejected > 100,
            "{accepted} accepted, {rejected} rejected"
        );
    }

    /// What is wrong between brackets ends at the bracket that closes them: one
    /// error, and what follows is read.
    #[test]
    fn an_error_between_brackets_ends_at_their_own_closing_one() {
        for source in ["a: { b: c : d } and e: f", "(a: b : c) and e: f"] {
            let errors = parse(source, false).1.errors;
            let messages: Vec<_> = errors.iter().map(|e| e.message.as_str()).collect();
            assert_eq!(messages, [UNEXPECTED], "{source}");
        }
        // The other kind of bracket closes nothing.
        for (source, missing) in [
            ("a: { b: c : d )", MISSING_BRACE),
            ("(a: b : c }", MISSING_PAREN),
        ] {
            let errors = parse(source, false).1.errors;
            let messages: Vec<_> = errors.iter().map(|e| e.message.as_str()).collect();
            assert_eq!(messages, [UNEXPECTED, missing], "{source}");
        }
    }

    /// A rejected text builds no tree through the public `parses` (ADR 0014
    /// §7): the other engine asks it of every query its own grammar rejects.
    #[test]
    fn a_rejected_text_builds_no_tree() {
        let before = trees_built();
        assert!(!crate::parses("a:1 and (b or c"));
        assert_eq!(trees_built() - before, 0);
        assert!(crate::parses("a:1 and (b or c)"));
        assert_eq!(trees_built() - before, 1);
    }

    #[test]
    fn every_tree_is_lossless() {
        for source in [
            "a:1 and (b or c",
            "\\ \"x y:\u{e9}\u{a0}and\n\tor",
            "f:{ a:(b or",
            ")(}{:<<=",
            "",
            "   ",
        ] {
            let (root, _) = parse(source, true);
            assert_eq!(root.text(), source, "{source:?}");
        }
    }

    #[test]
    fn a_chain_is_one_flat_node() {
        let n = 20_000;
        let source = vec!["a:1"; n].join(" or ");
        let (root, parse) = parse(&source, true);
        assert!(parse.errors.is_empty());
        assert!(parse.depth < 10, "depth {}", parse.depth);
        let chain = root.first_child().expect("the or chain");
        assert_eq!(chain.kind(), K::OrQuery);
        assert_eq!(chain.children().count(), n);
    }

    #[test]
    fn nesting_past_the_limit_is_one_diagnostic_not_an_overflow() {
        for source in [
            "(".repeat(200_000),
            format!("{}a{}", "(".repeat(100_000), ")".repeat(100_000)),
            format!("f:{}a", "(".repeat(100_000)),
            "a:{".repeat(50_000),
        ] {
            let (root, parse) = parse(&source, true);
            assert_eq!(root.text(), source.as_str());
            let deep: Vec<_> = parse
                .errors
                .iter()
                .filter(|e| matches!(e.kind, ErrorKind::TooDeep { .. }))
                .collect();
            assert_eq!(deep.len(), 1, "{:?}", parse.errors.len());
            assert!(parse.depth < MAX_TREE_DEPTH);
        }
    }

    #[test]
    fn nesting_at_the_limit_parses() {
        let levels = usize::try_from(MAX_DEPTH).expect("fits");
        for source in [
            format!("{}a:1{}", "(".repeat(levels), ")".repeat(levels)),
            format!("a:{}b{}", "(".repeat(levels), ")".repeat(levels)),
            format!("{}a:1{}", "a:{".repeat(levels), "}".repeat(levels)),
        ] {
            let (_, parse) = parse(&source, true);
            assert!(parse.errors.is_empty(), "{:?}", &parse.errors[..1]);
        }
    }

    #[test]
    fn the_language_maps_its_kinds_both_ways() {
        use rowan::Language;
        for k in [K::Whitespace, K::Group, K::Error] {
            assert_eq!(Kuery::kind_from_raw(Kuery::kind_to_raw(k)), k);
        }
    }
}
