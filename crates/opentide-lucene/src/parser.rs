//! The Lucene classic query grammar, as functions over
//! [`opentide_parse::Parser`]. It follows
//! `grammars/tree-sitter-opentide-lucene/grammar.js`: clauses have no
//! precedence, so a run of clauses and operators is one flat n-ary
//! `BooleanQuery`, however long.
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the queries that
//! `crate::grammar`, the grammar as a specification, accepts, but for a parse that hits a limit
//! and says so ([`parse_in`]). Each function's contract names the rule it reads.

use crate::Dialect;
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
    Event, Grammar, Input, Lexeme, Marker, Parse, Parser, TokenSet, build, debug_errors, debug_tree,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The toolkit's kinds for Lucene.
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

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lex` proves (#2944).
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@, networks),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str, networks: bool) -> Vec<Lexeme> {
    lex(source, networks)
}

/// Nesting (`(`) deeper than this is one error. The tree-sitter engine took
/// 10 000 levels; the floor every language keeps is `deep_queries`'
/// `NESTING_CEILING` (1,000). A level opens at most four nodes (a group, its
/// clause list, a modified clause and a field query), so the tree stays
/// under `MAX_TREE_DEPTH` (4,096) at this limit: at 1,024 levels a valid
/// query got `TreeTooDeep` instead.
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 1_000;

/// Error messages the analysis maps to its own text.
#[verus_verify]
pub(crate) const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
pub(crate) const MISSING_CLAUSE: &str = "missing a clause";
#[verus_verify]
pub(crate) const MISSING_BOUND: &str = "missing a range bound";
#[verus_verify]
pub(crate) const MISSING_TO: &str = "missing `TO`";
#[verus_verify]
pub(crate) const MISSING_CLOSE: &str = "missing a range closer";
#[verus_verify]
pub(crate) const UNEXPECTED: &str = "unexpected";

/// A token that stands for a term where a clause begins: `&&` and `||` are
/// operators only after a clause.
#[verus_spec(ensures TERMS@ =~= g::terms())]
const TERMS: TokenSet = K::set(&[K::Term, K::AmpAmp, K::PipePipe]);
#[verus_spec(ensures FIELD_NAMES@ =~= g::field_names())]
const FIELD_NAMES: TokenSet = K::set(&[K::Term, K::AmpAmp, K::PipePipe, K::Star, K::WildcardTerm]);
#[verus_spec(ensures TERM_QUERIES@ =~= g::term_queries())]
const TERM_QUERIES: TokenSet = K::set(&[
    K::Term,
    K::AmpAmp,
    K::PipePipe,
    K::Star,
    K::WildcardTerm,
    K::BareOperator,
]);
#[verus_spec(ensures BODIES@ =~= g::bodies())]
const BODIES: TokenSet = K::set(&[
    K::Term,
    K::AmpAmp,
    K::PipePipe,
    K::Star,
    K::WildcardTerm,
    K::BareOperator,
    K::Phrase,
    K::Regexp,
    K::LParen,
    K::LBracket,
    K::LBrace,
]);
#[verus_spec(ensures MODIFIERS@ =~= g::modifiers())]
const MODIFIERS: TokenSet = K::set(&[K::Plus, K::Minus, K::NotKw, K::Bang]);
#[verus_spec(ensures AND@ =~= g::and_ops())]
const AND: TokenSet = K::set(&[K::AndKw, K::AmpAmp]);
#[verus_spec(ensures OR@ =~= g::or_ops())]
const OR: TokenSet = K::set(&[K::OrKw, K::PipePipe]);
#[verus_spec(ensures BOUNDS@ =~= g::bounds())]
const BOUNDS: TokenSet = K::set(&[K::RangeTerm, K::Phrase]);
#[verus_spec(ensures CLOSERS@ =~= g::closers())]
const CLOSERS: TokenSet = K::set(&[K::RBracket, K::RBrace]);

/// Parses `source`, as Elasticsearch reads it.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    parse_in(source, Dialect::Elastic)
}

/// Parses `source` as `dialect` reads it.
pub(crate) fn parse_in(source: &str, dialect: Dialect) -> (SyntaxNode, Parse) {
    let parse = read(source, dialect.bare_networks());
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// Whether [`parse_in`] reports no error. Every error the grammar records is
/// one of the tree's, so a text with one is rejected without building the
/// tree (ADR 0014 §4). A text with none is built, as a backstop for the
/// errors only the build finds (a tree too deep, unbalanced events); the
/// grammar's own depth limit fires before either today.
pub(crate) fn accepts(source: &str, dialect: Dialect) -> bool {
    let input = Input::new(source, lexemes(source, dialect.bare_networks()), GRAMMAR);
    let events = events(&input);
    !events.iter().any(|e| matches!(e, Event::Error { .. }))
        && built(&input, events).errors.is_empty()
}

/// Reads `source`: its errors say whether the grammar accepts the tokens of its lexemes. With
/// `networks`, Carbon Black's IPv4 network is one term.
#[verus_spec(r =>
    ensures
        verdict(
            kinds_of(r.errors@),
            tokens_in(source@, lexemes_of(source@, networks), g::unread()),
        ),
)]
fn read(source: &str, networks: bool) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source, networks), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@, networks), g::unread());
    }
    let events = events(&input);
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
        verdict(errors_in(r@), tokens_of(*input)),
)]
fn events(input: &Input<'_>) -> Vec<Event> {
    let mut p = Parser::new(input);
    let root = p.start();
    query(&mut p);
    root.complete(&mut p, K::SourceFile.raw());
    p.finish()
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
fn at(p: &mut Parser<'_>, kind: K) -> bool {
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

/// Takes a `kind`, if one is there.
#[verus_spec(
    requires
        ready(*old(p)),
        kind.code() != K::Eof.code(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::maybe(old(p)@.toks, old(p)@.pos, kind))),
)]
fn maybe(p: &mut Parser<'_>, kind: K) {
    p.eat(kind.raw());
}

/// The markers a clause opened before its body: a `FieldQuery` and a
/// `ModifiedClause`, completed inside out once the body is read.
#[verus_verify]
struct Wrap {
    field: Option<Marker>,
    modified: Option<Marker>,
}

#[verus_verify]
impl Wrap {
    #[verus_spec(
        requires
            ready(*old(p)),
        ensures
            ready(*final(p)),
            still(final(p)@, old(p)@),
    )]
    fn finish(self, p: &mut Parser<'_>) {
        if let Some(m) = self.field {
            m.complete(p, K::FieldQuery.raw());
        }
        if let Some(m) = self.modified {
            m.complete(p, K::ModifiedClause.raw());
        }
    }
}

/// A clause list being read: the whole query, or the inside of a group
/// (`group` is that group's marker and what its clause opened around it).
#[verus_verify]
struct List {
    m: Marker,
    clauses: usize,
    /// Whether an operator was read and a clause must follow.
    pending: bool,
    /// Whether nothing was read yet: a group that closes so is `()`.
    empty: bool,
    group: Option<(Marker, Wrap)>,
}

/// `_query`: clauses and operators up to the end. A group's clause list is
/// read by the same loop, on an explicit stack, not by recursion: a level
/// of nesting costs a `List` on the heap, not a chain of stack frames (five
/// rules deep, which held only about 640 levels on a 1 MB debug stack).
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.pos == 0 && old(p)@.errors.len() == 0,
        old(p)@.depth == 0,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        final(p)@.cut() || g::accepts(old(p)@.toks) == (final(p)@.errors.len() == 0),
)]
fn query(p: &mut Parser<'_>) {
    // The lists around the current one, the outermost first.
    let mut outer: Vec<List> = Vec::new();
    let mut list = List {
        m: p.start(),
        clauses: 0,
        pending: false,
        empty: true,
        group: None,
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
        invariant_except_break
            nested(list, outer@),
            state(p@, list, outer@.len()),
        ensures
            p@.cut() || p@.depth == 0 && g::accepts(p@.toks) == (p@.errors.len() == 0),
        decreases p@.left(), outer@.len(),
    ))]
    loop {
        if p.at_eof() || (list.group.is_some() && at(p, K::RParen)) {
            list = match end(p, list, &mut outer) {
                Some(around) => around,
                None => break,
            };
            continue;
        }
        list.empty = false;
        if list.clauses > 0 && !list.pending && (p.at_set(AND) || p.at_set(OR)) {
            conjunction(p);
            list.pending = true;
            continue;
        }
        let modified = p.at_set(MODIFIERS);
        if modified || p.at_set(BODIES) {
            match clause(p, modified) {
                // The body is a group: read its clauses, then come back.
                Some(group) => {
                    proof! {
                        g::lemma_clauses(p@.toks, p@.pos, g::At::Start);
                    }
                    outer.push(list);
                    list = List {
                        m: p.start(),
                        clauses: 0,
                        pending: false,
                        empty: true,
                        group: Some(group),
                    };
                }
                None => {
                    list.clauses = list.clauses.saturating_add(1);
                    list.pending = false;
                }
            }
        } else {
            stray(p, list.pending);
            list.pending = false;
        }
    }
}

/// `list` ends: the list around it, one clause longer, or `None` when it is the whole query.
#[inline]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        nested(list, old(outer)@),
        state(old(p)@, list, old(outer)@.len()),
        old(p)@.cut() || old(p)@.pos == old(p)@.toks.len() || old(outer)@.len() > 0 && g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::RParen,
        ),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        match r {
            Some(around) => {
                &&& nested(around, final(outer)@)
                &&& state(final(p)@, around, final(outer)@.len())
                &&& final(outer)@.len() < old(outer)@.len()
            },
            None => final(p)@.cut() || final(p)@.depth == 0 && g::accepts(final(p)@.toks) == (
            final(p)@.errors.len() == 0),
        },
)]
fn end(p: &mut Parser<'_>, list: List, outer: &mut Vec<List>) -> Option<List> {
    // `( )`: Lucene wants a clause in a group (#4790). An unclosed
    // one is reported by `close_group`.
    if list.empty && !p.at_eof() {
        err(p, MISSING_CLAUSE);
    }
    end_list(p, list.m, list.clauses, list.pending);
    let (group, wrap) = list.group?;
    close_group(p, group);
    wrap.finish(p);
    let mut around = outer.pop()?;
    around.clauses = around.clauses.saturating_add(1);
    around.pending = false;
    Some(around)
}

/// A stray closer, an operator with no clause before it, `AND` where a clause begins: the token is
/// the error.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn stray(p: &mut Parser<'_>, pending: bool) {
    if pending {
        err(p, MISSING_CLAUSE);
    }
    p.err_and_bump(UNEXPECTED);
}

/// A clause list ends: one `BooleanQuery` when it holds more than one clause.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.pos == old(p)@.pos || final(p)@.cut(),
        pending ==> final(p)@.fails(old(p)@),
        !pending ==> still(final(p)@, old(p)@),
)]
fn end_list(p: &mut Parser<'_>, m: Marker, clauses: usize, pending: bool) {
    if pending {
        err(p, MISSING_CLAUSE);
    }
    if clauses > 1 {
        m.complete(p, K::BooleanQuery.raw());
    } else {
        m.abandon(p);
    }
}

/// An operator.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(old(p)@.pos + 1)),
        final(p)@.left() < old(p)@.left(),
)]
fn conjunction(p: &mut Parser<'_>) {
    let m = p.start();
    let kind = if p.at_set(AND) { K::And } else { K::Or };
    p.bump();
    m.complete(p, kind.raw());
}

/// A clause, with its modifier when it has one (`modified`). When its body is a group, the group
/// is open (its `(` read) and returned with what the clause opened around it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on_any(
            old(p)@.toks,
            old(p)@.pos,
            if modified {
                g::modifiers()
            } else {
                g::bodies()
            },
        ),
    ensures
        ready(*final(p)),
        opens(final(p)@, old(p)@, r is Some, g::clause(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn clause(p: &mut Parser<'_>, modified: bool) -> Option<(Marker, Wrap)> {
    if !modified {
        return clause_body(p, None);
    }
    let m = p.start();
    let n = p.start();
    let kind = if on(p, 0, K::Plus) {
        K::Required
    } else if on(p, 0, K::Minus) {
        K::Prohibited
    } else {
        K::Not
    };
    p.bump();
    n.complete(p, kind.raw());
    if p.at_set(BODIES) {
        clause_body(p, Some(m))
    } else {
        err(p, MISSING_CLAUSE);
        m.complete(p, K::ModifiedClause.raw());
        None
    }
}

/// `_clause`: a field query or a clause body.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        g::on_any(old(p)@.toks, old(p)@.pos, g::bodies()),
    ensures
        ready(*final(p)),
        opens(final(p)@, old(p)@, r is Some, g::field_or_body(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn clause_body(p: &mut Parser<'_>, modified: Option<Marker>) -> Option<(Marker, Wrap)> {
    if p.at_set(FIELD_NAMES) && on(p, 1, K::Colon) {
        let m = p.start();
        let name = p.start();
        term(p);
        name.complete(p, K::FieldName.raw());
        p.bump();
        let wrap = Wrap {
            field: Some(m),
            modified,
        };
        if p.at_set(BODIES) {
            body(p, wrap)
        } else {
            err(p, MISSING_CLAUSE);
            wrap.finish(p);
            None
        }
    } else {
        body(
            p,
            Wrap {
                field: None,
                modified,
            },
        )
    }
}

/// A group, a term, a phrase, a range or a regexp, with its suffixes. A
/// group is only opened here: `query` reads its clauses.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        g::on_any(old(p)@.toks, old(p)@.pos, g::bodies()),
    ensures
        ready(*final(p)),
        opens(final(p)@, old(p)@, r is Some, g::body(old(p)@.toks, old(p)@.pos)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn body(p: &mut Parser<'_>, wrap: Wrap) -> Option<(Marker, Wrap)> {
    if on(p, 0, K::LParen) {
        if !p.enter() {
            wrap.finish(p);
            return None;
        }
        let m = p.start();
        p.bump();
        return Some((m, wrap));
    }
    if on(p, 0, K::LBracket) || on(p, 0, K::LBrace) {
        range(p);
    } else if on(p, 0, K::Regexp) {
        let m = p.start();
        p.bump();
        // Lucene reads a `~` here too, and ignores it.
        suffix(p);
        m.complete(p, K::RegexpQuery.raw());
    } else if on(p, 0, K::Phrase) {
        let m = p.start();
        p.bump();
        suffix(p);
        m.complete(p, K::PhraseQuery.raw());
    } else if p.at_set(TERM_QUERIES) {
        let m = p.start();
        term(p);
        suffix(p);
        m.complete(p, K::TermQuery.raw());
    } else {
        // No other token starts a body: a look-up out of fuel ends here.
        p.err_and_bump(MISSING_CLAUSE);
    }
    wrap.finish(p);
    None
}

/// A term token; `&&` and `||` are terms here.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.steps(old(p)@),
)]
fn term(p: &mut Parser<'_>) {
    if p.at_set(TERMS) {
        p.bump_as(K::Term.raw());
    } else {
        p.bump();
    }
}

/// A boost and a fuzzy, in either order, once each.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(g::suffix(old(p)@.toks, old(p)@.pos))),
)]
fn suffix(p: &mut Parser<'_>) {
    if p.eat(K::Boost.raw()) {
        maybe(p, K::Fuzzy);
    } else if p.eat(K::Fuzzy.raw()) {
        maybe(p, K::Boost);
    }
}

/// A group's `)` and boost, after its clauses: the level that `body` entered is left.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.depth > 0,
    ensures
        ready(*final(p)),
        closes(final(p)@, old(p)@, g::group_end(old(p)@.toks, Some(old(p)@.pos))),
)]
fn close_group(p: &mut Parser<'_>, m: Marker) {
    if at(p, K::RParen) {
        p.bump();
    } else {
        err(p, MISSING_PAREN);
    }
    maybe(p, K::Boost);
    m.complete(p, K::Group.raw());
    p.exit();
}

/// `[lower TO upper]`, with `{` and `}` for an open end.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        g::on(old(p)@.toks, old(p)@.pos, K::LBracket) || g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::LBrace,
        ),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::simple(old(p)@.toks, old(p)@.pos)),
        final(p)@.left() < old(p)@.left(),
)]
fn range(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    bound(p);
    if !p.eat(K::ToKw.raw()) {
        err(p, MISSING_TO);
    }
    bound(p);
    if p.at_set(CLOSERS) {
        p.bump();
    } else {
        err(p, MISSING_CLOSE);
    }
    maybe(p, K::Boost);
    m.complete(p, K::RangeQuery.raw());
}

#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            if g::on_any(old(p)@.toks, old(p)@.pos, g::bounds()) {
                Some(old(p)@.pos + 1)
            } else {
                None
            },
        ),
)]
fn bound(p: &mut Parser<'_>) {
    if p.at_set(BOUNDS) {
        p.bump();
    } else {
        err(p, MISSING_BOUND);
    }
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>, networks: bool) -> Seq<Lexeme>;

/// What the errors of a parse say of the tokens `t`.
spec fn verdict(errors: Seq<opentide_parse::ErrorKind>, t: Seq<Tok>) -> bool {
    if errors.len() == 0 {
        // No error: the grammar accepts, whatever the limits did.
        g::accepts(t)
    } else {
        // An error: the grammar refuses, or an error says which limit was hit.
        !g::accepts(t) || limited(errors)
    }
}

/// No token has the kind that stands for the end.
spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::Eof.code()
}

/// What every rule needs, and keeps.
spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::Eof.code() && lexed(p@.toks)
}

/// Nothing read and no error since `old`, unless a limit was hit.
spec fn still(new: Cursor, old: Cursor) -> bool {
    new.reads(old, Some(old.pos))
}

/// What the parser is after reading a clause's rule from `old`, which ends at `end`. When its body
/// is a group (`group`), only the group's `(` is read, one level deeper: the rule ends where the
/// group does.
spec fn opens(new: Cursor, old: Cursor, group: bool, end: Option<int>) -> bool {
    if group {
        &&& new.follows(old)
        &&& new.cut() || new.depth == old.depth + 1 && new.errors == old.errors && end
            == g::group_end(new.toks, g::clauses(new.toks, new.pos, g::At::Start))
    } else {
        new.reads(old, end)
    }
}

/// What the parser is after reading the end of a group from `old`, which ends at `end`: as after
/// any rule, but one level up.
spec fn closes(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    new.reads(Cursor { depth: old.depth - 1, ..old }, end)
}

/// Every list but the outermost is a group's.
spec fn nested(list: List, outer: Seq<List>) -> bool {
    &&& list.group is Some <==> outer.len() > 0
    &&& forall|i: int| 0 <= i < outer.len() ==> ((#[trigger] outer[i]).group is Some <==> i > 0)
    &&& forall|i: int| 0 <= i < outer.len() ==> !(#[trigger] outer[i]).empty
}

/// Where `list` is, as the grammar says it.
spec fn place(list: List) -> g::At {
    if list.pending {
        g::At::Operator
    } else if list.clauses > 0 {
        g::At::Clause
    } else {
        g::At::Start
    }
}

/// The parser is inside `depth` groups with no error so far: the whole query reads as the grammar
/// reads the rest of `list`, then what is around it.
spec fn goes_on(new: Cursor, list: List, depth: nat) -> bool {
    &&& list.empty <==> place(list) is Start
    &&& if list.empty && depth == 0 {
        new.pos == 0
    } else {
        new.pos > 0
    }
    &&& g::clauses(new.toks, 0, g::At::Start) == g::unwind(
        new.toks,
        depth,
        g::clauses(new.toks, new.pos, place(list)),
    )
}

/// Inside `depth` groups, as many levels deep, reading `list`: with no error so far the parse
/// [`goes_on`], and with one the grammar refuses the query.
spec fn state(new: Cursor, list: List, depth: nat) -> bool {
    new.cut() || new.depth == depth && if new.errors.len() == 0 {
        goes_on(new, list, depth)
    } else {
        !g::accepts(new.toks)
    }
}

} // verus!

/// The tree of `source` and its errors as indented text, for the snapshot
/// tests (`tests/trees.rs`).
pub(crate) fn debug(source: &str) -> String {
    let (root, parse) = parse(source);
    let mut out = debug_tree(&root, |k| format!("{k:?}"));
    // Kind names, not message spellings: several kinds read "a term".
    out.push_str(&debug_errors(&parse.errors, |k| {
        format!("{:?}", K::from_raw(k))
    }));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Queries of the corpus and the external sets, written here: an engine
    /// crate reads no file, its tests in `src/` included (`check-io-free.sh`).
    const SAMPLES: &[&str] = &[
        r#"(a OR b) AND c"#,
        r#"process.name:AND"#,
        r#"message:"failed login"#,
        r#"title:alert^2"#,
        r#"book.*:x"#,
        r#"bytes:[100 TO 200} AND @timestamp:[now-1d/d TO now]"#,
        r#"process.name:"#,
        r#"title:alert^"#,
        r#"name:jon~1 AND name:bob~AUTO"#,
        r#"process.name:cmd* AND file.name:a?c"#,
        r#"bytes:[100 TO]"#,
        r#"process.name:cmd.exe AND _exists_:host.name"#,
        r#"*:"#,
        r#"process.name:/cmd\.exe/"#,
        r#"+title:quick -body:"brown fox"~3 NOT status:500"#,
        r#"a && b || !c"#,
        r#"field:(one two "three four")^1.5"#,
        r#"port:>=1024 AND port:<49152"#,
        r#"path:C\:\\Windows\\System32\\*"#,
        r#"user.name:"SYSTEM" OR user.name:LOCAL\ SERVICE"#,
        r#"(a:1 or b:2) and c:3"#,
        r#"event.code >= 4624"#,
        r#"title:{a TO *]"#,
        r#"/re[gx]+p/ AND x"#,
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
            sources.push(format!("{}a{}", "(".repeat(depth), ")".repeat(depth)));
        }
        let (mut accepted, mut rejected) = (0, 0);
        for source in &sources {
            let expected = parse(source).1.errors.is_empty();
            assert_eq!(accepts(source, Dialect::Elastic), expected, "{source:?}");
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

    /// A rejected text builds no tree through the public `parses` (ADR 0014
    /// §7): the other engine asks it of every query its own grammar rejects.
    #[test]
    fn a_rejected_text_builds_no_tree() {
        let before = trees_built();
        assert!(!crate::parses("a AND (b OR c"));
        assert_eq!(trees_built() - before, 0);
        assert!(crate::parses("a AND (b OR c)"));
        assert_eq!(trees_built() - before, 1);
    }

    #[test]
    fn every_tree_is_lossless() {
        for source in [
            "a AND (b OR c",
            "\\ \"x y:\u{e9}\u{a0}AND\n\tOR",
            "f:[ a TO",
            ")(}{:^~",
            "a:[1 TO 2}^3 -",
            "",
            "   ",
        ] {
            let (root, _) = parse(source);
            assert_eq!(root.text(), source, "{source:?}");
        }
    }

    #[test]
    fn a_chain_is_one_flat_node() {
        let n = 20_000;
        let source = vec!["a:1"; n].join(" OR ");
        let (root, parse) = parse(&source);
        assert!(parse.errors.is_empty());
        assert!(parse.depth < 10, "depth {}", parse.depth);
        let chain = root.first_child().expect("the clause list");
        assert_eq!(chain.kind(), K::BooleanQuery);
        // The clauses and the operators between them.
        assert_eq!(chain.children().count(), 2 * n - 1);
    }

    #[test]
    fn a_stray_token_is_an_error_and_the_parse_goes_on() {
        let (root, parse) = parse("a ) b AND");
        assert_eq!(root.text(), "a ) b AND");
        assert!(parse.errors.len() >= 2);
    }
}
