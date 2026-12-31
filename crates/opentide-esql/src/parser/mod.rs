//! The ES|QL parser: recursive descent over `opentide-parse`, with a Pratt
//! loop for expressions. It builds the tree `esql.ungram` describes.
//!
//! The lexer reads every word as [`K::WORD`]; ES|QL's keywords are contextual,
//! so a grammar function asks `at_kw` where a keyword may stand, and re-kinds
//! the word it takes (`bump_as`).
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the
//! queries that `crate::grammar`, the grammar as a specification, accepts, but
//! for a parse that hits a limit and says so ([`parse`]). Each function's
//! contract names the rule it reads.

mod commands;
mod expressions;
mod processing;

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer;
use crate::syntax::SyntaxKind as K;
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_of,
    touching, unread,
};
use opentide_parse::{Grammar, Input, Lexeme, Parse, Parser, TokenSet, build};
use rowan::SyntaxKind;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The toolkit's view of the language. The nesting limit sits above the
/// floor `deep_queries` holds (1,000 parentheses) by the levels a query's own
/// structure adds.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::EOF.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::COMMENT]),
    max_depth: 1_100,
};

/// The operator levels, from the loosest. A condition is a `not`, a tuple before `in`, a match
/// (`a : "b"`), or a comparison and the predicate after it (`in`, `is null`, `like`, `rlike`).
#[verus_verify]
pub const OR: u8 = 1;
#[verus_verify]
pub const AND: u8 = 2;
#[verus_verify]
pub const CONDITION: u8 = 3;
#[verus_verify]
pub const COMPARISON: u8 = 4;
#[verus_verify]
pub const ADDITIVE: u8 = 5;
#[verus_verify]
pub const MULTIPLICATIVE: u8 = 6;
#[verus_verify]
pub const UNARY: u8 = 7;
#[verus_verify]
pub const CAST: u8 = 8;

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lexer::lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lexer::lex(source)
}

/// Parses `source` into a lossless tree and its syntax errors, which say whether the grammar
/// accepts the tokens of its lexemes.
#[verus_spec(r => ensures verdict(r, g::tokens(source@, lexemes_of(source@))))]
pub fn parse(source: &str) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    source_file(&input)
}

/// No kind: an error that goes to the end.
#[verus_spec(ensures true)]
const NOTHING: TokenSet = K::set(&[]);

/// `SourceFile = SetCommand* Query?`
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, tokens_of(*input)),
)]
fn source_file(input: &Input<'_>) -> Parse {
    proof! { reveal(g::settings); reveal(g::query); reveal(g::source); }
    let mut p = Parser::new(input);
    proof_decl! { let ghost begun = p@; }
    let m = p.start();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            p@.follows(begun),
            p@.level(begun),
            begun.toks == tokens_of(*input),
            begun.errors.len() == 0,
            p@.cut() || if p@.errors.len() == 0 {
                g::accepts(begun.toks) == g::settings(begun.toks, p@.pos)
            } else {
                !g::accepts(begun.toks)
            },
        decreases p@.left(),
    ))]
    while at_kw(&mut p, K::SET_KW) {
        proof! { reveal(g::settings); reveal(g::query); reveal(g::source); }
        commands::set_command(&mut p);
    }
    if !p.at_eof() {
        commands::query(&mut p);
    }
    if !p.at_eof() {
        p.err_until("expected `|` or the end of the query", NOTHING);
    }
    m.complete(&mut p, K::SOURCE_FILE.raw());
    build(input, p.finish())
}

// ---- Tokens and keywords ------------------------------------------------------------------

/// Whether the current token is a `kind` (recorded as expected, as `Parser::at`).
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*final(p)) && g::on(old(p)@.toks, old(p)@.pos, kind),
        !r ==> final(p)@.halted || !g::on(old(p)@.toks, old(p)@.pos, kind),
)]
fn at(p: &mut Parser<'_>, kind: K) -> bool {
    p.at(kind.raw())
}

/// The kind of the current token, the end's own past the last one: read once, where several are
/// tried ([`is`]).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r.0 != K::EOF.code() ==> live(*p) && r.0 == p@.toks[p@.pos].kind.0,
        r.0 == K::EOF.code() ==> p@.cut() || p@.pos == p@.toks.len(),
)]
fn current(p: &Parser<'_>) -> SyntaxKind {
    p.current()
}

/// Whether `current` is a `kind`.
#[verus_spec(r => ensures r == (current.0 == kind.code()))]
fn is(current: SyntaxKind, kind: K) -> bool {
    current.0 == kind.raw().0
}

/// Whether the `n`th token ahead is a `kind` (not recorded as expected).
#[inline]
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 0xffff || p@.pos + n <= p@.toks.len(),
        kind.code() < K::EOF.code(),
    ensures
        r ==> live(*p) && g::on(p@.toks, p@.pos + n, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + n, kind),
)]
fn on(p: &Parser<'_>, n: usize, kind: K) -> bool {
    p.nth(n).0 == kind.raw().0
}

/// Whether the `n`th token ahead is in `set`.
#[inline]
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 0xffff || p@.pos + n <= p@.toks.len(),
        !set@.contains(K::EOF.code()),
    ensures
        r ==> live(*p) && p@.pos + n < p@.toks.len() && set@.contains(p@.toks[p@.pos + n].kind.0),
        !r ==> p@.cut() || !(p@.pos + n < p@.toks.len() && set@.contains(
            p@.toks[p@.pos + n].kind.0,
        )),
)]
fn on_any(p: &Parser<'_>, n: usize, set: &TokenSet) -> bool {
    set.contains(p.nth(n))
}

/// Consumes the current token if it is a `kind`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        r ==> live(*old(p)) && final(p)@.steps(old(p)@) && g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        ),
        !r ==> final(p)@.quiet(old(p)@) && (final(p)@.halted || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        )),
)]
fn eat(p: &mut Parser<'_>, kind: K) -> bool {
    p.eat(kind.raw())
}

/// Consumes a `kind`, or records `message`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kind.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        r ==> live(*old(p)) && final(p)@.steps(old(p)@) && g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        ),
        !r ==> final(p)@.fails(old(p)@) && (final(p)@.halted || !g::on(
            old(p)@.toks,
            old(p)@.pos,
            kind,
        )),
)]
fn expect(p: &mut Parser<'_>, kind: K, message: &str) -> bool {
    let found = eat(p, kind);
    if !found {
        p.error(message);
    }
    found
}

/// What the lexer reads as text that may be a word.
#[verus_spec(ensures forall|k: u16| #[trigger] WORDS@.contains(k) <==> k == K::WORD.code() || k == K::SOURCE_TEXT.code() || k == K::POLICY_PART.code() || k == K::COMMAND_WORD.code())]
const WORDS: TokenSet = K::set(&[K::WORD, K::SOURCE_TEXT, K::POLICY_PART, K::COMMAND_WORD]);

/// A word or a quoted name.
#[verus_spec(ensures forall|k: u16| #[trigger] TEXTS@.contains(k) <==> k == K::WORD.code() || k == K::QUOTED_IDENT.code())]
const TEXTS: TokenSet = K::set(&[K::WORD, K::QUOTED_IDENT]);

/// Whether `text` spells the keyword `kw`, in any case. Trusted: Verus has no contract for the
/// comparison.
// unproved(library): vstd has no contract for `str::eq_ignore_ascii_case`; a test tries every
// keyword and case
#[inline]
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (g::keyword(text@) == Some(kw)))]
fn spelled(text: &str, kw: K) -> bool {
    kw.keyword_text()
        .is_some_and(|w| text.eq_ignore_ascii_case(w))
}

/// The keyword `text` spells, if it is one. Trusted, as [`spelled`].
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::keyword(text@))]
fn keyword_of(text: &str) -> Option<K> {
    K::from_keyword(text)
}

/// Whether `text` is `using`, in any case. Trusted, as [`spelled`].
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::using(text@))]
fn is_using(text: &str) -> bool {
    text.eq_ignore_ascii_case("using")
}

/// The current token's text, if it may be a word: read once, where several keywords are tried.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> live(*p),
        p@.cut() || match r {
            Some(text) => g::worded(p@.toks, p@.pos) && text@ == p@.toks[p@.pos].text,
            None => !g::worded(p@.toks, p@.pos),
        },
)]
fn word<'i>(p: &Parser<'i>) -> Option<&'i str> {
    if on_any(p, 0, &WORDS) {
        Some(p.current_text())
    } else {
        None
    }
}

/// The keyword the current token spells, if it is one.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> live(*p),
        p@.cut() || r == g::word(p@.toks, p@.pos),
)]
fn keyword(p: &Parser<'_>) -> Option<K> {
    if on_any(p, 0, &WORDS) {
        keyword_of(p.current_text())
    } else {
        None
    }
}

/// Whether the current token is the keyword `kw`, in any case. A miss or a
/// hit adds `kw` to the kinds the next error expects.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kw.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        r ==> live(*final(p)),
        final(p)@.cut() || r == g::kw(old(p)@.toks, old(p)@.pos, kw),
)]
fn at_kw(p: &mut Parser<'_>, kw: K) -> bool {
    p.at(kw.raw());
    nth_kw(p, 0, kw)
}

/// Whether the `n`th token ahead is the keyword `kw` (not recorded as expected).
#[inline]
#[verus_spec(r =>
    requires
        ready(*p),
        n <= 2,
    ensures
        r ==> live(*p) && p@.pos + n < p@.toks.len(),
        p@.cut() || r == g::kw(p@.toks, p@.pos + n, kw),
)]
fn nth_kw(p: &Parser<'_>, n: usize, kw: K) -> bool {
    on_any(p, n, &WORDS) && spelled(p.nth_text(n), kw)
}

/// Takes the keyword `kw` if the parser is at it.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kw.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.cut() || r == g::kw(old(p)@.toks, old(p)@.pos, kw),
        r ==> live(*old(p)) && final(p)@.steps(old(p)@),
        !r ==> final(p)@.quiet(old(p)@),
)]
fn eat_kw(p: &mut Parser<'_>, kw: K) -> bool {
    let found = at_kw(p, kw);
    if found {
        p.bump_as(kw.raw());
    }
    found
}

/// Takes the keyword `kw` between two patterns, if the parser is at it: with a quoted name right
/// after it the word is part of a pattern (``AS`q` ``).
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kw.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.cut() || r == g::alone(old(p)@.toks, old(p)@.pos, kw),
        r ==> live(*old(p)) && final(p)@.steps(old(p)@),
        !r ==> final(p)@.quiet(old(p)@),
)]
fn eat_kw_alone(p: &mut Parser<'_>, kw: K) -> bool {
    let part = on(p, 1, K::QUOTED_IDENT) && p.touches(0);
    !part && eat_kw(p, kw)
}

/// Takes the keyword `kw`, or records `expected `kw``.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        kw.code() < K::EOF.code(),
    ensures
        ready(*final(p)),
        final(p)@.cut() || r == g::kw(old(p)@.toks, old(p)@.pos, kw),
        r ==> live(*old(p)) && final(p)@.steps(old(p)@),
        !r ==> final(p)@.fails(old(p)@),
)]
fn expect_kw(p: &mut Parser<'_>, kw: K) -> bool {
    let found = eat_kw(p, kw);
    if !found {
        p.error(missing(kw));
    }
    found
}

/// The message for the keyword `kw` that is not there. Claims nothing: no proof reads a message.
#[inline(never)]
#[verus_verify(external_body)]
fn missing(kw: K) -> String {
    format!("expected `{}`", kw.keyword_text().unwrap_or(""))
}

/// The words a command reserves among its names: Elasticsearch lexes them as its keywords
/// wherever they stand in it, and a field of that name needs backticks.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Reserved {
    /// None: `KEEP as, with`.
    Nothing,
    /// The sources of `FROM` and `TS`: `metadata`, `with`.
    From,
    /// The target of `LOOKUP JOIN`: `as`, `join` and `using`.
    Join,
    /// `RENAME`: `as`.
    Rename,
    /// `ENRICH`: `with`.
    Enrich,
    /// `CHANGE_POINT`: `on`, `as`, `by`.
    ChangePoint,
    /// `FUSE`: `score`, `key`, `group`, `by`, `with`.
    Fuse,
    /// `MMR`: `on`, `limit`.
    Mmr,
    /// `SET`: `null`, `true`, `false`.
    Set,
}

#[verus_verify]
impl Reserved {
    /// Whether the current token is one of the words.
    #[verus_spec(r =>
        requires
            ready(*p),
        ensures
            r ==> live(*p),
            p@.cut() || r == g::reserves(self, p@.toks, p@.pos),
    )]
    fn at(self, p: &Parser<'_>) -> bool {
        proof! { reveal(g::reserves); }
        if matches!(self, Self::Nothing) || !on_any(p, 0, &WORDS) {
            return false;
        }
        let text = p.current_text();
        match self {
            Self::Nothing => false,
            Self::From => spelled(text, K::METADATA_KW) || spelled(text, K::WITH_KW),
            Self::Join => spelled(text, K::AS_KW) || spelled(text, K::JOIN_KW) || is_using(text),
            Self::Rename => spelled(text, K::AS_KW),
            Self::Enrich => spelled(text, K::WITH_KW),
            Self::ChangePoint => {
                spelled(text, K::ON_KW) || spelled(text, K::AS_KW) || spelled(text, K::BY_KW)
            }
            Self::Fuse => {
                spelled(text, K::SCORE_KW)
                    || spelled(text, K::KEY_KW)
                    || spelled(text, K::GROUP_KW)
                    || spelled(text, K::BY_KW)
                    || spelled(text, K::WITH_KW)
            }
            Self::Mmr => spelled(text, K::ON_KW) || spelled(text, K::LIMIT_KW),
            Self::Set => {
                spelled(text, K::NULL_KW) || spelled(text, K::TRUE_KW) || spelled(text, K::FALSE_KW)
            }
        }
    }
}

// ---- Lists --------------------------------------------------------------------------------

/// What a list is of: one function reads every list, and one the item of each.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Item {
    /// Any expression.
    Expr,
    /// A value of a tuple or of `in (...)`: no condition.
    Operand,
    /// `name = value` or `value`.
    Field,
    /// A field of `STATS`, with a filter.
    Aggregate,
    /// A key of `SORT`.
    Order,
    /// An index pattern or a subquery of `FROM`.
    Source,
    /// A field of `METADATA`.
    Metadata,
    /// A name pattern.
    Pattern,
    /// A clause of `RENAME`.
    Rename,
    /// A clause of `ENRICH ... WITH`.
    Enriched,
    /// A qualified name.
    Name,
    /// A name of `FUSE ... KEY BY`.
    Key,
    /// A pattern of `HIGHLIGHT ... ON`.
    Starred,
    /// A pattern of `GROK`.
    Text,
    /// A pattern of `LIKE (...)`.
    Like,
    /// An option of `DISSECT`.
    Setting,
}

/// `item (',' item)*`: it stops where an item takes nothing and no comma follows.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::list(old(p)@.toks, old(p)@.pos, which)),
    decreases old(p)@.left(), 30nat,
)]
fn comma_list(p: &mut Parser<'_>, which: Item) {
    proof! { reveal(g::list); reveal(g::item); }
    proof_decl! { let ghost begun = p@; }
    item(p, which);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            begun == old(p)@,
            listed(p@, begun, which),
        decreases p@.left(),
    ))]
    while eat(p, K::COMMA) {
        proof! { reveal(g::list); reveal(g::item); }
        item(p, which);
    }
}

/// One item of a list.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::item(old(p)@.toks, old(p)@.pos, which)),
    decreases old(p)@.left(), 29nat,
)]
fn item(p: &mut Parser<'_>, which: Item) {
    proof! { reveal(g::item); reveal(g::aggregate); reveal(g::expr); reveal(g::field); reveal(g::order); reveal(g::subquery); }
    match which {
        Item::Expr => {
            expressions::expr(p);
        }
        Item::Operand => {
            expressions::expr_bp(p, COMPARISON);
        }
        Item::Field => processing::field_node(p, K::FIELD_ASSIGNMENT_OR_EXPRESSION, false),
        Item::Aggregate => processing::field_node(p, K::AGGREGATE_FIELD, true),
        Item::Order => processing::order_expression(p),
        Item::Source => commands::source(p),
        _ => plain(p, which),
    }
}

/// One item of a list that holds no expression.
#[verus_spec(
    requires
        ready(*old(p)),
        !(which is Expr || which is Operand || which is Field || which is Aggregate || which is Order || which is Source),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::plain(old(p)@.toks, old(p)@.pos, which)),
)]
fn plain(p: &mut Parser<'_>, which: Item) {
    proof! { reveal(g::plain); }
    match which {
        Item::Metadata => commands::metadata_field(p),
        Item::Rename => processing::rename_clause(p),
        Item::Enriched => processing::enrich_clause(p),
        Item::Name => {
            expressions::qualified_name(p);
        }
        Item::Key => processing::own_name(p, Reserved::Fuse),
        Item::Starred => processing::highlight_pattern(p),
        Item::Text => processing::string(p),
        Item::Like => expressions::like_pattern(p),
        Item::Setting => processing::command_option(p),
        _ => expressions::name_pattern(p, Reserved::Nothing),
    }
}

/// A node that wraps the current token as `kind`.
#[verus_spec(requires ready(*old(p)), ensures ready(*final(p)), final(p)@.steps(old(p)@))]
fn token_node(p: &mut Parser<'_>, token: K, kind: K) {
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, kind.raw());
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// What the errors of `parse` say of the tokens `t`.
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
spec fn lexed(t: Seq<Tok>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]).kind.0 != K::EOF.code()
}

/// What every rule needs, and keeps.
spec fn ready(p: Parser<'_>) -> bool {
    p.wf() && p@.eof.0 == K::EOF.code() && lexed(p@.toks)
}

/// The parser is at a token, and will consume it.
spec fn live(p: Parser<'_>) -> bool {
    p@.live()
}

/// [`Cursor::reads`], of a rule that is never empty.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& new.cut() || (end matches Some(e) ==> old.pos < e)
}

/// After an item of the list that `begun` starts.
spec fn listed(new: Cursor, begun: Cursor, which: Item) -> bool {
    &&& new.follows(begun)
    &&& new.level(begun)
    &&& new.cut() || if new.errors == begun.errors {
        &&& begun.pos < new.pos
        &&& g::list(begun.toks, begun.pos, which) == if g::on(begun.toks, new.pos, K::COMMA) {
            g::list(begun.toks, new.pos + 1, which)
        } else {
            Some(new.pos)
        }
    } else {
        &&& new.errors.len() > begun.errors.len()
        &&& g::list(begun.toks, begun.pos, which) is None
    }
}

/// After a part of the rule that `begun` starts: its end is `whole`, and that is what
/// `rest`, what is left of it, gives.
spec fn partly(new: Cursor, begun: Cursor, whole: Option<int>, rest: Option<int>) -> bool {
    &&& new.follows(begun)
    &&& new.level(begun)
    &&& new.cut() || if new.errors == begun.errors {
        whole == rest
    } else {
        new.errors.len() > begun.errors.len() && whole is None
    }
}

/// Two kinds with one number are one kind.
proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Lang;
    use opentide_parse::debug_tree;

    fn tree(source: &str) -> (String, usize) {
        let parse = parse(source);
        let errors = parse.errors.len();
        let node = rowan::SyntaxNode::<Lang>::new_root(parse.green);
        assert_eq!(node.to_string(), source, "lossless");
        (debug_tree(&node, |k| format!("{k:?}")), errors)
    }

    fn clean(source: &str) -> String {
        let (tree, errors) = tree(source);
        assert_eq!(errors, 0, "{source}\n{tree}");
        tree
    }

    #[test]
    fn a_pipeline_of_commands_parses_without_errors() {
        for source in [
            "FROM logs-* METADATA _id | WHERE a == 1 AND NOT b IN (1, 2) OR c LIKE \"x*\"",
            "FROM a, b | STATS n = COUNT(*), m = MAX(x) WHERE y > 1 BY h = BUCKET(@timestamp, 1 hour)",
            "ROW a = 1 | EVAL b = a::long + 2 * 3 - -4 | KEEP a*, b.c | SORT b DESC NULLS FIRST | LIMIT 10",
            "FROM a | LOOKUP JOIN idx ON x == y | ENRICH p ON f WITH n = g | RENAME a AS b, c = d",
            "FROM a | FORK (WHERE x | LIMIT 1) (KEEP y) | FUSE RRF | DEDUP",
            "SET a = 1; FROM a | WHERE (x, y) IN (FROM b | KEEP x, y) AND z IS NOT NULL",
            "FROM a | WHERE m : \"q\" AND f(x, {\"k\": [1, 2]}) > ?p AND 5 minutes > 1",
            "FROM a | WEHRE x == 1 | LIMIT 1",
            "PROMQL rate(a[5m]) | LIMIT 1",
            "PROMQL sum(a{b='(|x'}) # ) |",
            "EXPLAIN (FROM a) | LIMIT 1",
        ] {
            clean(source);
        }
    }

    /// `at_end` is where a command with optional operands stops: at a `|`, at a `)`
    /// that closes a subquery, and at the end of the input.
    #[test]
    fn a_command_with_optional_operands_ends_at_a_pipe_a_paren_or_the_end() {
        for source in [
            "FROM a | STATS",
            "FROM a | STATS | LIMIT 1",
            "FROM a | FORK (STATS) (KEEP x)",
            "FROM a | HIGHLIGHT",
            "FROM a | HIGHLIGHT | LIMIT 1",
            "FROM a | FORK (HIGHLIGHT) (KEEP x)",
            "FROM a | DENSE_VECTOR x",
            "FROM a | DENSE_VECTOR x | LIMIT 1",
        ] {
            clean(source);
        }
    }

    #[test]
    fn operators_bind_as_the_grammar_says() {
        // A chain of `or` is one flat node; `and` binds tighter; arithmetic under comparison.
        let t = clean("ROW x = a or b or c and d == 1 + 2 * 3");
        assert_eq!(t.matches(" OR_EXPRESSION@").count(), 1, "{t}");
        assert_eq!(t.matches(" AND_EXPRESSION@").count(), 1, "{t}");
        assert_eq!(t.matches("BINARY_EXPRESSION@").count(), 2, "{t}");
        assert_eq!(t.matches("COMPARISON@").count(), 1, "{t}");
    }

    #[test]
    fn broken_queries_have_errors_and_stay_lossless() {
        for source in [
            "FROM",
            "FROM a | WHERE",
            "FROM a | WHERE (a == 1",
            "FROM a | LIMIT",
            "FROM a | KEEP",
            "FROM a | EVAL f(",
            "FROM a | | LIMIT 1",
            "FROM a | STATS x = ",
            "ROW a = [1, 2",
            "PROMQL (rate(x)",
            "FROM a | WHERE (a, b) IN (1, 2)",
            "FROM a | WHERE a == == 1",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// Every query here is rejected by Elastic's reference ES|QL parser (run by hand with
    /// `scripts/engine/oracles/elastic/esql.cjs`). The old engine rejected them
    /// too, except `LIMIT 1 LIKE`, `LIMIT 5WITH`, `LIMIT 10 not BY x`,
    /// `x > 1 on`, `EVAL x = 5 where` and `LIMIT 10 or BY x`: tree-sitter lexed
    /// by parser state and read the reserved word as the unit of the number.
    #[test]
    fn what_elasticsearch_rejects_is_an_error() {
        for source in [
            // A map starts with `{`.
            "FROM a | DENSE_VECTOR embedding = title WITH == \"inference_id\": \"e5\" }",
            "FROM a | USER_AGENT x = y WITH \"k\": 1 }",
            "FROM a | RERANK \"q\" ON t WITH 5",
            "FROM a | FUSE WITH 1",
            "FROM a | MMR ON f LIMIT 3 WITH 1",
            "FROM a | HIGHLIGHT WITH 1",
            // `AS` takes a qualifier (#1641).
            "FROM a | LOOKUP JOIN t AS ON x",
            "FROM a | LOOKUP JOIN t AS AS ON x",
            // `not` is a keyword only where a boolean expression starts.
            "FROM a | WHERE b == not 2",
            "FROM a | WHERE x > not NOW()",
            "FROM a | WHERE x IN (not a)",
            // A tuple is the left of an `in`, and nothing else.
            "FROM a | WHERE x * (b, c) IN (\"a\", \"b\")",
            "FROM a | WHERE (b, c) + 1 IN (FROM d)",
            "FROM a | WHERE (b, c) AND x",
            // A reserved word is never a unit.
            "FROM a | LIMIT 1 LIKE",
            "FROM a | LIMIT 5WITH",
            "FROM a | LIMIT 10 not BY x",
            "FROM a | WHERE x > 1 on",
            "FROM a | EVAL x = 5 where",
            "FROM a | LIMIT 10 or BY x",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// Accepted by Elastic's reference ES|QL parser, and by the old engine.
    #[test]
    fn a_parameter_names_an_assignment_and_a_word_is_a_unit() {
        for source in [
            "ROW ?p = 1",
            "FROM a | EVAL ?p = 1",
            "FROM a | EVAL ??p = 1",
            "FROM a | STATS ?p = COUNT(*)",
            "FROM a | EVAL x = 5 foo",
            "FROM a | EVAL x = 5 from",
            "FROM a | LIMIT 10 BY x",
            "FROM a | WHERE x > 1 AND y",
        ] {
            let t = clean(source);
            assert!(!t.contains("ERROR@"), "{source}\n{t}");
        }
        let t = clean("ROW ?p = 1");
        assert!(t.contains("QUALIFIED_NAME@4..6"), "{t}");
    }

    /// The cast of a primary expression (the pattern of `LIKE`, the input of
    /// `GROK`, `DISSECT` and the extract commands) names a `TypeName`, as any
    /// other cast does, and a missing type is an error: the old engine said
    /// `missing identifier` and coloured the type `type`.
    #[test]
    fn the_cast_of_a_primary_names_a_type() {
        for source in [
            "FROM a | WHERE x LIKE \"a\"::keyword::text",
            "FROM a | GROK x::keyword \"%{WORD:a}\"",
            "FROM a | DISSECT a.b::keyword \"%{x}\"",
        ] {
            let t = clean(source);
            assert_eq!(
                t.matches("TYPE_NAME@").count(),
                t.matches("INLINE_CAST@").count(),
                "{source}\n{t}"
            );
        }
        for source in [
            "FROM a | WHERE x LIKE \"a\"::",
            "FROM a | WHERE x LIKE \"a\"::\"b\"",
            "FROM a | URI_PARTS p = x::",
            "FROM a | GROK x:: \"%{a}\"",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
        // The pipe after a missing type is the pipeline's, not a type name.
        let (t, _) = tree("FROM a | WHERE x LIKE \"a\"::| LIMIT 1");
        assert!(t.contains("LIMIT_COMMAND@"), "{t}");
    }

    /// #4860: `as` is a keyword wherever it stands in `RENAME`, `with` in `ENRICH`, and `on`
    /// is no policy's name. Every verdict here is Kibana's parser package 4.33.0's.
    #[test]
    fn the_keyword_of_a_command_is_no_name_in_it() {
        for command in [
            "RENAME a AS `as`",
            "RENAME as* AS b",
            "RENAME a AS with, on AS b",
            "KEEP as, with",
            "DROP as",
            "ENRICH p ON on",
            "ENRICH p ON as WITH as = on",
            "ENRICH p ON a WITH `with`, with*",
            "ENRICH on:p ON a",
            "ENRICH \"on\" ON a",
        ] {
            clean(&format!("FROM i | {command}"));
        }
        for command in [
            "RENAME a AS as",
            "RENAME as AS b",
            "RENAME a = AS",
            "RENAME a.as AS b",
            "RENAME as.b AS c",
            "RENAME a AS b, As AS c",
            "ENRICH p ON with",
            "ENRICH p ON a WITH with",
            "ENRICH p ON a WITH b = with",
            "ENRICH p ON a WITH b.WITH",
            "ENRICH ON a",
        ] {
            let (tree, errors) = tree(&format!("FROM i | {command}"));
            assert!(errors > 0, "{command}\n{tree}");
        }
    }

    /// #5221: every verdict here is that of Elastic's reference ES|QL parser.
    #[test]
    fn elastic_accepts_these() {
        for command in [
            "WHERE a : -1",
            "WHERE a : + 1.5 OR b : -1 minutes",
            "WHERE match(a, \"s\", {\"boost\": -1, \"b\": {\"c\": +2}})",
            "KEEP `my-field`*, a.*`b`c, a`b`",
            "RENAME a`b` AS c, as`x` AS `as`",
            "ENRICH p ON a`b` WITH x`y` = z*`w`, with*",
            "EVAL x = a::`long`",
            "MV_EXPAND first",
            "CHANGE_POINT with ON null AS `on`, first BY a, ?p",
            "ENRICH _any:with ON a",
            "ENRICH _any:on ON on WITH b",
            "ENRICH on:p WITH b",
            "LOOKUP JOIN a:b ON x",
            "LOOKUP JOIN metadata ON x",
            "WHERE x IN ([1, -2.5], [true, false], [\"a\", \"b\"])",
            "WHERE (a == 1, (b OR c)) IN (FROM d)",
            "HIGHLIGHT ON limit, `x`*, x*y z, * *, ?p.a*b",
            "HIGHLIGHT tag = \"b\" ON a* WITH {}",
            "HIGHLIGHT tag = \"b\" \"q\" ON a.b*",
            "DENSE_VECTOR",
            "DENSE_VECTOR x = ",
            "DENSE_VECTOR \"s\" WITH {}",
            "DENSE_VECTOR `x` = \"s\"",
            "DENSE_VECTOR s = \"_v\" ON a, b.c",
            "DENSE_VECTOR x = ?p, a.b",
            "MMR a ON b LIMIT 10 WITH {}",
            "MMR with ON null LIMIT 10",
            "DISSECT a \"b\" `null` = 1, c = \"d\"",
            "FUSE `rrf` KEY BY a",
            "WHERE a == ??p AND ??p.b LIKE ??p AND ??f(a)",
            "FUSE on SCORE BY null.first KEY BY ?p, `key`",
        ] {
            clean(&format!("FROM i | {command}"));
        }
        for source in [
            "FROM metadata*, \"metadata\", metadata-x METADATA _id, _index",
            "SET `null` = 1; SET on = 2; SET set = {}; FROM a",
            "PROMQL ()",
            "PROMQL \"x\" | LIMIT 1",
        ] {
            clean(source);
        }
    }

    /// #5221: every verdict here is that of Elastic's reference ES|QL parser.
    #[test]
    fn elastic_refuses_these() {
        for command in [
            "WHERE a : -\"s\"",
            "WHERE a : --1",
            "WHERE f({\"a\": -true})",
            "KEEP a `b`",
            "KEEP a ?p",
            "KEEP a?p",
            "RENAME as `x` AS b",
            "EVAL x = a::\"long\"",
            "ENRICH with",
            "ENRICH with ON a",
            "ENRICH _any: p",
            "ENRICH _any :p",
            "ENRICH _any/**/:p",
            "ENRICH _any:",
            "ENRICH _any:| LIMIT 1",
            "ENRICH a:b:c",
            "CHANGE_POINT ?p",
            "CHANGE_POINT a.?p",
            "CHANGE_POINT a.by",
            "CHANGE_POINT a ON as",
            "CHANGE_POINT a AS b, on",
            "LOOKUP JOIN ON a",
            "LOOKUP JOIN as ON a",
            "LOOKUP JOIN using ON a",
            "LOOKUP JOIN join ON a",
            "LOOKUP JOIN a join ON a",
            "LOOKUP JOIN a:as ON a",
            "LOOKUP JOIN a::data ON x",
            "WHERE x IN ([1, \"s\"])",
            "WHERE x IN ([true, 1])",
            "WHERE x IN ([\"s\", \"t\", false])",
            "WHERE (a OR b, c) IN (FROM d)",
            "WHERE (NOT a, c) IN (FROM d)",
            "WHERE (a IS NULL, c) IN (FROM d)",
            "HIGHLIGHT ON on",
            "HIGHLIGHT ON a, with",
            "HIGHLIGHT ON a.first",
            "HIGHLIGHT ON a*5",
            "HIGHLIGHT ON , *",
            "HIGHLIGHT ON .*",
            "HIGHLIGHT ON 1*",
            "FUSE by",
            "FUSE WITH {} KEY BY a",
            "FUSE KEY BY score",
            "FUSE KEY BY a, b.with",
            "FUSE GROUP BY by",
            "HIGHLIGHT ON a b",
            "HIGHLIGHT ON a`b`",
            "HIGHLIGHT tag = b",
            "DENSE_VECTOR 1",
            "DENSE_VECTOR (x)",
            "DENSE_VECTOR a, \"s\"",
            "DENSE_VECTOR \"s\", \"s\"",
            "DENSE_VECTOR a::keyword",
            "DENSE_VECTOR \"s\" ON a",
            "DENSE_VECTOR s.t = \"_v\" ON a",
            "RENAME a AS`q`b",
            "ENRICH p ON a WITH`q`n = b",
            "LIMIT ??p",
            "WHERE a : ??p",
            "WHERE f({\"k\": ??p})",
            "WHERE a RLIKE (\"a\", ??p)",
            "RERANK ??p ON a",
            "MMR ON a LIMIT 1 minutes",
            "MMR ON a LIMIT ?p",
            "MMR ON a LIMIT 1.5",
            "MMR ON a LIMIT",
            "MMR ON limit LIMIT 1",
            "MMR ON a.on LIMIT 1",
            "MMR limit ON a LIMIT 1",
            "COMPLETION a WITH null",
        ] {
            let (tree, errors) = tree(&format!("FROM i | {command}"));
            assert!(errors > 0, "{command}\n{tree}");
        }
        for source in [
            "FROM metadata",
            "FROM metadata METADATA _id",
            "FROM a, METADATA _id",
            "FROM a:metadata",
            "FROM with",
            "FROM a:with",
            "TS a METADATA with",
            "FROM a METADATA metadata",
            "TS a METADATA _id, Metadata",
            "PROMQL",
            "SET null = 1; FROM a",
            "SET a.b = 1; FROM a",
            "PROMQL | LIMIT 1",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// #5359: what Elastic's grammar reads and ours refused, and its neighbours that it refuses.
    #[test]
    fn a_quoted_function_a_pattern_in_parentheses_and_a_fill_value() {
        for source in [
            "FROM a | EVAL x = `abs`(y)",
            "FROM a | STATS `count`(*) BY `date_trunc`(1 day, d)",
            "FROM a | WHERE a LIKE (\"x\"::keyword)",
            "FROM a | WHERE a LIKE (\"x\")::keyword AND b",
            "FROM a | WHERE a LIKE (?p)::keyword",
            "FROM a | WHERE a RLIKE (CONCAT(\"x\", \"y\"))",
            "FROM a | WHERE a LIKE (??p)",
            "FROM a | FILLNULL -1 ON b",
            "FROM a | FILLNULL +1.5 ON b",
            "FROM a | FILLNULL DEFAULT ON default",
            "FROM a | FILLNULL null ON b*",
        ] {
            clean(source);
        }
        for source in [
            "FROM a | EVAL x = `abs`.b(y)",
            "FROM a | WHERE a LIKE (\"x\", \"y\")::keyword",
            "FROM a | WHERE a LIKE (\"x\", ??p)",
            "FROM a | WHERE a LIKE ()",
            "FROM a | FILLNULL - ON b",
            "FROM a | FILLNULL -\"x\" ON b",
            "FROM a | FILLNULL 1 day ON b",
            "FROM a | FILLNULL [1] ON b",
            "FROM a | FILLNULL ??p ON b",
            // #5587: no hexadecimal, no unit, no array of any kind.
            "FROM a | FILLNULL 0xFFF ON b",
            "FROM a | FILLNULL 39 days ON b",
            "FROM a | FILLNULL [+30, 30] ON b",
            "FROM a | FILLNULL [false, true] ON b",
            "FROM a | FILLNULL [\"x\", \"\"] ON b",
        ] {
            let (tree, errors) = tree(source);
            assert!(errors > 0, "{source}\n{tree}");
        }
    }

    /// A list of patterns is one with a single pattern too, but not one that is cast.
    #[test]
    fn one_pattern_in_parentheses_is_a_list() {
        let list = clean("FROM a | WHERE a LIKE (\"x\")");
        assert!(!list.contains("PARENTHESIZED_EXPRESSION"), "{list}");
        let cast = clean("FROM a | WHERE a LIKE (\"x\")::keyword");
        assert!(cast.contains("PARENTHESIZED_EXPRESSION"), "{cast}");
    }

    /// #5359: the missing value is the error, not that it is a condition.
    #[test]
    fn a_tuple_that_misses_its_first_value_has_one_reason() {
        let errors = parse("FROM i | WHERE ( , a) IN (FROM j)").errors;
        assert!(!errors.is_empty());
        assert!(
            errors
                .iter()
                .all(|e| !e.message.contains("put a condition in it")),
            "{errors:?}"
        );
        let errors = parse("FROM i | WHERE (a == 1 AND b, a) IN (FROM j)").errors;
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("put a condition in it")),
            "{errors:?}"
        );
    }

    /// Elasticsearch's builder refuses what its grammar takes: a suffix with no field.
    #[test]
    fn a_suffix_needs_a_field() {
        assert!(tree("FROM i | DENSE_VECTOR s = \"_v\" ON").1 > 0);
    }

    /// `` `a`b* `` is one pattern of two tokens.
    #[test]
    fn a_quoted_name_and_a_star_are_one_pattern() {
        let t = clean("FROM i | KEEP `a`b*, c");
        assert_eq!(t.matches(" ID_PATTERN@").count(), 2, "{t}");
        assert!(!t.contains("QUOTED_IDENTIFIER@"), "{t}");
    }

    #[test]
    fn nesting_past_the_limit_is_one_diagnostic() {
        let deep = format!("ROW x = {}1{}", "(".repeat(2_000), ")".repeat(2_000));
        let (_, errors) = tree(&deep);
        assert_eq!(errors, 1);
        let ok = format!("ROW x = {}1{}", "(".repeat(1_000), ")".repeat(1_000));
        clean(&ok);
        let chain = format!("ROW x = {}", vec!["a == 1"; 20_000].join(" OR "));
        clean(&chain);
    }

    /// What the proof trusts of a word's spelling: `spelled` and `keyword_of` answer one
    /// question, `g::keyword`, for every keyword, in any case, and for text that is none.
    #[test]
    fn a_word_spells_the_keyword_that_keyword_of_finds() {
        use crate::syntax::KEYWORD_KINDS;
        let mut texts: Vec<String> = ["", "usin", "using", "K", "li\u{212a}e", "a_b", "`by`", "*"]
            .map(str::to_owned)
            .to_vec();
        for &(word, _) in KEYWORD_KINDS {
            let mixed = word.char_indices().map(|(i, c)| {
                if i % 2 == 0 {
                    c.to_ascii_uppercase()
                } else {
                    c
                }
            });
            texts.push(mixed.collect());
            texts.push(word.to_owned());
            texts.push(word.to_ascii_uppercase());
            texts.push(word.chars().skip(1).collect());
            texts.push(format!("{word}s"));
            texts.push(format!(" {word}"));
        }
        for &(word, kind) in KEYWORD_KINDS {
            assert_eq!(kind.keyword_text(), Some(word));
            assert_eq!(keyword_of(word), Some(kind), "{word}");
            assert_eq!(keyword_of(&word.to_ascii_uppercase()), Some(kind), "{word}");
        }
        for text in &texts {
            let found = keyword_of(text);
            for &(word, kind) in KEYWORD_KINDS {
                assert_eq!(spelled(text, kind), found == Some(kind), "{text} {word}");
            }
            assert!(!spelled(text, K::WORD), "{text}");
        }
    }

    #[test]
    fn using_is_read_in_any_case_and_is_no_keyword() {
        for text in ["using", "USING", "uSiNg"] {
            assert!(is_using(text), "{text}");
            assert_eq!(keyword_of(text), None, "{text}");
        }
        for text in ["", "usin", "usings", " using", "u\u{17f}ing"] {
            assert!(!is_using(text), "{text}");
        }
    }
}
