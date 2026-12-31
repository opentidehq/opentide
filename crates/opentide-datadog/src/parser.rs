//! The grammar of `datadog.ungram` as functions over [`opentide_parse::Parser`]
//! (docs/internal/rfc-datadog-cloud-siem.md, §6.3).
//!
//! Precedence: a modifier binds tightest, then AND (written or implied), then OR, the same
//! inside a value group, as rules and Logs Search read it (the probes of #1918). Runs of
//! AND and runs of OR are each one flat node. Every rule that recurses (a group) calls
//! [`Parser::enter`].
//!
//! The lexer cuts small pieces; the parser glues the ones that touch into a term, a field, a
//! CIDR block or a range bound, and re-kinds the words its grammar reads (`AND`, `OR`, `NOT`,
//! `TO`, `CIDR`, `&&`, `||`, numbers).
//!
//! Proved (docs/internal/proofs.md): the parser reports no error exactly on the queries that
//! `crate::grammar`, the grammar as a specification, accepts, but for a parse that hits a limit
//! and says so ([`read`]). Each function's contract names the rule it reads.

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::{is_number, lex};
use crate::syntax::{SyntaxKind as K, SyntaxNode, TERM_PIECES};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_in,
    tokens_of, touching, unread,
};
use opentide_parse::{Grammar, Input, Lexeme, Parse, Parser, TokenSet, build};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Nesting deeper than this is one error: the floor every new language keeps
/// (`deep_queries`' `NESTING_CEILING`). A group opens at most four nodes a level (a `NOT`, an
/// AND run, an OR run and the group), so 1,000 levels stay under the toolkit's `TREE_BUDGET`.
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 1_000;

#[verus_verify]
pub(crate) const UNEXPECTED: &str = "unexpected";
#[verus_verify]
pub(crate) const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
pub(crate) const MISSING_RANGE_CLOSE: &str = "the range is never closed: missing `]` or `}`";
#[verus_verify]
pub(crate) const EXPECTED_RANGE_CLOSE: &str =
    "expected `]` or `}` after the range's upper bound: a range holds two bounds";
#[verus_verify]
pub(crate) const EMPTY_GROUP: &str = "an empty group: put a clause between the parentheses";
#[verus_verify]
pub(crate) const EXPECTED_CLAUSE: &str = "expected a search term after the operator";
#[verus_verify]
pub(crate) const EXPECTED_MODIFIED: &str = "expected a search term after the modifier";
#[verus_verify]
pub(crate) const TWO_MODIFIERS: &str =
    "two modifiers in a row: `-`, `+`, `!` and `NOT` do not stack (write one, or group)";
#[verus_verify]
pub(crate) const DETACHED_BANG: &str =
    "a space after `!`, which Datadog refuses: write `!` against what it negates, or use `NOT`";
#[verus_verify]
pub(crate) const EXPECTED_VALUE: &str = "expected a value after `:`";
#[verus_verify]
pub(crate) const EXPECTED_COMPARED: &str =
    "expected a number or a term right after the comparison operator";
#[verus_verify]
pub(crate) const UNCLOSED_PHRASE: &str = "the phrase is never closed: missing `\"`";
#[verus_verify]
pub(crate) const EXPECTED_LOWER: &str = "expected the range's lower bound";
#[verus_verify]
pub(crate) const EXPECTED_TO: &str = "expected `TO` between the range's bounds";
#[verus_verify]
pub(crate) const EXPECTED_UPPER: &str = "expected the range's upper bound";
#[verus_verify]
pub(crate) const EXPECTED_CIDR_FIELD: &str = "expected an attribute: `CIDR(@attribute, block)`";
#[verus_verify]
pub(crate) const EXPECTED_CIDR_BLOCK: &str = "expected a CIDR block after `,`";
#[verus_verify]
pub(crate) const EXPECTED_CIDR_NEXT: &str = "expected `,` or `)` in `CIDR(…)`";

/// The toolkit's kinds for the search syntax.
#[verus_spec(ensures
    GRAMMAR.eof.0 == K::EOF.code(),
    unread(GRAMMAR) == g::unread(),
)]
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE]),
    max_depth: MAX_DEPTH,
};

/// The tokens a clause can start with.
#[verus_spec(ensures CLAUSE_START@ =~= g::starts())]
const CLAUSE_START: TokenSet = K::set(&[
    K::WORD,
    K::NUMBER,
    K::ESCAPE,
    K::PHRASE_TOKEN,
    K::UNCLOSED_PHRASE,
    K::STAR,
    K::QUESTION,
    K::COMMA,
    K::MINUS,
    K::PLUS,
    K::BANG,
    K::TILDE,
    K::CARET,
    K::LT,
    K::LT_EQ,
    K::GT,
    K::GT_EQ,
    K::L_PAREN,
    K::L_BRACK,
    K::L_BRACE,
]);

/// The tokens a field may be made of before its colon.
#[verus_spec(ensures FIELD_PIECES@ =~= g::field_pieces())]
const FIELD_PIECES: TokenSet = K::set(&[
    K::WORD,
    K::NUMBER,
    K::ESCAPE,
    K::STAR,
    K::QUESTION,
    K::MINUS,
    K::PLUS,
    K::EQ,
    K::COMMA,
]);

/// The tokens a CIDR block is made of (`fc00::/7` holds colons).
#[verus_spec(ensures CIDR_PIECES@ =~= g::cidr_pieces())]
const CIDR_PIECES: TokenSet = K::set(&[K::WORD, K::NUMBER, K::COLON, K::ESCAPE]);

/// The tokens the attribute of `CIDR(…)` is made of: a field's, but a comma ends it.
#[verus_spec(ensures CIDR_FIELD_PIECES@ =~= g::cidr_field_pieces())]
const CIDR_FIELD_PIECES: TokenSet = K::set(&[
    K::WORD,
    K::NUMBER,
    K::ESCAPE,
    K::STAR,
    K::QUESTION,
    K::MINUS,
    K::PLUS,
    K::EQ,
]);

/// The most pieces a field is looked for in before its colon: far above any real field
/// (`@user.first\ name` is three), and few enough that the lookahead never nears the fuel.
#[verus_verify]
const MAX_FIELD_PIECES: usize = 1_024;

#[verus_spec(ensures COMPARE@ =~= g::compares())]
const COMPARE: TokenSet = K::set(&[K::GT, K::GT_EQ, K::LT, K::LT_EQ]);
#[verus_spec(ensures CLOSERS@ =~= g::closers())]
const CLOSERS: TokenSet = K::set(&[K::R_BRACK, K::R_BRACE]);

/// Parses `source`.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    let parse = read(source);
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// `source`'s lexemes. Trusted to be a function of the text (`lexemes_of`); that they tile it is
/// what `lex` proves.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == lexemes_of(source@),
        tiled(r@, source.spec_bytes()),
)]
fn lexemes(source: &str) -> Vec<Lexeme> {
    lex(source)
}

/// Reads `source`: its errors say whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r =>
    ensures
        verdict(r, tokens_in(source@, lexemes_of(source@), g::unread())),
)]
fn read(source: &str) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    query(&input)
}

/// Reads `input`: its errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        verdict(r, tokens_of(*input)),
)]
fn query(input: &Input<'_>) -> Parse {
    let mut p = Parser::new(input);
    let root = p.start();
    if starts_clause(&p) {
        or_expr(&mut p, false);
    }
    // What no clause takes (`)`, `:`, `]`, an operator with nothing before it): an error, and
    // the clauses after it parse again for the highlight. Only the first error is reported.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            p@.toks == tokens_of(*input),
            p@.cut() || g::accepts(p@.toks) == (p@.errors.len() == 0 && p@.pos == p@.toks.len()),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        p.err_and_bump(UNEXPECTED);
        if starts_clause(&p) {
            or_expr(&mut p, false);
        }
    }
    root.complete(&mut p, K::QUERY.raw());
    build(input, p.finish())
}

// ---- Helpers -------------------------------------------------------------------------------

/// The kind of the `n`th token ahead.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        forall|k: K|
            k.code() < K::EOF.code() ==> p@.cut() || #[trigger] g::on(p@.toks, p@.pos + n, k) == (r
                == k),
        r.code() < K::EOF.code() ==> p@.live() && g::on(p@.toks, p@.pos + n, r),
)]
fn kind(p: &Parser<'_>, n: usize) -> K {
    let kind = K::from_raw(p.nth(n));
    proof! {
        lemma_kinds();
    }
    kind
}

/// Whether the `n`th token ahead is a `kind`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        kind.code() < K::EOF.code(),
    ensures
        r ==> p@.live() && g::on(p@.toks, p@.pos + n, kind),
        !r ==> p@.cut() || !g::on(p@.toks, p@.pos + n, kind),
)]
fn on(p: &Parser<'_>, n: usize, kind: K) -> bool {
    p.nth(n).0 == kind.raw().0
}

/// Whether the kind of the `n`th token ahead is in `set`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
        !set@.contains(K::EOF.code()),
    ensures
        r ==> p@.live() && g::on_any(p@.toks, p@.pos + n, set@),
        !r ==> p@.cut() || !g::on_any(p@.toks, p@.pos + n, set@),
)]
fn on_any(p: &Parser<'_>, n: usize, set: TokenSet) -> bool {
    set.contains(p.nth(n))
}

/// Whether the token after the `n`th ahead touches it and is in `set`.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xfffe,
        !set@.contains(K::EOF.code()),
    ensures
        r ==> p@.live() && g::glued(p@.toks, p@.pos + n, set@),
        !r ==> p@.cut() || !g::glued(p@.toks, p@.pos + n, set@),
)]
fn glued(p: &Parser<'_>, n: usize, set: TokenSet) -> bool {
    p.touches(n) && on_any(p, n + 1, set)
}

/// Whether the `n`th token is the word `text`, exactly.
#[verus_spec(r =>
    requires
        ready(*p),
        n < 0xffff,
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::word(p@.toks, p@.pos + n, text@),
)]
fn word(p: &Parser<'_>, n: usize, text: &str) -> bool {
    on(p, n, K::WORD) && p.nth_text(n) == text
}

/// `OR` or `||` at the current token: the kind it is read as.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::or_at(p@.toks, p@.pos),
)]
fn or_at(p: &Parser<'_>) -> Option<K> {
    if word(p, 0, "OR") {
        Some(K::OR_KW)
    } else if word(p, 0, "||") {
        Some(K::PIPE_PIPE)
    } else {
        None
    }
}

/// `AND` or `&&` at the current token: the kind it is read as.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::and_at(p@.toks, p@.pos),
)]
fn and_at(p: &Parser<'_>) -> Option<K> {
    if word(p, 0, "AND") {
        Some(K::AND_KW)
    } else if word(p, 0, "&&") {
        Some(K::AMP_AMP)
    } else {
        None
    }
}

/// A modifier at the current token: `-`, `!`, `NOT`, and at the top level `+` (in a value group
/// a leading `+` is part of the value, as Datadog's docs write `@process.args:+x`). `!` is NOT
/// in rules and in Logs Search alike (`!@pa:y` matches the events without `pa:y`, #3411).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r is Some ==> p@.live(),
        p@.cut() || (r is Some) == g::modifier(p@.toks, p@.pos, value),
        p@.cut() || (r == Some(K::BANG)) == g::on(p@.toks, p@.pos, K::BANG),
)]
fn modifier_at(p: &Parser<'_>, value: bool) -> Option<K> {
    proof! {
        assert(p@.pos + 0 == p@.pos);
    }
    match kind(p, 0) {
        K::MINUS => Some(K::MINUS),
        K::BANG => Some(K::BANG),
        K::PLUS if !value => Some(K::PLUS),
        K::WORD if word(p, 0, "NOT") => Some(K::NOT_KW),
        _ => None,
    }
}

/// Whether a clause starts at the current token: not an operator, a closer or the end.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::clause(p@.toks, p@.pos),
)]
fn starts_clause(p: &Parser<'_>) -> bool {
    on_any(p, 0, CLAUSE_START) && or_at(p).is_none() && and_at(p).is_none()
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

// ---- Boolean structure ---------------------------------------------------------------------

/// `and_expr (OR and_expr)*`, one flat node when there is an OR.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::or_expr(old(p)@.toks, old(p)@.pos, value)),
    decreases old(p)@.left(), 4nat,
)]
fn or_expr(p: &mut Parser<'_>, value: bool) {
    let m = p.start();
    and_expr(p, value);
    let mut many = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            p@.cut() || if p@.errors == old(p)@.errors {
                g::or_expr(old(p)@.toks, old(p)@.pos, value) == g::ors(p@.toks, p@.pos, value)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::or_expr(old(p)@.toks, old(p)@.pos, value) is None
            },
        ensures
            p@.reads(old(p)@, g::or_expr(old(p)@.toks, old(p)@.pos, value)),
        decreases p@.left(),
    ))]
    while let Some(op) = or_at(p) {
        p.bump_as(op.raw());
        many = true;
        if !starts_clause(p) {
            err(p, EXPECTED_CLAUSE);
            break;
        }
        and_expr(p, value);
    }
    if many {
        m.complete(p, if value { K::VALUE_OR_EXPR } else { K::OR_EXPR }.raw());
    } else {
        m.abandon(p);
    }
}

/// `unary (AND? unary)*`, one flat node when there are two or more.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::and_expr(old(p)@.toks, old(p)@.pos, value)),
    decreases old(p)@.left(), 3nat,
)]
fn and_expr(p: &mut Parser<'_>, value: bool) {
    let m = p.start();
    unary(p, value);
    let mut many = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            p@.cut() || if p@.errors == old(p)@.errors {
                g::and_expr(old(p)@.toks, old(p)@.pos, value) == g::ands(p@.toks, p@.pos, value)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::and_expr(old(p)@.toks, old(p)@.pos, value) is None
            },
        ensures
            p@.reads(old(p)@, g::and_expr(old(p)@.toks, old(p)@.pos, value)),
        decreases p@.left(),
    ))]
    loop {
        if let Some(op) = and_at(p) {
            p.bump_as(op.raw());
            many = true;
            if !starts_clause(p) {
                err(p, EXPECTED_CLAUSE);
                break;
            }
            unary(p, value);
        } else if starts_clause(p) {
            many = true;
            unary(p, value);
        } else {
            break;
        }
    }
    if many {
        m.complete(
            p,
            if value {
                K::VALUE_AND_EXPR
            } else {
                K::AND_EXPR
            }
            .raw(),
        );
    } else {
        m.abandon(p);
    }
}

/// One modifier and its operand, or a primary. Called only where a clause starts, so it always
/// consumes a token.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::unary(old(p)@.toks, old(p)@.pos, value)),
    decreases old(p)@.left(), 2nat,
)]
fn unary(p: &mut Parser<'_>, value: bool) {
    let Some(op) = modifier_at(p, value) else {
        primary(p, value);
        return;
    };
    let m = p.start();
    // `!` touches what it negates: Datadog refuses `! @a:b` (rules and Logs Search, #1918).
    let detached = matches!(op, K::BANG) && p.nth_range(1).is_some() && !p.touches(0);
    p.bump_as(op.raw());
    if detached {
        err(p, DETACHED_BANG);
    }
    // Modifiers do not stack (`--a`, `NOT NOT a`, `-NOT a`, `!-a`): one error, and the extra ones are
    // read as if they were not there, so the operand still parses for the highlight.
    if modifier_at(p, value).is_some() {
        err(p, TWO_MODIFIERS);
        proof_decl! { let ghost stacked = p@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                p@.follows(stacked),
                p@.level(stacked),
                p@.left() <= stacked.left(),
            decreases p@.left(),
        ))]
        while let Some(extra) = modifier_at(p, value) {
            p.bump_as(extra.raw());
        }
    }
    if starts_clause(p) {
        primary(p, value);
    } else {
        err(p, EXPECTED_MODIFIED);
    }
    m.complete(
        p,
        if value {
            K::VALUE_NOT_EXPR
        } else {
            K::NOT_EXPR
        }
        .raw(),
    );
}

/// A group, `*:*`, `CIDR(…)`, a field clause or a value (free text). Called only where a clause
/// starts.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::primary(old(p)@.toks, old(p)@.pos, value)),
    decreases old(p)@.left(), 1nat,
)]
fn primary(p: &mut Parser<'_>, value: bool) {
    if on(p, 0, K::L_PAREN) {
        group(p, value);
        return;
    }
    if !value {
        if cidr_at(p) {
            cidr_call(p);
            return;
        }
        if match_all_at(p) {
            let m = p.start();
            p.bump();
            p.bump();
            p.bump();
            m.complete(p, K::MATCH_ALL.raw());
            return;
        }
        if let Some(pieces) = field_at(p) {
            field_clause(p, pieces);
            return;
        }
    }
    value_node(p);
}

/// `( or_expr )`: a group, or a value group inside a value.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::group(old(p)@.toks, old(p)@.pos, value)),
    decreases old(p)@.left(), 0nat,
)]
fn group(p: &mut Parser<'_>, value: bool) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    if on(p, 0, K::R_PAREN) {
        err(p, EMPTY_GROUP);
    } else if starts_clause(p) {
        or_expr(p, value);
    }
    close_paren(p);
    p.exit();
    m.complete(p, if value { K::VALUE_GROUP } else { K::GROUP }.raw());
}

/// The `)` of a group or a call. Where it is not, the token there says which fault it is: the
/// end of the text is a missing `)`; anything else is a token that does not fit.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::then(old(p)@.toks, Some(old(p)@.pos), K::R_PAREN)),
)]
fn close_paren(p: &mut Parser<'_>) {
    if p.eat(K::R_PAREN.raw()) {
        return;
    }
    let message = if p.at_eof() {
        MISSING_PAREN
    } else {
        UNEXPECTED
    };
    err(p, message);
}

// ---- Clauses -------------------------------------------------------------------------------

/// `*:*` that ends there (`*:*abc` is the field `*` and the term `*abc`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::match_all(p@.toks, p@.pos),
)]
fn match_all_at(p: &Parser<'_>) -> bool {
    on(p, 0, K::STAR)
        && p.touches(0)
        && on(p, 1, K::COLON)
        && p.touches(1)
        && on(p, 2, K::STAR)
        && !glued(p, 2, TERM_PIECES)
}

/// The number of tokens of a field at the current token, if a colon touches them: a field is
/// everything before the first unescaped `:` of a term.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r matches Some(n) ==> p@.live() && 0 < n <= MAX_FIELD_PIECES && g::on(
            p@.toks,
            p@.pos + n,
            K::COLON,
        ),
        p@.cut() || match r {
            Some(n) => g::field(p@.toks, p@.pos) == Some(p@.pos + n),
            None => g::field(p@.toks, p@.pos) is None,
        },
)]
fn field_at(p: &Parser<'_>) -> Option<usize> {
    match kind(p, 0) {
        // A quoted field name (Observability Pipelines) and `*:` are one token.
        K::PHRASE_TOKEN | K::STAR => {
            if p.touches(0) && on(p, 1, K::COLON) {
                return Some(1);
            }
        }
        K::MINUS | K::PLUS | K::EQ => return None,
        _ => {}
    }
    if !on_any(p, 0, FIELD_PIECES) {
        return None;
    }
    // The lookahead consumes nothing, so it is bounded: a run longer than any field name is a
    // term, read as one (a colon past the bound is then a colon in a value). Unbounded, a
    // multi-megabyte term ran the parser's fuel out (2^24 lookups without progress).
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            n <= MAX_FIELD_PIECES,
            p@.live(),
            p@.cut() || g::field(p@.toks, p@.pos) == g::colon(
                p@.toks,
                p@.pos + n,
                (MAX_FIELD_PIECES - n) as nat,
            ),
        decreases MAX_FIELD_PIECES - n,
    ))]
    while n < MAX_FIELD_PIECES && p.touches(n) {
        n += 1;
        if on(p, n, K::COLON) {
            return Some(n);
        }
        if !on_any(p, n, FIELD_PIECES) {
            return None;
        }
    }
    None
}

/// `field : value` or `field : ( value_expr )`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.pos + pieces < old(p)@.toks.len(),
        0 < pieces,
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::field_value(old(p)@.toks, old(p)@.pos + pieces)),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 0nat,
)]
fn field_clause(p: &mut Parser<'_>, pieces: usize) {
    let m = p.start();
    field(p, pieces);
    p.bump(); // `:`
    let touching = p.touches_previous();
    if on(p, 0, K::L_PAREN) {
        group(p, true);
    } else if on_any(p, 0, CLAUSE_START) && (touching || !next_clause_at(p)) {
        value_node(p);
    } else {
        err(p, EXPECTED_VALUE);
    }
    m.complete(p, K::FIELD_CLAUSE.raw());
}

/// Whether `CIDR(` is at the current token, glued.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::cidr_at(p@.toks, p@.pos),
)]
fn cidr_at(p: &Parser<'_>) -> bool {
    word(p, 0, "CIDR") && p.touches(0) && on(p, 1, K::L_PAREN)
}

/// After a space that follows a field's colon: whether what comes is the next clause rather
/// than the value (`@a: OR b`, `@a: NOT b`, `@a: @b:c`, `@a: CIDR(@b, …)`), which leaves the
/// field with no value.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::next_clause(p@.toks, p@.pos),
)]
fn next_clause_at(p: &Parser<'_>) -> bool {
    or_at(p).is_some()
        || and_at(p).is_some()
        || word(p, 0, "NOT")
        || cidr_at(p)
        || field_at(p).is_some()
}

/// The kind of field its first character says; a word's `text`. Claims nothing: no proof reads
/// the tree.
#[verus_verify(external_body)]
fn named(text: &str) -> K {
    if text.starts_with('@') {
        K::ATTRIBUTE
    } else if text.starts_with('#') {
        K::CALCULATED_FIELD
    } else {
        K::TAG_KEY
    }
}

/// The `pieces` tokens before the colon, as the field kind its first character says.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.pos + pieces <= old(p)@.toks.len(),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, Some(old(p)@.pos + pieces)),
)]
fn field(p: &mut Parser<'_>, pieces: usize) {
    let node = match kind(p, 0) {
        K::PHRASE_TOKEN => K::QUOTED_FIELD,
        K::STAR if pieces == 1 => K::ALL_ATTRIBUTES,
        K::WORD => named(p.current_text()),
        _ => K::TAG_KEY,
    };
    let m = p.start();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            n <= pieces,
            old(p)@.cut() || old(p)@.pos + pieces <= old(p)@.toks.len(),
            p@.reads(old(p)@, Some(old(p)@.pos + n)),
        decreases pieces - n,
    ))]
    while n < pieces {
        p.bump();
        n += 1;
    }
    m.complete(p, node.raw());
}

/// `CIDR ( attribute (, block)* )`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.pos + 2 <= old(p)@.toks.len(),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::cidr(old(p)@.toks, old(p)@.pos)),
)]
fn cidr_call(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::CIDR_KW.raw());
    p.bump(); // `(`
    if on_any(p, 0, CIDR_PIECES) && !on(p, 0, K::COLON) {
        let node = cidr_field(p.current_text());
        let f = p.start();
        glue(p, CIDR_FIELD_PIECES);
        f.complete(p, node.raw());
    } else {
        err(p, EXPECTED_CIDR_FIELD);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || if p@.errors == old(p)@.errors {
                g::cidr(old(p)@.toks, old(p)@.pos) == g::blocks(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::cidr(old(p)@.toks, old(p)@.pos) is None
            },
        ensures
            p@.fails(old(p)@) || !g::on(p@.toks, p@.pos, K::COMMA),
        decreases p@.left(),
    ))]
    while p.eat(K::COMMA.raw()) {
        if on_any(p, 0, CIDR_PIECES) {
            let b = p.start();
            glue(p, CIDR_PIECES);
            b.complete(p, K::CIDR_BLOCK.raw());
        } else {
            err(p, EXPECTED_CIDR_BLOCK);
            break;
        }
    }
    if !p.eat(K::R_PAREN.raw()) {
        let message = if p.at_eof() {
            MISSING_PAREN
        } else {
            EXPECTED_CIDR_NEXT
        };
        err(p, message);
    }
    m.complete(p, K::CIDR_CALL.raw());
}

/// The node of `CIDR(…)`'s attribute, which starts with `text`. Claims nothing, as [`named`].
#[verus_verify(external_body)]
fn cidr_field(text: &str) -> K {
    if text.starts_with('@') {
        K::ATTRIBUTE
    } else {
        K::TAG_KEY
    }
}

/// Consumes the current token and the tokens of `pieces` that touch it, one after another.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
        !pieces@.contains(K::EOF.code()),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(g::glue(old(p)@.toks, old(p)@.pos, pieces@))),
)]
fn glue(p: &mut Parser<'_>, pieces: TokenSet) {
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            !pieces@.contains(K::EOF.code()),
            old(p)@.live() ==> p@.left() < old(p)@.left(),
            p@.follows(old(p)@),
            p@.level(old(p)@),
            p@.cut() || p@.errors == old(p)@.errors && old(p)@.pos < p@.pos && g::glue(old(p)@.toks, old(p)@.pos, pieces@)
                == g::glue(p@.toks, p@.pos - 1, pieces@),
        decreases p@.left(),
    ))]
    while p.touches_previous() && on_any(p, 0, pieces) {
        p.bump();
    }
}

// ---- Values --------------------------------------------------------------------------------

/// A comparison, a range, a phrase or a term. Called only where a clause or a value starts.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::term_or_range(old(p)@.toks, old(p)@.pos)),
)]
fn value_node(p: &mut Parser<'_>) {
    let first = kind(p, 0);
    proof! {
        let (t, i) = (p@.toks, p@.pos);
        assert(i + 0 == i);
        assert(p@.cut() || g::on_any(t, i, g::compares()) == (g::on(t, i, K::GT) || g::on(
            t,
            i,
            K::GT_EQ,
        ) || g::on(t, i, K::LT) || g::on(t, i, K::LT_EQ)));
    }
    match first {
        K::GT | K::GT_EQ | K::LT | K::LT_EQ => comparison(p),
        K::L_BRACK | K::L_BRACE => range(p),
        K::PHRASE_TOKEN | K::UNCLOSED_PHRASE => {
            if glued(p, 0, TERM_PIECES) {
                term(p);
                return;
            }
            let m = p.start();
            if matches!(first, K::UNCLOSED_PHRASE) {
                err(p, UNCLOSED_PHRASE);
            }
            p.bump();
            m.complete(p, K::PHRASE.raw());
            proof! {
                assert(p@.cut() || p@.pos == old(p)@.pos + 1);
            }
        }
        _ => term(p),
    }
}

/// The pieces that touch, from the current token: a term. A word alone, or a word after a
/// leading `-` (`>-1`), that reads as a number is a number.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::term(old(p)@.toks, old(p)@.pos)),
)]
fn term(p: &mut Parser<'_>) {
    let m = p.start();
    let mut first = true;
    let mut after_sign = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            old(p)@.live() ==> p@.left() <= old(p)@.left(),
            waits(p@),
            p@.cut() || if p@.errors == old(p)@.errors {
                g::term(old(p)@.toks, old(p)@.pos) == g::term(p@.toks, p@.pos)
            } else {
                p@.errors.len() > old(p)@.errors.len() && g::term(old(p)@.toks, old(p)@.pos) is None
            },
        ensures
            eats(p@, old(p)@, g::term(old(p)@.toks, old(p)@.pos)),
        decreases p@.left(),
    ))]
    loop {
        let k = kind(p, 0);
        let last = !glued(p, 0, TERM_PIECES);
        if matches!(k, K::UNCLOSED_PHRASE) {
            err(p, UNCLOSED_PHRASE);
        }
        if matches!(k, K::WORD) && (first || after_sign) && last && is_number(p.current_text()) {
            p.bump_as(K::NUMBER.raw());
        } else {
            p.bump();
        }
        after_sign = first && matches!(k, K::MINUS);
        first = false;
        if last {
            break;
        }
    }
    m.complete(p, K::TERM.raw());
}

/// `>=` and the operand that touches it.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
        old(p)@.cut() || g::on_any(old(p)@.toks, old(p)@.pos, g::compares()),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::term_or_range(old(p)@.toks, old(p)@.pos)),
)]
fn comparison(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if p.touches_previous() && on_any(p, 0, TERM_PIECES) && !on_any(p, 0, COMPARE) {
        term(p);
    } else {
        err(p, EXPECTED_COMPARED);
    }
    m.complete(p, K::COMPARISON.raw());
}

/// `[ lower TO upper ]`, with `{ }` for exclusive bounds.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, g::range(old(p)@.toks, old(p)@.pos)),
)]
fn range(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if !at_bound(p) || on_to(p) {
        err(p, EXPECTED_LOWER);
    } else {
        range_bound(p);
    }
    if on_to(p) {
        p.bump_as(K::TO_KW.raw());
        if at_bound(p) {
            range_bound(p);
        } else {
            err(p, EXPECTED_UPPER);
        }
    } else if !p.at_eof() {
        err(p, EXPECTED_TO);
    }
    if p.at_set(CLOSERS) {
        p.bump();
    } else {
        let message = if p.at_eof() {
            MISSING_RANGE_CLOSE
        } else {
            EXPECTED_RANGE_CLOSE
        };
        err(p, message);
    }
    m.complete(p, K::RANGE.raw());
}

/// Whether a bound may start at the current token: at any but a closer and the end.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.quiet(old(p)@),
        final(p)@.cut() || r == g::bounds(old(p)@.toks, old(p)@.pos),
)]
fn at_bound(p: &mut Parser<'_>) -> bool {
    !p.at_eof() && !p.at_set(CLOSERS)
}

/// Whether the current token is the word `TO`, in either case.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::on_to(p@.toks, p@.pos),
)]
fn on_to(p: &Parser<'_>) -> bool {
    if !on(p, 0, K::WORD) {
        return false;
    }
    let text = p.current_text();
    text == "TO" || text == "to" || text == "To" || text == "tO"
}

/// A bound: the tokens that touch, up to whitespace or a closing bracket.
#[verus_spec(
    requires
        ready(*old(p)),
        waits(old(p)@),
    ensures
        ready(*final(p)),
        eats(final(p)@, old(p)@, Some(g::bound(old(p)@.toks, old(p)@.pos))),
)]
fn range_bound(p: &mut Parser<'_>) {
    let m = p.start();
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.level(old(p)@),
        invariant_except_break
            old(p)@.live() ==> p@.left() <= old(p)@.left(),
            waits(p@),
            p@.cut() || p@.errors == old(p)@.errors && g::bound(old(p)@.toks, old(p)@.pos) == g::bound(p@.toks, p@.pos),
        ensures
            eats(p@, old(p)@, Some(g::bound(old(p)@.toks, old(p)@.pos))),
        decreases p@.left(),
    ))]
    loop {
        let last = !p.touches(0) || CLOSERS.contains(p.nth(1));
        if first && last && on(p, 0, K::WORD) && is_number(p.current_text()) {
            p.bump_as(K::NUMBER.raw());
        } else {
            p.bump();
        }
        first = false;
        if last {
            break;
        }
    }
    m.complete(p, K::RANGE_BOUND.raw());
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use group_follows;

/// The lexemes of `source`: what `lexemes` returns.
pub uninterp spec fn lexemes_of(source: Seq<char>) -> Seq<Lexeme>;

/// What the errors of `parse` say of the tokens `t`.
spec fn verdict(parse: Parse, t: Seq<Tok>) -> bool {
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

/// A token is there to read, unless the parse is cut short.
spec fn waits(at: Cursor) -> bool {
    at.cut() || at.pos < at.toks.len()
}

/// `new` is what the parser is after reading a rule from `old`, which ends at
/// `end`, and it has consumed a token.
spec fn eats(new: Cursor, old: Cursor, end: Option<int>) -> bool {
    &&& new.reads(old, end)
    &&& old.live() ==> new.left() < old.left()
}

/// Two kinds with one number are one kind.
proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

} // verus!
