//! The grammar of `s1ql.ungram` as functions over [`opentide_parse::Parser`]
//! (specs/languages/s1ql-1.0.md, "Grammar").
//!
//! Precedence, tightest first: a prefix operator (`!`, `not`, unary `-`), `*` `/` `%`, `+` `-`, a
//! comparison, AND (written or implied), OR, the ternary. Every level that holds a run of
//! operators of its own (OR, AND, `+ -`, `* / %`) is one flat n-ary node, so a 20,000-term chain
//! is not 20,000 levels deep; a node is opened with `precede` only when its operator is seen, so
//! a level that has none opens none. Every rule that recurses (a group, a call, a prefix operator,
//! a ternary branch) calls [`Parser::enter`].
//!
//! The lexer cuts a name as one token; the parser re-kinds `any` and `all` where `(` touches
//! them, and reads the layout the kinds do not carry: a call's `(` touches its name, an accessor
//! continues a field.
//!
//! The profile is an input ([`Ctx::search`]): a rule body is one expression, and a `|` in it is an
//! error that takes the rest of the text; a hunt (profile `search`) is a pipeline, whose stages are
//! `parser/pipeline.rs`'s. In a hunt a stage's words (`by`, `from`, `where`, …) end an expression
//! only where the stage reads them ([`Ctx::stops`]), and are names everywhere else.
//!
//! Proved (docs/internal/proofs.md): the parser reports no error on a rule body exactly where
//! `crate::grammar`, the grammar as a specification, accepts it, but for a parse that hits a limit
//! and says so ([`read`]). Each function's contract names the rule it reads. Of a hunt it is
//! proved that the parse ends; what its pipeline reads (`parser/pipeline.rs`) is trusted to
//! consume tokens and to put back what it finds on [`Stack`].

mod pipeline;

#[cfg(verus_keep_ghost)]
use crate::grammar as g;
use crate::lexer::lex;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::unreadable::Reason;
use opentide_parse::{
    CompletedMarker, Grammar, Input, Lexeme, Marker, Parse, Parser, TokenSet, build,
};
#[cfg(verus_keep_ghost)]
use opentide_parse::{
    Cursor, Tok, eof_of, group_follows, kinds_of, lemma_tokens_in, limited, tiled, tokens_in,
    tokens_of, unread,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Nesting deeper than this is one error: the floor every new language keeps
/// (`deep_queries`' `NESTING_CEILING`).
#[verus_verify]
pub(crate) const MAX_DEPTH: u32 = 1_000;

#[verus_verify]
pub(crate) const UNEXPECTED: &str = "unexpected";
#[verus_verify]
pub(crate) const UNREADABLE: &str = "a token that cannot be read";
#[verus_verify]
pub(crate) const PIPE: &str = "a rule body is one filter expression: `|` starts a PowerQuery pipeline, which a rule does not take";
#[verus_verify]
pub(crate) const LAMBDA: &str = "a lambda (`->`) is not part of a rule body";
#[verus_verify]
pub(crate) const UNTERMINATED: &str = "the string is never closed: a backslash escapes the character after it, so a string that ends in one backslash escapes its own closing quote";
#[verus_verify]
pub(crate) const UNTERMINATED_TRIPLE: &str = "the triple-quoted string is never closed: it ends at the next three quotes of the same kind, and has no escapes";
#[verus_verify]
pub(crate) const UNTERMINATED_RAW: &str = "the raw string is never closed: it has no escapes, so it ends at the next quote of the same kind";
#[verus_verify]
pub(crate) const UNTERMINATED_REGEX: &str =
    "the regex shorthand `$\"…\"` is never closed: it ends at the next `\"`";
#[verus_verify]
pub(crate) const STRAY_BACKSLASH: &str =
    "a `\\` escapes the character after it, and this one has none";
#[verus_verify]
pub(crate) const BAD_CHARACTER: &str = "a character no S1QL token holds";
#[verus_verify]
pub(crate) const STRAY_DOLLAR: &str = "a `$` stands only before the quote of a regex shorthand, `$\"…\"`, or in a hunt before a field name, with no space";
#[verus_verify]
pub(crate) const BAD_NUMBER: &str = "a word that starts with a digit must be a number: digits, `_` separators, an optional fraction";
#[verus_verify]
pub(crate) const BAD_MODIFIER: &str = "this operator does not take that modifier: `contains` takes `:matchcase` and `:anycase`; `matches`, `starts_with` and `ends_with` take `:matchcase`; `in` takes `:anycase`";
#[verus_verify]
pub(crate) const MISSING_PAREN: &str = "missing `)`";
#[verus_verify]
pub(crate) const MISSING_BRACKET: &str = "missing `]`";
#[verus_verify]
pub(crate) const EMPTY_GROUP: &str = "an empty group: put an expression between the parentheses";
#[verus_verify]
pub(crate) const EMPTY_LIST: &str = "an empty list: a list holds one literal or more";
#[verus_verify]
pub(crate) const EXPECTED_EXPRESSION: &str = "expected an expression";
#[verus_verify]
pub(crate) const EXPECTED_TERM: &str = "expected a term after the operator";
#[verus_verify]
pub(crate) const EXPECTED_OPERAND: &str = "expected a value after the operator";
#[verus_verify]
pub(crate) const EXPECTED_LITERAL: &str =
    "a list holds literals only: strings, numbers, `true` and `false`";
#[verus_verify]
pub(crate) const EXPECTED_FIELD: &str = "expected a field name";
#[verus_verify]
pub(crate) const EXPECTED_ARGUMENT: &str = "expected an argument";
#[verus_verify]
pub(crate) const EXPECTED_ACCESSOR: &str = "expected `*`, a number or a string between `[` and `]`";
#[verus_verify]
pub(crate) const EXPECTED_COLON: &str = "expected ` : ` (with spaces around it) in the ternary";

#[verus_verify]
pub(crate) const PIPE_IN_GROUP: &str =
    "a pipeline in parentheses stands only after `in` and in a branch of `join` or `union`";
#[verus_verify]
pub(crate) const NO_PIPE: &str = "a subquery is a query with a pipe that ends in the column to match: `field in (filter | group 1 by field)`";
#[verus_verify]
pub(crate) const STRAY_ARROW: &str = "a lambda is written `func(x) -> expression`";

/// The toolkit's kinds for S1QL.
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

/// The tokens a term can start with, after an operand has ended: `-` is then a subtraction and
/// `*` a multiplication, so neither starts a new term (the grammar's note on `-` and `*`).
#[verus_spec(ensures TERM_START@ =~= g::terms())]
const TERM_START: TokenSet = K::set(&[
    K::IDENT,
    K::BACKTICK_NAME,
    K::SHORTCUT,
    K::NUMBER,
    K::BAD_NUMBER,
    K::STRING,
    K::RAW_STRING,
    K::TRIPLE_STRING,
    K::REGEX_STRING,
    K::TRUE_KW,
    K::FALSE_KW,
    K::NULL_KW,
    K::NOT_KW,
    K::BANG,
    K::L_PAREN,
    K::ERROR_TOKEN,
]);

/// The tokens an operand can start with: a term's, and `-` and `*`.
#[verus_spec(ensures OPERAND_START@ =~= g::operands())]
const OPERAND_START: TokenSet = TERM_START.union(K::set(&[K::MINUS, K::STAR]));

/// The comparison operators that are symbols.
#[verus_spec(ensures SYMBOL_OPERATORS@ =~= g::symbols())]
const SYMBOL_OPERATORS: TokenSet = K::set(&[
    K::EQ,
    K::EQ_EQ,
    K::EQ_ANYCASE,
    K::BANG_EQ,
    K::LT,
    K::LT_EQ,
    K::GT,
    K::GT_EQ,
]);

/// The tokens a list item is made of.
#[verus_spec(ensures LITERALS@ =~= g::literals())]
const LITERALS: TokenSet = K::set(&[
    K::STRING,
    K::RAW_STRING,
    K::TRIPLE_STRING,
    K::NUMBER,
    K::TRUE_KW,
    K::FALSE_KW,
]);

/// The operators that are words ([`K::is_word_operator`]).
#[verus_spec(ensures WORD_OPERATORS@ =~= g::words())]
const WORD_OPERATORS: TokenSet = K::set(&[
    K::IN_KW,
    K::CONTAINS_KW,
    K::MATCHES_KW,
    K::STARTS_WITH_KW,
    K::ENDS_WITH_KW,
]);

/// The operators that take a list: the words, and those of S1QL 1.0.
#[verus_spec(ensures LIST_OPERATORS@ =~= g::words().insert(K::LEGACY_OPERATOR.code()))]
const LIST_OPERATORS: TokenSet = WORD_OPERATORS.union(K::set(&[K::LEGACY_OPERATOR]));

/// Every token that is a comparison operator by itself: all but the `not` of `not in`.
#[verus_spec(ensures
    COMPARISON_OPERATORS@ =~= g::symbols().union(g::words()).insert(K::LEGACY_OPERATOR.code()).insert(
        K::BAD_MODIFIER.code(),
    ),
)]
const COMPARISON_OPERATORS: TokenSet = SYMBOL_OPERATORS
    .union(LIST_OPERATORS)
    .union(K::set(&[K::BAD_MODIFIER]));

/// What ends the error of a pipe in a rule body: nothing but the end of the text.
#[verus_spec(ensures NOTHING@ =~= ISet::empty())]
const NOTHING: TokenSet = K::set(&[]);

/// The strings.
#[verus_spec(ensures STRINGS@ =~= g::strings())]
const STRINGS: TokenSet = K::set(&[K::STRING, K::RAW_STRING, K::TRIPLE_STRING]);

/// The operands of one token.
#[verus_spec(ensures SINGLES@ =~= g::singles())]
const SINGLES: TokenSet =
    LITERALS.union(K::set(&[K::NULL_KW, K::SHORTCUT, K::REGEX_STRING, K::STAR]));

/// The prefix operators of a rule body.
#[verus_spec(ensures PREFIXES@ =~= g::prefixes())]
const PREFIXES: TokenSet = K::set(&[K::BANG, K::NOT_KW, K::MINUS]);

/// What stands between the brackets of an accessor.
#[verus_spec(ensures KEYS@ =~= g::keys())]
const KEYS: TokenSet = STRINGS.union(K::set(&[K::STAR, K::NUMBER]));

/// Where an expression stands: the profile, and the words of the stage around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, Debug, Default)]
struct Ctx {
    /// The profile is `search`: a hunt. Every other field is only ever set in one.
    search: bool,
    /// The stage words that end the expression ([`pipeline::Words`]).
    stops: pipeline::Words,
    /// The stage computes values (it is not a filter): `any(…)` is the aggregate, a call, and a
    /// name before a parenthesis is a call whatever stands between them.
    computes: bool,
    /// The stage names values (`let`, `columns`): a pipeline in parentheses is read there, for the
    /// check that refuses it to say why.
    names: bool,
}

#[verus_verify]
impl Ctx {
    /// The initial expression of a pipeline, or of a rule body.
    #[verus_spec(r => ensures r.search == search, settled(r))]
    const fn initial(search: bool) -> Self {
        Self {
            search,
            stops: pipeline::Words::Nothing,
            computes: false,
            names: false,
        }
    }
}

/// Parses `source` as a rule body.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    parse_as(source, false)
}

/// Parses `source`: as a hunt when `search` is set, else as a rule body.
pub(crate) fn parse_as(source: &str, search: bool) -> (SyntaxNode, Parse) {
    let parse = read(source, search);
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

/// Reads `source`: a rule body's errors say whether the grammar accepts the tokens of its lexemes.
#[verus_spec(r =>
    ensures
        !search ==> verdict(r, tokens_in(source@, lexemes_of(source@), g::unread())),
)]
fn read(source: &str, search: bool) -> Parse {
    let grammar = GRAMMAR;
    let input = Input::new(source, lexemes(source), grammar);
    proof! {
        lemma_tokens_in(source@, lexemes_of(source@), g::unread());
    }
    whole(&input, search)
}

/// Reads `input`: a rule body's errors say whether the grammar accepts its tokens.
#[verus_spec(r =>
    requires
        eof_of(*input).0 == K::EOF.code(),
        lexed(tokens_of(*input)),
    ensures
        !search ==> verdict(r, tokens_of(*input)),
)]
fn whole(input: &Input<'_>, search: bool) -> Parse {
    let mut p = Parser::new(input);
    let root = p.start();
    let mut stack = Stack::new(search);
    query(&mut p, &mut stack);
    // What no term takes (`)`, `,`, a stray operator, a rule body's `|`): an error, and the terms
    // after it parse again for the highlight. Only the first error is reported.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(p),
            settled(stack.ctx),
            stack.ctx.search == search,
            p@.toks == tokens_of(*input),
            !search ==> p@.cut() || g::accepts(p@.toks) == (p@.errors.len() == 0 && p@.pos
                == p@.toks.len()),
        decreases p@.left(),
    ))]
    while !p.at_eof() {
        unexpected(&mut p, stack.ctx);
        query(&mut p, &mut stack);
    }
    root.complete(&mut p, K::QUERY.raw());
    build(input, p.finish())
}

/// `[ expr ] { stage }`; a rule body has no stage. The caller opens the node, and closes it.
/// Whether there was a stage.
#[verus_spec(
    requires
        ready(*old(p)),
        settled(old(stack).ctx),
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
        !old(stack).ctx.search ==> final(p)@.reads(
            old(p)@,
            if g::on_any(old(p)@.toks, old(p)@.pos, g::operands()) {
                g::expr(old(p)@.toks, old(p)@.pos)
            } else {
                Some(old(p)@.pos)
            },
        ),
    decreases old(p)@.left(), 7nat,
)]
fn query(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
    if starts_operand(p, stack.ctx) {
        expr(p, stack);
    }
    stack.ctx.search && pipeline::stages(p, stack)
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

/// Whether `text` is `word`, in any case. Trusted: Verus has no contract for the comparison.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == g::is(text@, word@))]
fn is(text: &str, word: &str) -> bool {
    text.eq_ignore_ascii_case(word)
}

/// `text` up to its first colon. Trusted: Verus has no contract for the split.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == g::stem(text@))]
fn stem(text: &str) -> &str {
    text.split(':').next().unwrap_or(text)
}

/// Whether `text` starts with a dot. Trusted: Verus has no contract for the test.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == (text@.len() > 0 && text@[0] == '.'))]
fn dotted(text: &str) -> bool {
    text.starts_with('.')
}

/// Whether a segment that goes on from the token before it is next (`.name`).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::segment(p@.toks, p@.pos),
)]
fn segment(p: &Parser<'_>) -> bool {
    on(p, 0, K::IDENT) && dotted(p.nth_text(0)) && p.touches_previous()
}

/// Whether an operand can start at the current token: a term, `-` or `*`; in a hunt, a `+` and an
/// operator word that is a name ([`word_name`]) too.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        !ctx.search ==> p@.cut() || r == g::on_any(p@.toks, p@.pos, g::operands()),
)]
fn starts_operand(p: &Parser<'_>, ctx: Ctx) -> bool {
    on_any(p, 0, OPERAND_START) || (ctx.search && (on(p, 0, K::PLUS) || word_name(p)))
}

/// Whether the operator word an operand would start at (`contains`, `matches`, …) is a name: a
/// column of a hunt can be called so (`let matches = …`), and what follows it is no value.
#[verus_spec(r => requires ready(*p), ensures r ==> p@.live())]
fn word_name(p: &Parser<'_>) -> bool {
    on_any(p, 0, WORD_OPERATORS) && pipeline::names(p)
}

/// Whether the current token is a written AND.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::and_at(p@.toks, p@.pos),
)]
fn at_and(p: &Parser<'_>) -> bool {
    on(p, 0, K::AND_KW) || on(p, 0, K::AMP_AMP)
}

/// Records `message` without consuming; at a pipe of a rule body the error is the pipe's, and the
/// rest of the text goes into one error node.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
)]
fn fail(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) {
    if !ctx.search && on(p, 0, K::PIPE) {
        p.err_until(PIPE, NOTHING);
    } else {
        p.error(message);
    }
}

/// The message of an error the lexer or a stray token stands for. A token the lexer could not
/// read gets [`UNREADABLE`]: the crate's `parse_error` asks why for the one error it reports.
#[verus_spec(requires ready(*p))]
fn describe(p: &Parser<'_>, ctx: Ctx) -> &'static str {
    match kind(p, 0) {
        K::ARROW if ctx.search => STRAY_ARROW,
        K::ARROW => LAMBDA,
        K::BAD_NUMBER => BAD_NUMBER,
        K::BAD_MODIFIER => BAD_MODIFIER,
        K::ERROR_TOKEN => UNREADABLE,
        // A `|` never gets here: a rule body's is `unexpected`'s own, a hunt's stages take theirs.
        _ => UNEXPECTED,
    }
}

/// The wording of why the lexer could not read a token.
pub(crate) fn unreadable(reason: Reason) -> &'static str {
    match reason {
        Reason::String => UNTERMINATED,
        Reason::RegexShorthand => UNTERMINATED_REGEX,
        Reason::Triple => UNTERMINATED_TRIPLE,
        Reason::Raw => UNTERMINATED_RAW,
        Reason::StrayDollar => STRAY_DOLLAR,
        Reason::StrayBackslash => STRAY_BACKSLASH,
        Reason::Character => BAD_CHARACTER,
        Reason::NoFault => UNEXPECTED,
    }
}

/// A token no term, operator or closer takes: one error, the token in an error node (a rule body's
/// pipe takes the rest of the text with it).
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn unexpected(p: &mut Parser<'_>, ctx: Ctx) {
    if !ctx.search && on(p, 0, K::PIPE) {
        p.err_until(PIPE, NOTHING);
    } else {
        let message = describe(p, ctx);
        p.err_and_bump(message);
    }
}

/// A token that starts an operand and is none: an error node of that one token.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.fails(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn bad_token(p: &mut Parser<'_>, message: &'static str) -> CompletedMarker {
    let m = p.start();
    p.error(message);
    p.bump();
    m.complete(p, K::ERROR.raw())
}

// ---- Expressions ---------------------------------------------------------------------------

/// The binary levels, loosest first. A level's run is one flat node, so a 20,000-term chain is
/// not 20,000 levels deep; comparisons do not chain.
#[verus_verify]
const OR: u8 = 1;
#[verus_verify]
const AND: u8 = 2;
#[verus_verify]
const CMP: u8 = 3;
#[verus_verify]
const ADD: u8 = 4;
#[verus_verify]
const MUL: u8 = 5;

/// `binary(OR) [ "?" expr ":" expr ]`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::expr(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 6nat,
)]
fn expr(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let cond = binary(p, stack, OR)?;
    if !on(p, 0, K::QUESTION) {
        return Some(cond);
    }
    Some(ternary(p, stack, cond))
}

/// `? expr : expr` after the condition `cond`. Out of line, so that `expr`, on the machine's
/// stack at every level of nesting, keeps a small frame (#4123: a debug build on Windows
/// overflowed a 1 MB stack at the nesting floor).
#[inline(never)]
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::QUESTION),
    ensures
        ready(*final(p)),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::branches(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 0nat,
)]
fn ternary(p: &mut Parser<'_>, stack: &mut Stack, cond: CompletedMarker) -> CompletedMarker {
    if !p.enter() {
        return cond;
    }
    let m = cond.precede(p);
    p.bump();
    if starts_operand(p, stack.ctx) {
        expr(p, stack);
    } else {
        fail(p, stack.ctx, EXPECTED_EXPRESSION);
    }
    if on(p, 0, K::COLON) {
        p.bump();
        if starts_operand(p, stack.ctx) {
            expr(p, stack);
        } else {
            fail(p, stack.ctx, EXPECTED_EXPRESSION);
        }
    } else {
        fail(p, stack.ctx, EXPECTED_COLON);
    }
    p.exit();
    m.complete(p, K::TERNARY_EXPR.raw())
}

/// The level of the operator the parser is at, or of the term that follows an operand (the
/// juxtaposition that is AND); `0` where neither stands.
#[verus_spec(r =>
    requires
        ready(*p),
        settled(ctx),
    ensures
        r <= MUL,
        r > 0 ==> p@.live(),
        !ctx.search ==> p@.cut() || r == g::level(p@.toks, p@.pos),
)]
fn level(p: &Parser<'_>, ctx: Ctx) -> u8 {
    let at = kind(p, 0);
    proof! {
        // Which operator token stands here, as the grammar asks it.
        let (t, i) = (p@.toks, p@.pos);
        assert(p@.cut() || g::on(t, i, K::OR_KW) == (at == K::OR_KW));
        assert(p@.cut() || g::on(t, i, K::PIPE_PIPE) == (at == K::PIPE_PIPE));
        assert(p@.cut() || g::on(t, i, K::AND_KW) == (at == K::AND_KW));
        assert(p@.cut() || g::on(t, i, K::AMP_AMP) == (at == K::AMP_AMP));
        assert(p@.cut() || g::on(t, i, K::PLUS) == (at == K::PLUS));
        assert(p@.cut() || g::on(t, i, K::MINUS) == (at == K::MINUS));
        assert(p@.cut() || g::on(t, i, K::STAR) == (at == K::STAR));
        assert(p@.cut() || g::on(t, i, K::SLASH) == (at == K::SLASH));
        assert(p@.cut() || g::on(t, i, K::PERCENT) == (at == K::PERCENT));
    }
    match at {
        K::OR_KW | K::PIPE_PIPE => OR,
        K::AND_KW | K::AMP_AMP => AND,
        K::PLUS | K::MINUS => ADD,
        K::STAR if starts_search(p) => AND,
        K::STAR | K::SLASH | K::PERCENT => MUL,
        _ if comparison_operator(p) => CMP,
        _ if on_any(p, 0, TERM_START) && !ctx.stops.holds(p) => AND,
        _ => 0,
    }
}

/// A binary call that is waiting: its left side so far, and what it is waiting for.
#[verus_verify]
struct Level {
    min: u8,
    /// Only an operator looser than this one goes on after `lhs`: the last one read, so that a
    /// comparison never follows another, nor the AND or OR that holds one.
    below: u8,
    lhs: CompletedMarker,
    pending: Option<Pending>,
}

/// The operand a [`Level`] has asked for, and the node it is in.
#[verus_verify]
enum Pending {
    /// The right side of a comparison.
    Comparison(Marker),
    /// The operand of a chain of operators of level `at`.
    Chain(u8, Marker),
}

/// What the loop of [`binary`] does next.
#[verus_verify]
enum Next {
    /// Call `binary` at this level.
    Call(u8),
    /// Parse the subquery the parser is at, a comparison's right side.
    Subquery,
    /// A call returned this.
    Return(Option<CompletedMarker>),
    /// The top level looks at the operator after its left side.
    Operators,
}

/// The calls of every [`binary`] of one parse that are waiting, in one stack: a call is entered
/// at a higher `min` than the one below it, so one holds at most OR, AND, a comparison's right
/// side, ADD, MUL and the operand of MUL (six) of them, and nesting stacks them. It is passed
/// down the rules that recurse instead of living in a frame of `binary`, so a group costs the
/// machine's stack the same few small frames wherever it stands (`a or b c = d + e * (` is no
/// deeper than `(`).
#[verus_verify]
struct Stack {
    levels: Vec<Level>,
    /// The calls whose arguments are being parsed, innermost last.
    chains: Vec<Chain>,
    /// Where the expression being parsed stands: a rule that changes it puts it back.
    ctx: Ctx,
}

#[verus_verify]
impl Stack {
    #[verus_spec(r => ensures r.ctx.search == search, settled(r.ctx))]
    fn new(search: bool) -> Self {
        Self {
            // The calls of one binary level hold six at most: room for them, in one allocation.
            levels: Vec::with_capacity(8),
            chains: Vec::new(),
            ctx: Ctx::initial(search),
        }
    }
}

/// Whether the `*` the parser is at starts an all-fields search (`* contains 'x'`, `* matches 'x'`,
/// with or without a modifier): after an operand it is a term of its own, never a multiplication
/// (`dataSource.name = 'a' * contains 'evil.com'`, a form SentinelOne documents).
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::searches(p@.toks, p@.pos + 1),
)]
fn starts_search(p: &Parser<'_>) -> bool {
    proof! { reveal(g::searches); }
    match kind(p, 1) {
        K::CONTAINS_KW | K::MATCHES_KW => true,
        K::BAD_MODIFIER => {
            let word = stem(p.nth_text(1));
            is(word, "contains") || is(word, "matches")
        }
        _ => false,
    }
}

/// An operand and the operators of level `min` and above after it, as one tree.
///
/// This is one loop with its calls on `stack` (above where it found it): the recursion the
/// grammar of the binary levels would be does not touch the machine's stack.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        OR <= min <= MUL,
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(
            final(p)@,
            old(p)@,
            old(stack).ctx.search,
            g::binary(old(p)@.toks, old(p)@.pos, min as int),
        ),
    decreases old(p)@.left(), 5nat,
)]
fn binary(p: &mut Parser<'_>, stack: &mut Stack, min: u8) -> Option<CompletedMarker> {
    let base = stack.levels.len();
    let mut next = Next::Call(min);
    proof! {
        assert(run(*stack, base as int) =~= seq![]);
        assert(stack.levels@.take(base as int) =~= old(stack).levels@);
    }
    // Only the call of an operand recurses, and this frame is the one that waits: everything else
    // is `returned` and `operators`, which are back before the operand is parsed (a frame of a
    // group is a few hundred bytes, on a debug build's 1 MB).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            old(p)@.live(),
            settled(old(stack).ctx),
            OR <= min <= MUL,
            p@.follows(old(p)@),
            held(*stack, *old(stack), base as int),
            old(stack).levels@.len() == base,
            orderly(next, run(*stack, base as int), p@),
            next is Subquery ==> stack.ctx.search,
            !stack.ctx.search ==> (next matches Next::Return(None)) ==> p@.cut(),
            next is Call && p@.left() == old(p)@.left() || p@.left() < old(p)@.left(),
            !stack.ctx.search ==> p@.level(old(p)@) && stands(
                p@,
                old(p)@,
                g::binary(old(p)@.toks, old(p)@.pos, min as int),
                state(p@, next, run(*stack, base as int)),
            ),
        decreases p@.left(), stack.levels@.len(), rank(next), looser(run(*stack, base as int)),
    ))]
    loop {
        if let Next::Return(value) = next {
            if stack.levels.len() == base {
                proof! {
                    assert(stack.levels@.take(base as int) =~= stack.levels@);
                    assert(old(stack).levels@.take(base as int) =~= old(stack).levels@);
                }
                return value;
            }
            proof_with! { Ghost(base as int) }
            let after = returned(p, stack);
            next = after;
        } else if let Next::Operators = next {
            proof_with! { Ghost(base as int) }
            let after = operators(p, stack);
            next = after;
        } else if let Next::Call(min) = next {
            proof_decl! {
                let ghost waited = run(*stack, base as int);
                let ghost below = stack.levels@.take(base as int);
            }
            proof! {
                g::lemma_climb(p@.toks, p@.pos, g::MUL + 1, min as int);
            }
            next = match prefix(p, stack) {
                Some(lhs) => {
                    stack.levels.push(Level {
                        min,
                        below: MUL + 1,
                        lhs,
                        pending: None,
                    });
                    proof! {
                        assert(run(*stack, base as int).drop_last() =~= waited);
                        assert(stack.levels@.take(base as int) =~= below);
                    }
                    Next::Operators
                }
                None => Next::Return(None),
            };
        } else {
            next = Next::Return(pipeline::subquery(p, stack));
        }
    }
}

/// A step of [`binary`]: a call has returned, to the level that waits for it on top of `stack`.
#[verus_spec(r =>
    with
        Ghost(base): Ghost<int>,
    requires
        ready(*old(p)),
        settled(old(stack).ctx),
        0 <= base < old(stack).levels@.len(),
        waits(run(*old(stack), base)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        held(*final(stack), *old(stack), base),
        final(stack).levels@.len() == old(stack).levels@.len(),
        orderly(r, run(*final(stack), base), final(p)@),
        r is Operators || r is Call,
        !old(stack).ctx.search ==> final(p)@.level(old(p)@) && stands(
            final(p)@,
            old(p)@,
            fin(old(p)@.toks, run(*old(stack), base), Some(old(p)@.pos)),
            state(final(p)@, r, run(*final(stack), base)),
        ),
)]
fn returned(p: &mut Parser<'_>, stack: &mut Stack) -> Next {
    let ctx = stack.ctx;
    proof! {
        let was = run(*stack, base);
        lemma_waits(was);
        assert(was.last() == stack.levels@.last());
        if let Some(Pending::Chain(at, _)) = was.last().pending {
            let min = was.last().min as int;
            if g::level(p@.toks, p@.pos) == at {
                g::lemma_run(p@.toks, p@.pos, at as int, min);
            } else {
                g::lemma_idle(p@.toks, p@.pos, at as int, at - 1, min);
            }
        }
    }
    // In place: a level popped and pushed again is moved field by field, twice a step.
    let last = stack.levels.len() - 1;
    let Some(top) = stack.levels.get_mut(last) else {
        return Next::Operators;
    };
    let next = match top.pending.take() {
        Some(Pending::Comparison(m)) => {
            top.lhs = m.complete(p, K::COMPARISON.raw());
            Next::Operators
        }
        Some(Pending::Chain(at, m)) => {
            if level(p, ctx) == at && chain_head(p, ctx, at) {
                top.pending = Some(Pending::Chain(at, m));
                Next::Call(at + 1)
            } else {
                top.below = at;
                top.lhs = m.complete(p, chain_node(at).raw());
                Next::Operators
            }
        }
        None => Next::Operators,
    };
    proof! {
        assert(stack.levels@.drop_last() =~= old(stack).levels@.drop_last());
        lemma_run_ends(*old(stack), *stack, base);
        let now = run(*stack, base);
        lemma_waits(now);
        // An operand with no reading leaves the levels below it none.
        assert(fin(p@.toks, now.drop_last(), None) is None);
    }
    next
}

/// A step of [`binary`]: the operator after the left side of the level on top of `stack`.
#[verus_spec(r =>
    with
        Ghost(base): Ghost<int>,
    requires
        ready(*old(p)),
        settled(old(stack).ctx),
        0 <= base < old(stack).levels@.len(),
        orderly(Next::Operators, run(*old(stack), base), old(p)@),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        held(*final(stack), *old(stack), base),
        orderly(r, run(*final(stack), base), final(p)@),
        r is Subquery ==> old(stack).ctx.search,
        !(r matches Next::Return(None)),
        less(final(p)@, *final(stack), r, old(p)@, *old(stack), base),
        !old(stack).ctx.search ==> final(p)@.level(old(p)@) && stands(
            final(p)@,
            old(p)@,
            state(old(p)@, Next::Operators, run(*old(stack), base)),
            state(final(p)@, r, run(*final(stack), base)),
        ),
)]
fn operators(p: &mut Parser<'_>, stack: &mut Stack) -> Next {
    let ctx = stack.ctx;
    let at = level(p, ctx);
    proof! {
        let was = run(*stack, base);
        assert(was.last() == stack.levels@.last());
        let (min, below) = (was.last().min as int, was.last().below as int);
        let now = g::level(p@.toks, p@.pos);
        if min <= now < below {
            g::lemma_idle(p@.toks, p@.pos, below - 1, now, min);
            if now != g::CMP {
                g::lemma_run(p@.toks, p@.pos, now, min);
            } else {
                g::lemma_compared(p@.toks, p@.pos, min);
            }
        } else if min <= below {
            g::lemma_idle(p@.toks, p@.pos, below - 1, min - 1, min);
        }
    }
    let last = stack.levels.len() - 1;
    let Some(top) = stack.levels.get_mut(last) else {
        return Next::Return(None);
    };
    if at == 0 || at < top.min || at >= top.below {
        let lhs = top.lhs;
        stack.levels.pop();
        proof! {
            assert(stack.levels@ =~= old(stack).levels@.drop_last());
            lemma_run_ends(*old(stack), *stack, base);
        }
        return Next::Return(Some(lhs));
    }
    let m = top.lhs.precede(p);
    let next = if at == CMP {
        top.below = CMP;
        match comparison_head(p, ctx) {
            Rhs::Operand => {
                top.pending = Some(Pending::Comparison(m));
                Next::Call(ADD)
            }
            Rhs::Subquery => {
                if top.lhs.kind().0 != K::FIELD.raw().0 {
                    p.error(pipeline::SUBQUERY_FIELD);
                }
                top.pending = Some(Pending::Comparison(m));
                Next::Subquery
            }
            Rhs::Done => {
                top.lhs = m.complete(p, K::COMPARISON.raw());
                Next::Operators
            }
        }
    } else if chain_head(p, ctx, at) {
        top.pending = Some(Pending::Chain(at, m));
        Next::Call(at + 1)
    } else {
        top.below = at;
        top.lhs = m.complete(p, chain_node(at).raw());
        Next::Operators
    };
    proof! {
        assert(stack.levels@.drop_last() =~= old(stack).levels@.drop_last());
        lemma_run_ends(*old(stack), *stack, base);
        let now = run(*stack, base);
        lemma_waits(now);
        // An operand with no reading leaves the levels below it none.
        assert(fin(p@.toks, now.drop_last(), None) is None);
    }
    next
}

/// The node of a chain of level `at`.
#[verus_verify]
fn chain_node(at: u8) -> K {
    match at {
        OR => K::OR_EXPR,
        AND => K::AND_EXPR,
        ADD => K::ADD_EXPR,
        _ => K::MUL_EXPR,
    }
}

/// The start of one step of a chain of level `at`: its operator, at the operator (or, for AND, at
/// the juxtaposed term, which has none to take). Whether an operand follows, to parse.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        !ctx.search ==> old(p)@.cut() || g::level(old(p)@.toks, old(p)@.pos) == at,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        r ==> final(p)@.live(),
        !ctx.search ==> final(p)@.level(old(p)@) && (final(p)@.cut() || {
            let next = g::operand_at(old(p)@.toks, old(p)@.pos, at as int);
            if r {
                &&& final(p)@.pos == next
                &&& final(p)@.errors == old(p)@.errors
                &&& g::on_any(old(p)@.toks, next, g::operands())
            } else {
                &&& final(p)@.errors.len() > old(p)@.errors.len()
                &&& !g::on_any(old(p)@.toks, next, g::operands())
            }
        }),
)]
fn chain_head(p: &mut Parser<'_>, ctx: Ctx, at: u8) -> bool {
    if at != AND || at_and(p) {
        p.bump();
    }
    if starts_operand(p, ctx) {
        return true;
    }
    fail(
        p,
        ctx,
        if at <= AND {
            EXPECTED_TERM
        } else {
            EXPECTED_OPERAND
        },
    );
    false
}

/// Whether the current token is a comparison operator, a negated word operator (`not in`)
/// included.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        r ==> p@.live(),
        p@.cut() || r == g::compares(p@.toks, p@.pos),
)]
fn comparison_operator(p: &Parser<'_>) -> bool {
    proof! { reveal(g::compares); }
    on_any(p, 0, COMPARISON_OPERATORS) || (on(p, 0, K::NOT_KW) && on_any(p, 1, WORD_OPERATORS))
}

/// What [`comparison_head`] leaves to parse of a comparison's right side.
#[verus_verify]
enum Rhs {
    /// A value, by `binary` at ADD.
    Operand,
    /// The subquery the parser is at (a hunt).
    Subquery,
    /// Nothing: a list, which is parsed, or an error, which is recorded.
    Done,
}

/// The operator of a comparison, after its `not`. Whether it takes a list.
#[verus_spec(r =>
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.level(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        final(p)@.cut() || {
            let (t, i) = (old(p)@.toks, old(p)@.pos);
            &&& i < t.len() ==> final(p)@.pos == i + 1
            &&& (final(p)@.errors.len() > old(p)@.errors.len()) == g::on(t, i, K::BAD_MODIFIER)
            &&& r == g::listed(t, i)
        },
)]
fn operator(p: &mut Parser<'_>) -> bool {
    if on(p, 0, K::BAD_MODIFIER) {
        p.error(BAD_MODIFIER);
    }
    let list = on_any(p, 0, LIST_OPERATORS);
    p.bump();
    list
}

/// The operator of a comparison, and its right side when that is a list: what is still to be
/// parsed.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        !ctx.search ==> old(p)@.cut() || g::level(old(p)@.toks, old(p)@.pos) == CMP,
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
        !(r is Done) ==> final(p)@.live(),
        r is Subquery ==> ctx.search,
        !ctx.search ==> final(p)@.level(old(p)@) && stands(
            final(p)@,
            old(p)@,
            g::comparison(old(p)@.toks, old(p)@.pos),
            if r is Operand {
                g::binary(final(p)@.toks, final(p)@.pos, g::ADD as int)
            } else {
                Some(final(p)@.pos)
            },
        ),
)]
fn comparison_head(p: &mut Parser<'_>, ctx: Ctx) -> Rhs {
    proof! { reveal(g::compares); }
    if on(p, 0, K::NOT_KW) {
        p.bump();
    }
    let subquery = ctx.search && on(p, 0, K::IN_KW);
    let list = operator(p);
    if list && on(p, 0, K::L_PAREN) {
        if subquery && pipeline::opens_subquery(p) {
            return Rhs::Subquery;
        }
        list_operand(p, ctx);
    } else if starts_operand(p, ctx) {
        return Rhs::Operand;
    } else {
        fail(p, ctx, EXPECTED_OPERAND);
    }
    Rhs::Done
}

/// `( literal { , literal } )`, the operand of a word operator.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::items(old(p)@.toks, old(p)@.pos + 1)),
)]
fn list_operand(p: &mut Parser<'_>, ctx: Ctx) {
    let m = p.start();
    p.bump();
    if on(p, 0, K::R_PAREN) {
        p.error(EMPTY_LIST);
    } else {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                p@.level(old(p)@),
            invariant_except_break
                stands(
                    p@,
                    old(p)@,
                    g::items(old(p)@.toks, old(p)@.pos + 1),
                    g::items(p@.toks, p@.pos),
                ),
            ensures
                stands(
                    p@,
                    old(p)@,
                    g::items(old(p)@.toks, old(p)@.pos + 1),
                    g::closed(p@.toks, p@.pos),
                ),
            decreases p@.left(),
        ))]
        loop {
            if on_any(p, 0, LITERALS) || (on(p, 0, K::MINUS) && on(p, 1, K::NUMBER)) {
                signed_literal(p);
            } else {
                let message = if !ctx.search && on(p, 0, K::PIPE) {
                    PIPE
                } else {
                    EXPECTED_LITERAL
                };
                p.err_until(message, K::set(&[K::COMMA, K::R_PAREN]));
            }
            if on(p, 0, K::COMMA) {
                p.bump();
            } else {
                break;
            }
        }
    }
    close_paren(p, ctx);
    m.complete(p, K::LIST.raw());
}

/// A literal of a list, which may carry a sign.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.cut() || old(p)@.pos + if g::on(old(p)@.toks, old(p)@.pos, K::MINUS) {
            1int
        } else {
            0
        } < old(p)@.toks.len(),
    ensures
        ready(*final(p)),
        final(p)@.reads(
            old(p)@,
            Some(old(p)@.pos + if g::on(old(p)@.toks, old(p)@.pos, K::MINUS) { 2int } else { 1 }),
        ),
)]
fn signed_literal(p: &mut Parser<'_>) {
    let m = p.start();
    if on(p, 0, K::MINUS) {
        p.bump();
    }
    p.bump();
    m.complete(p, K::LITERAL.raw());
}

/// `("!" | "not" | "-") prefix | primary`. Called only where an operand starts.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::prefix(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 4nat,
)]
fn prefix(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !(on_any(p, 0, PREFIXES) || (stack.ctx.search && on(p, 0, K::PLUS))) {
        return if stack.ctx.search {
            pipeline::primary(p, stack)
        } else {
            primary(p, stack)
        };
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if starts_operand(p, stack.ctx) {
        prefix(p, stack);
    } else {
        fail(p, stack.ctx, EXPECTED_OPERAND);
    }
    p.exit();
    Some(m.complete(p, K::PREFIX_EXPR.raw()))
}

/// A group, a field set, a call, `*`, a shortcut, a regex shorthand, a field or a literal.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        old(p)@.cut() || !g::on_any(old(p)@.toks, old(p)@.pos, g::prefixes()),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::prefix(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 3nat,
)]
fn primary(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let done = atom(p, stack);
    proof! {
        if !p@.cut() && !g::segment(p@.toks, p@.pos) {
            assert(g::links(p@.toks, p@.pos) == Some(p@.pos));
        }
    }
    if links(p) {
        postfix(p, stack, done)
    } else {
        done
    }
}

/// Whether a method or a path goes on from the operand before: a method from any (`'a,b'.split(',')`),
/// a path from a `)` or a `]` alone. `x != *.exe` stays a comparison with `*`, which has a check, and
/// then a name.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == (g::segment(p@.toks, p@.pos) && (g::bracketed(p@.toks, p@.pos)
            || g::calls(p@.toks, p@.pos))),
)]
fn links(p: &Parser<'_>) -> bool {
    segment(p) && (bracketed(p) || (on(p, 1, K::L_PAREN) && p.touches(0)))
}

/// Whether the token before is a `)` or a `]`.
#[verus_spec(r =>
    requires
        ready(*p),
    ensures
        p@.cut() || r == g::bracketed(p@.toks, p@.pos),
)]
fn bracketed(p: &Parser<'_>) -> bool {
    let before = p.previous().0;
    before == K::R_PAREN.raw().0 || before == K::R_BRACK.raw().0
}

/// An operand of [`primary`] without what follows it.
#[inline]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        old(p)@.cut() || !g::on_any(old(p)@.toks, old(p)@.pos, g::prefixes()),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 2nat,
)]
fn atom(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if on(p, 0, K::L_PAREN) {
        paren_expr(p, stack)
    } else if on(p, 0, K::IDENT) && on(p, 1, K::L_PAREN) && p.touches(0) {
        if is_field_set_name(p.nth_text(0)) {
            Some(field_set(p, stack.ctx))
        } else {
            call(p, stack)
        }
    } else {
        Some(simple(p, stack.ctx))
    }
}

/// An operand of [`primary`] that holds no expression.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        !ctx.search && !g::on_any(old(p)@.toks, old(p)@.pos, g::prefixes()) && !g::on(
            old(p)@.toks,
            old(p)@.pos,
            K::L_PAREN,
        ) && !g::calls(old(p)@.toks, old(p)@.pos) ==> final(p)@.reads(
            old(p)@,
            g::primary(old(p)@.toks, old(p)@.pos),
        ),
        final(p)@.follows(old(p)@),
        final(p)@.left() < old(p)@.left(),
)]
fn simple(p: &mut Parser<'_>, ctx: Ctx) -> CompletedMarker {
    if on(p, 0, K::IDENT) || on(p, 0, K::BACKTICK_NAME) {
        return field(p, ctx);
    }
    if on_any(p, 0, SINGLES) {
        let node = match kind(p, 0) {
            K::SHORTCUT => K::SHORTCUT_FIELD,
            K::REGEX_STRING => K::REGEX_SHORTHAND,
            K::STAR => K::ALL_FIELDS,
            _ => K::LITERAL,
        };
        return single(p, node);
    }
    let message = describe(p, ctx);
    bad_token(p, message)
}

/// A node of one token.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        old(p)@.live() ==> final(p)@.reads(old(p)@, Some(old(p)@.pos + 1)),
        final(p)@.follows(old(p)@),
        old(p)@.live() ==> final(p)@.left() < old(p)@.left(),
)]
fn single(p: &mut Parser<'_>, node: K) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, node.raw())
}

/// Whether `name` is `any` or `all`, in any case.
#[verus_spec(r => ensures r == (g::is(name@, "any"@) || g::is(name@, "all"@)))]
fn is_field_set_name(name: &str) -> bool {
    is(name, "any") || is(name, "all")
}

/// `( expr )`.
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos, K::L_PAREN),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        takes(final(p)@, old(p)@, old(stack).ctx.search, g::primary(old(p)@.toks, old(p)@.pos)),
    decreases old(p)@.left(), 1nat,
)]
fn paren_expr(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    proof! {
        assert(!g::operands().contains(K::R_PAREN.code()));
        assert(!g::prefixes().contains(K::L_PAREN.code()));
        let (t, next) = (p@.toks, p@.pos + 1);
        assert(g::expr_at(t, next) == if g::on_any(t, next, g::operands()) {
            g::expr(t, next)
        } else {
            None
        });
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if on(p, 0, K::R_PAREN) {
        p.error(EMPTY_GROUP);
    } else if starts_operand(p, stack.ctx) {
        expr(p, stack);
    } else {
        fail(p, stack.ctx, EXPECTED_EXPRESSION);
    }
    let node = if stack.ctx.search {
        pipeline::group_tail(p, stack)
    } else {
        K::PAREN_EXPR
    };
    close_paren(p, stack.ctx);
    p.exit();
    Some(m.complete(p, node.raw()))
}

/// The `)` of a group, a list or a call. Where it is not, the token there says which fault it is:
/// the end of the text is a missing `)`; anything else is a token that does not fit.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.reads(old(p)@, g::closed(old(p)@.toks, old(p)@.pos)),
)]
fn close_paren(p: &mut Parser<'_>, ctx: Ctx) {
    if p.eat(K::R_PAREN.raw()) {
        return;
    }
    if p.at_eof() {
        p.error(MISSING_PAREN);
    } else {
        fail(p, ctx, UNEXPECTED);
    }
}

/// `name accessors`: a field path, with its `[*]` accessors and the segments after them; a segment
/// before a `(` is a method, which [`postfix`] reads. In a hunt a key can be quoted
/// (`field."key"`), and a `$` can stand before the name.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.left() < old(p)@.left(),
        !ctx.search && !g::on(old(p)@.toks, old(p)@.pos, K::ERROR_TOKEN) ==> final(p)@.reads(
            old(p)@,
            g::accessors(old(p)@.toks, old(p)@.pos + 1),
        ),
)]
fn field(p: &mut Parser<'_>, ctx: Ctx) -> CompletedMarker {
    let m = p.start();
    if on(p, 0, K::ERROR_TOKEN) {
        p.bump_as(K::DOLLAR.raw());
    }
    let mut open = ctx.search && pipeline::ends_in_dot(p);
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.left() < old(p)@.left(),
            !ctx.search ==> !open,
            !ctx.search && !g::on(old(p)@.toks, old(p)@.pos, K::ERROR_TOKEN) ==> p@.level(old(p)@)
                && stands(
                p@,
                old(p)@,
                g::accessors(old(p)@.toks, old(p)@.pos + 1),
                g::accessors(p@.toks, p@.pos),
            ),
        ensures
            !ctx.search ==> p@.cut() || !g::on(p@.toks, p@.pos, K::L_BRACK),
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::L_BRACK) {
            accessor(p, ctx);
        } else if open && pipeline::at_quoted_key(p) {
            single(p, K::QUOTED_KEY);
        } else {
            break;
        }
        open = false;
        // `resources[*].name`: the next segment touches the bracket. `resources[*].len()` has a
        // method there ([`postfix`]).
        if segment(p) && !(on(p, 1, K::L_PAREN) && p.touches(0)) {
            open = ctx.search && pipeline::ends_in_dot(p);
            p.bump();
        }
    }
    m.complete(p, K::FIELD.raw())
}

/// `[ * ]`, `[ digits ]`, `[ string ]`.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
    ensures
        ready(*final(p)),
        final(p)@.left() < old(p)@.left(),
        final(p)@.reads(
            old(p)@,
            if g::on_any(old(p)@.toks, old(p)@.pos + 1, g::keys()) && g::on(
                old(p)@.toks,
                old(p)@.pos + 2,
                K::R_BRACK,
            ) {
                Some(old(p)@.pos + 3)
            } else {
                None
            },
        ),
)]
fn accessor(p: &mut Parser<'_>, ctx: Ctx) {
    let m = p.start();
    p.bump();
    if on_any(p, 0, KEYS) {
        p.bump();
    } else {
        let message = if !ctx.search && on(p, 0, K::PIPE) {
            PIPE
        } else {
            EXPECTED_ACCESSOR
        };
        p.err_until(message, K::set(&[K::R_BRACK]));
    }
    if !p.eat(K::R_BRACK.raw()) {
        if p.at_eof() {
            p.error(MISSING_BRACKET);
        } else {
            fail(p, ctx, UNEXPECTED);
        }
    }
    m.complete(p, K::ACCESSOR.raw());
}

/// `any(f, …)` and `all(f, …)`: bare field names; a string is the parser's to read and the
/// checks' to refuse.
#[verus_spec(
    requires
        ready(*old(p)),
        old(p)@.live(),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        takes(
            final(p)@,
            old(p)@,
            ctx.search,
            g::fields(old(p)@.toks, old(p)@.pos + 2),
        ),
)]
fn field_set(p: &mut Parser<'_>, ctx: Ctx) -> CompletedMarker {
    let m = p.start();
    let name = if is(p.nth_text(0), "any") {
        K::ANY_KW
    } else {
        K::ALL_KW
    };
    p.bump_as(name.raw());
    p.bump();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            p@.follows(old(p)@),
            p@.left() < old(p)@.left(),
            !ctx.search ==> p@.level(old(p)@),
        invariant_except_break
            !ctx.search ==> stands(
                p@,
                old(p)@,
                g::fields(old(p)@.toks, old(p)@.pos + 2),
                g::fields(p@.toks, p@.pos),
            ),
        ensures
            !ctx.search ==> stands(
                p@,
                old(p)@,
                g::fields(old(p)@.toks, old(p)@.pos + 2),
                g::closed(p@.toks, p@.pos),
            ),
        decreases p@.left(),
    ))]
    loop {
        if on(p, 0, K::IDENT) || on(p, 0, K::BACKTICK_NAME) {
            field(p, ctx);
        } else if on_any(p, 0, STRINGS) {
            single(p, K::LITERAL);
        } else {
            fail(p, ctx, EXPECTED_FIELD);
            break;
        }
        if on(p, 0, K::COMMA) {
            p.bump();
        } else {
            break;
        }
    }
    close_paren(p, ctx);
    m.complete(p, K::FIELD_SET.raw())
}

/// `name ( [ expr { , expr } ] )`, and the method calls chained after it (`s.substr(1).len()`).
#[verus_spec(r =>
    requires
        ready(*old(p)),
        old(p)@.live(),
        settled(old(stack).ctx),
        old(p)@.cut() || g::on(old(p)@.toks, old(p)@.pos + 1, K::L_PAREN),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        !old(stack).ctx.search && g::calls(old(p)@.toks, old(p)@.pos) ==> final(p)@.reads(
            old(p)@,
            g::call(old(p)@.toks, old(p)@.pos),
        ),
        final(p)@.follows(old(p)@),
        final(p)@.left() < old(p)@.left(),
    decreases old(p)@.left(), 1nat,
)]
fn call(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !Chain::call(p, stack) {
        return None;
    }
    proof! {
        assert(old(p).wf());
        g::lemma_more(p@.toks, old(p)@.pos + 2);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            0 <= old(p)@.depth,
            settled(stack.ctx),
            settled(old(stack).ctx),
            calling(*stack, *old(stack)),
            p@.follows(old(p)@),
            p@.left() < old(p)@.left(),
        invariant_except_break
            stack.chains@.last().sound(stack.ctx.search),
            !stack.ctx.search && g::calls(old(p)@.toks, old(p)@.pos) ==> stands(
                p@,
                old(p)@,
                g::call(old(p)@.toks, old(p)@.pos),
                stack.chains@.last().rest(p@.toks, p@.pos),
            ),
            !stack.ctx.search ==> p@.cut() || p@.depth == old(p)@.depth
                + stack.chains@.last().levels(),
        ensures
            stack.chains@.last().done is Some,
            !stack.ctx.search && g::calls(old(p)@.toks, old(p)@.pos) ==> stands(
                p@,
                old(p)@,
                g::call(old(p)@.toks, old(p)@.pos),
                Some(p@.pos),
            ),
            !stack.ctx.search ==> p@.level(old(p)@),
        decreases p@.left(),
    ))]
    while Chain::step(p, stack) {
        expr(p, stack);
    }
    Chain::finish(stack)
}

/// The methods and paths after an operand that is no plain name: `(a + b).len()`,
/// `resources[*].name.len()`, `array_get(resources, 0).name`. Each touches what it follows.
#[inline(never)]
#[verus_spec(r =>
    requires
        ready(*old(p)),
        settled(old(stack).ctx),
        !old(stack).ctx.search && done is None ==> old(p)@.cut(),
    ensures
        ready(*final(p)),
        !old(stack).ctx.search && r is None ==> final(p)@.cut(),
        kept(*final(stack), *old(stack)),
        final(p)@.follows(old(p)@),
        !old(stack).ctx.search ==> final(p)@.reads(
            old(p)@,
            g::links(old(p)@.toks, old(p)@.pos),
        ),
    decreases old(p)@.left(), 2nat,
)]
fn postfix(
    p: &mut Parser<'_>,
    stack: &mut Stack,
    done: Option<CompletedMarker>,
) -> Option<CompletedMarker> {
    let done = done?;
    Chain::postfix(stack, done);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            0 <= old(p)@.depth,
            settled(stack.ctx),
            settled(old(stack).ctx),
            calling(*stack, *old(stack)),
            p@.follows(old(p)@),
        invariant_except_break
            stack.chains@.last().open is None || p@.left() < old(p)@.left(),
            stack.chains@.last().sound(stack.ctx.search),
            !stack.ctx.search ==> stands(
                p@,
                old(p)@,
                g::links(old(p)@.toks, old(p)@.pos),
                stack.chains@.last().rest(p@.toks, p@.pos),
            ),
            !stack.ctx.search ==> p@.cut() || p@.depth == old(p)@.depth
                + stack.chains@.last().levels(),
        ensures
            stack.chains@.last().done is Some,
            !stack.ctx.search ==> stands(
                p@,
                old(p)@,
                g::links(old(p)@.toks, old(p)@.pos),
                Some(p@.pos),
            ),
            !stack.ctx.search ==> p@.level(old(p)@),
        decreases p@.left(),
    ))]
    while Chain::step(p, stack) {
        expr(p, stack);
    }
    Chain::finish(stack)
}

/// A call or an operand and the calls chained after it, between two of their arguments. It waits in
/// [`Stack::chains`], as a binary call waits in [`Stack::levels`], and [`Chain::step`] reads all that
/// stands between two arguments and has returned before the next one is parsed: a call costs the
/// machine's stack one small frame a level, wherever in a chain it stands (#4123: with a frame for
/// the chain and one for the arguments, `f(a).g(` nested a thousand times overflowed 1 MB in a
/// debug build on Windows).
#[verus_verify]
struct Chain {
    /// The node of the last finished call, or the operand.
    done: Option<CompletedMarker>,
    /// The call whose arguments are being parsed.
    open: Option<Arguments>,
    /// How many links have entered a level: each link of a chain is one, so that a chain past the
    /// limit is one error, not a deep tree.
    links: u32,
    /// Whether the chain follows any operand ([`postfix`]), where a link can be a path
    /// (`METHOD_CALL`), and not a call.
    postfix: bool,
}

/// A call whose `(` is read.
#[verus_verify]
struct Arguments {
    /// The call's node, and its list's.
    call: Marker,
    list: Marker,
    /// Whether no argument has been read.
    first: bool,
    /// The open clause of an aggregate's `where`.
    clause: Option<Marker>,
}

#[verus_verify]
impl Arguments {
    /// The arguments of the call `call`, at their `(`. In a hunt the words that end an argument are
    /// not those of the stage, which `pipeline::primary` puts back.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            settled(old(stack).ctx),
        ensures
            ready(*final(p)),
            kept(*final(stack), *old(stack)),
            r.first,
            r.clause is None,
            final(p)@.follows(old(p)@),
            final(p)@.steps(old(p)@),
    )]
    fn open(p: &mut Parser<'_>, stack: &mut Stack, call: Marker) -> Self {
        let list = p.start();
        p.bump();
        stack.ctx.stops = pipeline::argument_stops(stack.ctx);
        Self {
            call,
            list,
            first: true,
            clause: None,
        }
    }

    /// Whether an expression stands next in the arguments: the first, after a `,`, or, in a hunt,
    /// after the `where` that ends an aggregate's argument, whose clause is then open.
    #[inline(never)]
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            settled(ctx),
            !ctx.search ==> old(self).clause is None,
        ensures
            ready(*final(p)),
            !final(self).first,
            !ctx.search ==> final(self).clause is None,
            final(p)@.follows(old(p)@),
            r ==> final(p)@.live(),
            !ctx.search ==> final(p)@.level(old(p)@) && stands(
                final(p)@,
                old(p)@,
                old(self).rest(old(p)@.toks, old(p)@.pos),
                if r {
                    g::arguments(final(p)@.toks, final(p)@.pos)
                } else {
                    g::closed(final(p)@.toks, final(p)@.pos)
                },
            ),
            !ctx.search && r ==> final(p)@.cut() || g::on_any(
                final(p)@.toks,
                final(p)@.pos,
                g::operands(),
            ),
    )]
    fn next(&mut self, p: &mut Parser<'_>, ctx: Ctx) -> bool {
        if self.first {
            self.first = false;
            if on(p, 0, K::R_PAREN) {
                return false;
            }
        } else {
            if let Some(open) = self.clause.take() {
                open.complete(p, K::WHERE_CLAUSE.raw());
            } else if ctx.search {
                self.clause = pipeline::where_clause(p, ctx);
                if self.clause.is_some() {
                    return true;
                }
            }
            // Asked by kind, not `eat`: what a missing `)` says it expected is the `)`.
            if !on(p, 0, K::COMMA) {
                return false;
            }
            p.bump();
        }
        let found = starts_operand(p, ctx);
        if !found {
            fail(p, ctx, EXPECTED_ARGUMENT);
        }
        found
    }
}

#[verus_verify]
impl Chain {
    /// Opens the call the parser is at. Whether the limit has room for it.
    #[inline(never)]
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            old(p)@.live(),
            settled(old(stack).ctx),
        ensures
            ready(*final(p)),
            settled(final(stack).ctx),
            final(p)@.follows(old(p)@),
            final(p)@.left() < old(p)@.left(),
            !r ==> final(p)@.cut() && kept(*final(stack), *old(stack)),
            r ==> {
                &&& calling(*final(stack), *old(stack))
                &&& final(stack).chains@.last().sound(old(stack).ctx.search)
                &&& final(stack).chains@.last().open is Some
                &&& final(stack).chains@.last().open->0.first
                &&& !final(stack).chains@.last().postfix
                &&& final(stack).chains@.last().links == 0
                &&& final(p)@.cut() || {
                    &&& final(p)@.depth == old(p)@.depth + 1
                    &&& final(p)@.errors == old(p)@.errors
                    &&& final(p)@.pos == old(p)@.pos + 2 || old(p)@.pos + 1 >= old(p)@.toks.len()
                }
            },
    )]
    fn call(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        if !p.enter() {
            return false;
        }
        let call = p.start();
        p.bump();
        let open = Arguments::open(p, stack, call);
        stack.chains.push(Self {
            done: None,
            open: Some(open),
            links: 0,
            postfix: false,
        });
        proof! { assert(stack.chains@.drop_last() =~= old(stack).chains@); }
        true
    }

    /// Opens the chain of what follows the operand `done`.
    #[inline(never)]
    #[verus_spec(
        requires
            settled(old(stack).ctx),
        ensures
            calling(*final(stack), *old(stack)),
            settled(final(stack).ctx),
            final(stack).chains@.last().sound(old(stack).ctx.search),
            final(stack).chains@.last().open is None,
            final(stack).chains@.last().postfix,
            final(stack).chains@.last().links == 0,
    )]
    fn postfix(stack: &mut Stack, done: CompletedMarker) {
        stack.chains.push(Self {
            done: Some(done),
            open: None,
            links: 0,
            postfix: true,
        });
        proof! { assert(stack.chains@.drop_last() =~= old(stack).chains@); }
    }

    /// The node of the innermost chain, which is over.
    #[inline(never)]
    #[verus_spec(r =>
        ensures
            final(stack).levels == old(stack).levels,
            final(stack).ctx == old(stack).ctx,
            old(stack).chains@.len() > 0 ==> final(stack).chains@ == old(stack).chains@.drop_last()
                && r == old(stack).chains@.last().done,
    )]
    fn finish(stack: &mut Stack) -> Option<CompletedMarker> {
        match stack.chains.pop() {
            Some(chain) => chain.done,
            None => None,
        }
    }

    /// Reads the innermost chain up to its next argument, over the ends of calls and the links after
    /// them. Whether an expression stands next; where none does, the chain is over.
    #[inline(never)]
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            settled(old(stack).ctx),
            old(stack).chains@.len() > 0,
            old(stack).chains@.last().sound(old(stack).ctx.search),
            !old(stack).ctx.search ==> old(p)@.cut() || old(p)@.depth
                >= old(stack).chains@.last().levels(),
        ensures
            ready(*final(p)),
            settled(final(stack).ctx),
            final(p)@.follows(old(p)@),
            final(stack).levels@ == old(stack).levels@,
            same(final(stack).ctx, old(stack).ctx),
            final(stack).chains@.len() == old(stack).chains@.len(),
            final(stack).chains@.drop_last() == old(stack).chains@.drop_last(),
            old(stack).chains@.last().steps(
                old(p)@,
                final(stack).chains@.last(),
                final(p)@,
                r,
                old(stack).ctx.search,
            ),
    )]
    fn step(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        let Some(mut chain) = stack.chains.pop() else {
            return false;
        };
        let found = chain.advance(p, stack);
        stack.chains.push(chain);
        proof! { assert(stack.chains@.drop_last() =~= old(stack).chains@.drop_last()); }
        found
    }

    /// [`Chain::step`], on the chain itself.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            settled(old(stack).ctx),
            old(self).sound(old(stack).ctx.search),
            !old(stack).ctx.search ==> old(p)@.cut() || old(p)@.depth >= old(self).levels(),
        ensures
            ready(*final(p)),
            kept(*final(stack), *old(stack)),
            final(p)@.follows(old(p)@),
            old(self).steps(old(p)@, *final(self), final(p)@, r, old(stack).ctx.search),
    )]
    fn advance(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                ready(*p),
                settled(old(stack).ctx),
                kept(*stack, *old(stack)),
                p@.follows(old(p)@),
                self.sound(old(stack).ctx.search),
                self.postfix == old(self).postfix,
                old(self).open is None ==> self.open is None || p@.left() < old(p)@.left(),
                !stack.ctx.search ==> {
                    &&& stands(
                        p@,
                        old(p)@,
                        old(self).rest(old(p)@.toks, old(p)@.pos),
                        self.rest(p@.toks, p@.pos),
                    )
                    &&& p@.cut() || p@.depth - self.levels() == old(p)@.depth - old(self).levels()
                    &&& p@.cut() || p@.depth >= self.levels()
                },
            decreases p@.left(),
        ))]
        loop {
            if let Some(mut open) = self.open.take() {
                if open.next(p, stack.ctx) {
                    self.open = Some(open);
                    return true;
                }
                close_paren(p, stack.ctx);
                open.list.complete(p, K::ARG_LIST.raw());
                // The first call's level ends with it; a link's, with the chain.
                if self.links == 0 {
                    p.exit();
                }
                self.done = Some(open.call.complete(p, self.node().raw()));
            }
            if !self.link(p, stack) {
                leave(p, self.links);
                return false;
            }
        }
    }

    /// The node of a link.
    #[verus_verify]
    fn node(&self) -> K {
        if self.postfix {
            K::METHOD_CALL
        } else {
            K::CALL
        }
    }

    /// Opens the next link: `.name(`, or in a postfix chain a path too (`.name`), which is done at
    /// once. Each touches what it follows. Whether there was one, within the limit.
    #[verus_spec(r =>
        requires
            ready(*old(p)),
            settled(old(stack).ctx),
            old(self).sound(old(stack).ctx.search),
            old(self).open is None,
        ensures
            ready(*final(p)),
            kept(*final(stack), *old(stack)),
            final(self).sound(old(stack).ctx.search),
            final(self).postfix == old(self).postfix,
            final(p)@.follows(old(p)@),
            r ==> final(p)@.left() < old(p)@.left(),
            !r ==> final(self).links == old(self).links && final(self).open is None,
            !old(stack).ctx.search ==> {
                &&& stands(
                    final(p)@,
                    old(p)@,
                    old(self).goes_on(old(p)@.toks, Some(old(p)@.pos)),
                    if r {
                        final(self).rest(final(p)@.toks, final(p)@.pos)
                    } else {
                        Some(final(p)@.pos)
                    },
                )
                &&& final(p)@.cut() || if r {
                    &&& final(p)@.depth == old(p)@.depth + 1
                    &&& final(self).open is Some || old(self).postfix
                    &&& old(p)@.depth >= old(self).links ==> final(self).links == old(self).links
                        + 1
                } else {
                    final(p)@.depth == old(p)@.depth
                }
            },
    )]
    fn link(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        if !segment(p) {
            return false;
        }
        let method = on(p, 1, K::L_PAREN) && p.touches(0);
        proof! { g::lemma_more(p@.toks, p@.pos + 2); }
        if !(method || self.postfix) || !p.enter() {
            return false;
        }
        let Some(done) = self.done.take() else {
            return false;
        };
        self.links = self.links.saturating_add(1);
        let call = done.precede(p);
        // A full tree budget (`TREE_BUDGET`) takes the rest of the text here, a link's `(` with it.
        let method = method && !(self.postfix && p.at_eof());
        p.bump();
        if method {
            self.open = Some(Arguments::open(p, stack, call));
        } else {
            self.done = Some(call.complete(p, self.node().raw()));
        }
        true
    }
}

/// Leaves the levels that `links` links entered.
#[verus_spec(
    requires
        ready(*old(p)),
    ensures
        ready(*final(p)),
        final(p)@.follows(old(p)@),
        final(p)@.pos == old(p)@.pos,
        final(p)@.errors == old(p)@.errors,
        final(p)@.halted == old(p)@.halted,
        old(p)@.depth >= links ==> final(p)@.depth == old(p)@.depth - links,
)]
fn leave(p: &mut Parser<'_>, links: u32) {
    let mut left = links;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ready(*p),
            left <= links,
            p@.follows(old(p)@),
            p@.pos == old(p)@.pos,
            p@.errors == old(p)@.errors,
            p@.halted == old(p)@.halted,
            old(p)@.depth >= links ==> p@.depth == old(p)@.depth - (links - left),
        decreases left,
    ))]
    while left > 0 {
        p.exit();
        left -= 1;
    }
}

// The contract: what the code above is proved against, with `crate::grammar`. Ghost only, erased
// from a normal build.
verus! {

broadcast use {group_follows, crate::grammar::lemma_errors};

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

/// A rule body has no stage, so no word of one.
spec fn settled(ctx: Ctx) -> bool {
    !ctx.search ==> ctx.stops is Nothing && !ctx.computes
}

/// A rule leaves on the stack what it finds there.
spec fn kept(new: Stack, old: Stack) -> bool {
    &&& new.levels@ == old.levels@
    &&& new.chains@ == old.chains@
    &&& same(new.ctx, old.ctx)
}

/// The profile does not change; what stands around an expression only does in a
/// hunt, whose `pipeline::primary` puts it back.
spec fn same(new: Ctx, old: Ctx) -> bool {
    new.search == old.search && settled(new)
}

/// `new` is where the parser goes on after `old`, for a rule whose reading from
/// `old` is `goal`: it is `now` if no error was recorded, and an error says that
/// there is none.
spec fn stands(new: Cursor, old: Cursor, goal: Option<int>, now: Option<int>) -> bool {
    new.follows(old) && (new.cut() || if new.errors.len() == old.errors.len() {
        goal == now
    } else {
        goal is None
    })
}

/// `new` is what the parser is after reading a rule from `old`, which in a rule
/// body ends at `end`, and it has consumed a token.
spec fn takes(new: Cursor, old: Cursor, search: bool, end: Option<int>) -> bool {
    &&& new.follows(old)
    &&& new.left() < old.left()
    &&& !search ==> new.reads(old, end)
}

/// Two kinds with one number are one kind.
proof fn lemma_kinds()
    ensures
        forall|a: K, b: K| #[trigger] a.code() == #[trigger] b.code() ==> a == b,
{
}

// ---- The machine of `binary`
/// The levels a call of `binary` has put on the stack, which had `base`.
spec fn run(stack: Stack, base: int) -> Seq<Level> {
    stack.levels@.subrange(base, stack.levels@.len() as int)
}

/// The levels wait when the topmost and those below it do.
proof fn lemma_waits(run: Seq<Level>)
    requires
        run.len() > 0,
    ensures
        waits(run) == (waits(run.drop_last()) && waiting(run.last())),
{
    let below = run.drop_last();
    if waits(run) {
        assert forall|i: int| 0 <= i < below.len() implies waiting(#[trigger] below[i]) by {
            assert(waiting(run[i]));
        }
    }
    if waits(below) && waiting(run.last()) {
        assert forall|i: int| 0 <= i < run.len() implies waiting(#[trigger] run[i]) by {
            assert(i < below.len() ==> waiting(below[i]));
        }
    }
}

/// A step takes the topmost level, and puts one back or none.
proof fn lemma_run_ends(old: Stack, new: Stack, base: int)
    requires
        0 <= base < old.levels@.len(),
        ({
            ||| new.levels@ == old.levels@.drop_last()
            ||| new.levels@.len() == old.levels@.len() && new.levels@.drop_last()
                == old.levels@.drop_last()
        }),
    ensures
        new.levels@.take(base) == old.levels@.take(base),
        run(old, base).drop_last() == if new.levels@.len() < old.levels@.len() {
            run(new, base)
        } else {
            run(new, base).drop_last()
        },
        new.levels@.len() == old.levels@.len() ==> run(new, base).last() == new.levels@.last(),
{
    let waiting = old.levels@.drop_last();
    assert(old.levels@.take(base) =~= waiting.take(base));
    assert(new.levels@.take(base) =~= waiting.take(base));
    assert(run(old, base).drop_last() =~= waiting.subrange(base, waiting.len() as int));
    if new.levels@.len() == old.levels@.len() {
        assert(run(new, base).drop_last() =~= waiting.subrange(base, waiting.len() as int));
    }
}

/// What a call of `binary` leaves alone: all but its own levels.
spec fn held(new: Stack, old: Stack, base: int) -> bool {
    &&& base <= new.levels@.len()
    &&& new.levels@.take(base) == old.levels@.take(base)
    &&& new.chains@ == old.chains@
    &&& same(new.ctx, old.ctx)
}

/// A level waits for the operand of an operator it may read.
spec fn waiting(level: Level) -> bool {
    &&& g::OR <= level.min <= g::MUL + 1
    &&& match level.pending {
        Some(Pending::Chain(at, _)) => level.min <= at <= g::MUL && at != g::CMP,
        Some(Pending::Comparison(_)) => level.below == g::CMP,
        None => false,
    }
}

spec fn waits(run: Seq<Level>) -> bool {
    forall|i: int| 0 <= i < run.len() ==> waiting(#[trigger] run[i])
}

/// What holds of the levels, by what is next.
spec fn orderly(next: Next, run: Seq<Level>, at: Cursor) -> bool {
    match next {
        Next::Operators => {
            &&& run.len() > 0
            &&& waits(run.drop_last())
            &&& run.last().pending is None
            &&& g::OR <= run.last().min <= g::MUL + 1
            &&& g::OR <= run.last().below <= g::MUL + 1
        },
        Next::Return(_) => waits(run),
        Next::Call(min) => waits(run) && at.live() && g::OR <= min <= g::MUL + 1,
        Next::Subquery => waits(run),
    }
}

/// The tightest level that a waiting level still reads after its operand.
spec fn from(level: Level) -> int {
    match level.pending {
        Some(Pending::Chain(at, _)) => at as int,
        _ => level.below - 1,
    }
}

/// Where the waiting levels end, the topmost first, when an operand ends at `end`.
spec fn fin(t: Seq<Tok>, run: Seq<Level>, end: Option<int>) -> Option<int>
    decreases run.len(),
{
    match end {
        Some(e) => if run.len() == 0 {
            Some(e)
        } else {
            fin(t, run.drop_last(), g::climb(t, e, from(run.last()), run.last().min as int))
        },
        None => None,
    }
}

/// Where the call of `binary` ends, by what is next.
spec fn state(at: Cursor, next: Next, run: Seq<Level>) -> Option<int> {
    match next {
        Next::Call(min) => fin(at.toks, run, g::binary(at.toks, at.pos, min as int)),
        Next::Return(_) | Next::Operators => fin(at.toks, run, Some(at.pos)),
        Next::Subquery => None,
    }
}

/// How near the machine is to its next operand.
spec fn rank(next: Next) -> int {
    match next {
        Next::Call(_) => 0,
        Next::Operators => 1,
        Next::Return(_) => 2,
        Next::Subquery => 3,
    }
}

/// How loose the next operator must be.
spec fn looser(run: Seq<Level>) -> int {
    if run.len() > 0 {
        run.last().below as int
    } else {
        0
    }
}

/// A step after which `binary` is nearer its end.
spec fn less(new: Cursor, on: Stack, next: Next, old: Cursor, was: Stack, base: int) -> bool {
    ||| new.left() < old.left()
    ||| on.levels@.len() < was.levels@.len()
    ||| on.levels@.len() == was.levels@.len() && (rank(next) < 1 || next is Operators && looser(
        run(on, base),
    ) < looser(run(was, base)))
}

// ---- The chain of calls
/// While a chain of calls is read, it is one more on the stack.
spec fn calling(new: Stack, old: Stack) -> bool {
    &&& new.levels@ == old.levels@
    &&& new.chains@.len() == old.chains@.len() + 1
    &&& new.chains@.drop_last() == old.chains@
    &&& same(new.ctx, old.ctx)
}

impl Arguments {
    /// The rule that reads what is left of the arguments.
    spec fn rest(self, t: Seq<Tok>, i: int) -> Option<int> {
        if self.first {
            g::argument_list(t, i)
        } else {
            g::more(t, i)
        }
    }
}

impl Chain {
    /// What holds of a chain between two steps.
    spec fn sound(self, search: bool) -> bool {
        &&& self.open is Some || self.done is Some
        &&& !search && self.open is Some ==> self.open->0.clause is None
    }

    /// How many levels of nesting the chain is in.
    spec fn levels(self) -> int {
        self.links + if self.open is Some && self.links == 0 {
            1int
        } else {
            0
        }
    }

    /// The rule that reads what is left of the chain.
    spec fn rest(self, t: Seq<Tok>, i: int) -> Option<int> {
        match self.open {
            Some(open) => self.goes_on(t, open.rest(t, i)),
            None => self.goes_on(t, Some(i)),
        }
    }

    /// One [`Chain::step`], from `self` at `old` to `new` at `at`: an argument is
    /// next when it `found` one, else the chain is over.
    spec fn steps(self, old: Cursor, new: Self, at: Cursor, found: bool, search: bool) -> bool {
        &&& new.sound(search)
        &&& new.postfix == self.postfix
        &&& found && self.open is None ==> at.left() < old.left()
        &&& found ==> at.live() && new.open is Some && !new.open->0.first
        &&& !found ==> new.done is Some
        &&& !search ==> stands(
            at,
            old,
            self.rest(old.toks, old.pos),
            if found {
                self.goes_on(at.toks, g::arguments(at.toks, at.pos))
            } else {
                Some(at.pos)
            },
        )
        &&& !search ==> at.cut() || if found {
            &&& at.depth - new.levels() == old.depth - self.levels()
            &&& g::on_any(at.toks, at.pos, g::operands())
        } else {
            at.depth == old.depth - self.levels()
        }
    }

    /// Where a chain ends, whose call or link so far ends at `end`.
    spec fn goes_on(self, t: Seq<Tok>, end: Option<int>) -> Option<int> {
        match end {
            Some(e) => if self.postfix {
                g::links(t, e)
            } else {
                g::methods(t, e)
            },
            None => None,
        }
    }
}

} // verus!
