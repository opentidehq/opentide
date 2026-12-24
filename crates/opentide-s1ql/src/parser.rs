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
//! Verus: out of scope (rule 5): grammar productions of the vendor's language

mod pipeline;

use std::ops::ControlFlow;

use crate::lexer;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{CompletedMarker, Grammar, Marker, Parse, Parser, TokenSet, build};

/// Nesting deeper than this is one error: the floor every new language keeps
/// (`deep_queries`' `NESTING_CEILING`).
pub(crate) const MAX_DEPTH: u32 = 1_000;

pub(crate) const UNEXPECTED: &str = "unexpected";
pub(crate) const PIPE: &str = "a rule body is one filter expression: `|` starts a PowerQuery pipeline, which a rule does not take";
pub(crate) const LAMBDA: &str = "a lambda (`->`) is not part of a rule body";
pub(crate) const UNTERMINATED: &str = "the string is never closed: a backslash escapes the character after it, so a string that ends in one backslash escapes its own closing quote";
pub(crate) const UNTERMINATED_TRIPLE: &str = "the triple-quoted string is never closed: it ends at the next three quotes of the same kind, and has no escapes";
pub(crate) const UNTERMINATED_RAW: &str = "the raw string is never closed: it has no escapes, so it ends at the next quote of the same kind";
pub(crate) const UNTERMINATED_REGEX: &str =
    "the regex shorthand `$\"…\"` is never closed: it ends at the next `\"`";
pub(crate) const STRAY_BACKSLASH: &str =
    "a `\\` escapes the character after it, and this one has none";
pub(crate) const BAD_CHARACTER: &str = "a character no S1QL token holds";
pub(crate) const STRAY_DOLLAR: &str = "a `$` stands only before the quote of a regex shorthand, `$\"…\"`, or in a hunt before a field name, with no space";
pub(crate) const BAD_NUMBER: &str = "a word that starts with a digit must be a number: digits, `_` separators, an optional fraction";
pub(crate) const BAD_MODIFIER: &str = "this operator does not take that modifier: `contains` takes `:matchcase` and `:anycase`; `matches`, `starts_with` and `ends_with` take `:matchcase`; `in` takes `:anycase`";
pub(crate) const MISSING_PAREN: &str = "missing `)`";
pub(crate) const MISSING_BRACKET: &str = "missing `]`";
pub(crate) const EMPTY_GROUP: &str = "an empty group: put an expression between the parentheses";
pub(crate) const EMPTY_LIST: &str = "an empty list: a list holds one literal or more";
pub(crate) const EXPECTED_EXPRESSION: &str = "expected an expression";
pub(crate) const EXPECTED_TERM: &str = "expected a term after the operator";
pub(crate) const EXPECTED_OPERAND: &str = "expected a value after the operator";
pub(crate) const EXPECTED_LITERAL: &str =
    "a list holds literals only: strings, numbers, `true` and `false`";
pub(crate) const EXPECTED_FIELD: &str = "expected a field name";
pub(crate) const EXPECTED_ARGUMENT: &str = "expected an argument";
pub(crate) const EXPECTED_ACCESSOR: &str = "expected `*`, a number or a string between `[` and `]`";
pub(crate) const EXPECTED_COLON: &str = "expected ` : ` (with spaces around it) in the ternary";

pub(crate) const PIPE_IN_GROUP: &str =
    "a pipeline in parentheses stands only after `in` and in a branch of `join` or `union`";
pub(crate) const NO_PIPE: &str = "a subquery is a query with a pipe that ends in the column to match: `field in (filter | group 1 by field)`";
pub(crate) const STRAY_ARROW: &str = "a lambda is written `func(x) -> expression`";

/// The toolkit's kinds for S1QL.
pub(crate) const GRAMMAR: Grammar = Grammar {
    eof: K::EOF.raw(),
    error: K::ERROR.raw(),
    trivia: K::set(&[K::WHITESPACE, K::COMMENT]),
    max_depth: MAX_DEPTH,
};

/// The tokens a term can start with, after an operand has ended: `-` is then a subtraction and
/// `*` a multiplication, so neither starts a new term (the grammar's note on `-` and `*`).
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
const OPERAND_START: TokenSet = TERM_START.union(K::set(&[K::MINUS, K::STAR]));

/// The comparison operators that are symbols.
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
const LITERALS: TokenSet = K::set(&[
    K::STRING,
    K::RAW_STRING,
    K::TRIPLE_STRING,
    K::NUMBER,
    K::TRUE_KW,
    K::FALSE_KW,
]);

/// Where an expression stands: the profile, and the words of the stage around it.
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

impl Ctx {
    /// The initial expression of a pipeline, or of a rule body.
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
    let input = lexer::input(source, GRAMMAR);
    let mut p = Parser::new(&input);
    let root = p.start();
    let mut stack = Stack::new(search);
    let ctx = stack.ctx;
    query(&mut p, &mut stack);
    // What no term takes (`)`, `,`, a stray operator, a rule body's `|`): an error, and the terms
    // after it parse again for the highlight. Only the first error is reported.
    while !p.at_eof() {
        unexpected(&mut p, ctx);
        query(&mut p, &mut stack);
    }
    root.complete(&mut p, K::QUERY.raw());
    let parse = build(&input, p.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse)
}

/// `[ expr ] { stage }`; a rule body has no stage. The caller opens the node, and closes it.
/// Whether there was a stage.
fn query(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
    if starts_operand(p, stack.ctx) {
        expr(p, stack);
    }
    stack.ctx.search && pipeline::stages(p, stack)
}

// ---- Helpers -------------------------------------------------------------------------------

fn kind(p: &Parser<'_>, n: usize) -> K {
    K::from_raw(p.nth(n))
}

/// Whether the `n`th significant token ends where the one after it starts.
fn touches(p: &Parser<'_>, n: usize) -> bool {
    match (p.nth_range(n), p.nth_range(n + 1)) {
        (Some(a), Some(b)) => a.end() == b.start(),
        _ => false,
    }
}

/// Whether the current token touches the token consumed before it.
fn touches_previous(p: &Parser<'_>) -> bool {
    let Some(here) = p.nth_range(0) else {
        return false;
    };
    let at = usize::from(here.start());
    // A byte-order mark is whitespace only at the start of the text (the lexer's rule).
    let bom = at == '\u{feff}'.len_utf8() && p.source().starts_with('\u{feff}');
    at > 0
        && !bom
        && !matches!(
            p.source().as_bytes().get(at - 1),
            Some(b' ' | b'\t' | b'\r' | b'\n')
        )
}

/// Whether an operand can start at the current token: a term, `-` or `*`; in a hunt, a `+` and an
/// operator word that is a name ([`word_name`]) too.
fn starts_operand(p: &Parser<'_>, ctx: Ctx) -> bool {
    OPERAND_START.contains(p.nth(0)) || (ctx.search && (kind(p, 0) == K::PLUS || word_name(p)))
}

/// Whether the operator word an operand would start at (`contains`, `matches`, …) is a name: a
/// column of a hunt can be called so (`let matches = …`), and what follows it is no value.
fn word_name(p: &Parser<'_>) -> bool {
    kind(p, 0).is_word_operator()
        && !p.current_text().contains(':')
        && !pipeline::starts_value(p, 1)
}

/// Whether a new term can start at the current token, after an operand has ended.
fn starts_term(p: &Parser<'_>) -> bool {
    TERM_START.contains(p.nth(0))
}

fn at_and(p: &Parser<'_>) -> bool {
    matches!(kind(p, 0), K::AND_KW | K::AMP_AMP)
}

/// Records `message` without consuming; at a pipe of a rule body the error is the pipe's, and the
/// rest of the text goes into one error node.
fn fail(p: &mut Parser<'_>, ctx: Ctx, message: &'static str) {
    if kind(p, 0) == K::PIPE && !ctx.search {
        p.err_until(PIPE, TokenSet::EMPTY);
    } else {
        p.error(message);
    }
}

/// The message of an error the lexer or a stray token stands for.
fn describe(p: &Parser<'_>, ctx: Ctx) -> &'static str {
    match kind(p, 0) {
        K::ARROW if ctx.search => STRAY_ARROW,
        K::ARROW => LAMBDA,
        K::BAD_NUMBER => BAD_NUMBER,
        K::BAD_MODIFIER => BAD_MODIFIER,
        K::ERROR_TOKEN if opens(p, "\"\"\"") => UNTERMINATED_TRIPLE,
        K::ERROR_TOKEN if p.current_text().starts_with(['\'', '"']) => UNTERMINATED,
        K::ERROR_TOKEN if p.current_text().starts_with(['r', 'R']) => UNTERMINATED_RAW,
        K::ERROR_TOKEN if opens(p, "$\"") => UNTERMINATED_REGEX,
        K::ERROR_TOKEN if p.current_text() == "$" => STRAY_DOLLAR,
        K::ERROR_TOKEN if p.current_text() == "\\" => STRAY_BACKSLASH,
        K::ERROR_TOKEN => BAD_CHARACTER,
        // A `|` never gets here: a rule body's is `unexpected`'s own, a hunt's stages take theirs.
        _ => UNEXPECTED,
    }
}

/// Whether the error token the parser is at begins `opener` in the text: the lexer cuts the
/// opener of a `"""` or a `$"` that is never closed into single characters.
fn opens(p: &Parser<'_>, opener: &str) -> bool {
    p.current_range().is_some_and(|range| {
        p.source()
            .get(usize::from(range.start())..)
            .is_some_and(|rest| rest.starts_with(opener))
    })
}

/// A token no term, operator or closer takes: one error, the token in an error node (a rule body's
/// pipe takes the rest of the text with it).
fn unexpected(p: &mut Parser<'_>, ctx: Ctx) {
    if kind(p, 0) == K::PIPE && !ctx.search {
        p.err_until(PIPE, TokenSet::EMPTY);
    } else {
        let message = describe(p, ctx);
        p.err_and_bump(message);
    }
}

/// A token that starts an operand and is none: an error node of that one token.
fn bad_token(p: &mut Parser<'_>, ctx: Ctx) -> Option<CompletedMarker> {
    let message = describe(p, ctx);
    let m = p.start();
    p.error(message);
    p.bump();
    Some(m.complete(p, K::ERROR.raw()))
}

// ---- Expressions ---------------------------------------------------------------------------

/// The binary levels, loosest first. A level's run is one flat node, so a 20,000-term chain is
/// not 20,000 levels deep; comparisons do not chain.
const OR: u8 = 1;
const AND: u8 = 2;
const CMP: u8 = 3;
const ADD: u8 = 4;
const MUL: u8 = 5;

/// `binary(OR) [ "?" expr ":" expr ]`.
fn expr(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    let cond = binary(p, stack, OR)?;
    if kind(p, 0) != K::QUESTION {
        return Some(cond);
    }
    Some(ternary(p, stack, cond))
}

/// `? expr : expr` after the condition `cond`. Out of line, so that `expr`, on the machine's
/// stack at every level of nesting, keeps a small frame (#4123: a debug build on Windows
/// overflowed a 1 MB stack at the nesting floor).
#[inline(never)]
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
    if kind(p, 0) == K::COLON {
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
fn level(p: &Parser<'_>, ctx: Ctx) -> u8 {
    match kind(p, 0) {
        K::OR_KW | K::PIPE_PIPE => OR,
        K::AND_KW | K::AMP_AMP => AND,
        K::PLUS | K::MINUS => ADD,
        K::STAR if starts_search(p) => AND,
        K::STAR | K::SLASH | K::PERCENT => MUL,
        _ if comparison_operator(p) => CMP,
        _ if starts_term(p) && !ctx.stops.holds(p) => AND,
        _ => 0,
    }
}

/// A binary call that is waiting: its left side so far, and what it is waiting for.
struct Level {
    min: u8,
    /// Whether this call has parsed its (one) comparison.
    compared: bool,
    lhs: CompletedMarker,
    pending: Option<Pending>,
}

/// The operand a [`Level`] has asked for, and the node it is in.
enum Pending {
    /// The right side of a comparison.
    Comparison(Marker),
    /// The operand of a chain of operators of level `at`.
    Chain(u8, Marker),
}

/// What the loop of [`binary`] does next.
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
struct Stack {
    levels: Vec<Level>,
    /// The calls whose arguments are being parsed, innermost last.
    chains: Vec<Chain>,
    /// Where the expression being parsed stands: a rule that changes it puts it back.
    ctx: Ctx,
}

impl Stack {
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
fn starts_search(p: &Parser<'_>) -> bool {
    match kind(p, 1) {
        K::CONTAINS_KW | K::MATCHES_KW => true,
        K::BAD_MODIFIER => {
            let word = p.nth_text(1);
            let word = word.split(':').next().unwrap_or(word);
            word.eq_ignore_ascii_case("contains") || word.eq_ignore_ascii_case("matches")
        }
        _ => false,
    }
}

/// An operand and the operators of level `min` and above after it, as one tree.
///
/// This is one loop with its calls on `stack` (above where it found it): the recursion the
/// grammar of the binary levels would be does not touch the machine's stack.
fn binary(p: &mut Parser<'_>, stack: &mut Stack, min: u8) -> Option<CompletedMarker> {
    let base = stack.levels.len();
    let mut next = Next::Call(min);
    // Only the call of an operand recurses, and this frame is the one that waits: everything else
    // is `advance`, which has returned before the operand is parsed (a frame of a group is a few
    // hundred bytes, on a debug build's 1 MB).
    loop {
        next = if let Next::Subquery = next {
            Next::Return(pipeline::subquery(p, stack))
        } else if let Next::Call(min) = next {
            match prefix(p, stack) {
                Some(lhs) => {
                    stack.levels.push(Level {
                        min,
                        compared: false,
                        lhs,
                        pending: None,
                    });
                    Next::Operators
                }
                None => Next::Return(None),
            }
        } else {
            match advance(p, stack, base, next) {
                ControlFlow::Continue(next) => next,
                ControlFlow::Break(done) => return done,
            }
        };
    }
}

/// One step of [`binary`] that is not an operand's parse: the finished call's value delivered to
/// the one waiting for it, or the operator after the top call's left side.
fn advance(
    p: &mut Parser<'_>,
    stack: &mut Stack,
    base: usize,
    next: Next,
) -> ControlFlow<Option<CompletedMarker>, Next> {
    let live = stack.levels.len() > base;
    let ctx = stack.ctx;
    let top = stack.levels.last_mut().filter(|_| live);
    match next {
        Next::Call(_) | Next::Subquery => ControlFlow::Continue(next),
        Next::Return(value) => {
            let Some(top) = top else {
                return ControlFlow::Break(value);
            };
            match top.pending.take() {
                Some(Pending::Comparison(m)) => {
                    top.lhs = m.complete(p, K::COMPARISON.raw());
                }
                Some(Pending::Chain(at, m)) => {
                    if level(p, ctx) == at && chain_head(p, ctx, at) {
                        top.pending = Some(Pending::Chain(at, m));
                        return ControlFlow::Continue(Next::Call(at + 1));
                    }
                    top.lhs = m.complete(p, chain_node(at).raw());
                }
                None => {}
            }
            ControlFlow::Continue(Next::Operators)
        }
        Next::Operators => {
            let Some(top) = top else {
                return ControlFlow::Break(None);
            };
            let at = level(p, ctx);
            if at == 0 || at < top.min || (at == CMP && top.compared) {
                let done = stack.levels.pop().map(|level| level.lhs);
                ControlFlow::Continue(Next::Return(done))
            } else if at == CMP {
                top.compared = true;
                let m = top.lhs.precede(p);
                match comparison_head(p, ctx) {
                    Rhs::Operand => {
                        top.pending = Some(Pending::Comparison(m));
                        ControlFlow::Continue(Next::Call(ADD))
                    }
                    Rhs::Subquery => {
                        if top.lhs.kind() != K::FIELD.raw() {
                            p.error(pipeline::SUBQUERY_FIELD);
                        }
                        top.pending = Some(Pending::Comparison(m));
                        ControlFlow::Continue(Next::Subquery)
                    }
                    Rhs::Done => {
                        top.lhs = m.complete(p, K::COMPARISON.raw());
                        ControlFlow::Continue(Next::Operators)
                    }
                }
            } else {
                let m = top.lhs.precede(p);
                if chain_head(p, ctx, at) {
                    top.pending = Some(Pending::Chain(at, m));
                    ControlFlow::Continue(Next::Call(at + 1))
                } else {
                    top.lhs = m.complete(p, chain_node(at).raw());
                    ControlFlow::Continue(Next::Operators)
                }
            }
        }
    }
}

/// The node of a chain of level `at`.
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
fn chain_head(p: &mut Parser<'_>, ctx: Ctx, at: u8) -> bool {
    if at != AND || at_and(p) {
        p.bump();
        if !starts_operand(p, ctx) {
            fail(
                p,
                ctx,
                if at <= AND {
                    EXPECTED_TERM
                } else {
                    EXPECTED_OPERAND
                },
            );
            return false;
        }
    }
    true
}

/// Whether the current token is a comparison operator, a negated word operator (`not in`)
/// included.
fn comparison_operator(p: &Parser<'_>) -> bool {
    let k = kind(p, 0);
    SYMBOL_OPERATORS.contains(k.raw())
        || k.is_word_operator()
        || matches!(k, K::LEGACY_OPERATOR | K::BAD_MODIFIER)
        || (k == K::NOT_KW && kind(p, 1).is_word_operator())
}

/// What [`comparison_head`] leaves to parse of a comparison's right side.
enum Rhs {
    /// A value, by `binary` at ADD.
    Operand,
    /// The subquery the parser is at (a hunt).
    Subquery,
    /// Nothing: a list, which is parsed, or an error, which is recorded.
    Done,
}

/// The operator of a comparison, and its right side when that is a list: what is still to be
/// parsed.
fn comparison_head(p: &mut Parser<'_>, ctx: Ctx) -> Rhs {
    if kind(p, 0) == K::NOT_KW {
        p.bump();
    }
    let operator = kind(p, 0);
    if operator == K::BAD_MODIFIER {
        p.error(BAD_MODIFIER);
    }
    p.bump();
    let list = operator.is_word_operator() || operator == K::LEGACY_OPERATOR;
    if list && kind(p, 0) == K::L_PAREN {
        if ctx.search && operator == K::IN_KW && pipeline::opens_subquery(p) {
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
fn list_operand(p: &mut Parser<'_>, ctx: Ctx) {
    let m = p.start();
    p.bump();
    if kind(p, 0) == K::R_PAREN {
        p.error(EMPTY_LIST);
    } else {
        loop {
            if LITERALS.contains(p.nth(0)) || (kind(p, 0) == K::MINUS && kind(p, 1) == K::NUMBER) {
                signed_literal(p);
            } else {
                p.err_until(
                    if kind(p, 0) == K::PIPE && !ctx.search {
                        PIPE
                    } else {
                        EXPECTED_LITERAL
                    },
                    K::set(&[K::COMMA, K::R_PAREN]),
                );
            }
            if kind(p, 0) == K::COMMA {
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
fn signed_literal(p: &mut Parser<'_>) {
    let m = p.start();
    if kind(p, 0) == K::MINUS {
        p.bump();
    }
    p.bump();
    m.complete(p, K::LITERAL.raw());
}

/// `("!" | "not" | "-") prefix | primary`. Called only where an operand starts.
fn prefix(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !(matches!(kind(p, 0), K::BANG | K::NOT_KW | K::MINUS)
        || (kind(p, 0) == K::PLUS && stack.ctx.search))
    {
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
fn primary(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    match kind(p, 0) {
        K::L_PAREN => paren_expr(p, stack),
        K::IDENT if touches(p, 0) && kind(p, 1) == K::L_PAREN => {
            if is_field_set_name(p.current_text()) {
                field_set(p, stack.ctx)
            } else {
                call(p, stack)
            }
        }
        _ => simple(p, stack.ctx),
    }
}

/// An operand of [`primary`] that holds no expression.
fn simple(p: &mut Parser<'_>, ctx: Ctx) -> Option<CompletedMarker> {
    match kind(p, 0) {
        K::IDENT | K::BACKTICK_NAME => Some(field(p, ctx)),
        K::SHORTCUT => Some(single(p, K::SHORTCUT_FIELD)),
        K::REGEX_STRING => Some(single(p, K::REGEX_SHORTHAND)),
        K::STAR => Some(single(p, K::ALL_FIELDS)),
        K::STRING
        | K::RAW_STRING
        | K::TRIPLE_STRING
        | K::NUMBER
        | K::TRUE_KW
        | K::FALSE_KW
        | K::NULL_KW => Some(single(p, K::LITERAL)),
        K::BAD_NUMBER | K::ERROR_TOKEN => bad_token(p, ctx),
        _ => {
            fail(p, ctx, EXPECTED_OPERAND);
            None
        }
    }
}

/// A node of one token.
fn single(p: &mut Parser<'_>, node: K) -> CompletedMarker {
    let m = p.start();
    p.bump();
    m.complete(p, node.raw())
}

/// Whether `name` is `any` or `all`, in any case.
fn is_field_set_name(name: &str) -> bool {
    name.eq_ignore_ascii_case("any") || name.eq_ignore_ascii_case("all")
}

/// `( expr )`.
fn paren_expr(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if kind(p, 0) == K::R_PAREN {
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

/// `name accessors`: a field path, with its `[*]` accessors and the segments after them. In a hunt
/// a key can be quoted (`field."key"`), a `$` can stand before the name, and a segment before a
/// `(` is a method ([`pipeline::primary`] reads it).
fn field(p: &mut Parser<'_>, ctx: Ctx) -> CompletedMarker {
    let m = p.start();
    if kind(p, 0) == K::ERROR_TOKEN {
        p.bump_as(K::DOLLAR.raw());
    }
    let mut dotted = ctx.search && p.current_text().ends_with('.');
    p.bump();
    loop {
        if kind(p, 0) == K::L_BRACK {
            accessor(p, ctx);
        } else if pipeline::at_quoted_key(p, dotted) {
            single(p, K::QUOTED_KEY);
        } else {
            break;
        }
        dotted = false;
        // `resources[*].name`: the next segment touches the bracket.
        if kind(p, 0) == K::IDENT
            && p.current_text().starts_with('.')
            && touches_previous(p)
            && !(ctx.search && kind(p, 1) == K::L_PAREN && touches(p, 0))
        {
            dotted = ctx.search && p.current_text().ends_with('.');
            p.bump();
        }
    }
    m.complete(p, K::FIELD.raw())
}

/// `[ * ]`, `[ digits ]`, `[ string ]`.
fn accessor(p: &mut Parser<'_>, ctx: Ctx) {
    let m = p.start();
    p.bump();
    if matches!(
        kind(p, 0),
        K::STAR | K::NUMBER | K::STRING | K::RAW_STRING | K::TRIPLE_STRING
    ) {
        p.bump();
    } else {
        p.err_until(
            if kind(p, 0) == K::PIPE && !ctx.search {
                PIPE
            } else {
                EXPECTED_ACCESSOR
            },
            K::set(&[K::R_BRACK]),
        );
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
fn field_set(p: &mut Parser<'_>, ctx: Ctx) -> Option<CompletedMarker> {
    let m = p.start();
    let name = if p.current_text().eq_ignore_ascii_case("any") {
        K::ANY_KW
    } else {
        K::ALL_KW
    };
    p.bump_as(name.raw());
    p.bump();
    loop {
        match kind(p, 0) {
            K::IDENT | K::BACKTICK_NAME => {
                field(p, ctx);
            }
            K::STRING | K::RAW_STRING | K::TRIPLE_STRING => {
                single(p, K::LITERAL);
            }
            _ => {
                fail(p, ctx, EXPECTED_FIELD);
                break;
            }
        }
        if kind(p, 0) == K::COMMA {
            p.bump();
        } else {
            break;
        }
    }
    close_paren(p, ctx);
    Some(m.complete(p, K::FIELD_SET.raw()))
}

/// `name ( [ expr { , expr } ] )`, and the method calls chained after it (`s.substr(1).len()`).
fn call(p: &mut Parser<'_>, stack: &mut Stack) -> Option<CompletedMarker> {
    if !Chain::call(p, stack) {
        return None;
    }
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
struct Chain {
    /// The node of the last finished call, or the operand.
    done: Option<CompletedMarker>,
    /// The call whose arguments are being parsed.
    open: Option<Arguments>,
    /// How many links have entered a level: each link of a chain is one, so that a chain past the
    /// limit is one error, not a deep tree.
    links: u32,
    /// Whether the chain follows any operand of a hunt, where a link can be a path
    /// (`METHOD_CALL`), and not a call.
    postfix: bool,
}

/// A call whose `(` is read.
struct Arguments {
    /// The call's node, and its list's.
    call: Marker,
    list: Marker,
    /// Whether no argument has been read.
    first: bool,
    /// The open clause of an aggregate's `where`.
    clause: Option<Marker>,
}

impl Arguments {
    /// The arguments of the call `call`, at their `(`. In a hunt the words that end an argument are
    /// not those of the stage, which `pipeline::primary` puts back.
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
}

impl Chain {
    /// Opens the call the parser is at. Whether the limit has room for it.
    #[inline(never)]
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
        true
    }

    /// Opens the chain of what follows the operand `done` of a hunt.
    #[inline(never)]
    fn postfix(stack: &mut Stack, done: CompletedMarker) {
        stack.chains.push(Self {
            done: Some(done),
            open: None,
            links: 0,
            postfix: true,
        });
    }

    /// The node of the innermost chain, which is over.
    #[inline(never)]
    fn finish(stack: &mut Stack) -> Option<CompletedMarker> {
        stack.chains.pop().and_then(|chain| chain.done)
    }

    /// Reads the innermost chain up to its next argument, over the ends of calls and the links after
    /// them. Whether an expression stands next; where none does, the chain is over.
    #[inline(never)]
    fn step(p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        let Some(mut chain) = stack.chains.pop() else {
            return false;
        };
        let found = chain.advance(p, stack);
        stack.chains.push(chain);
        found
    }

    /// [`Chain::step`], on the chain itself.
    fn advance(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        loop {
            if let Some(open) = &mut self.open
                && next_argument(p, stack, &mut open.first, &mut open.clause)
            {
                return true;
            }
            if let Some(open) = self.open.take() {
                close_paren(p, stack.ctx);
                open.list.complete(p, K::ARG_LIST.raw());
                // The first call's level ends with it; a link's, with the chain.
                if self.links == 0 {
                    p.exit();
                }
                self.done = Some(open.call.complete(p, self.node().raw()));
            }
            if !self.link(p, stack) {
                for _ in 0..self.links {
                    p.exit();
                }
                return false;
            }
        }
    }

    /// The node of a link.
    fn node(&self) -> K {
        if self.postfix {
            K::METHOD_CALL
        } else {
            K::CALL
        }
    }

    /// Opens the next link: `.name(`, or in a postfix chain a path too (`.name`), which is done at
    /// once. Each touches what it follows. Whether there was one, within the limit.
    fn link(&mut self, p: &mut Parser<'_>, stack: &mut Stack) -> bool {
        let Some(done) = self.done.take_if(|_| {
            kind(p, 0) == K::IDENT && p.current_text().starts_with('.') && touches_previous(p)
        }) else {
            return false;
        };
        let method = kind(p, 1) == K::L_PAREN && touches(p, 0);
        if !(method || self.postfix) || !p.enter() {
            self.done = Some(done);
            return false;
        }
        self.links += 1;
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

/// Whether an expression stands next in a call's arguments: the `first`, after a `,`, or, in a
/// hunt, after the `where` that ends an aggregate's argument, whose clause is open in `clause`.
#[inline(never)]
fn next_argument(
    p: &mut Parser<'_>,
    stack: &mut Stack,
    first: &mut bool,
    clause: &mut Option<Marker>,
) -> bool {
    if std::mem::take(first) {
        if kind(p, 0) == K::R_PAREN {
            return false;
        }
    } else {
        if let Some(open) = clause.take() {
            open.complete(p, K::WHERE_CLAUSE.raw());
        } else {
            *clause = pipeline::where_clause(p, stack.ctx);
            if clause.is_some() {
                return true;
            }
        }
        // Asked by kind, not `eat`: what a missing `)` says it expected is the `)`.
        if kind(p, 0) != K::COMMA {
            return false;
        }
        p.bump();
    }
    let found = starts_operand(p, stack.ctx);
    if !found {
        fail(p, stack.ctx, EXPECTED_ARGUMENT);
    }
    found
}
