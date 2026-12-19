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

use crate::lexer;
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use opentide_parse::{CompletedMarker, Grammar, Parse, Parser, TokenSet, build};

/// Nesting deeper than this is one error: the floor every new language keeps
/// (`deep_queries`' `NESTING_CEILING`).
pub(crate) const MAX_DEPTH: u32 = 1_000;

pub(crate) const UNEXPECTED: &str = "unexpected";
pub(crate) const PIPE: &str = "a rule body is one filter expression: `|` starts a PowerQuery pipeline, which a rule does not take";
pub(crate) const LAMBDA: &str = "a lambda (`->`) is not part of a rule body";
pub(crate) const UNTERMINATED: &str = "the string is never closed: a backslash escapes the character after it, so a string that ends in one backslash escapes its own closing quote";
pub(crate) const BAD_CHARACTER: &str = "a character no S1QL token holds";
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

/// Parses `source`.
pub(crate) fn parse(source: &str) -> (SyntaxNode, Parse) {
    let input = lexer::input(source, GRAMMAR);
    let mut p = Parser::new(&input);
    let root = p.start();
    if starts_operand(&p) {
        expr(&mut p);
    }
    // What no term takes (`)`, `,`, a stray operator, `|`): an error, and the terms after it
    // parse again for the highlight. Only the first error is reported.
    while !p.at_eof() {
        unexpected(&mut p);
        if starts_operand(&p) {
            expr(&mut p);
        }
    }
    root.complete(&mut p, K::QUERY.raw());
    let parse = build(&input, p.finish());
    (SyntaxNode::new_root(parse.green.clone()), parse)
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

/// Whether an operand can start at the current token: a term, `-` or `*`.
fn starts_operand(p: &Parser<'_>) -> bool {
    OPERAND_START.contains(p.nth(0))
}

/// Whether a new term can start at the current token, after an operand has ended.
fn starts_term(p: &Parser<'_>) -> bool {
    TERM_START.contains(p.nth(0))
}

fn at_and(p: &Parser<'_>) -> bool {
    matches!(kind(p, 0), K::AND_KW | K::AMP_AMP)
}

/// Records `message` without consuming; at a pipe the error is the pipe's, and the rest of the
/// text goes into one error node.
fn fail(p: &mut Parser<'_>, message: &'static str) {
    if kind(p, 0) == K::PIPE {
        p.err_until(PIPE, TokenSet::EMPTY);
    } else {
        p.error(message);
    }
}

/// The message of an error the lexer or a stray token stands for.
fn describe(p: &Parser<'_>) -> &'static str {
    match kind(p, 0) {
        K::PIPE => PIPE,
        K::ARROW => LAMBDA,
        K::BAD_NUMBER => BAD_NUMBER,
        K::BAD_MODIFIER => BAD_MODIFIER,
        K::ERROR_TOKEN if p.current_text().starts_with(['\'', '"']) => UNTERMINATED,
        K::ERROR_TOKEN if p.current_text().starts_with(['r', 'R', '$']) => UNTERMINATED,
        K::ERROR_TOKEN if p.current_text() == "\\" => UNTERMINATED,
        K::ERROR_TOKEN => BAD_CHARACTER,
        _ => UNEXPECTED,
    }
}

/// A token no term, operator or closer takes: one error, the token in an error node (a pipe takes
/// the rest of the text with it).
fn unexpected(p: &mut Parser<'_>) {
    if kind(p, 0) == K::PIPE {
        p.err_until(PIPE, TokenSet::EMPTY);
    } else {
        let message = describe(p);
        p.err_and_bump(message);
    }
}

/// A token that starts an operand and is none: an error node of that one token.
fn bad_token(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let message = describe(p);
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
fn expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let cond = binary(p, OR)?;
    if kind(p, 0) != K::QUESTION {
        return Some(cond);
    }
    if !p.enter() {
        return Some(cond);
    }
    let m = cond.precede(p);
    p.bump();
    if starts_operand(p) {
        expr(p);
    } else {
        fail(p, EXPECTED_EXPRESSION);
    }
    if kind(p, 0) == K::COLON {
        p.bump();
        if starts_operand(p) {
            expr(p);
        } else {
            fail(p, EXPECTED_EXPRESSION);
        }
    } else {
        fail(p, EXPECTED_COLON);
    }
    p.exit();
    Some(m.complete(p, K::TERNARY_EXPR.raw()))
}

/// The level of the operator the parser is at, or of the term that follows an operand (the
/// juxtaposition that is AND); `0` where neither stands.
fn level(p: &Parser<'_>) -> u8 {
    match kind(p, 0) {
        K::OR_KW | K::PIPE_PIPE => OR,
        K::AND_KW | K::AMP_AMP => AND,
        K::PLUS | K::MINUS => ADD,
        K::STAR | K::SLASH | K::PERCENT => MUL,
        _ if comparison_operator(p) => CMP,
        _ if starts_term(p) => AND,
        _ => 0,
    }
}

/// An operand and the operators of level `min` and above after it, as one tree. Each level is
/// a loop, not a call: a group nests through `prefix`, `primary` and `expr` alone, which keeps
/// the stack of a deeply nested query small.
fn binary(p: &mut Parser<'_>, min: u8) -> Option<CompletedMarker> {
    let mut lhs = prefix(p)?;
    let mut compared = false;
    loop {
        let at = level(p);
        if at == 0 || at < min {
            break;
        }
        if at == CMP {
            if compared {
                break;
            }
            compared = true;
            lhs = comparison_tail(p, lhs);
            continue;
        }
        let m = lhs.precede(p);
        chain(p, at);
        let node = match at {
            OR => K::OR_EXPR,
            AND => K::AND_EXPR,
            ADD => K::ADD_EXPR,
            _ => K::MUL_EXPR,
        };
        lhs = m.complete(p, node.raw());
    }
    Some(lhs)
}

/// The run of one level's operators and their operands, at the first operator (or, for AND, the
/// first juxtaposed term).
fn chain(p: &mut Parser<'_>, at: u8) {
    loop {
        // AND by juxtaposition has no token to take.
        if at != AND || at_and(p) {
            p.bump();
            if !starts_operand(p) {
                fail(
                    p,
                    if at <= AND {
                        EXPECTED_TERM
                    } else {
                        EXPECTED_OPERAND
                    },
                );
                break;
            }
        }
        binary(p, at + 1);
        if level(p) != at {
            break;
        }
    }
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

/// The operator and the right side of a comparison whose left side is `lhs`.
fn comparison_tail(p: &mut Parser<'_>, lhs: CompletedMarker) -> CompletedMarker {
    let m = lhs.precede(p);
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
        list_operand(p);
    } else if starts_operand(p) {
        binary(p, ADD);
    } else {
        fail(p, EXPECTED_OPERAND);
    }
    m.complete(p, K::COMPARISON.raw())
}

/// `( literal { , literal } )`, the operand of a word operator.
fn list_operand(p: &mut Parser<'_>) {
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
                    if kind(p, 0) == K::PIPE {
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
    close_paren(p);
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
fn prefix(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !matches!(kind(p, 0), K::BANG | K::NOT_KW | K::MINUS) {
        return primary(p);
    }
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if starts_operand(p) {
        prefix(p);
    } else {
        fail(p, EXPECTED_OPERAND);
    }
    p.exit();
    Some(m.complete(p, K::PREFIX_EXPR.raw()))
}

/// A group, a field set, a call, `*`, a shortcut, a regex shorthand, a field or a literal.
fn primary(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    match kind(p, 0) {
        K::L_PAREN => paren_expr(p),
        K::IDENT if touches(p, 0) && kind(p, 1) == K::L_PAREN => {
            if is_field_set_name(p.current_text()) {
                field_set(p)
            } else {
                call(p)
            }
        }
        K::IDENT | K::BACKTICK_NAME => Some(field(p)),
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
        K::BAD_NUMBER | K::ERROR_TOKEN => bad_token(p),
        _ => {
            fail(p, EXPECTED_OPERAND);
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
fn paren_expr(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    if kind(p, 0) == K::R_PAREN {
        p.error(EMPTY_GROUP);
    } else if starts_operand(p) {
        expr(p);
    } else {
        fail(p, EXPECTED_EXPRESSION);
    }
    close_paren(p);
    p.exit();
    Some(m.complete(p, K::PAREN_EXPR.raw()))
}

/// The `)` of a group, a list or a call. Where it is not, the token there says which fault it is:
/// the end of the text is a missing `)`; anything else is a token that does not fit.
fn close_paren(p: &mut Parser<'_>) {
    if p.eat(K::R_PAREN.raw()) {
        return;
    }
    if p.at_eof() {
        p.error(MISSING_PAREN);
    } else {
        fail(p, UNEXPECTED);
    }
}

/// `name accessors`: a field path, with its `[*]` accessors and the segments after them.
fn field(p: &mut Parser<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    while kind(p, 0) == K::L_BRACK {
        accessor(p);
        // `resources[*].name`: the next segment touches the bracket.
        if kind(p, 0) == K::IDENT && p.current_text().starts_with('.') && touches_previous(p) {
            p.bump();
        }
    }
    m.complete(p, K::FIELD.raw())
}

/// `[ * ]`, `[ digits ]`, `[ string ]`.
fn accessor(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if matches!(
        kind(p, 0),
        K::STAR | K::NUMBER | K::STRING | K::RAW_STRING | K::TRIPLE_STRING
    ) {
        p.bump();
    } else {
        p.err_until(
            if kind(p, 0) == K::PIPE {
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
            fail(p, UNEXPECTED);
        }
    }
    m.complete(p, K::ACCESSOR.raw());
}

/// `any(f, …)` and `all(f, …)`: bare field names; a string is the parser's to read and the
/// checks' to refuse.
fn field_set(p: &mut Parser<'_>) -> Option<CompletedMarker> {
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
                field(p);
            }
            K::STRING | K::RAW_STRING | K::TRIPLE_STRING => {
                single(p, K::LITERAL);
            }
            _ => {
                fail(p, EXPECTED_FIELD);
                break;
            }
        }
        if kind(p, 0) == K::COMMA {
            p.bump();
        } else {
            break;
        }
    }
    close_paren(p);
    Some(m.complete(p, K::FIELD_SET.raw()))
}

/// `name ( [ expr { , expr } ] )`, and the method calls chained after it (`s.substr(1).len()`).
fn call(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let m = p.start();
    p.bump();
    arguments(p);
    p.exit();
    let mut done = m.complete(p, K::CALL.raw());
    // Each link of a chain is a level: a chain past the limit is one error, not a deep tree.
    let mut links = 0u32;
    while kind(p, 0) == K::IDENT
        && p.current_text().starts_with('.')
        && touches_previous(p)
        && touches(p, 0)
        && kind(p, 1) == K::L_PAREN
    {
        if !p.enter() {
            return Some(done);
        }
        links += 1;
        let m = done.precede(p);
        p.bump();
        arguments(p);
        done = m.complete(p, K::CALL.raw());
    }
    for _ in 0..links {
        p.exit();
    }
    Some(done)
}

/// `( [ expr { , expr } ] )`, at the `(`.
fn arguments(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump();
    if kind(p, 0) != K::R_PAREN {
        loop {
            if starts_operand(p) {
                expr(p);
            } else {
                fail(p, EXPECTED_ARGUMENT);
                break;
            }
            if kind(p, 0) == K::COMMA {
                p.bump();
            } else {
                break;
            }
        }
    }
    close_paren(p);
    m.complete(p, K::ARG_LIST.raw());
}
