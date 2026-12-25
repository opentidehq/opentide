//! Expressions, by precedence: `or`, `and`, a comparison, `+ -`,
//! `* / %`, a sign, then a primary with its `.member` and `[index]`.
//! A chain of `or` (or `and`, `+`, `*`) is one node with all its operands.

use super::reserved::{self, Place};
use super::{P, statement, tabular};
use crate::syntax::SyntaxKind as K;
use opentide_parse::CompletedMarker;

const AN_EXPRESSION: &str = "an expression";
const MATERIALIZE_IN_SCALAR: &str = "`materialize` takes a tabular expression and is not a scalar function; if it is meant as a name, bracket it as ['materialize']";

const NOT_WITHOUT_PARENS: &str =
    "`not` is a function: put what it negates in parentheses, as in `not(Account == \"x\")`";

/// An expression, or an error where one was expected. `false` when the
/// nesting limit was reached.
pub(super) fn expr(p: &mut P<'_>) -> bool {
    if !p.enter() {
        return false;
    }
    if chain(p, OR).is_none() {
        p.expected(AN_EXPRESSION);
    }
    p.exit();
    true
}

/// [`expr`] for a caller that goes on from the expression: what it parsed,
/// or `None` after the error where one was expected (or at the nesting limit).
pub(super) fn expr_value(p: &mut P<'_>) -> Option<CompletedMarker> {
    if !p.enter() {
        return None;
    }
    let value = chain(p, OR);
    if value.is_none() {
        p.expected(AN_EXPRESSION);
    }
    p.exit();
    value
}

/// Whether an expression can start at the current token.
pub(super) fn at_expr_start(p: &P<'_>) -> bool {
    matches!(
        p.current(),
        K::STRING
            | K::NUMBER
            | K::TIMESPAN
            | K::TYPED_LITERAL
            | K::QUOTED_IDENT
            | K::L_PAREN
            | K::MINUS
            | K::PLUS
    ) || p.name_at(0)
        || p.at_open_name()
}

/// The number of tokens of the literal that starts here, if one does: a run
/// of strings, a number and the sign that touches it, `datetime(...)`,
/// `true`.
fn literal_tokens(p: &P<'_>) -> Option<usize> {
    match p.current() {
        K::STRING => {
            let mut n = 1;
            while p.nth(n) == K::STRING {
                n += 1;
            }
            Some(n)
        }
        K::NUMBER | K::TIMESPAN | K::TYPED_LITERAL | K::BOOLEAN => Some(1),
        K::MINUS | K::PLUS if matches!(p.nth(1), K::NUMBER | K::TIMESPAN) && p.touches(0) => {
            Some(2)
        }
        _ => None,
    }
}

/// A literal, where Kusto computes nothing (`place`): `now()` or `1 + 1` in a
/// row of `datatable` is an error. What stands there is read as an expression
/// either way.
pub(super) fn literal(p: &mut P<'_>, place: &str) {
    // `dynamic(...)` alone is read, so an operator after it is the caller's
    // error: a look past the group would cost a scan for each one.
    match p.current() {
        K::DYNAMIC_KW if p.nth(1) == K::L_PAREN => {
            dynamic_literal(p);
            return;
        }
        K::TYPEOF_KW if p.nth(1) == K::L_PAREN => {
            call(p, true);
            return;
        }
        _ => {}
    }
    let literal = literal_tokens(p).is_some_and(|n| !p.value_goes_on(n));
    if !literal && (at_expr_start(p) || p.current() == K::STAR) {
        p.error(&format!(
            "{place} is a literal, such as `1`, `\"a\"` or `datetime(2024-01-01)`: Kusto computes nothing there"
        ));
    }
    expr(p);
}

/// The operator levels that chain, from the loosest. The comparisons, which
/// don't, are between `AND` and `ADDITIVE`.
const OR: u8 = 1;
const AND: u8 = 2;
const ADDITIVE: u8 = 4;
const MULTIPLICATIVE: u8 = 5;

/// Whether an operator of `level` is at the cursor.
fn at_level(p: &mut P<'_>, level: u8) -> bool {
    match level {
        OR => p.at(K::OR_KW),
        AND => p.at(K::AND_KW),
        ADDITIVE => p.at(K::PLUS) || p.at(K::MINUS),
        _ => p.at(K::STAR) || p.at(K::SLASH) || p.at(K::PERCENT),
    }
}

/// An operand of `level`: what binds tighter.
fn operand(p: &mut P<'_>, level: u8) -> Option<CompletedMarker> {
    match level {
        OR => chain(p, AND),
        AND => negated(p),
        ADDITIVE => chain(p, MULTIPLICATIVE),
        _ => unary(p),
    }
}

/// One level of a flat chain: `operand (op operand)*` as one node.
fn chain(p: &mut P<'_>, level: u8) -> Option<CompletedMarker> {
    let first = operand(p, level)?;
    if !at_level(p, level) {
        return Some(first);
    }
    let m = p.precede(first);
    while at_level(p, level) {
        p.bump();
        if operand(p, level).is_none() {
            p.expected(AN_EXPRESSION);
            break;
        }
    }
    let kind = match level {
        OR => K::OR_EXPR,
        AND => K::AND_EXPR,
        ADDITIVE => K::ADDITIVE_EXPR,
        _ => K::MULTIPLICATIVE_EXPR,
    };
    Some(p.done(m, kind))
}

/// Kusto's `not` is a function and no operator: `not(...)` is a call and a
/// bare `not` a name, both read by [`primary`] (#4788). The `not` of `not a`
/// is an error, and the comparison after it is read as if it were not there.
fn negated(p: &mut P<'_>) -> Option<CompletedMarker> {
    while p.current() == K::NOT_KW && operand_after_not(p) {
        p.0.err_and_bump(NOT_WITHOUT_PARENS);
    }
    comparison(p)
}

/// Whether the token after a `not` starts a value, so that the `not` is no
/// name: `not a`, `not "x"`. A sign does not, as `not - 1` subtracts from a
/// column named `not`.
fn operand_after_not(p: &P<'_>) -> bool {
    matches!(
        p.nth(1),
        K::IDENT
            | K::QUOTED_IDENT
            | K::STRING
            | K::NUMBER
            | K::TIMESPAN
            | K::TYPED_LITERAL
            | K::BOOLEAN
            | K::NULL_KW
            | K::DYNAMIC_KW
            | K::TOSCALAR_KW
            | K::NOT_KW
    )
}

/// `a == b`, `a matches regex b`, `a in (..)`, `a between (x .. y)`: one
/// operator, not a chain.
fn comparison(p: &mut P<'_>) -> Option<CompletedMarker> {
    let mut lhs = chain(p, ADDITIVE)?;
    let mut next = p.current();
    // `a : "x" == true`: the search term binds first. Read from the token the
    // operator match reads anyway: a level of its own cost every operand a
    // call (parse +1.0% on the external corpus).
    let mut term = false;
    if next == K::COLON {
        lhs = colon_rest(p, lhs);
        next = p.current();
        term = true;
    }
    // A search term stands where a string operator does: after one, only an
    // equality or ordering, a set or a range test (`a : "x" == true`, `a :
    // "x" in (…)`); `a : "x" has "y"` is an error, as in Kusto.
    let (kind, shape) = match next {
        K::CMP_OP if !term || equality_or_ordering(p.nth_text(0)) => {
            (K::COMPARISON_EXPR, Shape::Operand)
        }
        K::MATCHES_KW if !term => (K::COMPARISON_EXPR, Shape::Matches),
        K::IN_KW if p.nth(1) == K::L_PAREN => (K::IN_EXPR, Shape::List),
        K::SET_OP => (K::IN_EXPR, Shape::List),
        K::BETWEEN_OP => (K::BETWEEN_EXPR, Shape::Range),
        _ => return Some(lhs),
    };
    let equality = shape == Shape::Operand && equality_or_ordering(p.nth_text(0));
    let m = p.precede(lhs);
    p.bump();
    match shape {
        // `a == "x" : true`; after a string operator the right side is no
        // search term (`a has "y" : "x"` is an error).
        Shape::Operand => right_operand(p, equality),
        Shape::Matches => {
            p.expect(K::REGEX_KW);
            right_operand(p, false);
        }
        Shape::List => expression_list(p),
        Shape::Range => range(p),
    }
    Some(p.done(m, kind))
}

/// `Column : "value"`, a search term, from its `:`: Kusto reads `:`
/// anywhere an expression goes, binding tighter than `==` (`a : "x" == true`,
/// `a == "x" : true`) and once (`a : b : c` is an error). The callers test the
/// token with `current`, not `at`: a missing operator's message names no `:`.
fn colon_rest(p: &mut P<'_>, lhs: CompletedMarker) -> CompletedMarker {
    let m = p.precede(lhs);
    p.bump();
    right_operand(p, false);
    p.done(m, K::COMPARISON_EXPR)
}

/// The right operand of a comparison, a search term included where `term`, or
/// an error.
fn right_operand(p: &mut P<'_>, term: bool) {
    let Some(rhs) = chain(p, ADDITIVE) else {
        p.expected(AN_EXPRESSION);
        return;
    };
    if term && p.current() == K::COLON {
        colon_rest(p, rhs);
    }
}

/// `==`, `!=`, `<>` and the orderings: the comparisons a search term goes with.
fn equality_or_ordering(op: &str) -> bool {
    matches!(op, "==" | "!=" | "<>" | "<" | "<=" | ">" | ">=")
}

#[derive(PartialEq, Eq)]
enum Shape {
    Operand,
    Matches,
    List,
    Range,
}

/// A sign, once, then a primary: `--a` is an error.
fn unary(p: &mut P<'_>) -> Option<CompletedMarker> {
    if !matches!(p.current(), K::MINUS | K::PLUS) {
        return primary(p);
    }
    let m = p.start();
    p.bump();
    if primary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
    Some(p.done(m, K::UNARY_EXPR))
}

/// [`postfix`], or a sign and one: no binary operator.
pub(super) fn signed(p: &mut P<'_>) {
    if unary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
}

/// A primary expression and its `.member`, `[index]`: no sign and no binary
/// operator (a legacy `render … title=` value), or an error.
pub(super) fn postfix(p: &mut P<'_>) {
    if primary(p).is_none() {
        p.expected(AN_EXPRESSION);
    }
}

/// A primary expression and the `.member` and `[index]` that follow it.
fn primary(p: &mut P<'_>) -> Option<CompletedMarker> {
    let mut lhs = match p.current() {
        K::STRING | K::NUMBER | K::TIMESPAN | K::TYPED_LITERAL | K::BOOLEAN | K::NULL_KW => {
            let m = p.start();
            let string = p.current() == K::STRING;
            p.bump();
            // Kusto reads a run of string literals (`"a" 'b' @"c"`) as one
            // constant: one `LITERAL` holds every token of the run.
            while string && p.current() == K::STRING {
                p.bump();
            }
            p.done(m, K::LITERAL)
        }
        K::DYNAMIC_KW if p.nth(1) == K::L_PAREN => dynamic_literal(p),
        K::TOSCALAR_KW if p.nth(1) == K::L_PAREN => toscalar(p),
        K::L_PAREN => {
            let m = p.start();
            p.bump();
            expr(p);
            p.expect(K::R_PAREN);
            p.done(m, K::PAREN_EXPR)
        }
        // `['strlen'](a)`: a function called by its bracketed name (#4879).
        K::QUOTED_IDENT if p.nth(1) == K::L_PAREN => function_call(p),
        K::QUOTED_IDENT => name_ref(p),
        // `mv-expand kind=array ['x']`: read again as a name.
        K::L_BRACKET if p.at_open_name() => {
            p.reread_name();
            let m = p.start();
            p.eat_open_name();
            p.done(m, K::NAME_REF)
        }
        // `* has "x"`: every column, as Kusto's term search takes it, on the
        // left of a string operator (`has`, `contains`, `startswith`, `=~`,
        // `matches regex`, ...), `==` or the search term's `:`, and of nothing
        // else: not `!=`, `<` or `>=`, not `in` or `has_any`.
        K::STAR
            if matches!(p.nth(1), K::MATCHES_KW | K::COLON)
                || (p.nth(1) == K::CMP_OP
                    && !matches!(p.0.nth_text(1), "!=" | "<>" | "<" | "<=" | ">" | ">=")) =>
        {
            let m = p.start();
            p.bump();
            p.done(m, K::STAR_EXPR)
        }
        // In an expression, `dynamic` and `toscalar` only open
        // `dynamic(...)` and `toscalar(...)`: never a column, as in the old
        // grammar (found by the switch's full differential, seed 3).
        K::DYNAMIC_KW | K::TOSCALAR_KW => return None,
        // `materialize(...)` takes a tabular expression: a keyword of the
        // tabular grammar, never a scalar function (#1638). Kusto reports it
        // as a missing expression and hints at the bracketed name; the call
        // is still read, so that nothing after it is noise.
        K::MATERIALIZE_KW if p.nth(1) == K::L_PAREN => {
            p.error(MATERIALIZE_IN_SCALAR);
            function_call(p)
        }
        _ if p.name_at(0) => {
            if p.nth(1) == K::L_PAREN {
                if reserved::in_calls(p.nth_text(0)) {
                    let message = reserved::called_message(p.nth_text(0));
                    p.error(&message);
                }
                let typeof_ = p.current() == K::TYPEOF_KW;
                call(p, typeof_)
            } else if reserved::in_expressions(p.nth_text(0)) {
                // `T | project long`: Kusto reads no name there, and reports
                // the expression missing; the word is left to what follows.
                p.keyword_error();
                return None;
            } else {
                name_ref(p)
            }
        }
        _ if p.at_hyphen_keyword() => {
            p.keyword_error();
            return None;
        }
        _ => return None,
    };
    loop {
        p.quoted_name_after_value();
        match (p.current(), p.nth(1)) {
            (K::DOT, K::L_BRACKET) | (K::L_BRACKET, _) => {
                let m = p.precede(lhs);
                // `a.['f'](1)` is `a.f(1)`; `a['f'](1)` is an error.
                let member = p.eat(K::DOT) && p.at_open_name();
                p.bump();
                expr(p);
                p.expect(K::R_BRACKET);
                lhs = p.done(m, K::INDEX_EXPR);
                if member {
                    lhs = member_call(p, lhs);
                }
            }
            (K::DOT, _) => {
                let m = p.precede(lhs);
                p.bump();
                p.expect_name_at(if p.nth(1) == K::L_PAREN {
                    Place::Called
                } else {
                    Place::Read
                });
                lhs = p.done(m, K::MEMBER_EXPR);
                lhs = member_call(p, lhs);
            }
            _ => return Some(lhs),
        }
    }
}

/// `a.b(1)`: Kusto reads a call on a member. `member` as it is where no `(`
/// follows it.
fn member_call(p: &mut P<'_>, member: CompletedMarker) -> CompletedMarker {
    if p.current() != K::L_PAREN {
        return member;
    }
    let call = p.precede(member);
    let args = p.start();
    p.bump();
    call_arguments(p);
    p.done(args, K::ARGUMENT_LIST);
    p.done(call, K::MEMBER_CALL_EXPR)
}

/// A name token of a graph edge, as a bare token (the edge's own `name`).
pub(super) fn name_ref_token(p: &mut P<'_>) {
    if p.at(K::QUOTED_IDENT) {
        p.bump();
    } else {
        p.bump_as(K::IDENT);
    }
}

pub(super) fn name_ref(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump_any_name();
    p.done(m, K::NAME_REF)
}

/// `name(arg, name = arg, *)`
pub(super) fn function_call(p: &mut P<'_>) -> CompletedMarker {
    call(p, false)
}

/// [`function_call`], its arguments the names of types: `typeof(long)`,
/// `typeof(a: string)`.
pub(super) fn call(p: &mut P<'_>, typeof_: bool) -> CompletedMarker {
    let m = p.start();
    p.bump_any_name();
    p.bump();
    if typeof_ {
        typeof_arguments(p);
    } else {
        call_arguments(p);
    }
    p.done(m, K::FUNCTION_CALL)
}

/// The arguments of a call after its `(`, and the closing `)`.
fn call_arguments(p: &mut P<'_>) {
    if p.current() != K::R_PAREN {
        loop {
            argument(p);
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(K::R_PAREN);
}

/// Whether a scalar type's name is here.
fn at_type(p: &P<'_>) -> bool {
    p.current() == K::DYNAMIC_KW || reserved::is_type(p.nth_text(0), false)
}

/// What `typeof` takes: one type (`long`), or the columns of a table, `*`
/// among them (`*, a: string`); or nothing.
fn typeof_arguments(p: &mut P<'_>) {
    if p.current() == K::R_PAREN {
        // `typeof()`
    } else if at_type(p) || (p.any_name_at(0) && p.nth(1) == K::R_PAREN) {
        name_ref(p);
    } else if p.any_name_at(0) || p.current() == K::STAR {
        loop {
            if p.current() == K::STAR {
                let m = p.start();
                p.bump();
                p.done(m, K::STAR_ARG);
            } else if at_type(p) {
                p.expected("a column");
                break;
            } else {
                let m = p.start();
                p.expect_name_at(Place::Declared);
                p.expect(K::COLON);
                statement::type_(p);
                p.done(m, K::TABLE_COLUMN);
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    } else {
        p.expected("a type");
    }
    p.expect(K::R_PAREN);
}

fn argument(p: &mut P<'_>) {
    if p.current() == K::STAR && matches!(p.nth(1), K::COMMA | K::R_PAREN) {
        let m = p.start();
        p.bump();
        p.done(m, K::STAR_ARG);
    } else if p.nth(1) == K::EQ && p.any_name_at(0) {
        let m = p.start();
        p.refuse_reserved(Place::Declared);
        p.bump_any_name();
        p.bump();
        if !table_argument(p) {
            expr(p);
        }
        p.done(m, K::NAMED_ARGUMENT);
    } else if matches!(
        p.current(),
        K::DATATABLE_KW | K::EXTERNALDATA_KW | K::EXTERNAL_DATA_KW
    ) {
        // A tabular literal, for a function's tabular parameter: Kusto takes
        // `datatable` and `externaldata` there, no other tabular expression
        // (#3462).
        if p.enter() {
            tabular::tabular_literal(p);
            p.exit();
        }
    } else if !table_argument(p) {
        expr(p);
    }
}

/// `f((T | where a == 1))`: a table that no value can be, in parentheses of
/// its own, for a function's tabular parameter. False where none starts.
fn table_argument(p: &mut P<'_>) -> bool {
    let table = p.current() == K::L_PAREN && p.paren_is_query(0);
    if table && p.enter() {
        tabular::paren_tabular(p);
        p.exit();
    }
    table
}

/// `(a, b)`, or `(T | project x)`.
fn expression_list(p: &mut P<'_>) {
    let m = p.start();
    let tabular = p.paren_is_tabular(0);
    if p.expect(K::L_PAREN) {
        if tabular {
            if p.enter() {
                tabular::tabular_expression(p);
                p.exit();
            }
        } else {
            // `in ()` is an error in Kusto: a set has at least one value.
            loop {
                expr(p);
                if !p.eat(K::COMMA) {
                    break;
                }
            }
        }
        p.expect(K::R_PAREN);
    }
    p.done(m, K::EXPRESSION_LIST);
}

/// `(from .. to)`
fn range(p: &mut P<'_>) {
    let m = p.start();
    if p.expect(K::L_PAREN) {
        expr(p);
        p.expect(K::DOT_DOT);
        expr(p);
        p.expect(K::R_PAREN);
    }
    p.done(m, K::RANGE);
}

/// `toscalar(T | ...)`
fn toscalar(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    p.bump();
    if p.enter() {
        tabular::tabular_expression(p);
        p.exit();
    }
    p.expect(K::R_PAREN);
    p.done(m, K::TOSCALAR_EXPR)
}

/// `dynamic([1, "a"])`, `dynamic({"k": null})`, `dynamic(null)`.
pub(super) fn dynamic_literal(p: &mut P<'_>) -> CompletedMarker {
    let m = p.start();
    p.bump();
    p.bump();
    if p.current() == K::R_PAREN {
        p.expected("a value");
    } else if p.enter() {
        json_value(p);
        p.exit();
    }
    p.expect(K::R_PAREN);
    p.done(m, K::DYNAMIC_LITERAL)
}

/// The types of a typed literal inside `dynamic(...)`: Kusto takes no `int`.
const JSON_TYPES: &[&str] = &[
    "bool", "date", "datetime", "decimal", "double", "guid", "int64", "long", "real", "time",
    "timespan",
];

/// Those of [`JSON_TYPES`] a `-` may stand before.
const JSON_SIGNED: &[&str] = &["double", "int64", "long", "real"];

/// Whether the typed literal `text` (`long(1)`) is of one of `types`.
fn json_type(text: &str, types: &[&str]) -> bool {
    text.split_once('(')
        .is_some_and(|(name, _)| types.contains(&name))
}

fn json_value(p: &mut P<'_>) {
    match p.current() {
        K::L_BRACKET => {
            let m = p.start();
            p.bump();
            json_items(p, K::R_BRACKET);
            p.done(m, K::JSON_ARRAY);
        }
        K::L_BRACE => {
            let m = p.start();
            p.bump();
            json_items(p, K::R_BRACE);
            p.done(m, K::JSON_OBJECT);
        }
        K::DYNAMIC_KW if p.nth(1) == K::L_PAREN => {
            dynamic_literal(p);
        }
        K::TYPED_LITERAL if !json_type(p.nth_text(0), JSON_TYPES) => {
            p.expected("a JSON value");
        }
        K::STRING
        | K::MINUS
        | K::NUMBER
        | K::TIMESPAN
        | K::TYPED_LITERAL
        | K::BOOLEAN
        | K::NULL_KW => {
            let m = p.start();
            if p.eat(K::MINUS) {
                if p.current() == K::TYPED_LITERAL && json_type(p.nth_text(0), JSON_SIGNED) {
                    p.bump();
                } else {
                    p.expect(K::NUMBER);
                }
            } else if p.eat(K::STRING) {
                // Strings side by side are one (`dynamic('a' 'b')`).
                while p.eat(K::STRING) {}
            } else {
                p.bump();
            }
            p.done(m, K::JSON_SCALAR);
        }
        _ => p.expected("a JSON value"),
    }
}

/// The values of an array or the properties of an object, up to `close`, or
/// nothing: no comma ends the list, as in JSON.
fn json_items(p: &mut P<'_>, close: K) {
    if p.current() != close && !p.at_eof() {
        loop {
            if close == K::R_BRACE {
                json_property(p);
            } else {
                nested_json_value(p);
            }
            if !p.eat(K::COMMA) {
                break;
            }
        }
    }
    p.expect(close);
}

/// `"name": value`
fn json_property(p: &mut P<'_>) {
    let m = p.start();
    p.expect(K::STRING);
    p.expect(K::COLON);
    nested_json_value(p);
    p.done(m, K::JSON_PROPERTY);
}

/// A value inside another: one level deeper.
fn nested_json_value(p: &mut P<'_>) {
    if p.enter() {
        json_value(p);
        p.exit();
    }
}
