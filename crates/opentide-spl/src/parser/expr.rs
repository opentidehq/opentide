//! Eval and where expressions, and `where` and `eval` themselves.
//!
//! Precedence, loosest first: `or`, `xor` < `and` < negation (`NOT not !`) <
//! comparison (`= == != < > <= >= LIKE IN`, not chained) < additive (`+ - .`) <
//! multiplicative (`* / %`) < sign (`- +`, over one primary) < primary. A run
//! of one level is one flat n-ary node (`a or b or c` is one `BIN_EXPR` with
//! five children), so a 20,000-term chain is not 20,000 levels deep; parentheses, calls and subsearches nest, and so does an
//! operator's operand that has operators of its own (see [`bin`]).

use super::search;
use super::{at, at_word, leaf};
use crate::syntax::SyntaxKind as K;
use opentide_parse::{CompletedMarker, Parser};

/// The binding power of the current token as an infix operator, and the kind
/// it takes in the tree.
fn infix(p: &Parser<'_>) -> Option<(u8, K)> {
    let kind = p.current();
    if kind == K::IDENT.raw() {
        // Any case (#4691); the kinds of `And` and `Like` are the lower case's.
        return match p.current_text() {
            "OR" => Some((1, K::OR_KW)),
            "AND" => Some((2, K::AND_KW)),
            "LIKE" => Some((3, K::LIKE_KW)),
            // No operator is longer: a field's name is told by its length.
            word if word.len() > 4 => None,
            word => [
                ("or", 1, K::OR_LOWER_KW),
                ("xor", 1, K::XOR_KW),
                ("and", 2, K::AND_LOWER_KW),
                ("in", 3, K::IN_KW),
                ("like", 3, K::LIKE_LOWER_KW),
            ]
            .into_iter()
            .find(|(name, ..)| word.eq_ignore_ascii_case(name))
            .map(|(_, power, kind)| (power, kind)),
        };
    }
    [
        (K::EQ, 3),
        (K::EQ2, 3),
        (K::NE, 3),
        (K::LT, 3),
        (K::GT, 3),
        (K::LE, 3),
        (K::GE, 3),
        (K::PLUS, 4),
        (K::MINUS, 4),
        (K::DOT, 4),
        (K::STAR, 5),
        (K::SLASH, 5),
        (K::PERCENT, 5),
    ]
    .into_iter()
    .find(|(k, _)| k.raw() == kind)
    .map(|(k, power)| (power, k))
}

/// `.25`: a number with no digit before its point, the dot glued to the digits
/// (ESCU's `where ... AND .25 > (success/failure)`, #4030). Splunk reads it as
/// the number 0.25 wherever an operand is wanted, and `a.25` as `a` joined
/// to `25`, which the grammar's binary `.` still reads: this is only asked
/// where an operand starts. `.25.5` is no number there (Splunk: "The number
/// 0.25.5 is invalid"), so the digits after the point are digits alone.
fn dotted_number(p: &Parser<'_>) -> bool {
    p.current() == K::DOT.raw()
        && p.nth(1) == K::NUMBER_TOKEN.raw()
        && glued(p, 0, 1)
        && p.nth_text(1).bytes().all(|b| b.is_ascii_digit())
}

/// An expression; `None` (and nothing consumed) when none starts here.
pub(super) fn expression(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    bin(p, 1)
}

/// Operators of binding power at least `min`.
///
/// An operator's operand (`min` above 1) that has operators of its own is a
/// level of `max_depth`: it recurses into the tighter levels, and a chain
/// through every precedence inside each call (`f(a OR b AND NOT c == d + e *
/// -(`) recursed several frames a level unchecked and overflowed a 1 MB stack
/// (#1473). A plain operand (`x=[ subsearch ]`) costs nothing more.
fn bin(p: &mut Parser<'_>, min: u8) -> Option<CompletedMarker> {
    let mut lhs = operand(p)?;
    let mut entered = false;
    // The power of the last run: an operator that binds tighter than it is
    // one the run's operand refused (a second comparison, `a and b = c = d`),
    // which no level of the grammar takes either.
    let mut last: Option<u8> = None;
    while let Some((power, _)) = infix(p) {
        if power < min || last.is_some_and(|last| power > last || (power == 3 && last == 3)) {
            break;
        }
        last = Some(power);
        if min > 1 && !entered {
            if !p.enter() {
                return Some(lhs);
            }
            entered = true;
        }
        let m = lhs.precede(p);
        // One flat node per level and run: `a + b - c` is one node.
        while let Some((next, kind)) = infix(p) {
            if next != power {
                break;
            }
            p.bump_as(kind.raw());
            if kind == K::IN_KW {
                if at(p, K::L_PAREN) {
                    expression_list(p);
                } else if at(p, K::MACRO_TOKEN) {
                    // A macro that expands to the list.
                    leaf_marker(p, K::MACRO_CALL, K::MACRO_TOKEN);
                } else {
                    p.error("expected a list of values after `IN`");
                }
            } else if bin(p, power + 1).is_none() {
                p.error("expected an expression after the operator");
                break;
            }
            if power == 3 {
                // Comparisons do not chain.
                break;
            }
        }
        lhs = m.complete(p, K::BIN_EXPR.raw());
    }
    if entered {
        p.exit();
    }
    Some(lhs)
}

/// `( a, len(b), c = 1 )`, the list of `IN`: expressions between commas, or none (measured on
/// Splunk 10.6.1). A search's list, which has words and blanks, is `search::value_list`.
fn expression_list(p: &mut Parser<'_>) {
    if !p.enter() {
        return;
    }
    let m = p.start();
    p.bump();
    if !at(p, K::R_PAREN) {
        loop {
            if expression(p).is_none() {
                p.error("expected a value");
                break;
            }
            if !p.eat(K::COMMA.raw()) {
                break;
            }
        }
    }
    if !p.eat(K::R_PAREN.raw()) {
        p.error("missing `)`");
    }
    m.complete(p, K::EXPR_LIST.raw());
    p.exit();
}

/// A negation over a comparison, a sign over one primary, or a primary.
fn operand(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let kind = p.current();
    let sign = [K::BANG, K::MINUS, K::PLUS].iter().any(|k| k.raw() == kind);
    let not = at_word(p, "not");
    // `NOT` is reserved: always negation. `not(x)`, in any other case, is a call.
    let not = not && (p.current_text() == "NOT" || p.nth(1) != K::L_PAREN.raw());
    if sign || not {
        let m = p.start();
        let kind = match p.current_text() {
            "NOT" => K::NOT_KW,
            "!" => K::BANG,
            "-" => K::MINUS,
            "+" => K::PLUS,
            _ => K::NOT_LOWER_KW,
        };
        p.bump_as(kind.raw());
        // A negation takes the whole comparison: `NOT a = 2` is `NOT (a = 2)`
        // (measured on Splunk 10.6.1). A sign takes one primary.
        let negated = if matches!(kind, K::MINUS | K::PLUS) {
            primary(p)
        } else {
            bin(p, 3)
        };
        if negated.is_none() {
            p.error("expected an expression after the operator");
        }
        return Some(m.complete(p, K::UNARY_EXPR.raw()));
    }
    primary(p)
}

fn primary(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let kind = p.current();
    let is = |k: K| k.raw() == kind;
    if is(K::L_PAREN) {
        if !p.enter() {
            return None;
        }
        let m = p.start();
        p.bump();
        if bin(p, 1).is_none() {
            p.error("expected an expression");
        }
        if !p.eat(K::R_PAREN.raw()) {
            p.error("missing `)`");
        }
        let done = m.complete(p, K::PAREN_EXPR.raw());
        p.exit();
        Some(done)
    } else if is(K::L_BRACKET) {
        search::subsearch(p)
    } else if is(K::MACRO_TOKEN) {
        Some(leaf_marker(p, K::MACRO_CALL, K::MACRO_TOKEN))
    } else if is(K::NUMBER_TOKEN) {
        Some(leaf_marker(p, K::NUMBER, K::NUMBER_TOKEN))
    } else if dotted_number(p) {
        let m = p.start();
        p.bump();
        p.bump_as(K::NUMBER_TOKEN.raw());
        Some(m.complete(p, K::NUMBER.raw()))
    } else if is(K::STRING_TOKEN) {
        Some(leaf_marker(p, K::STR, K::STRING_TOKEN))
    } else if is(K::TOKEN_NAME) || is(K::TEMPLATE_NAME) {
        Some(leaf_marker(p, K::IDENTIFIER, kind_of(p)))
    } else if is(K::IDENT) && !matches!(p.current_text(), "AND" | "OR" | "NOT") {
        name_or_call(p)
    } else {
        None
    }
}

fn kind_of(p: &Parser<'_>) -> K {
    let kind = p.current();
    [K::DYNAMIC_NAME, K::TOKEN_NAME, K::TEMPLATE_NAME]
        .into_iter()
        .find(|k| k.raw() == kind)
        .unwrap_or(K::IDENT)
}

fn leaf_marker(p: &mut Parser<'_>, node: K, token: K) -> CompletedMarker {
    let m = p.start();
    p.bump_as(token.raw());
    m.complete(p, node.raw())
}

/// A name, a boolean, or a call (`f(`, `true()`).
pub(super) fn name_or_call(p: &mut Parser<'_>) -> Option<CompletedMarker> {
    let boolean = matches!(p.current_text(), "true" | "false" | "TRUE" | "FALSE");
    let call = p.nth(1) == K::L_PAREN.raw();
    let name_node = if boolean && !call {
        K::BOOLEAN
    } else {
        K::IDENTIFIER
    };
    let token = if boolean { K::BOOL_KW } else { K::IDENT };
    let name = leaf_marker(p, name_node, token);
    if !call {
        return Some(name);
    }
    if !p.enter() {
        return Some(name);
    }
    let m = name.precede(p);
    p.bump();
    if !at(p, K::R_PAREN) {
        loop {
            if expression(p).is_none() {
                p.error("expected an argument");
                break;
            }
            if !p.eat(K::COMMA.raw()) {
                break;
            }
        }
    }
    if !p.eat(K::R_PAREN.raw()) {
        p.error("missing `)`");
    }
    let done = m.complete(p, K::FUNCTION_CALL.raw());
    p.exit();
    Some(done)
}

/// `where [expression]`: no predicate keeps every row. A token no operand
/// starts with reads no expression, and no error.
pub(super) fn where_command(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::WHERE_KW.raw());
    expression(p);
    m.complete(p, K::WHERE_COMMAND.raw());
}

/// `eval name=expr, ...`.
/// Whether the token `first` ahead ends where the token `second` ahead
/// starts: no space between.
pub(super) fn glued(p: &Parser<'_>, first: usize, second: usize) -> bool {
    match (p.nth_range(first), p.nth_range(second)) {
        (Some(before), Some(after)) => before.end() == after.start(),
        _ => false,
    }
}

pub(super) fn eval_command(p: &mut Parser<'_>) {
    let m = p.start();
    p.bump_as(K::EVAL_KW.raw());
    loop {
        if p.current() == K::MACRO_TOKEN.raw() {
            // A macro may stand for the whole assignment, for its name or for its start
            // (`` eval `set_risk`, x=1 ``): only its expansion tells, so what it leads is read as
            // an expression (#5018).
            expression(p);
        } else {
            assignment(p);
        }
        if !p.eat(K::COMMA.raw()) {
            break;
        }
    }
    m.complete(p, K::EVAL_COMMAND.raw());
}

fn assignment(p: &mut Parser<'_>) {
    let m = p.start();
    // `-time = _time`: a `-` glued to the name is part of it (ESCU's o365
    // searches, #4030); `- time` is not.
    if p.current() == K::MINUS.raw()
        && p.nth(1) == K::IDENT.raw()
        && p.nth(2) == K::EQ.raw()
        && glued(p, 0, 1)
    {
        p.bump();
    }
    let kind = p.current();
    let named = [K::IDENT, K::DYNAMIC_NAME, K::TEMPLATE_NAME, K::STRING_TOKEN]
        .iter()
        .any(|k| k.raw() == kind);
    if named {
        if kind == K::STRING_TOKEN.raw() {
            leaf(p, K::STR, K::STRING_TOKEN);
        } else {
            leaf(p, K::IDENTIFIER, kind_of(p));
        }
    } else {
        p.error("expected a field name");
        m.complete(p, K::ASSIGNMENT.raw());
        return;
    }
    if p.eat(K::EQ.raw()) {
        if expression(p).is_none() {
            p.error("expected an expression");
        }
    } else {
        p.error("expected `=`");
    }
    m.complete(p, K::ASSIGNMENT.raw());
}

#[cfg(test)]
mod tests {
    use super::super::tests::render;

    /// `where NOT n=2` is `where NOT (n=2)`: Splunk keeps the rows where `n` is
    /// not 2, and those without it.
    #[test]
    fn a_negation_takes_the_whole_comparison() {
        for (source, negated) in [
            ("| where NOT a = 2 AND b = 3", "NOT a = 2"),
            ("| where not a + 1 = 2 or b = 3", "not a + 1 = 2"),
            ("| eval b=if(!a = 2, 1, 0)", "!a = 2"),
            ("| where NOT a IN (1, 2) AND b = 3", "NOT a IN (1, 2)"),
            ("| where NOT a LIKE \"x\"", "NOT a LIKE \"x\""),
            ("| where !a = 2", "!a = 2"),
            ("| where !(a = 2)", "!(a = 2)"),
            ("| where !match(a, \"b\") AND c = 3", "!match(a, \"b\")"),
            ("| where -a = 2", "-a"),
        ] {
            let tree = crate::syntax_tree(source).map(|root| {
                root.descendants()
                    .find(|n| n.kind() == crate::syntax::SyntaxKind::UNARY_EXPR)
                    .map(|n| n.text().to_string())
            });
            assert_eq!(tree, Some(Some(negated.to_owned())), "{source}");
        }
    }

    #[test]
    fn a_where_with_no_predicate_reads_no_expression() {
        assert!(render("| where").ends_with("--\n"), "{}", render("| where"));
        let out = render("| where | head 1");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("BIN_EXPR@").count(), 0, "{out}");
    }

    #[test]
    fn precedence_and_flat_chains() {
        let out = render("| where a or b or c and d");
        assert!(out.ends_with("--\n"), "{out}");
        // `a or b or (c and d)`: the outer or is one node with five children.
        assert_eq!(out.matches("BIN_EXPR@").count(), 2, "{out}");
        let out = render("| eval x=a+b*c-d");
        assert!(out.ends_with("--\n"), "{out}");
        assert_eq!(out.matches("BIN_EXPR@").count(), 2, "{out}");
    }

    #[test]
    fn comparisons_do_not_chain_and_in_takes_a_list() {
        assert!(render("| where a<b").ends_with("--\n"));
        assert!(render("| where a<b<c").contains("unexpected token"));
        // A comparison after an `and` or `or` run does not chain either:
        // tree-sitter's comparison operands are additive expressions.
        for chained in [
            "| where a and b = c = d",
            "| where a or b < c > d",
            "| where a<b and c<d<e",
            "| eval x=a and b == c != d",
            "| where (a and b = c = d)",
        ] {
            assert!(!render(chained).ends_with("--\n"), "{chained}");
        }
        for valid in [
            "| where a<b and c<d",
            "| where a + b = c and d",
            "| where a * b = c or d = e",
            "| where a = b and c or d",
        ] {
            assert!(render(valid).ends_with("--\n"), "{valid}");
        }
        let out = render(r#"| where x IN ("a", b) and not y"#);
        assert!(out.contains("EXPR_LIST") && out.ends_with("--\n"), "{out}");
        let out = render("| where x IN `private_ranges` and not y");
        assert!(out.contains("MACRO_CALL") && out.ends_with("--\n"), "{out}");
        assert!(render("| where x IN y").contains("expected a list of values after `IN`"));
    }

    #[test]
    fn calls_booleans_and_templates() {
        let out = render("| eval a=if(x>1, true, false()), {f}=1, `m`");
        assert_eq!(out.matches("FUNCTION_CALL@").count(), 2, "{out}");
        assert_eq!(out.matches("BOOLEAN@").count(), 1, "{out}");
    }

    #[test]
    fn a_long_chain_stays_flat() {
        let source = format!("| where {}a", "a or ".repeat(30_000));
        let out = super::super::parse(&source);
        assert!(out.1.errors.is_empty(), "{:?}", out.1.errors.first());
    }
}
