//! Whether two parts of a query are one expression.
//!
//! Verus: pending #5242

use opentide_esql::reading::{Expr, Says, Sign};

/// Whether two expressions are the same but for where they are written: they
/// say the same, part by part, with each column by its exact name. A part whose
/// tree does not hold all it says is the same as none: a parameter, the options
/// of a call, a query or tuples after `IN`, what is too deep or did not parse.
// unproved(pending #5242)
pub(super) fn same(a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::Null, Says::Null) | (Says::Star, Says::Star) => true,
        (Says::Bool(a), Says::Bool(b)) => *a == *b,
        // The units of a span, and the `e` of a number, are of either case.
        (Says::Number(a), Says::Number(b)) => any_case(a, b),
        (Says::Interval(a, unit), Says::Interval(b, other)) => *a == *b && any_case(unit, other),
        (Says::Text(Some(a)), Says::Text(Some(b))) | (Says::Name(Some(a)), Says::Name(Some(b))) => {
            *a == *b
        }
        (Says::Minus(a), Says::Minus(b)) | (Says::Not(a), Says::Not(b)) => same(a, b),
        (Says::List(a), Says::List(b)) => same_items(a, b),
        (Says::Chain(a, rest), Says::Chain(b, others)) => same(a, b) && same_chain(rest, others),
        (Says::Cast(a, to), Says::Cast(b, other)) => *to == *other && same(a, b),
        (Says::Call(a), Says::Call(b)) => a.name == b.name && same_each(&a.args, &b.args),
        (Says::All(a), Says::All(b)) | (Says::Any(a), Says::Any(b)) => same_each(a, b),
        (Says::Compare(operator, a, b), Says::Compare(other, c, d)) => {
            *operator == *other && same(a, c) && same(b, d)
        }
        (Says::In(a, not, parts), Says::In(b, other, others)) => {
            *not == *other && same(a, b) && same_each(parts, others)
        }
        (Says::IsNull(a, not), Says::IsNull(b, other)) => *not == *other && same(a, b),
        (Says::Like(a), Says::Like(b)) => {
            a.is_not == b.is_not
                && a.is_regex == b.is_regex
                && same(&a.of, &b.of)
                && same_each(&a.patterns, &b.patterns)
        }
        (Says::Match(a, b), Says::Match(c, d)) => same(a, c) && same(b, d),
        _ => false,
    }
}

/// Whether two lists of expressions are the same, place by place.
// unproved(pending #5242)
fn same_each(a: &[Expr], b: &[Expr]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !same(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the items of `[1, -2]`.
// unproved(pending #5242)
fn same_items(a: &[(bool, Expr)], b: &[(bool, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].0 != b[i].0 || !same(&a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the signs and values that follow the first of a chain.
// unproved(pending #5242)
fn same_chain(a: &[(Sign, Expr)], b: &[(Sign, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].0 != b[i].0 || !same(&a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two texts differ in the case of ASCII letters at most.
// unproved(pending #5242)
fn any_case(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}
