//! Whether two parts of a query are one expression.
//!
//! Verus: pending #5242

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Says, Sign};

/// Whether two expressions of the query `text` are the same but for where they
/// are written: they say the same, part by part, with each column by its exact
/// name. A part whose tree does not hold all it says is the same as its copy
/// where both are written the same: a parameter with a name or a number, a name
/// with one in it, the options of a call, a query after `IN`. Tuples after
/// `IN`, what is too deep and what did not parse are the same as none.
// unproved(pending #5242)
pub(super) fn same(text: &str, a: &Expr, b: &Expr) -> bool {
    match (&a.says, &b.says) {
        (Says::Null, Says::Null) | (Says::Star, Says::Star) => true,
        (Says::Bool(a), Says::Bool(b)) => *a == *b,
        // The units of a span, and the `e` of a number, are of either case.
        (Says::Number(a), Says::Number(b)) => any_case(a, b),
        (Says::Interval(a, unit), Says::Interval(b, other)) => *a == *b && any_case(unit, other),
        (Says::Text(Some(a)), Says::Text(Some(b))) | (Says::Name(Some(a)), Says::Name(Some(b))) => {
            *a == *b
        }
        (Says::Minus(a), Says::Minus(b)) | (Says::Not(a), Says::Not(b)) => same(text, a, b),
        (Says::List(a), Says::List(b)) => same_items(text, a, b),
        (Says::Chain(a, rest), Says::Chain(b, others)) => {
            same(text, a, b) && same_chain(text, rest, others)
        }
        (Says::Cast(a, to), Says::Cast(b, other)) => *to == *other && same(text, a, b),
        (Says::Call(a), Says::Call(b)) => a.name == b.name && same_each(text, &a.args, &b.args),
        (Says::All(a), Says::All(b)) | (Says::Any(a), Says::Any(b)) => same_each(text, a, b),
        (Says::Compare(operator, a, b), Says::Compare(other, c, d)) => {
            *operator == *other && same(text, a, c) && same(text, b, d)
        }
        (Says::In(a, not, parts), Says::In(b, other, others)) => {
            *not == *other && same(text, a, b) && same_each(text, parts, others)
        }
        (Says::IsNull(a, not), Says::IsNull(b, other)) => *not == *other && same(text, a, b),
        (Says::Like(a), Says::Like(b)) => {
            a.is_not == b.is_not
                && a.is_regex == b.is_regex
                && same(text, &a.of, &b.of)
                && same_each(text, &a.patterns, &b.patterns)
        }
        (Says::Match(a, b), Says::Match(c, d)) => same(text, a, c) && same(text, b, d),
        (Says::Parameter, Says::Parameter)
        | (Says::Options, Says::Options)
        | (Says::Name(None), Says::Name(None)) => written_same(text, a, a.at, b.at),
        (Says::InQuery(of, not, query), Says::InQuery(other_of, other, others)) => {
            *not == *other && same(text, of, other_of) && written_same(text, a, query.at, others.at)
        }
        _ => false,
    }
}

/// Whether two lists of expressions are the same, place by place.
// unproved(pending #5242)
fn same_each(text: &str, a: &[Expr], b: &[Expr]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !same(text, &a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the items of `[1, -2]`.
// unproved(pending #5242)
fn same_items(text: &str, a: &[(bool, Expr)], b: &[(bool, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].0 != b[i].0 || !same(text, &a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// The same of the signs and values that follow the first of a chain.
// unproved(pending #5242)
fn same_chain(text: &str, a: &[(Sign, Expr)], b: &[(Sign, Expr)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].0 != b[i].0 || !same(text, &a[i].1, &b[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two parts of the query, in the expression `of`, are written the same
/// and have one value: a `?` without a name or a number is another value each
/// time.
// unproved(pending #5242)
fn written_same(text: &str, of: &Expr, a: ByteSpan, b: ByteSpan) -> bool {
    let (Some(a), Some(b)) = (text.get(a.start..a.end), text.get(b.start..b.end)) else {
        return false;
    };
    a == b && !(of.has_parameter && has_anonymous(a))
}

/// Whether a `?` or `??` stands with no name or number after it. One in a string
/// counts too.
// unproved(pending #5242)
fn has_anonymous(written: &str) -> bool {
    let mut rest = written;
    while let Some(at) = rest.find('?') {
        rest = rest.split_at(at).1.trim_start_matches('?');
        if !rest.starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_') {
            return true;
        }
    }
    false
}

/// Whether two texts differ in the case of ASCII letters at most.
fn any_case(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
}

#[cfg(test)]
mod tests {
    use opentide_esql::reading::{Does, read};

    use super::same;

    /// Whether two expressions of one query are the same.
    #[expect(clippy::panic, reason = "a test helper: a panic fails the test")]
    fn alike(a: &str, b: &str) -> bool {
        let text = format!("FROM t | EVAL a = {a}, b = {b}");
        let query = read(&text).expect("it parses").expect("a query");
        let Some(Does::Eval(fields)) = query.main.steps.get(1).map(|step| &step.does) else {
            panic!("no EVAL: {text}");
        };
        same(&text, &fields[0].value, &fields[1].value)
    }

    #[test]
    fn a_part_the_tree_does_not_hold_is_the_same_as_its_copy() {
        for of in [
            "?_tstart",
            "?1",
            "??column",
            "BUCKET(ts, 100, ?_tstart, ?_tend)",
            "MATCH(a, \"b\", {\"boost\": 2})",
            "a IN (FROM u | WHERE b == ?c | KEEP b)",
            "a IN (FROM u | WHERE b == \"?\" | KEEP b)",
        ] {
            assert!(alike(of, of), "{of}");
        }
    }

    #[test]
    fn it_is_no_other_that_is_written_otherwise() {
        for (a, b) in [
            // A column's name has its letter case.
            ("Foo", "foo"),
            ("BUCKET(Foo, 10)", "BUCKET(foo, 10)"),
            ("a::integer", "a::long"),
            ("a - 1", "a + 1"),
            ("a < 1", "a > 1"),
            ("?_tstart", "?_tend"),
            ("??one", "??two"),
            (
                "MATCH(a, \"b\", {\"boost\": 2})",
                "MATCH(a, \"b\", {\"boost\": 3})",
            ),
            ("a IN (FROM u | KEEP b)", "a IN (FROM u | KEEP c)"),
            ("a IN (FROM u | KEEP b)", "a NOT IN (FROM u | KEEP b)"),
            ("a IN (FROM u | KEEP b)", "c IN (FROM u | KEEP b)"),
        ] {
            assert!(!alike(a, b), "{a} and {b}");
        }
    }

    /// A `?` without a name is the next value of the request each time.
    #[test]
    fn an_anonymous_parameter_is_the_same_as_none() {
        for of in [
            "?",
            "ABS(?)",
            "a + ?",
            "BUCKET(ts, 100, ?, ?_tend)",
            "a IN (FROM u | WHERE b == ? | KEEP b)",
        ] {
            assert!(!alike(of, of), "{of}");
        }
    }
}
