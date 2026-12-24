//! How values stand to each other, against what the standard library says of
//! numbers and texts.
//!
//! Verus: out of scope (rule 1): tests

use std::cmp::Ordering;

use opentide_mir::{Value, same_key, stand};

fn real(x: f64) -> Value {
    Value::Real(x.to_bits())
}

fn text(s: &str) -> Value {
    Value::Str(s.to_owned())
}

const DOUBLES: [f64; 15] = [
    0.0,
    -0.0,
    5e-324,
    -5e-324,
    2.225_073_858_507_201_4e-308,
    0.1,
    0.5,
    1.0,
    1.5,
    -1.5,
    9_007_199_254_740_992.0,
    9_223_372_036_854_775_808.0,
    -9_223_372_036_854_775_808.0,
    f64::MAX,
    f64::NEG_INFINITY,
];

const WHOLES: [i64; 9] = [
    0,
    1,
    -1,
    2,
    9_007_199_254_740_992,
    9_007_199_254_740_993,
    i64::MAX,
    i64::MIN,
    i64::MIN + 1,
];

/// A whole number against a double, by way of the double's whole part.
fn exact(n: i64, x: f64) -> Ordering {
    if x >= 9_223_372_036_854_775_808.0 {
        return Ordering::Less;
    }
    if x < -9_223_372_036_854_775_808.0 {
        return Ordering::Greater;
    }
    #[expect(clippy::cast_possible_truncation, reason = "it fits, as just checked")]
    let whole = x.trunc() as i64;
    let rest = if x.fract() > 0.0 {
        Ordering::Less
    } else if x.fract() < 0.0 {
        Ordering::Greater
    } else {
        Ordering::Equal
    };
    n.cmp(&whole).then(rest)
}

#[test]
fn doubles_stand_as_numbers() {
    for a in DOUBLES {
        for b in DOUBLES {
            assert_eq!(
                Some(stand(&real(a), &real(b))),
                a.partial_cmp(&b),
                "{a} {b}"
            );
        }
    }
}

#[test]
fn whole_numbers_and_doubles_compare_exactly() {
    for n in WHOLES {
        for x in DOUBLES {
            assert_eq!(stand(&Value::Int(n), &real(x)), exact(n, x), "{n} {x}");
            assert_eq!(
                stand(&real(x), &Value::Int(n)),
                exact(n, x).reverse(),
                "{x} {n}"
            );
        }
    }
    assert!(same_key(&Value::Int(1), &real(1.0)));
    assert!(!same_key(
        &Value::Int(9_007_199_254_740_993),
        &real(9_007_199_254_740_992.0)
    ));
}

#[test]
fn a_list_of_one_is_its_value() {
    let nested = Value::List(vec![Value::List(vec![text("a")])]);
    assert!(same_key(&nested, &text("a")));
    assert!(!same_key(&Value::List(vec![]), &Value::Missing));
}

#[test]
fn types_and_parts_have_an_order() {
    let ascending = [
        Value::Missing,
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(7),
        Value::Duration(-1),
        Value::Time(0),
        Value::Ip(false, 9),
        Value::Ip(true, 1),
        text(""),
        text("B"),
        text("a"),
        text("a\u{ffff}"),
        text("a\u{10000}"),
        Value::List(vec![]),
        Value::List(vec![Value::Int(1), Value::Int(2)]),
        Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(0)]),
        Value::List(vec![Value::Int(1), Value::Int(3)]),
        Value::Map(vec![("a".to_owned(), Value::Int(2))]),
        Value::Map(vec![("b".to_owned(), Value::Int(1))]),
    ];
    for (i, a) in ascending.iter().enumerate() {
        for (k, b) in ascending.iter().enumerate() {
            assert_eq!(stand(a, b), i.cmp(&k), "{i} {k}");
        }
    }
}
