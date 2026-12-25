//! Lists: order, repeats and parts, by hand.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Value, as_text, extreme, list_distinct, list_sort, slice};

fn shown(of: &[Value]) -> Vec<String> {
    let text = |v: &Value| as_text(v).unwrap_or_else(|| "missing".to_owned());
    of.iter().map(text).collect()
}

fn ints(of: &[i64]) -> Vec<Value> {
    of.iter().map(|n| Value::Int(*n)).collect()
}

fn mixed() -> Vec<Value> {
    vec![
        Value::Str("b".to_owned()),
        Value::Int(2),
        Value::Str("B".to_owned()),
        Value::Real(1.5_f64.to_bits()),
        Value::Real(2.0_f64.to_bits()),
        Value::Missing,
    ]
}

#[test]
fn numbers_stand_before_texts_and_ties_stay() {
    let of = list_sort(&mixed());
    assert_eq!(shown(&of), ["missing", "1.5", "2", "2", "B", "b"]);
    assert!(matches!(of[2], Value::Int(_)) && matches!(of[3], Value::Real(_)));
    let many: Vec<i64> = (0..500).map(|n| n * 7919 % 1009).collect();
    let mut sorted = many.clone();
    sorted.sort_unstable();
    assert_eq!(shown(&list_sort(&ints(&many))), shown(&ints(&sorted)));
}

#[test]
fn the_first_of_each_is_kept() {
    let of = list_distinct(&mixed());
    assert_eq!(shown(&of), ["b", "2", "B", "1.5", "missing"]);
    assert!(matches!(of[1], Value::Int(_)));
}

#[test]
fn the_least_and_the_greatest() {
    assert_eq!(shown(&[extreme(&ints(&[3, 1, 2]), false)]), ["1"]);
    assert_eq!(shown(&[extreme(&mixed(), true)]), ["b"]);
    assert_eq!(shown(&[extreme(&[].into(), true)]), ["missing"]);
}

#[test]
fn a_slice_counts_from_either_end() {
    let of = ints(&[0, 1, 2, 3]);
    let is = |start, count| shown(&slice(&of, start, count)).concat();
    assert_eq!(is(1, None), "123");
    assert_eq!(is(-2, None), "23");
    assert_eq!(is(-9, Some(2)), "01");
    assert_eq!(is(1, Some(2)), "12");
    assert_eq!(is(1, Some(-2)), "");
    assert_eq!(is(i64::MAX, Some(i64::MAX)), "");
    assert_eq!(is(i64::MIN, Some(i64::MAX)), "0123");
}
