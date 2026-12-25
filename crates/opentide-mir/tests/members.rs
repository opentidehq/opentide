//! Verus: out of scope (rule 1): tests.

use opentide_mir::{
    Value, coalesce, entries, get, list_concat, list_zip, most, to_json, type_name,
};

fn text(s: &str) -> Value {
    Value::Str(String::from(s))
}

fn map(of: Vec<(&str, Value)>) -> Value {
    Value::Map(of.into_iter().map(|(k, v)| (String::from(k), v)).collect())
}

fn shown(v: &Value) -> String {
    to_json(v)
}

#[test]
fn a_key_an_index_and_a_key_of_each() {
    let of = Value::List(vec![
        map(vec![("a", Value::Int(1))]),
        Value::Int(9),
        map(vec![("a", Value::List(vec![Value::Int(2), Value::Int(3)]))]),
    ]);
    assert_eq!(shown(&get(&of, &text("a"))), "[1,2,3]");
    assert_eq!(shown(&get(&of, &text("b"))), "null");
    assert_eq!(shown(&get(&of, &Value::Int(-2))), "9");
    assert_eq!(shown(&get(&of, &Value::Int(3))), "null");
    assert_eq!(
        shown(&get(&map(vec![("5", text("x"))]), &Value::Int(5))),
        "\"x\""
    );
}

#[test]
fn lists_put_together() {
    let (a, b) = (
        Value::List(vec![Value::Int(1), Value::Missing, Value::Int(2)]),
        Value::List(vec![text("x"), text("y")]),
    );
    let of = vec![a, b];
    assert_eq!(shown(&Value::List(list_concat(&of))), "[1,2,\"x\",\"y\"]");
    assert_eq!(
        shown(&Value::List(list_zip(&of))),
        "[[1,\"x\"],[null,\"y\"]]"
    );
}

#[test]
fn the_first_the_least_and_the_type() {
    let of = vec![Value::Missing, text(""), Value::Int(3)];
    assert_eq!(shown(&coalesce(&of, false)), "\"\"");
    assert_eq!(shown(&coalesce(&of, true)), "3");
    assert_eq!(shown(&most(&of, false)), "3");
    let with_list = vec![
        Value::Int(1),
        Value::List(vec![Value::Int(1), Value::Int(2)]),
    ];
    assert_eq!(shown(&most(&with_list, true)), "null");
    assert_eq!(type_name(&Value::List(vec![Value::Int(1)])), "int");
    assert_eq!(
        shown(&entries(&map(vec![
            ("a", Value::Int(1)),
            ("b", Value::Int(2))
        ]))),
        "[{\"a\":1},{\"b\":2}]"
    );
}
