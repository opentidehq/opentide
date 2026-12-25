//! What a call gives, and what it refuses.
//!
//! Verus: out of scope (rule 1): tests.

use opentide_mir::{Choice, Ended, Environment, Function, Kernel, Lacks, Value, call, to_json};
use opentide_semantics::words::OnFail;

fn nothing() -> Environment {
    Environment {
        references: Vec::new(),
        boxes: Vec::new(),
        open: Vec::new(),
        pick: None,
        exact: false,
        budget: None,
    }
}

fn text(s: &str) -> Value {
    Value::Str(s.to_owned())
}

/// The value as JSON, or what it needs that nobody gave.
fn made(f: &Function, args: &Vec<Value>, each_element: bool) -> String {
    match call(&nothing(), f, args, each_element, None) {
        Ok(v) => to_json(&v),
        Err(Ended::Lacks(Lacks::Function(Kernel::RealFunction))) => "a real function".to_owned(),
        Err(Ended::Lacks(Lacks::Module)) => "a module".to_owned(),
        Err(_) => "another".to_owned(),
    }
}

#[test]
fn a_function_of_one_value_takes_a_list_only_element_by_element() {
    let f = Function::Reverse;
    let list = || vec![Value::List(vec![text("ab"), Value::Missing, text("cd")])];
    let one = vec![Value::List(vec![text("ab")])];
    assert_eq!(made(&f, &one, false), "\"ba\"");
    assert_eq!(made(&f, &list(), false), "null");
    assert_eq!(made(&f, &list(), true), "[\"ba\",\"dc\"]");
}

#[test]
fn a_missing_argument_gives_missing_or_the_text_it_prints() {
    let args = vec![text("a"), Value::Missing];
    let plain = Function::Concat {
        missing: Choice::Set("spread".to_owned()),
    };
    let printing = Function::Concat {
        missing: Choice::Set("-".to_owned()),
    };
    assert_eq!(made(&plain, &args, false), "null");
    assert_eq!(made(&printing, &args, false), "\"a-\"");
    assert_eq!(made(&plain, &Vec::new(), false), "\"\"");
}

#[test]
fn what_is_not_computed_is_refused_by_name() {
    let sqrt = Function::Sqrt;
    assert_eq!(made(&sqrt, &vec![Value::Int(4)], false), "a real function");
    // As many arguments as the function takes, or no answer.
    assert_eq!(made(&sqrt, &Vec::new(), false), "a module");
}

#[test]
fn a_text_is_read_as_json() {
    let parse = Function::ParseJson {
        on_fail: Choice::Set(OnFail::Missing),
    };
    let written = "[1,\"a\",{\"b\":2.5}]";
    assert_eq!(made(&parse, &vec![text(written)], false), written);
}
