//! What a call gives, and what it refuses.
//!
//! Verus: out of scope (rule 1): tests.

use opentide_mir::{
    CaptureGroup, Choice, Ended, Environment, Function, Kernel, Lacks, Term, Value, call, to_json,
};
use opentide_semantics::words::{Case, Dialect, NoMatch, OnFail};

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
        Err(Ended::Lacks(Lacks::Depth)) => "depth".to_owned(),
        Err(Ended::Lacks(_)) => "another".to_owned(),
        Err(_) => "a failure".to_owned(),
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

/// What `parse_json` gives for a text, and what it does where it fails.
fn parsed(s: &str) -> (String, String) {
    let with = |on_fail| {
        let parse = Function::ParseJson {
            on_fail: Choice::Set(on_fail),
        };
        made(&parse, &vec![text(s)], false)
    };
    (with(OnFail::Missing), with(OnFail::Error))
}

#[test]
fn a_text_that_is_no_json_fails_as_the_call_says() {
    let fails = [
        "",
        "{a: 1}",
        "[1,]",
        "[1 2]",
        "{\"a\" 1}",
        "{\"a\":1 \"b\":2}",
        "\"a",
        "1 2",
        // A name twice, also where the values are the same or it stands deeper.
        "{\"a\":1,\"a\":2}",
        "{\"b\":0,\"a\":1,\"c\":2,\"a\":1}",
        "[{\"x\":{\"\":1,\"\":1}}]",
        // A number past the greatest double.
        "1e999",
        "[-1e999]",
        "{\"a\":2e308}",
    ];
    for s in fails {
        let wanted = ("null".to_owned(), "a failure".to_owned());
        assert_eq!(parsed(s), wanted, "{s}");
    }
    for whole in [format!("1{}", "0".repeat(309)), "9".repeat(400)] {
        assert_eq!(parsed(&whole).1, "a failure", "{whole}");
        assert_eq!(parsed(&format!("[-{whole}]")).1, "a failure", "{whole}");
    }
}

#[test]
fn a_name_may_stand_again_in_another_object() {
    let same = |s: &str| assert_eq!(parsed(s).1, s);
    same("[{\"a\":1},{\"a\":2}]");
    same("{\"a\":{\"a\":1,\"b\":2},\"b\":1.7976931348623157e+308}");
    // Its names are put in order.
    assert_eq!(
        parsed("{\"c\":1,\"a\":2,\"b\":3}").1,
        "{\"a\":2,\"b\":3,\"c\":1}"
    );
}

#[test]
fn a_text_that_nests_too_deep_is_not_said_to_fail() {
    let nested = |many| format!("{}1{}", "[".repeat(many), "]".repeat(many));
    let deep = ("depth".to_owned(), "depth".to_owned());
    assert_eq!(parsed(&nested(40)).1, nested(40));
    assert_eq!(parsed(&nested(100)), deep);
    assert_eq!(parsed(&format!("{{\"a\":{}}}", nested(100))), deep);
    // It is known to be no JSON before it gets there.
    assert_eq!(parsed(&format!("[1 {}]", nested(100))).1, "a failure");
    assert_eq!(parsed(&"[".repeat(20)).1, "a failure");
}

/// What `capture` gives for the names of `(?<k>[a-z]+)(=(?<v>[0-9]+))?`.
fn named(s: &str, no_match: NoMatch, all: bool, max: Option<u64>) -> String {
    let f = Function::Capture {
        pattern: "(?<k>[a-z]+)(=(?<v>[0-9]+))?".to_owned(),
        dialect: Choice::Set(Dialect::Pcre),
        case: Choice::Set(Case::Exact),
        flags: String::new(),
        group: Some(CaptureGroup::Named),
        no_match: Choice::Set(no_match),
        all: Choice::Set(all),
        max: max.map(Choice::Set),
    };
    made(&f, &vec![text(s)], false)
}

#[test]
fn all_named_groups_of_the_first_match() {
    let (missing, empty) = (NoMatch::Missing, NoMatch::Empty);
    let both = "{\"k\":\"a\",\"v\":\"1\"}";
    assert_eq!(named("a=1 b", missing, false, None), both);
    assert_eq!(named("a=1 b", empty, false, None), both);
    // A group that holds nothing.
    assert_eq!(named("b", missing, false, None), "{\"k\":\"b\"}");
    assert_eq!(named("b", empty, false, None), "{\"k\":\"b\",\"v\":\"\"}");
    // No match.
    assert_eq!(named("7", missing, false, None), "null");
    assert_eq!(named("7", empty, false, None), "{\"k\":\"\",\"v\":\"\"}");
}

#[test]
fn all_named_groups_of_each_match() {
    let (missing, empty) = (NoMatch::Missing, NoMatch::Empty);
    let two = "[{\"k\":\"a\",\"v\":\"1\"},{\"k\":\"b\"}]";
    assert_eq!(named("a=1 b", missing, true, None), two);
    assert_eq!(named("a=1 b", missing, true, Some(2)), two);
    assert_eq!(named("a=1 b", missing, true, Some(9)), two);
    assert_eq!(
        named("a=1 b", empty, true, None),
        "[{\"k\":\"a\",\"v\":\"1\"},{\"k\":\"b\",\"v\":\"\"}]"
    );
    assert_eq!(
        named("a=1 b", missing, true, Some(1)),
        "[{\"k\":\"a\",\"v\":\"1\"}]"
    );
    assert_eq!(named("7", missing, true, None), "null");
    assert_eq!(named("7", empty, true, None), "[]");
}

#[test]
fn an_origin_is_read_like_an_argument() {
    let bin = |of: Value, origin: Result<Value, Ended>, each_element| {
        let f = Function::Bin {
            width: Choice::Set(Value::Int(5)),
            origin: Some(Box::new(Term::Now)),
        };
        match call(&nothing(), &f, &vec![of], each_element, Some(&origin)) {
            Ok(v) => to_json(&v),
            Err(Ended::Run) => "a failure".to_owned(),
            Err(_) => "another".to_owned(),
        }
    };
    let list = || Value::List(vec![Value::Int(7), Value::Int(12)]);
    let several = || Ok(Value::List(vec![Value::Int(1), Value::Int(2)]));
    assert_eq!(bin(Value::Int(7), Ok(Value::Int(1)), false), "6");
    assert_eq!(bin(list(), Ok(Value::Int(1)), true), "[6,11]");
    // A list of one is its element.
    let one = Ok(Value::List(vec![Value::Int(1)]));
    assert_eq!(bin(list(), one, true), "[6,11]");
    let values: [fn() -> Value; 4] = [
        || Value::Missing,
        || Value::Int(7),
        || Value::List(vec![]),
        || Value::List(vec![Value::Int(7), Value::Int(12)]),
    ];
    for of in values {
        for each_element in [false, true] {
            let made = |origin| bin(of(), origin, each_element);
            assert_eq!(made(Err(Ended::Run)), "a failure");
            assert_eq!(made(Ok(Value::Missing)), "null");
            assert_eq!(made(several()), "null");
        }
    }
}

/// What `capture` gives for the named groups of a pattern.
fn names_of(pattern: &str, dialect: Dialect, s: &str, no_match: NoMatch, all: bool) -> String {
    let f = Function::Capture {
        pattern: pattern.to_owned(),
        dialect: Choice::Set(dialect),
        case: Choice::Set(Case::Exact),
        flags: String::new(),
        group: Some(CaptureGroup::Named),
        no_match: Choice::Set(no_match),
        all: Choice::Set(all),
        max: None,
    };
    made(&f, &vec![text(s)], false)
}

#[test]
fn a_map_of_named_groups_may_hold_none_or_an_empty_text() {
    let of = |p, s, no_match, all| names_of(p, Dialect::Pcre, s, no_match, all);
    let (missing, empty) = (NoMatch::Missing, NoMatch::Empty);
    // A group that matched the empty text holds it.
    assert_eq!(of("k(?<v>[0-9]*)", "k", missing, false), "{\"v\":\"\"}");
    // A match in which no group holds anything is still a match.
    assert_eq!(of("x(?<v>[0-9])?", "x", missing, false), "{}");
    assert_eq!(
        of("x(?<v>[0-9])?", "x x1", missing, true),
        "[{},{\"v\":\"1\"}]"
    );
    // A pattern that names no group.
    assert_eq!(of("x", "x", missing, false), "{}");
    assert_eq!(of("x", "7", empty, false), "{}");
    assert_eq!(of("x", "7", missing, false), "null");
    // Every name, not the first two.
    let three = of("(?<a>.)(?<b>.)(?<c>.)", "xyz", missing, false);
    assert_eq!(three, "{\"a\":\"x\",\"b\":\"y\",\"c\":\"z\"}");
}

#[test]
fn each_match_of_named_groups_is_read_in_oniguruma() {
    let got = names_of(
        "(?<k>[a-z])",
        Dialect::Oniguruma,
        "a b",
        NoMatch::Missing,
        true,
    );
    assert_eq!(got, "[{\"k\":\"a\"},{\"k\":\"b\"}]");
}
