//! The JSON reader beside another one, and at its depth limit. The proof says
//! that it reads what the formal definition reads; these say that the
//! definition reads JSON.

use opentide_mir::{DEEPEST, Json, Kind, read_text};
use proptest::prelude::*;
use serde_json::Value;

/// A value as `serde_json` has it: the last of two members with one name, and
/// a double for a whole number that 64 bits do not hold.
fn plain(j: &Json) -> Value {
    match &j.kind {
        Kind::Null => Value::Null,
        Kind::Bool(b) => Value::from(*b),
        Kind::Int(n) => Value::from(*n),
        Kind::Huge(minus, digits) => {
            let n = digits.parse().unwrap_or(f64::NAN);
            Value::from(if *minus { -n } else { n })
        }
        Kind::Real(bits) => Value::from(f64::from_bits(*bits)),
        Kind::Str(s) => Value::from(s.as_str()),
        Kind::List(of) => of.iter().map(plain).collect(),
        Kind::Object(of) => Value::Object(of.iter().map(|(k, v)| (k.clone(), plain(v))).collect()),
    }
}

/// Whether two values are the same, a number within what two ways to round a
/// text's digits may differ by.
fn same(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Number(a), Value::Number(b)) => {
            let (Some(a), Some(b)) = (a.as_f64(), b.as_f64()) else {
                return false;
            };
            (a - b).abs() <= a.abs() * 1e-15 || a.abs().max(b.abs()) < 1e-300
        }
        (Value::Array(a), Value::Array(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
        }
        (Value::Object(a), Value::Object(b)) => {
            a.len() == b.len()
                && a.iter()
                    .all(|(k, v)| b.get(k).is_some_and(|other| same(v, other)))
        }
        _ => a == b,
    }
}

fn agrees(text: &str) {
    match (read_text(text), serde_json::from_str::<Value>(text)) {
        (Ok(ours), Ok(theirs)) => assert!(same(&plain(&ours), &theirs), "{text}"),
        (Err(at), Err(_)) => assert!(at <= text.chars().count(), "{text}"),
        // A whole number past every double is a number here, and too long there.
        (Ok(_), Err(why)) if why.to_string().contains("number out of range") => {}
        (ours, theirs) => panic!("{text}: {:?} here, {theirs:?} there", ours.err()),
    }
}

#[test]
fn texts_that_are_nearly_json_are_read_as_another_reader_reads_them() {
    for text in [
        "",
        " ",
        "null",
        " null ",
        "nul",
        "nullx",
        "true",
        "false",
        "0",
        "-0",
        "00",
        "01",
        "-",
        "+1",
        "1.",
        "1.5",
        ".5",
        "1e3",
        "1E+3",
        "1e-3",
        "1e",
        "1e+",
        "1.5e2x",
        "1e999",
        "-1e999",
        "0.0",
        "9223372036854775807",
        "9223372036854775808",
        "-9223372036854775808",
        "-9223372036854775809",
        "18446744073709551616",
        "123456789012345678901234567890",
        "\"\"",
        "\"a",
        "\"a\nb\"",
        "\"\\n\\t\\\"\\\\\\/\\b\\f\\r\"",
        "\"\\x\"",
        "\"\\u00e9\"",
        "\"\\ud83d\\ude00\"",
        "\"\\ud83d\"",
        "\"\\ude00\"",
        "\"\\ud83d\\u0041\"",
        "\"\\u12\"",
        "\"\\u12G4\"",
        "\"\u{7f}\u{1f600}\"",
        "[]",
        "[ ]",
        "[1]",
        "[1,]",
        "[,1]",
        "[1 2]",
        "[1",
        "[1,2 , 3 ]",
        "{}",
        "{ }",
        "{\"a\":1}",
        "{\"a\" : 1 , \"b\":[{}]}",
        "{\"a\":1,}",
        "{a:1}",
        "{\"a\"}",
        "{\"a\":}",
        "{\"a\":1 \"b\":2}",
        "{\"a\":1,\"a\":2}",
        "[]]",
        "\u{a0}1",
        "\u{feff}1",
    ] {
        agrees(text);
    }
}

#[test]
fn a_problem_says_where_it_is() {
    for (text, at) in [
        ("[1, 2,, 3]", 6),
        ("{\"é\": tru}", 6),
        ("\"abc", 4),
        ("1 2", 2),
        ("", 0),
    ] {
        assert_eq!(read_text(text).err(), Some(at), "{text}");
    }
}

#[test]
fn a_value_knows_where_it_stands() {
    let Kind::Object(of) = read_text(" {\"é\": [true, 7]}").unwrap().kind else {
        panic!("an object")
    };
    let Kind::List(items) = &of[0].1.kind else {
        panic!("a list")
    };
    assert_eq!((of[0].1.at, items[0].at, items[1].at), (7, 8, 14));
}

/// The deepest text is read, and dropped, on a thread's 2 MiB stack.
#[test]
fn a_text_nests_to_the_limit_and_no_deeper() {
    let nested = |deep: usize| format!("{}1{}", "[{\"a\":".repeat(deep / 2), "}]".repeat(deep / 2));
    let run = move || {
        // The number is a level of its own.
        assert!(read_text(&nested(DEEPEST - 2)).is_ok());
        assert!(read_text(&nested(DEEPEST)).is_err());
        assert!(read_text(&"[".repeat(1_000_000)).is_err());
    };
    let small = std::thread::Builder::new().stack_size(2 << 20);
    small.spawn(run).unwrap().join().unwrap();
}

fn any_json() -> impl Strategy<Value = Value> {
    let leaf = prop_oneof![
        Just(Value::Null),
        any::<bool>().prop_map(Value::from),
        any::<i64>().prop_map(Value::from),
        any::<f64>().prop_map(Value::from),
        any::<String>().prop_map(Value::from),
    ];
    leaf.prop_recursive(5, 40, 6, |inner| {
        prop_oneof![
            proptest::collection::vec(inner.clone(), 0..6).prop_map(Value::from),
            proptest::collection::vec((any::<String>(), inner), 0..6)
                .prop_map(|of| Value::Object(of.into_iter().collect())),
        ]
    })
}

proptest! {
    #[test]
    fn any_value_is_read_back(v in any_json(), pretty in any::<bool>()) {
        let text = if pretty { serde_json::to_string_pretty(&v) } else { serde_json::to_string(&v) };
        agrees(&text.unwrap());
    }

    /// Text made of JSON's own pieces, most of it wrong.
    #[test]
    fn any_mixture_is_read_as_another_reader_reads_it(
        of in proptest::collection::vec(
            prop::sample::select(vec![
                "[", "]", "{", "}", ",", ":", "\"", "\\", "\\u", "d83d", "de00", "null", "true",
                "1", "0", "-", ".", "e", "+", " ", "\n", "a", "\"a\"", "\"a\":", "é",
            ]),
            0..12,
        ),
    ) {
        agrees(&of.concat());
    }
}
