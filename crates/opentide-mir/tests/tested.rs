//! A test's value, by operator and option.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{Comparison, Operator, Testing, Value, test, to_json};
use opentide_semantics::truth::Truth;
use opentide_semantics::words::{As, Case, Elements, Quantor, Wildcards};

fn plain(op: Operator) -> Testing {
    Testing {
        by: Comparison {
            op,
            case: Case::Exact,
            convert: None,
        },
        matches: Quantor::Any,
        elements: Elements::Any,
        negated: false,
        missing: Truth::Unknown,
        both_missing: Truth::Unknown,
    }
}

fn converting(op: Operator, to: As) -> Testing {
    let mut of = plain(op);
    of.by.convert = Some(to);
    of
}

fn text(s: &str) -> Value {
    Value::Str(s.to_owned())
}

fn list(of: &[&str]) -> Value {
    Value::List(of.iter().map(|s| text(s)).collect())
}

fn name(of: Elements) -> &'static str {
    match of {
        Elements::Any => "any",
        Elements::All => "all",
        Elements::Whole => "whole",
        Elements::Single => "single",
    }
}

/// What a test gives: `+`, `-` or `?`.
fn gives(of: Testing, tested: &Value, values: Vec<Value>) -> char {
    match test(of, tested, &values) {
        Ok(Truth::True) => '+',
        Ok(Truth::False) => '-',
        Ok(Truth::Unknown) => '?',
        Err(_) => '!',
    }
}

#[test]
fn a_text_starts_with_ends_with_or_contains_another() {
    let cases = [
        (Operator::Prefix, "power", '+'),
        (Operator::Prefix, "shell", '-'),
        (Operator::Prefix, "", '+'),
        (Operator::Suffix, "shell", '+'),
        (Operator::Suffix, "power", '-'),
        (Operator::Contains, "ersh", '+'),
        (Operator::Contains, "powershell", '+'),
        (Operator::Contains, "powershell.", '-'),
        (Operator::Contains, "Shell", '-'),
    ];
    for (op, v, is) in cases {
        assert_eq!(
            gives(plain(op), &text("powershell"), vec![text(v)]),
            is,
            "{v}"
        );
    }
}

/// Every text of `a` and `b` up to a length.
fn texts(longest: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut from = 0;
    for _ in 0..longest {
        let to = all.len();
        for i in from..to {
            for c in ["a", "b"] {
                let longer = format!("{}{c}", all[i]);
                all.push(longer);
            }
        }
        from = to;
    }
    all
}

/// A search that starts again inside what it has read misses nothing.
#[test]
fn a_text_that_repeats_itself_is_found() {
    for whole in texts(8) {
        for looked in texts(5) {
            let is = if whole.contains(&looked) { '+' } else { '-' };
            assert_eq!(
                gives(
                    plain(Operator::Contains),
                    &text(&whole),
                    vec![text(&looked)]
                ),
                is,
                "{looked} in {whole}"
            );
        }
    }
}

#[test]
fn a_pattern_has_wildcards_and_escapes() {
    let star = Wildcards::StarMark;
    let cases = [
        (star, "*.exe", "a.exe", '+'),
        (star, "*.exe", "a.exe ", '-'),
        (star, "a?c", "abc", '+'),
        (star, "a?c", "ac", '-'),
        (star, "a*b*c", "a--b--bc", '+'),
        (star, "a*b*c", "a--c--b", '-'),
        (star, r"a\*c", "a*c", '+'),
        (star, r"a\*c", "abc", '-'),
        (star, r"C:\Windows\*", r"C:\Windows*", '+'),
        (star, r"C:\\Windows\\*", r"C:\Windows\x", '+'),
        (star, "", "", '+'),
        (star, "**", "", '+'),
        (Wildcards::Star, "a?c", "a?c", '+'),
        (Wildcards::Star, "a?c", "abc", '-'),
        (Wildcards::Sql, "a_c%", "abcdef", '+'),
        (Wildcards::Sql, "a*", "abc", '-'),
    ];
    for (w, p, s, is) in cases {
        let of = plain(Operator::Glob(w));
        assert_eq!(gives(of, &text(s), vec![text(p)]), is, "{p} on {s}");
    }
}

#[test]
fn a_pattern_of_many_wildcards_ends_soon() {
    let (p, s) = ("a*".repeat(60) + "b", "a".repeat(4000));
    let of = plain(Operator::Glob(Wildcards::Star));
    assert_eq!(gives(of, &text(&s), vec![text(&p)]), '-');
}

#[test]
fn letter_case_is_folded_as_asked() {
    let mut of = plain(Operator::Eq);
    assert_eq!(gives(of, &text("Cmd"), vec![text("cMD")]), '-');
    of.by.case = Case::Ascii;
    assert_eq!(gives(of, &text("Cmd"), vec![text("cMD")]), '+');
    assert_eq!(gives(of, &text("É"), vec![text("é")]), '-');
    of.by.case = Case::Simple;
    assert_eq!(gives(of, &text("Cmd"), vec![text("cMD")]), '+');
    assert_eq!(gives(of, &text("É"), vec![text("é")]), '+');
    assert_eq!(gives(of, &text("ß"), vec![text("SS")]), '-');
    of.by.case = Case::Full;
    assert_eq!(gives(of, &text("ß"), vec![text("SS")]), '+');
    assert_eq!(gives(of, &text("ς"), vec![text("Σ")]), '+');
    of.by.op = Operator::Suffix;
    assert_eq!(gives(of, &text("Fuß"), vec![text("S")]), '+');
    of.by.op = Operator::Glob(Wildcards::Star);
    of.by.case = Case::Ascii;
    assert_eq!(gives(of, &text("CMD.exe"), vec![text("cmd*")]), '+');
}

#[test]
fn values_of_two_types_have_no_order_unless_converted() {
    let ten = || vec![Value::Int(10)];
    assert_eq!(gives(plain(Operator::Lt), &text("9"), ten()), '?');
    assert_eq!(gives(plain(Operator::Eq), &text("10"), ten()), '-');
    for (to, is) in [(As::Number, '+'), (As::Str, '-'), (As::Auto, '+')] {
        assert_eq!(gives(converting(Operator::Lt, to), &text("9"), ten()), is);
    }
    let of = converting(Operator::Lt, As::Auto);
    assert_eq!(gives(of, &text("9a"), ten()), '-');
    let of = converting(Operator::Eq, As::Number);
    for (s, is) in [
        ("10", '+'),
        ("+1e1", '+'),
        ("10.", '+'),
        (" 10", '?'),
        ("1e", '?'),
        ("", '?'),
        (".", '?'),
    ] {
        assert_eq!(gives(of, &text(s), ten()), is, "{s:?}");
    }
    for (op, is) in [
        (Operator::Lt, '-'),
        (Operator::Le, '+'),
        (Operator::Gt, '-'),
        (Operator::Ge, '+'),
    ] {
        assert_eq!(gives(plain(op), &Value::Int(10), ten()), is);
    }
}

#[test]
fn both_sides_convert_to_a_boolean_a_time_or_an_address() {
    let of = converting(Operator::Eq, As::Bool);
    assert_eq!(gives(of, &text("TRUE"), vec![Value::Bool(true)]), '+');
    assert_eq!(gives(of, &text("yes"), vec![Value::Bool(true)]), '?');
    let of = converting(Operator::Lt, As::Time);
    let day = "2026-01-02T00:00:00Z";
    let same = "2026-01-02T01:00:00+01:00";
    assert_eq!(
        gives(of, &text("2026-01-01T00:00:00Z"), vec![text(day)]),
        '+'
    );
    assert_eq!(gives(of, &text(same), vec![text(day)]), '-');
    assert_eq!(gives(of, &Value::Int(1), vec![text(day)]), '?');
    let of = converting(Operator::Eq, As::Ip);
    assert_eq!(gives(of, &text("0:0::1"), vec![text("::1")]), '+');
    assert_eq!(gives(of, &text("10.0.0.0/8"), vec![text("10.0.0.0")]), '?');
}

#[test]
fn an_address_is_in_a_network() {
    let of = plain(Operator::Cidr);
    for (a, n, is) in [
        ("10.1.2.3", "10.0.0.0/8", '+'),
        ("11.1.2.3", "10.0.0.0/8", '-'),
        ("10.1.2.3", "10.9.9.9/8", '+'),
        ("10.1.2.3", "10.1.2.3", '+'),
        ("10.1.2.3", "0.0.0.0/0", '+'),
        ("::1", "0.0.0.0/0", '-'),
        ("2001:db8::1", "2001:db8::/32", '+'),
        ("2001:db9::1", "2001:db8::/32", '-'),
        ("10.0.0.0/8", "10.0.0.0/8", '?'),
        ("host", "10.0.0.0/8", '?'),
    ] {
        assert_eq!(gives(of, &text(a), vec![text(n)]), is, "{a} in {n}");
    }
}

#[test]
fn a_list_is_tested_as_its_option_says() {
    let of = |elements, matches| Testing {
        elements,
        matches,
        ..plain(Operator::Eq)
    };
    let two = || list(&["a", "b"]);
    let (any, all) = (Quantor::Any, Quantor::All);
    assert_eq!(gives(of(Elements::Any, any), &two(), vec![text("a")]), '+');
    assert_eq!(gives(of(Elements::All, any), &two(), vec![text("a")]), '-');
    assert_eq!(gives(of(Elements::All, any), &two(), vec![two()]), '+');
    assert_eq!(gives(of(Elements::Any, all), &two(), vec![two()]), '-');
    assert_eq!(
        gives(of(Elements::Single, any), &two(), vec![text("a")]),
        '?'
    );
    assert_eq!(gives(of(Elements::Whole, any), &two(), vec![two()]), '+');
    assert_eq!(
        gives(of(Elements::Any, any), &list(&[]), vec![text("a")]),
        '?'
    );
    assert_eq!(gives(of(Elements::Any, any), &text("a"), Vec::new()), '-');
    assert_eq!(gives(of(Elements::Any, all), &text("a"), Vec::new()), '+');
}

/// "With none, there is nothing to compare: `any` is false and `all` true,
/// whatever the tested value is."
#[test]
fn a_test_without_values_is_decided_whatever_is_tested() {
    let tested = [
        text("a"),
        list(&[]),
        list(&["a"]),
        list(&["a", "b"]),
        Value::Missing,
    ];
    for v in &tested {
        for elements in [
            Elements::Any,
            Elements::All,
            Elements::Whole,
            Elements::Single,
        ] {
            for (matches, gave, negated) in [(Quantor::Any, '-', '+'), (Quantor::All, '+', '-')] {
                let mut of = Testing {
                    elements,
                    matches,
                    ..plain(Operator::Eq)
                };
                assert_eq!(
                    gives(of, v, Vec::new()),
                    gave,
                    "{} {}",
                    to_json(v),
                    name(elements)
                );
                of.negated = true;
                assert_eq!(
                    gives(of, v, Vec::new()),
                    negated,
                    "{} {}",
                    to_json(v),
                    name(elements)
                );
            }
        }
    }
}

/// What counts as missing on either side: under `single` a list of several is,
/// and an empty list never is.
#[test]
fn both_sides_are_missing_as_the_option_counts_lists() {
    let of = |elements| Testing {
        elements,
        both_missing: Truth::True,
        missing: Truth::False,
        ..plain(Operator::Eq)
    };
    let (two, none) = (|| list(&["a", "b"]), || list(&[]));
    for elements in [Elements::Any, Elements::All, Elements::Whole] {
        assert_eq!(gives(of(elements), &two(), vec![Value::Missing]), '-');
    }
    assert_eq!(
        gives(of(Elements::Single), &two(), vec![Value::Missing]),
        '+'
    );
    assert_eq!(
        gives(of(Elements::Single), &Value::Missing, vec![two()]),
        '+'
    );
    assert_eq!(gives(of(Elements::Single), &two(), vec![two()]), '+');
    for elements in [
        Elements::Any,
        Elements::All,
        Elements::Whole,
        Elements::Single,
    ] {
        assert_eq!(
            gives(of(elements), &Value::Missing, vec![none()]),
            '-',
            "{}",
            name(elements)
        );
        assert_eq!(
            gives(of(elements), &none(), vec![Value::Missing]),
            '-',
            "{}",
            name(elements)
        );
    }
    // A list of one missing value is that value, also in a list.
    let one_missing = || Value::List(vec![Value::Missing]);
    assert_eq!(
        gives(of(Elements::Whole), &Value::Missing, vec![one_missing()]),
        '+'
    );
    let within = Value::List(vec![text("a"), one_missing()]);
    assert_eq!(gives(of(Elements::Any), &Value::Missing, vec![within]), '+');
}

#[test]
fn an_undecided_test_has_the_value_it_states_and_is_not_negated() {
    let mut of = plain(Operator::Eq);
    of.negated = true;
    of.missing = Truth::True;
    of.both_missing = Truth::False;
    assert_eq!(gives(of, &text("a"), vec![text("a")]), '-');
    assert_eq!(gives(of, &text("a"), vec![text("b")]), '+');
    assert_eq!(gives(of, &Value::Missing, vec![text("a")]), '+');
    assert_eq!(gives(of, &Value::Missing, vec![Value::Missing]), '-');
    let two = || vec![text("a"), Value::Missing];
    assert_eq!(gives(of, &text("a"), two()), '-');
    of.negated = false;
    of.missing = Truth::Unknown;
    assert_eq!(gives(of, &text("b"), two()), '?');
}

/// Every pattern and text of at most four characters, against the definition
/// read as it is written.
#[test]
fn short_patterns_match_as_the_definition_says() {
    fn whole(s: &[char], p: &[char]) -> bool {
        match p.split_first() {
            None => s.is_empty(),
            Some(('*', rest)) => whole(s, rest) || (!s.is_empty() && whole(&s[1..], p)),
            Some(('?', rest)) => !s.is_empty() && whole(&s[1..], rest),
            Some((c, rest)) => s.first() == Some(c) && whole(&s[1..], rest),
        }
    }
    fn words(of: &[char]) -> Vec<Vec<char>> {
        let mut all = vec![vec![]];
        let mut from = 0;
        for _ in 0..4 {
            let to = all.len();
            for i in from..to {
                for c in of {
                    let mut word = all[i].clone();
                    word.push(*c);
                    all.push(word);
                }
            }
            from = to;
        }
        all
    }
    let of = plain(Operator::Glob(Wildcards::StarMark));
    let texts = words(&['a', 'b']);
    for p in words(&['a', 'b', '*', '?']) {
        let pattern: String = p.iter().collect();
        for s in &texts {
            let s_text: String = s.iter().collect();
            let is = if whole(s, &p) { '+' } else { '-' };
            assert_eq!(
                gives(of, &text(&s_text), vec![text(&pattern)]),
                is,
                "{pattern} on {s_text}"
            );
        }
    }
}
