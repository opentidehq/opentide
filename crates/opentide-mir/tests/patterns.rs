//! Regular expressions, against the answers of the engines themselves: PCRE2,
//! RE2, Java, Lucene, Rust's regex crate and Joni.
//!
//! Verus: out of scope (rule 1): tests

#![expect(
    clippy::unwrap_used,
    reason = "a case that does not load fails the test"
)]

use std::fs;
use std::path::Path;

use opentide_mir::{
    Asks, Case, Choice, Dialect, Ended, Environment, Function, Lacks, NoMatch, Sought, Spans,
    Value, call, find_matches, to_json,
};
use serde_json::Value as Json;

fn cases() -> Json {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-mir/regular-expressions.json");
    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap()
}

/// The pattern of a case.
fn sought(of: &Json) -> Sought<'_> {
    Sought {
        dialect: match of["dialect"].as_str().unwrap() {
            "re2" => Dialect::Re2,
            "pcre" => Dialect::Pcre,
            "java" => Dialect::Java,
            "rust" => Dialect::Rust,
            "oniguruma" => Dialect::Oniguruma,
            "kusto" => Dialect::Kusto,
            "lucene" => Dialect::Lucene,
            other => panic!("no dialect {other}"),
        },
        pattern: of["pattern"].as_str().unwrap(),
        flags: of["flags"].as_str().unwrap_or(""),
        case: match of["case"].as_str().unwrap_or("exact") {
            "exact" => Case::Exact,
            "ascii" => Case::Ascii,
            "simple" => Case::Simple,
            other => panic!("no case {other}"),
        },
    }
}

/// What is found, as a case writes it; what it needs when there is no answer.
fn found(of: Sought<'_>, asks: Asks, text: &str) -> Result<Vec<Spans>, String> {
    let text: Vec<char> = text.chars().collect();
    find_matches(of, asks, &text).map_err(|why| match why {
        Ended::Lacks(Lacks::Pattern(_)) => "not read".to_owned(),
        Ended::Lacks(Lacks::Budget) => "steps".to_owned(),
        _ => "another".to_owned(),
    })
}

#[test]
fn a_pattern_matches_where_its_engine_says() {
    let cases = cases();
    let cases = cases["matches"].as_array().unwrap();
    assert!(cases.len() >= 1382, "{} cases", cases.len());
    let mut wrong: Vec<String> = Vec::new();
    for case in cases {
        let of = sought(case);
        let text = case["text"].as_str().unwrap();
        let whole = case["whole"].as_bool().unwrap_or(false);
        let want: Vec<Spans> = serde_json::from_value(case["matches"].clone()).unwrap();
        // Of Oniguruma only the first match counts, and of Kusto where a pattern
        // can match nothing: the case says so.
        let first =
            matches!(of.dialect, Dialect::Oniguruma) || case["first"].as_bool().unwrap_or(false);
        let groups = match (whole, first) {
            (true, _) => Asks::Whole,
            (_, true) => Asks::First,
            _ => Asks::Groups,
        };
        let mut got = found(of, groups, text);
        if let (Ok(got), true) = (&mut got, first) {
            got.truncate(1);
        }
        let want_whole: Option<Option<(usize, usize)>> = want.first().map(|m| m[0]);
        // A test sees no group, and may read the pattern without them.
        let tested = found(of, if whole { Asks::Whole } else { Asks::Part }, text)
            .map(|m| m.first().map(|m| m[0]));
        // `Asks::Whole` reads no group either.
        let same = if whole {
            got.as_ref().map(|m| m.first().map(|m| m[0])) == Ok(want_whole)
        } else {
            got.as_ref() == Ok(&want)
        };
        if !same || tested != Ok(want_whole) {
            wrong.push(format!("{case}: {got:?}, tested {tested:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_pattern_that_engines_do_not_agree_on_is_not_read() {
    let cases = cases();
    let cases = cases["refused"].as_array().unwrap();
    assert!(cases.len() >= 100, "{} cases", cases.len());
    for case in cases {
        let of = sought(case);
        let asks = if matches!(of.dialect, Dialect::Oniguruma) {
            Asks::First
        } else {
            Asks::Groups
        };
        assert_eq!(found(of, asks, "a"), Err("not read".to_owned()), "{case}");
    }
}

/// What `capture` gives for a text within some steps.
fn captured(pattern: &str, text: &str, steps: u64) -> Result<String, String> {
    let env = Environment {
        references: Vec::new(),
        boxes: Vec::new(),
        open: Vec::new(),
        pick: None,
        exact: false,
        budget: Some(steps),
    };
    let f = Function::Capture {
        pattern: pattern.to_owned(),
        dialect: Choice::Set(Dialect::Pcre),
        case: Choice::Set(Case::Exact),
        flags: String::new(),
        group: None,
        no_match: Choice::Set(NoMatch::Missing),
        all: Choice::Set(false),
        max: None,
    };
    match call(&env, &f, &vec![Value::Str(text.to_owned())], false, None) {
        Ok(v) => Ok(to_json(&v)),
        Err(Ended::Lacks(Lacks::Budget)) => Err("steps".to_owned()),
        Err(_) => Err("another".to_owned()),
    }
}

#[test]
fn a_search_ends_or_says_that_its_steps_are_spent() {
    let long = "a".repeat(200);
    // With a back reference there are more ways to cut the text than anybody
    // can wait for.
    for pattern in ["(a*)*\\1b", "(a|a)*\\1b"] {
        let r = captured(pattern, &format!("{long}!"), 100_000);
        assert_eq!(r, Err("steps".to_owned()), "{pattern}");
    }
    // And where there are few, the answer comes.
    let r = captured("a.*a!", &format!("{long}!"), 100_000);
    assert_eq!(r, Ok(format!("\"{long}!\"")));
}

#[test]
fn what_leads_nowhere_is_tried_once() {
    // The steps grow as the text does, about fifteen for each character at most,
    // and not as its square or worse: a search goes over the text about once
    // before it remembers.
    for length in [2_000, 20_000] {
        let long = "a".repeat(length);
        let steps = length as u64 * 16;
        for pattern in [
            "(a+)+$",
            "(a|a)*b",
            "(a*)*b",
            "(?:a|aa)+b",
            ".*x",
            ".*x.*y",
            ".*.*.*x",
            "(?:.*,){3}x",
            "(a|b|ab)*c",
        ] {
            let r = captured(pattern, &format!("{long}!"), steps);
            assert_eq!(r, Ok("null".to_owned()), "{pattern}");
        }
        // What the groups hold is that of the match that is found.
        let r = captured("(a|a)*(a)!", &format!("{long}!"), steps);
        assert_eq!(r, Ok(format!("\"{long}!\"")));
    }
}

#[test]
fn a_search_that_a_memory_cannot_help_takes_the_steps_it_took_without_one() {
    // A look, an atomic group and a possessive repeat search from each place
    // anew, so a memory of one search is of no use to the next, and each search
    // reads the text once. The steps are what each case took before a search
    // remembered anything, and one in fifty more (#5420). The default budget
    // holds four times as long a text.
    let long = "a".repeat(1_500);
    let looked = format!("{};", "a".repeat(3_000));
    for (pattern, text, steps, want) in [
        (
            "^(?:(?=[^;]*;)[a-z])*;",
            &looked,
            3_655_000,
            format!("\"{looked}\""),
        ),
        ("a*+b", &long, 1_164_000, "null".to_owned()),
        ("(?>.*x)y", &long, 1_453_000, "null".to_owned()),
        ("(?=.*zz)GET", &long, 1_453_000, "null".to_owned()),
    ] {
        let r = captured(pattern, text, steps);
        assert_eq!(r, Ok(want), "{pattern}");
    }
    // The cells of a long search are held 1,024 at a time at the most, not
    // twice as many each time, which would pass the bytes that may be held.
    let text = "a".repeat(400_000);
    let r = captured("^(?:(a)|b)*$", &text, 1_178_000);
    assert_eq!(r, Ok(format!("\"{text}\"")));
}

#[test]
fn a_search_inside_another_remembers_too() {
    // Without a memory of its own the group would try each way to pass over the
    // text, two for each character.
    let long = "a".repeat(2_000);
    let r = captured("^(?>(?:a|a)*x|a)", &long, 32_000);
    assert_eq!(r, Ok("\"a\"".to_owned()));
}

#[test]
fn what_a_search_remembers_takes_no_answer_away() {
    // It takes no steps, and no room that the search itself could use: each of
    // these has an answer within the steps that it took before a search
    // remembered anything, and the second one holds 1 GB (#5501).
    let many = format!("(?>(?:{}|.)*x)y", ["b"; 100].join("|"));
    let r = captured(&many, &"a".repeat(200), 1_340_473);
    assert_eq!(r, Ok("null".to_owned()));
    let of = Sought {
        dialect: Dialect::Java,
        pattern: "(?:([a-b1])??)*",
        flags: "",
        case: Case::Exact,
    };
    let r = found(of, Asks::Whole, &"a".repeat(690_000));
    assert_eq!(r.map(|all| all.len()), Ok(1));
}
