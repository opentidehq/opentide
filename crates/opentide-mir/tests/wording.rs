//! Functions of texts, by hand.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{
    Value, as_text, join_texts, position_in_text, replace_text, reverse, split_text, substring,
    text_length, trim,
};
use opentide_semantics::words::{Case, TextSide, TextUnit};

fn text(of: &str) -> Value {
    Value::Str(of.to_owned())
}

fn shown(of: &Value) -> String {
    match of {
        Value::List(all) => all.iter().map(shown).collect::<Vec<_>>().join("|"),
        _ => as_text(of).unwrap_or_else(|| "missing".to_owned()),
    }
}

#[test]
fn lengths_and_parts_count_in_their_unit() {
    let of = text("aé€😀");
    let long = |unit| shown(&text_length(&of, unit));
    assert_eq!(long(TextUnit::Char), "4");
    assert_eq!(long(TextUnit::Utf16), "5");
    assert_eq!(long(TextUnit::Byte), "10");
    let part = |unit, start, count: Option<i64>| {
        let count = count.map(Value::Int);
        shown(&substring(&of, unit, &Value::Int(start), count.as_ref()))
    };
    assert_eq!(part(TextUnit::Char, 1, Some(2)), "é€");
    assert_eq!(part(TextUnit::Char, 1, None), "é€😀");
    assert_eq!(part(TextUnit::Char, -1, Some(2)), "a");
    // Only what lies whole between the two places.
    assert_eq!(part(TextUnit::Byte, 1, Some(4)), "é");
    assert_eq!(part(TextUnit::Utf16, 3, Some(1)), "");
    assert_eq!(part(TextUnit::Char, i64::MAX, Some(i64::MAX)), "");
    assert_eq!(
        shown(&substring(&of, TextUnit::Char, &text("x"), None)),
        "missing"
    );
}

#[test]
fn trims_the_ends_asked_for() {
    let is = |side| shown(&trim(&text("xyaxbyx"), Some("xy"), side));
    assert_eq!(is(TextSide::Both), "axb");
    assert_eq!(is(TextSide::Start), "axbyx");
    assert_eq!(is(TextSide::End), "xyaxb");
    assert_eq!(shown(&trim(&text("xx"), Some("x"), TextSide::Both)), "");
}

#[test]
fn splits_and_joins() {
    let is = |of, by| shown(&split_text(&text(of), &text(by)));
    assert_eq!(is("a,b,,c", ","), "a|b||c");
    assert_eq!(is("abc", ""), "abc");
    assert_eq!(is("aXXb", "XX"), "a|b");
    assert_eq!(is(",", ","), "|");
    let parts = vec![text("a"), Value::Int(1), Value::Bool(true)];
    assert_eq!(shown(&join_texts(&parts, "-")), "a-1-true");
    assert_eq!(shown(&join_texts(&vec![], "-")), "");
    assert_eq!(shown(&join_texts(&vec![Value::Missing], "-")), "missing");
}

#[test]
fn replaces_all_or_the_first() {
    let is = |of, what, case, first| {
        shown(&replace_text(
            &text(of),
            &text(what),
            &text("<>"),
            case,
            first,
        ))
    };
    assert_eq!(is("aAa", "a", Case::Exact, false), "<>A<>");
    assert_eq!(is("aAa", "a", Case::Ascii, false), "<><><>");
    assert_eq!(is("baab", "a", Case::Exact, true), "b<>ab");
    assert_eq!(is("aaa", "aa", Case::Exact, false), "<>a");
    assert_eq!(is("ab", "", Case::Exact, false), "ab");
}

#[test]
fn replaces_what_folds_to_the_value() {
    let is = |of, what, case| {
        shown(&replace_text(
            &text(of),
            &text(what),
            &text("<>"),
            case,
            false,
        ))
    };
    assert_eq!(is("STRASSE Straße", "straße", Case::Full), "<> <>");
    assert_eq!(is("STRASSE Straße", "straße", Case::Simple), "STRASSE <>");
    // The value may be shorter or longer than what it replaces.
    assert_eq!(is("aﬁb", "FI", Case::Full), "a<>b");
    assert_eq!(is("afib", "ﬁ", Case::Full), "a<>b");
    // A part of a character's folding is no part of the text.
    assert_eq!(is("aßa", "s", Case::Full), "aßa");
    assert_eq!(is("sß", "ss", Case::Full), "s<>");
    assert_eq!(is("ßs", "sss", Case::Full), "<>");
    assert_eq!(is("ÉÉ", "é", Case::Ascii), "ÉÉ");
}

#[test]
fn places_and_turns() {
    assert_eq!(shown(&position_in_text("abcabc", &text("ca"))), "2");
    assert_eq!(shown(&position_in_text("abc", &text(""))), "0");
    assert_eq!(shown(&position_in_text("abc", &text("d"))), "missing");
    assert_eq!(shown(&reverse(&text("aé€"))), "€éa");
}
