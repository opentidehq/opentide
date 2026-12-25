//! Letter case, white space and words, against the standard library's tables,
//! which are of the same version, and Unicode's own test of word boundaries.
//!
//! Verus: out of scope (rule 1): tests

use opentide_mir::{
    Comparison, Cut, Operator, Tokenizer, Value, all_words, change_case, compare, trim,
};
use opentide_semantics::truth::Truth;
use opentide_semantics::unicode::{Mapping, Property};
use opentide_semantics::words::{Case, TextSide, WordPart};
use proptest::prelude::*;

const TOKENIZERS: [Tokenizer; 5] = [
    Tokenizer::LettersDigits,
    Tokenizer::Ascii,
    Tokenizer::LettersDigitsUnderscore,
    Tokenizer::NotSpace,
    Tokenizer::Uax29,
];

fn text(of: &str) -> Value {
    Value::Str(of.to_owned())
}

fn said(of: &Value) -> String {
    match of {
        Value::Str(of) => of.clone(),
        _ => panic!("no text"),
    }
}

fn changed(of: &str, case: Case, upper: bool) -> String {
    said(&change_case(&text(of), case, upper))
}

/// The words of a text.
fn cut(by: Tokenizer, of: &str) -> Vec<String> {
    let of: Vec<char> = of.chars().collect();
    let words = all_words(by, &of);
    words
        .iter()
        .map(|&(start, end)| of[start..end].iter().collect())
        .collect()
}

fn has(op: Operator, case: Case, s: &str, v: &str) -> bool {
    let by = Comparison {
        op,
        case,
        convert: None,
    };
    matches!(compare(by, &text(s), &text(v)), Ok(Truth::True))
}

fn only(mut of: impl Iterator<Item = char>) -> Option<char> {
    match (of.next(), of.next()) {
        (one, None) => one,
        _ => None,
    }
}

#[test]
fn the_tables_are_of_the_version_the_standard_library_has() {
    // The other tests compare the two.
    assert_eq!(char::UNICODE_VERSION, (17, 0, 0));
}

#[test]
fn every_character_has_the_case_the_standard_library_gives_it() {
    for c in '\0'..=char::MAX {
        let s = c.to_string();
        let (lower, upper): (String, String) =
            (c.to_lowercase().collect(), c.to_uppercase().collect());
        assert_eq!(changed(&s, Case::Full, false), lower, "{c:?}");
        assert_eq!(changed(&s, Case::Full, true), upper, "{c:?}");
        // One character is the simple mapping, but for the capital I with a
        // dot, whose simple lower case is an `i`.
        if let Some(lower) = only(c.to_lowercase()) {
            assert_eq!(changed(&s, Case::Simple, false), lower.to_string(), "{c:?}");
        } else {
            assert_eq!(changed(&s, Case::Simple, false), "i", "{c:?}");
        }
        if let Some(upper) = only(c.to_uppercase()) {
            assert_eq!(changed(&s, Case::Simple, true), upper.to_string(), "{c:?}");
        }
    }
}

#[test]
fn a_simple_upper_case_is_one_character() {
    for (of, is) in [
        ("ß", "ß"),
        ("ᾳ", "ᾼ"),
        ("ŉ", "ŉ"),
        ("ǆ", "Ǆ"),
        ("ǅ", "Ǆ"),
        ("ﬁ", "ﬁ"),
    ] {
        assert_eq!(changed(of, Case::Simple, true), is);
    }
}

#[test]
fn a_character_folds_to_what_its_cases_fold_to() {
    for c in '\0'..=char::MAX {
        let s = c.to_string();
        for other in [c.to_lowercase().to_string(), c.to_uppercase().to_string()] {
            // The two i's that Turkic languages tell apart fold to themselves.
            let turkic = matches!(c, 'İ' | 'ı');
            assert!(
                turkic || has(Operator::Eq, Case::Full, &s, &other),
                "{c:?} {other:?}"
            );
            // The simple folding keeps a character whose only fellows are texts.
            if other.chars().count() == 1 && !turkic {
                assert!(
                    has(Operator::Eq, Case::Simple, &s, &other),
                    "{c:?} {other:?}"
                );
            }
        }
    }
}

#[test]
fn white_space_is_the_standard_librarys() {
    for c in '\0'..=char::MAX {
        let of = format!("{c}x{c}");
        let trimmed = said(&trim(&text(&of), None, TextSide::Both)) == "x";
        assert_eq!(trimmed, c.is_whitespace(), "{c:?}");
        let cut = cut(Tokenizer::NotSpace, &format!("a{c}b")).len() == 2;
        assert_eq!(cut, c.is_whitespace(), "{c:?}");
    }
}

#[test]
fn letters_and_digits_are_alphabetic_or_numeric() {
    let mut many = 0;
    for c in '\0'..=char::MAX {
        let word = !cut(Tokenizer::LettersDigits, &c.to_string()).is_empty();
        many += usize::from(word);
        assert!(!word || c.is_alphanumeric(), "{c:?}");
        let ascii = !cut(Tokenizer::Ascii, &c.to_string()).is_empty();
        assert_eq!(ascii, c.is_ascii_alphanumeric(), "{c:?}");
        let more = !cut(Tokenizer::LettersDigitsUnderscore, &c.to_string()).is_empty();
        assert_eq!(more, word || c == '_', "{c:?}");
    }
    // The letters and the digits of the version's DerivedGeneralCategory.txt.
    assert_eq!(many, 145_672 + 770);
}

#[test]
fn words_are_cut_as_unicodes_own_test_says() {
    let all = include_str!("../../testdata/conformance/unicode/WordBreakTest.txt");
    let mut many = 0;
    for line in all.lines() {
        let line = line.split('#').next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        let pieces = line.split('÷').map(|piece| {
            piece
                .split('×')
                .filter_map(|c| u32::from_str_radix(c.trim(), 16).ok())
                .map(|c| char::from_u32(c).unwrap())
                .collect::<String>()
        });
        let pieces: Vec<String> = pieces.filter(|p| !p.is_empty()).collect();
        let of: String = pieces.concat();
        let words: Vec<String> = pieces
            .into_iter()
            .filter(|p| !cut(Tokenizer::LettersDigits, p).is_empty())
            .collect();
        assert_eq!(cut(Tokenizer::Uax29, &of), words, "{line}");
        many += 1;
    }
    assert!(many > 1900, "{many} lines");
}

#[test]
fn a_word_test_asks_for_a_part() {
    let word = |by, part| Operator::Word(Cut::By(by), part);
    let plain = Tokenizer::LettersDigits;
    for (part, s, v, is) in [
        (WordPart::Whole, "a bc d", "bc", true),
        (WordPart::Whole, "a bc d", "b", false),
        (WordPart::Whole, "a bc d", "c", false),
        (WordPart::Whole, "a.b", ".b", true),
        (WordPart::Whole, "a b", "a b c", false),
        (WordPart::Whole, "xb b", "b", true),
        (WordPart::Whole, "a", "", false),
        (WordPart::Prefix, "a bc d", "b", true),
        (WordPart::Prefix, "a bc d", "c", false),
        (WordPart::Suffix, "a bc d", "c", true),
        (WordPart::Suffix, "a bc d", "b", false),
        (WordPart::Phrase, "a, b; c", "b c", true),
        (WordPart::Phrase, "a, b; c", "a c", false),
        (WordPart::Phrase, "a", "a b", false),
        (WordPart::Phrase, "a", ".", false),
        (WordPart::AllWords, "a, b; c", "c a", true),
        (WordPart::AllWords, "a, b; c", "c d", false),
        (WordPart::AllWords, "a", "", false),
    ] {
        let given = has(word(plain, part), Case::Exact, s, v);
        assert_eq!(given, is, "{v:?} in {s:?}");
    }
    let whole = word(Tokenizer::Uax29, WordPart::Whole);
    assert!(has(whole, Case::Simple, "Don't", "DON'T"));
    assert!(!has(whole, Case::Simple, "Don't", "DON"));
}

/// Every place a value stands at, whose ends no word crosses.
fn whole(by: Tokenizer, s: &str, v: &str) -> bool {
    let (s, v): (Vec<char>, Vec<char>) = (s.chars().collect(), v.chars().collect());
    let (have, want) = (all_words(by, &s), all_words(by, &v));
    let free = |place| !have.iter().any(|w| w.0 < place && place < w.1);
    !v.is_empty()
        && (0..=s.len().saturating_sub(v.len())).any(|at| {
            let end = at + v.len();
            let mut inside = have.iter().filter(|w| at <= w.0 && w.1 <= end);
            s.get(at..end) == Some(v.as_slice())
                && free(at)
                && free(end)
                && inside
                    .by_ref()
                    .map(|w| (w.0 - at, w.1 - at))
                    .eq(want.iter().copied())
        })
}

proptest! {
    #[test]
    fn a_text_is_lowered_as_the_standard_library_does(of in "[aΣσ. '\u{301}İß-]{0,8}") {
        // It passes over a mark that is cased too, which these are not.
        prop_assert_eq!(changed(&of, Case::Full, false), of.to_lowercase());
        prop_assert_eq!(changed(&of, Case::Full, true), of.to_uppercase());
    }

    #[test]
    fn a_whole_value_is_found_where_no_word_crosses(
        s in "[ab1.,'_ ]{0,12}", v in "[ab1.,'_ ]{0,4}",
    ) {
        for by in TOKENIZERS {
            let given = has(Operator::Word(Cut::By(by), WordPart::Whole), Case::Exact, &s, &v);
            prop_assert_eq!(given, whole(by, &s, &v));
        }
    }
}

#[test]
fn the_tables_that_patterns_read_are_the_standard_library_s_too() {
    let tables = opentide_unicode::categories();
    assert!(tables.windows(2).all(|two| two[0].1 < two[1].0));
    let mut spans = tables.iter().peekable();
    let alphabetic = opentide_unicode::spans(Property::Alphabetic);
    for c in '\0'..=char::MAX {
        while spans.peek().is_some_and(|span| span.1 < c) {
            spans.next();
        }
        let category = match spans.peek() {
            Some(&&(from, _, category)) if from <= c => category,
            _ => ('C', 'n'),
        };
        assert_eq!(category.0 == 'N', c.is_numeric(), "{c:?}");
        assert_eq!(category == ('C', 'c'), c.is_control(), "{c:?}");
        // Each letter is alphabetic, and so are some marks and symbols.
        let is_letter = category.0 == 'L' || category == ('N', 'l');
        assert!(!is_letter || c.is_alphabetic(), "{c:?}");
        let at = alphabetic.partition_point(|span| span.1 < c);
        let held = alphabetic.get(at).is_some_and(|span| span.0 <= c);
        assert_eq!(held, c.is_alphabetic(), "{c:?}");
    }
}

#[test]
fn what_folds_to_a_character_is_the_folding_turned_round() {
    let mut folds: Vec<(char, char)> = opentide_unicode::singles(Mapping::Fold)
        .iter()
        .map(|&(from, to)| (to, from))
        .collect();
    folds.sort_unstable();
    assert_eq!(opentide_unicode::unfolded(), folds);
}
