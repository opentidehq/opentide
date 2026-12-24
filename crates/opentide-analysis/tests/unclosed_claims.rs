//! A finding that says something is never closed is about something the text opens (#4745).
//!
//! Such a message states a fact, so a wrong one sends its reader to look for a quote that is not
//! there: S1QL said it of a lone `$` and of a trailing `\` (#4739). Each language reads every text
//! of up to three of the characters that open, close and escape things, after a few beginnings
//! that take the text to where values, stages and strings stand.
//!
//! A message that says so in words [`CLAIMS`] does not list fails its test, and so does a claim
//! listed for a language that no text makes: add or remove its row.

use opentide_analysis::{QueryRequest, analyze_query};
use opentide_core::LanguageId;
use std::collections::BTreeSet;

/// The words of a message that says something stays open.
const SAYS_OPEN: [&str; 5] = [
    "never closed",
    "unterminated",
    "unclosed",
    "not closed",
    "missing terminating",
];

/// The characters that open, close and escape things in one language or another, and a few that
/// do nothing.
const CHARS: [char; 18] = [
    'a', ' ', '$', '\\', '\'', '"', '/', '*', '(', ')', '=', '1', '|', '{', '`', '#', ':', '[',
];

/// What a claim is about, by a part of its message, and the texts that open it. The first row
/// whose part the message holds is the claim's.
struct Claim {
    part: &'static str,
    openers: &'static [&'static str],
}

/// Whether `text` leaves one of the claim's openers open, as far as counting tells: brackets are
/// more than their closers, and a quote or a `/` is there an odd number of times. A text with a
/// backslash, a comment or another kind of quote can hide a closer, and a `|` or a `[` can put it
/// in another stage, so there the opener only has
/// to be in it.
fn can_be_open(claim: &Claim, text: &str) -> bool {
    let hides = |opener: &str| {
        ["\\", "|", "[", "/*", "//", "#", "'", "\"", "`", "/"]
            .iter()
            .any(|by| !opener.contains(by) && text.contains(by))
    };
    claim.openers.iter().any(|&opener| {
        let opened = text.matches(opener).count();
        let closed = match opener {
            "(" => text.matches(')').count(),
            "[" => text.matches(']').count(),
            "{" => text.matches('}').count(),
            // A `*/` that shares its `*` with the opener closes nothing.
            "/*" => text
                .split("/*")
                .skip(1)
                .filter(|rest| rest.contains("*/"))
                .count(),
            _ => opened / 2 * 2,
        };
        opened > 0 && (opened > closed || hides(opener))
    })
}

/// Checks each claim the language makes of the texts, between each `before` and `after`.
fn check(language: LanguageId, around: &[(&str, &str)], claims: &[Claim]) {
    let mut made = BTreeSet::new();
    let mut texts = vec![String::new()];
    let mut last = 0;
    for _ in 0..3 {
        let next: Vec<String> = texts[last..]
            .iter()
            .flat_map(|head| CHARS.iter().map(move |c| format!("{head}{c}")))
            .collect();
        last = texts.len();
        texts.extend(next);
    }
    for (before, after) in around {
        for text in &texts {
            let query = format!("{before}{text}{after}");
            for finding in analyze_query(&QueryRequest::new(language, query.clone())) {
                let message = finding.message;
                if !SAYS_OPEN.iter().any(|words| message.contains(words)) {
                    continue;
                }
                let row = claims
                    .iter()
                    .position(|claim| message.contains(claim.part))
                    .unwrap_or_else(|| panic!("{query:?}: no row for {message:?}"));
                assert!(can_be_open(&claims[row], &query), "{query:?}: {message:?}");
                made.insert(row);
            }
        }
    }
    for (row, claim) in claims.iter().enumerate() {
        assert!(made.contains(&row), "no text makes {:?}", claim.part);
    }
}

/// The beginnings of a query: nothing, a value, a stage after the first, an operand, a raw
/// string.
const QUERY: [(&str, &str); 6] = [
    ("", ""),
    ("a=", ""),
    ("a:", ""),
    ("a = 1 | ", ""),
    ("a and ", ""),
    ("a=r", ""),
];

macro_rules! languages {
    ($($name:ident: $language:ident, $around:expr, [$($part:literal: $openers:expr),* $(,)?];)*) => {$(
        #[test]
        fn $name() {
            check(
                LanguageId::$language,
                &$around,
                &[$(Claim { part: $part, openers: &$openers }),*],
            );
        }
    )*};
}

languages! {
    kql: Kql, QUERY, [];
    spl: Spl, QUERY, [
        "this '(' is never closed": ["("],
        "'(' is never closed": ["("],
        "'[' is never closed": ["["],
    ];
    esql: Esql, QUERY, [];
    eql: Eql, QUERY, [
        "this ' string": ["'"],
        "this \" string": ["\""],
        "this ` quoted name": ["`"],
        "this `/*` comment": ["/*"],
    ];
    kuery: Kuery, QUERY, [
        "a quoted string": ["\""],
        "a `(` is": ["("],
        "a nested query": ["{"],
    ];
    lucene: Lucene, QUERY, [
        "a quoted phrase": ["\""],
        "a Lucene regular expression": ["/"],
        "a quoted literal": ["\""],
    ];
    falco: Falco, QUERY, [];
    cql: Cql, QUERY, [
        "the string": ["\""],
        "the regular expression": ["/"],
        "the block comment": ["/*"],
    ];
    exabeam: Exabeam, QUERY, [
        "unterminated string": ["\"", "'"],
        "unclosed function call": ["("],
    ];
    yaral: Yaral, QUERY, [
        "unclosed group": ["("],
        "unclosed character class": ["["],
    ];
    datadog: Datadog, QUERY, [
        "the phrase": ["\""],
        "the range": ["[", "{"],
    ];
    s1ql: S1ql, QUERY, [
        "the triple-quoted string": ["\"\"\""],
        "the raw string": ["r'", "r\""],
        "the regex shorthand": ["$\""],
        "the string": ["'", "\""],
    ];
    sigma: Sigma, [("title: t\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: ", "\n  condition: s\n"), ("title: t\nlogsource:\n  product: windows\ndetection:\n  s:\n    a|re: ", "\n  condition: s\n"), ("title: t\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: b\n  condition: ", "\n")], [
        "the quoted string": ["'", "\""],
        "the flow sequence": ["["],
        "the flow mapping": ["{"],
    ];
    yara: Yara, [("rule r { strings: $a = ", " condition: $a }"), ("rule r { strings: $a = /", "/ condition: $a }"), ("rule r { condition: ", " }")], [
        "unclosed literal string": ["\""],
        "unclosed regular expression": ["/"],
        "unclosed comment": ["/*"],
        "missing terminating ] for character class": ["["],
    ];
}
