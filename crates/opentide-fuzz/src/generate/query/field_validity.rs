//! How many field queries parse, per language and dialect (#2771): 10,000
//! draws from a fixed seed each, and at least four in five parse as the
//! engine of that dialect reads them.

use arbitrary::Unstructured;
use opentide_analysis::{LanguageId, engines};
use opentide_highlight::Setting;

/// How many draws each test makes.
const DRAWS: usize = 10_000;

/// The seed of the draws: fixed, so the rate is the same on every run.
const SEED: u64 = 0x2771_0000_0001;

/// `n` buffers of 64 to 1,024 bytes each, from `seed` (splitmix64).
fn buffers(n: usize, seed: u64) -> Vec<Vec<u8>> {
    let mut state = seed;
    let mut next = move || {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    (0..n)
        .map(|_| {
            let length = 64 + usize::try_from(next() % 961).unwrap_or(0);
            (0..length).map(|_| next().to_le_bytes()[0]).collect()
        })
        .collect()
}

/// One generator under test: its language, the platform that sets the dialect,
/// and how it draws.
struct Case {
    name: &'static str,
    language: LanguageId,
    platform: &'static str,
    draw: fn(&mut Unstructured<'_>, &str) -> String,
}

const CASES: &[Case] = &[
    Case {
        name: "kibana kql",
        language: LanguageId::Kuery,
        platform: "elastic",
        draw: |u, _| super::kuery::query(u),
    },
    Case {
        name: "lucene (elastic)",
        language: LanguageId::Lucene,
        platform: "elastic",
        draw: super::lucene::query,
    },
    Case {
        name: "lucene (carbon black)",
        language: LanguageId::Lucene,
        platform: "carbon_black_cloud",
        draw: super::lucene::query,
    },
    Case {
        name: "lucene (graylog)",
        language: LanguageId::Lucene,
        platform: "graylog",
        draw: super::lucene::query,
    },
    Case {
        name: "datadog",
        language: LanguageId::Datadog,
        platform: "datadog",
        draw: |u, _| super::datadog::query(u),
    },
];

impl Case {
    fn text(&self, bytes: &[u8]) -> String {
        (self.draw)(&mut Unstructured::new(bytes), self.platform)
    }

    fn has_syntax_error(&self, text: &str) -> bool {
        let setting = Setting {
            platform: self.platform,
            ..Setting::default()
        };
        engines::engine(self.language)
            .map(|engine| engine.analyze_for(text, &setting))
            .is_some_and(|found| {
                found
                    .diagnostics
                    .iter()
                    .any(|d| d.code.ends_with("_parse_error"))
            })
    }
}

#[test]
fn at_least_four_field_queries_in_five_parse_in_every_dialect() {
    for case in CASES {
        let mut valid = 0usize;
        let mut invalid = Vec::new();
        for bytes in buffers(DRAWS, SEED) {
            let text = case.text(&bytes);
            if case.has_syntax_error(&text) {
                if invalid.len() < 8 {
                    invalid.push(text);
                }
            } else {
                valid += 1;
            }
        }
        let rate = valid * 1000 / DRAWS;
        eprintln!(
            "{}: {}.{}% of {DRAWS} draws parse",
            case.name,
            rate / 10,
            rate % 10
        );
        assert!(
            rate >= 800,
            "{}: {}.{}% of {DRAWS} draws parse; some that do not:\n{}",
            case.name,
            rate / 10,
            rate % 10,
            invalid.join("\n---\n")
        );
    }
}

#[test]
fn a_query_is_a_function_of_its_bytes() {
    for case in CASES {
        for bytes in buffers(50, SEED ^ 1) {
            assert_eq!(case.text(&bytes), case.text(&bytes), "{}", case.name);
        }
    }
}

#[test]
fn no_bytes_is_a_short_plain_query_that_parses() {
    for case in CASES {
        let text = case.text(&[]);
        assert!(
            !text.is_empty() && text.len() < 200,
            "{}: {text:?}",
            case.name
        );
        assert!(!case.has_syntax_error(&text), "{}: {text:?}", case.name);
    }
}

/// What the draws cover: each construct, drawn at least once, and the draws
/// differ from one another.
fn covers(case: &Case, needles: &[&str]) {
    let texts: Vec<String> = buffers(DRAWS, SEED ^ 2)
        .iter()
        .map(|bytes| case.text(bytes))
        .collect();
    for needle in needles {
        let seen = texts.iter().filter(|text| text.contains(needle)).count();
        assert!(seen > 0, "{}: no draw of {DRAWS} has `{needle}`", case.name);
    }
    let mut distinct = texts.clone();
    distinct.sort();
    distinct.dedup();
    assert!(
        distinct.len() * 10 > DRAWS * 9,
        "{}: only {} of {DRAWS} draws are different",
        case.name,
        distinct.len()
    );
}

#[test]
fn kibana_kql_draws_cover_its_constructs() {
    covers(
        &CASES[0],
        &[
            ": *", " and ", " or ", "not ", ": (", " >= ", " < ", ": {", ": \"", "*",
        ],
    );
}

#[test]
fn lucene_draws_cover_its_constructs() {
    for case in &CASES[1..4] {
        covers(
            case,
            &[
                " TO ",
                "[*",
                ":>",
                ":/",
                "~",
                "^",
                "_exists_:",
                " AND ",
                " OR ",
                "NOT ",
                ":(",
                ":\"",
                "*",
            ],
        );
    }
}

#[test]
fn datadog_draws_cover_its_constructs() {
    covers(
        &CASES[4],
        &[
            ":*", " AND ", " OR ", "NOT ", ":[", " TO ", ":>", ":(", ":\"", "@", "-",
        ],
    );
}

#[test]
fn each_dialect_reads_its_own_catalog() {
    let texts = |case: &Case| -> String {
        buffers(2000, SEED ^ 3)
            .iter()
            .map(|bytes| case.text(bytes))
            .collect::<Vec<_>>()
            .join("\n")
    };
    assert!(texts(&CASES[2]).contains("process_name"));
    assert!(texts(&CASES[3]).contains("gl2_source_input"));
    assert!(texts(&CASES[1]).contains("process.name"));
    assert!(texts(&CASES[4]).contains("@http."));
}
