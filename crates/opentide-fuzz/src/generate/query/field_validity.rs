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

/// A node kind's name as the three grammars spell it, comparable: `NotList`,
/// `not_list` and `notlist` are one.
fn normal(kind: &str) -> String {
    kind.chars()
        .filter(|c| *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// The kinds of a text's tree.
type KindsOf = fn(&str) -> Vec<String>;

/// The node kinds of a language's grammar, and the kinds of `text`'s tree.
fn grammar(language: LanguageId) -> (Vec<String>, KindsOf) {
    match language {
        LanguageId::Kuery => (opentide_kuery::debug_node_kinds(), |t| {
            opentide_kuery::debug_kinds(t).1
        }),
        LanguageId::Lucene => (opentide_lucene::debug_node_kinds(), |t| {
            opentide_lucene::debug_kinds(t).1
        }),
        _ => (opentide_datadog::debug_node_kinds(), |t| {
            opentide_datadog::debug_kinds(t).1
        }),
    }
}

/// Every production of each grammar is drawn at least once in 10,000 draws, so
/// that a generator that stops reaching one (a catalog that changed, a branch
/// that was lost) is found here and not by a fuzzing run that never gets there.
/// What a generator cannot write on purpose is listed with its reason.
#[test]
fn every_node_kind_of_each_grammar_is_drawn() {
    for case in CASES {
        let (all, kinds) = grammar(case.language);
        let mut drawn = std::collections::BTreeSet::new();
        for bytes in buffers(DRAWS, SEED ^ 4) {
            for kind in kinds(&case.text(&bytes)) {
                drawn.insert(normal(&kind));
            }
        }
        let missing: Vec<&String> = all
            .iter()
            .filter(|kind| !drawn.contains(&normal(kind)))
            .collect();
        assert!(
            missing.is_empty(),
            "{}: no draw of {DRAWS} reaches {missing:?}",
            case.name
        );
    }
}

/// The construct each generated seed is named for, so that a seed that no
/// longer draws it (the catalogs it is read through changed) is found here.
const SEED_CONSTRUCTS: &[(&str, &str, &str, usize)] = &[
    // (target, seed, what its query has, the case that draws it)
    ("kuery", "range", " >= ", 0),
    ("kuery", "exists", ": *", 0),
    ("kuery", "nested", ": {", 0),
    ("kuery", "list", ": (", 0),
    ("kuery", "not-list", ": (not ", 0),
    ("kuery", "phrase", ": \"", 0),
    ("lucene", "elastic-range", " TO ", 1),
    ("lucene", "elastic-regexp", ":/", 1),
    ("lucene", "elastic-fuzzy", "~", 1),
    ("lucene", "elastic-exists", "_exists_:", 1),
    ("lucene", "carbon-black-process", "process_name:", 2),
    ("lucene", "carbon-black-range", " TO ", 2),
    ("lucene", "graylog-message", "message:", 3),
    ("lucene", "graylog-source", "source:", 3),
    ("datadog", "attribute", "@http.", 4),
    ("datadog", "range", ":[", 4),
    ("datadog", "comparison", ":>", 4),
    ("datadog", "list", ":(", 4),
    ("datadog", "negated", "-@", 4),
    ("datadog", "cidr", "CIDR(", 4),
    ("datadog", "match-all", "*:*", 4),
    ("datadog", "quoted-field", "\":", 4),
];

#[test]
fn each_generated_seed_has_the_construct_it_is_named_for() {
    let seeds = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds");
    for (target, name, needle, index) in SEED_CONSTRUCTS {
        let path = seeds.join(target).join(format!("generated-{name}"));
        let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // The mode byte, then the setting, as the target reads them.
        let mut u = Unstructured::new(&bytes);
        assert!(
            crate::targets::lang::generated(&mut u),
            "{name}: a text seed"
        );
        let setting = crate::targets::lang::draw(&mut u, CASES[*index].language);
        let text = (CASES[*index].draw)(&mut u, setting.platform);
        assert!(
            text.contains(needle),
            "{target}/generated-{name} draws {text:?}, which has no `{needle}`"
        );
    }
    // And no seed is left unlisted.
    for target in ["kuery", "lucene", "datadog"] {
        let dir = seeds.join(target);
        for entry in std::fs::read_dir(&dir).unwrap().flatten() {
            let file = entry.file_name().to_string_lossy().into_owned();
            if let Some(name) = file.strip_prefix("generated-") {
                assert!(
                    SEED_CONSTRUCTS
                        .iter()
                        .any(|(t, n, ..)| *t == target && *n == name),
                    "{target}/{file} is not in SEED_CONSTRUCTS"
                );
            }
        }
    }
}

/// The values are not all plain words: some have a non-ASCII letter, an escape,
/// an empty quoted string, a quote inside a quoted one.
#[test]
fn awkward_values_are_drawn() {
    for case in CASES {
        covers(case, &["caf\u{e9}", "\u{1F600}", "\"\"", "\\\"", "\\"]);
    }
}
