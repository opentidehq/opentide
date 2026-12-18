//! The validity tests of the Falco, CQL and Exabeam generators (#2772): over
//! 10,000 fixed-seed draws each, at least four in five parse, every construct
//! the issue names is drawn, the draws differ, and a draw is a function of its
//! bytes. (The KQL and SPL tests are `mod.rs`'s.)

use arbitrary::Unstructured;
use opentide_analysis::{LanguageId, engines};

/// How many draws a test makes.
const DRAWS: usize = 10_000;

/// The seed of the draws: fixed, so that the rate is the same on every run.
const SEED: u64 = 0x2772_0000_0001;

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

const LANGUAGES: [LanguageId; 3] = [LanguageId::Falco, LanguageId::Cql, LanguageId::Exabeam];

fn generated(language: LanguageId, bytes: &[u8]) -> String {
    let mut u = Unstructured::new(bytes);
    match language {
        LanguageId::Falco => super::falco::query(&mut u),
        LanguageId::Cql => super::cql::query(&mut u),
        _ => super::exabeam::query(&mut u),
    }
}

/// Whether `text` has a syntax error as an engine reads it by default.
fn has_syntax_error(language: LanguageId, text: &str) -> bool {
    engines::engine(language)
        .map(|engine| engine.analyze(text))
        .is_some_and(|found| {
            found
                .diagnostics
                .iter()
                .any(|d| d.code.ends_with("_parse_error"))
        })
}

/// The draws that parse, in tenths of a percent, and the first that do not.
fn validity(language: LanguageId) -> (usize, Vec<String>) {
    let mut valid = 0usize;
    let mut invalid = Vec::new();
    for bytes in buffers(DRAWS, SEED) {
        let text = generated(language, &bytes);
        if has_syntax_error(language, &text) {
            if invalid.len() < 8 {
                invalid.push(text);
            }
        } else {
            valid += 1;
        }
    }
    (valid * 1000 / DRAWS, invalid)
}

fn at_least_four_in_five(language: LanguageId) {
    let (rate, invalid) = validity(language);
    eprintln!(
        "{language:?}: {}.{}% of {DRAWS} draws parse",
        rate / 10,
        rate % 10
    );
    assert!(
        rate >= 800,
        "{}.{}% of {DRAWS} {language:?} draws parse; some that do not:\n{}",
        rate / 10,
        rate % 10,
        invalid.join("\n---\n")
    );
}

#[test]
fn at_least_four_falco_conditions_in_five_parse() {
    at_least_four_in_five(LanguageId::Falco);
}

#[test]
fn at_least_four_cql_queries_in_five_parse() {
    at_least_four_in_five(LanguageId::Cql);
}

#[test]
fn at_least_four_exabeam_queries_in_five_parse() {
    at_least_four_in_five(LanguageId::Exabeam);
}

#[test]
fn a_query_is_a_function_of_its_bytes() {
    for language in LANGUAGES {
        for bytes in buffers(50, SEED ^ 1) {
            assert_eq!(generated(language, &bytes), generated(language, &bytes));
        }
    }
}

#[test]
fn no_bytes_is_a_short_plain_query() {
    for language in LANGUAGES {
        let text = generated(language, &[]);
        assert!(
            !text.is_empty() && text.len() < 200,
            "{language:?}: {text:?}"
        );
        assert!(!has_syntax_error(language, &text), "{language:?}: {text:?}");
    }
}

/// What the draws cover: every construct named, drawn at least once, and the
/// draws mostly different.
fn covers(language: LanguageId, needles: &[&str]) {
    let texts: Vec<String> = buffers(DRAWS, SEED ^ 2)
        .iter()
        .map(|bytes| generated(language, bytes))
        .collect();
    for needle in needles {
        assert!(
            texts.iter().any(|text| text.contains(needle)),
            "{language:?}: no draw of {DRAWS} has `{needle}`"
        );
    }
    let mut distinct = texts.clone();
    distinct.sort();
    distinct.dedup();
    assert!(
        distinct.len() * 10 > DRAWS * 9,
        "{language:?}: only {} of {DRAWS} draws are different",
        distinct.len()
    );
}

#[test]
fn falco_draws_cover_conditions_lists_macros_and_fields() {
    covers(
        LanguageId::Falco,
        &[
            " and ",
            " or ",
            "not ",
            " in (",
            " exists",
            " in (",
            "evt.type in (",
            " startswith ",
            " contains ",
            "evt.arg.",
            "tolower(",
            " anyof ",
            " intersects ",
            " pmatch (",
            "join(",
            "val(",
            "proc.name",
            "fd.sport",
        ],
    );
}

#[test]
fn cql_draws_cover_pipelines_functions_and_correlation() {
    covers(
        LanguageId::Cql,
        &[
            "\n| ",
            " := ",
            "groupBy(",
            "function=",
            "#event_simpleName=",
            "event_platform=",
            "case {",
            "correlate(",
            " <=> ",
            "\n| $",
            "\n| [",
            " match {",
            "NOT ",
            " OR ",
            "[]",
            "count()",
            "{ ",
        ],
    );
}

#[test]
fn exabeam_draws_cover_conditions_selects_and_windows() {
    covers(
        LanguageId::Exabeam,
        &[
            "SELECT ",
            " WHERE ",
            "GROUP-BY ",
            "ORDER-BY ",
            " LIMIT ",
            " AND ",
            " OR ",
            "NOT ",
            ":(",
            " IN \"",
            " TO ",
            ":{",
            ":[",
            " | FOREACH ",
            " AS ",
            ":RGX",
            "activity_type:",
            "time:[2026-",
            "COUNT(",
        ],
    );
}

/// The `generated-*` seeds of `seeds/falco`, `seeds/cql` and `seeds/exabeam`:
/// each name, and what the query its bytes draw must contain. The bytes read
/// through the generator and the engines' catalogs, so a change to a catalog
/// can change what a seed draws: this test says which seed no longer draws its
/// construct (`regenerate_seeds` writes new bytes; run it with `--ignored`).
const NAMED: &[(LanguageId, &str, &[&str])] = &[
    (LanguageId::Falco, "event-type-list", &["evt.type in ("]),
    (LanguageId::Falco, "field-argument", &["[", "] "]),
    (LanguageId::Falco, "transformer", &["tolower(", ") "]),
    (LanguageId::Falco, "macro-and-comparison", &[" and ", " = "]),
    (LanguageId::Falco, "negated-membership", &["not ", " in ("]),
    (LanguageId::Falco, "intersects", &[" intersects "]),
    (LanguageId::Falco, "pmatch", &[" pmatch ("]),
    (LanguageId::Falco, "transformer-list", &["join(\",\""]),
    (LanguageId::Falco, "empty-string", &["\"\""]),
    (LanguageId::Cql, "group-by", &["groupBy(", "function="]),
    (LanguageId::Cql, "saved-query", &["\n| $"]),
    (LanguageId::Cql, "stats-shorthand", &["\n| ["]),
    (LanguageId::Cql, "match-block", &[" match {"]),
    (LanguageId::Cql, "empty-string", &["\"\""]),
    (LanguageId::Cql, "assignment", &["\n| ", " := "]),
    (LanguageId::Cql, "case-block", &["case {", "* ;"]),
    (LanguageId::Cql, "correlate", &["correlate(", " <=> "]),
    (LanguageId::Cql, "tag-filter", &["#event_simpleName="]),
    (LanguageId::Cql, "subquery", &["{ ", " }"]),
    (LanguageId::Cql, "unknown-function", &["no_such_"]),
    (LanguageId::Exabeam, "select-where", &["SELECT ", " WHERE "]),
    (
        LanguageId::Exabeam,
        "group-and-order",
        &["GROUP-BY ", "ORDER-BY "],
    ),
    (LanguageId::Exabeam, "rule-window", &["time:[2026-", " TO "]),
    (LanguageId::Exabeam, "context-table", &[" IN \""]),
    (LanguageId::Exabeam, "call", &[":RGX"]),
    (LanguageId::Exabeam, "exclusive-range", &[":{"]),
    (LanguageId::Exabeam, "foreach", &[" | FOREACH "]),
    (LanguageId::Exabeam, "alias", &[" AS "]),
    (LanguageId::Exabeam, "empty-string", &["\"\""]),
];

fn seed_path(language: LanguageId, name: &str) -> std::path::PathBuf {
    let dir = match language {
        LanguageId::Falco => "falco",
        LanguageId::Cql => "cql",
        _ => "exabeam",
    };
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("seeds")
        .join(dir)
        .join(format!("generated-{name}"))
}

fn draws(language: LanguageId, name: &str, needles: &[&str]) -> bool {
    let bytes = std::fs::read(seed_path(language, name))
        .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
    let text = generated(language, bytes.get(4..).unwrap_or_default());
    needles.iter().all(|n| text.contains(n))
}

#[test]
fn each_generated_seed_still_draws_the_construct_in_its_name() {
    for (language, name, needles) in NAMED {
        assert!(
            draws(*language, name, needles),
            "seeds/{language:?}/generated-{name} no longer draws {needles:?}: run `cargo test -p opentide-fuzz --lib regenerate_seeds -- --ignored`"
        );
    }
}

/// A seed is the mode byte (generated), the three setting bytes, and the bytes
/// the generator read.
#[test]
#[ignore = "writes the seeds"]
fn regenerate_seeds() {
    // What the seeds already hold, so that no two are one input.
    let mut used: Vec<Vec<u8>> = NAMED
        .iter()
        .filter(|(language, name, needles)| {
            std::fs::metadata(seed_path(*language, name)).is_ok() && draws(*language, name, needles)
        })
        .filter_map(|(language, name, _)| std::fs::read(seed_path(*language, name)).ok())
        .collect();
    for (language, name, needles) in NAMED {
        if std::fs::metadata(seed_path(*language, name)).is_ok() && draws(*language, name, needles)
        {
            continue;
        }
        let found = buffers(200_000, 0x2772_5eed)
            .into_iter()
            .find_map(|bytes| {
                let mut u = Unstructured::new(&bytes);
                let text = match language {
                    LanguageId::Falco => super::falco::query(&mut u),
                    LanguageId::Cql => super::cql::query(&mut u),
                    _ => super::exabeam::query(&mut u),
                };
                let used_bytes = bytes.len() - u.len();
                let fits = needles.iter().all(|n| text.contains(n))
                    && text.len() < 220
                    && !has_syntax_error(*language, &text);
                let mut seed = vec![1, 0, 0, 0];
                seed.extend_from_slice(&bytes[..used_bytes]);
                (fits && !used.contains(&seed)).then_some(seed)
            })
            .unwrap_or_else(|| panic!("no draw for {name}"));
        std::fs::write(seed_path(*language, name), &found).unwrap();
        used.push(found);
        println!("wrote {name}");
    }
}

/// No two generated seeds are one input: a seed that repeats another covers
/// nothing the other does not, whatever its name says.
#[test]
fn the_generated_seeds_are_pairwise_different() {
    let seeds: Vec<(String, Vec<u8>)> = NAMED
        .iter()
        .map(|(language, name, _)| {
            let bytes = std::fs::read(seed_path(*language, name))
                .unwrap_or_else(|error| panic!("generated-{name}: {error}"));
            (format!("{language:?}/{name}"), bytes)
        })
        .collect();
    for (at, (name, bytes)) in seeds.iter().enumerate() {
        for (other, same) in &seeds[at + 1..] {
            assert!(bytes != same, "{name} and {other} are the same input");
        }
    }
}

/// A node kind's name as the grammars spell it, comparable: `NotList`,
/// `not_list` and `notlist` are one.
fn normal(kind: &str) -> String {
    kind.chars()
        .filter(|c| *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// The kinds of a text's tree.
type KindsOf = fn(&str) -> Vec<String>;

/// The node kinds each grammar declares, and the kinds of a text's tree.
fn grammar(language: LanguageId) -> (Vec<String>, KindsOf) {
    match language {
        LanguageId::Falco => (opentide_falco::debug_node_kinds(), |t| {
            opentide_falco::debug_kinds(t).1
        }),
        LanguageId::Cql => (opentide_cql::debug_productions(), |t| {
            opentide_cql::debug_kinds(t).1
        }),
        _ => (opentide_exabeam::debug_node_kinds(), |t| {
            opentide_exabeam::debug_kinds(t).1
        }),
    }
}

/// Productions a generator does not write on purpose, each with its reason.
/// (A fragment of a rule that is not a condition of its own, and the node of a
/// text that does not parse.)
fn left_out(language: LanguageId) -> &'static [&'static str] {
    match language {
        // `append_fragment` is a tuning's `append` text, which starts with a
        // connector; the condition of a rule never does.
        LanguageId::Falco => &["appendfragment"],
        _ => &[],
    }
}

/// Every production of each grammar is drawn at least once in 10,000 draws, so a
/// generator that stops reaching one (a catalog that changed, a branch that was
/// lost) is found here and not by a fuzzing run that never gets there.
#[test]
fn every_node_kind_of_each_grammar_is_drawn() {
    for language in LANGUAGES {
        let (all, kinds) = grammar(language);
        let mut drawn = std::collections::BTreeSet::new();
        for bytes in buffers(DRAWS, SEED ^ 4) {
            for kind in kinds(&generated(language, &bytes)) {
                drawn.insert(normal(&kind));
            }
        }
        let missing: Vec<&String> = all
            .iter()
            .filter(|kind| {
                let kind = normal(kind);
                !drawn.contains(&kind) && !left_out(language).contains(&kind.as_str())
            })
            .collect();
        assert!(
            missing.is_empty(),
            "{language:?}: no draw of {DRAWS} reaches {missing:?}"
        );
    }
}

/// The awkward values a query holds: an escape, an inner quote, a character
/// outside ASCII (two bytes, and four), a path with backslashes, a value with a
/// space, a quoted word that looks like a keyword.
#[test]
fn the_draws_hold_escapes_inner_quotes_and_non_ascii_values() {
    for (language, needles) in [
        (
            LanguageId::Falco,
            &["\\\"", "\u{e9}", "\u{1F600}", "'", "\"\""][..],
        ),
        (
            LanguageId::Cql,
            &["\\\"", "\u{e9}", "\u{1F600}", "\\\\", "\"\""][..],
        ),
        (
            LanguageId::Exabeam,
            &["\\\\", "\\\"", "\u{e9}", "\u{1F600}", "\"\""][..],
        ),
    ] {
        let texts: Vec<String> = buffers(DRAWS, SEED ^ 5)
            .iter()
            .map(|bytes| generated(language, bytes))
            .collect();
        for needle in needles {
            assert!(
                texts.iter().any(|text| text.contains(needle)),
                "{language:?}: no draw of {DRAWS} has {needle:?}"
            );
        }
    }
}
