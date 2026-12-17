//! `backtest`'s classification of KQL and SPL (issue 06a), of CQL, Exabeam and Lucene (06b) and of
//! ES|QL and EQL (issue 3836):
//! the public rules of the corpus, each classified without a panic with the share of each class
//! pinned (a changed share is a reviewed diff), the source filter of each, and a property over
//! arbitrary text.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::fs;
use std::path::PathBuf;

use opentide_analysis::backtest::{
    NotRebasable, QueryShape, Rebase, classify, rebase, source_filter, time_relative,
};
use opentide_core::LanguageId;
use proptest::prelude::*;

/// The rule queries of `crates/testdata/conformance/external/<dir>` that end in `extension`,
/// without the broken twins, by file name.
fn rules(dir: &str, extension: &str) -> Vec<(String, String)> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/external")
        .join(dir);
    let mut rules: Vec<(String, String)> = fs::read_dir(path)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            let name = path.file_name().unwrap().to_string_lossy();
            name.ends_with(extension) && !name.contains(".broken.")
        })
        .map(|path| {
            (
                path.file_name().unwrap().to_string_lossy().into_owned(),
                fs::read_to_string(&path).unwrap(),
            )
        })
        .collect();
    rules.sort();
    rules
}

/// Like [`rules`], for a directory that holds the rules in folders of its own.
fn rules_below(dir: &str, extension: &str) -> Vec<(String, String)> {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/external")
        .join(dir);
    let mut rules = Vec::new();
    let mut folders = vec![base.clone()];
    while let Some(folder) = folders.pop() {
        for entry in fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
                continue;
            }
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            if name.ends_with(extension) && !name.contains(".broken.") {
                // `folder/rule.cql` on every OS: its components joined by
                // `/`, never Windows's `\`.
                let shown = path
                    .strip_prefix(&base)
                    .unwrap()
                    .components()
                    .map(|part| part.as_os_str().to_string_lossy())
                    .collect::<Vec<_>>()
                    .join("/");
                rules.push((shown, fs::read_to_string(&path).unwrap()));
            }
        }
    }
    rules.sort();
    rules
}

/// How many of the rules have a source filter, and how many read the clock: a clock reader is
/// `now()`, `start()` or `end()`, or what the tree does not show and so may hide one (a saved query,
/// a parameter, a function the catalog lacks).
fn sources_and_clocks(language: LanguageId, rules: &[(String, String)]) -> (usize, usize) {
    let filters = rules
        .iter()
        .filter(|(_, text)| source_filter(language, text).is_some())
        .count();
    let clocks = rules
        .iter()
        .filter(|(_, text)| time_relative(language, text))
        .count();
    (filters, clocks)
}

/// The names of the rules of `language` with class `shape`.
fn named(language: LanguageId, rules: &[(String, String)], shape: QueryShape) -> Vec<&str> {
    rules
        .iter()
        .filter(|(_, text)| classify(language, text) == shape)
        .map(|(name, _)| name.as_str())
        .collect()
}

/// The number of rules of each class: row-wise, aggregating, not told.
fn shares(language: LanguageId, rules: &[(String, String)]) -> (usize, usize, usize) {
    let mut counts = (0, 0, 0);
    for (_, text) in rules {
        match classify(language, text) {
            QueryShape::RowWise => counts.0 += 1,
            QueryShape::Aggregating => counts.1 += 1,
            QueryShape::Unknown => counts.2 += 1,
        }
    }
    counts
}

#[test]
fn the_kql_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("kql", ".kql");
    assert_eq!(rules.len(), 15, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Kql, &rules), (1, 14, 0));
    let row_wise: Vec<&str> = rules
        .iter()
        .filter(|(_, text)| classify(LanguageId::Kql, text) == QueryShape::RowWise)
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(row_wise, ["AccountCreatedDeletedByNonApprovedUser.kql"]);
}

#[test]
fn the_spl_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("spl", ".spl");
    assert_eq!(rules.len(), 14, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Spl, &rules), (0, 14, 0));
}

#[test]
fn the_cql_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules_below("cql", ".cql");
    assert_eq!(rules.len(), 45, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Cql, &rules), (4, 38, 3));
    // The four that fold: a wrongly row-wise rule here is a reviewed diff.
    assert_eq!(
        named(LanguageId::Cql, &rules, QueryShape::RowWise),
        [
            "log-sources/fluentbit.cql",
            "parsers-only/cisco-asa.cql",
            "parsers-only/fortinet-fortigate.cql",
            "parsers-only/squid-proxy.cql"
        ]
    );
    assert_eq!(
        named(LanguageId::Cql, &rules, QueryShape::Unknown),
        [
            "log-sources/1-password-audit.cql",
            "parsers-only/deciso-opnsense.cql",
            "queries-only/httprequestdetect.cql"
        ]
    );
    // None starts with a `#repo=` or `#type=` tag, which is what names a source in CQL. 26 read the
    // clock: `end()` (16) and `start()` (4), the search's own span, `now()` (8), and saved queries
    // (`$name()`, 9), which may hide one.
    assert_eq!(all_sources(LanguageId::Cql, &rules), []);
    assert_eq!(sources_and_clocks(LanguageId::Cql, &rules), (0, 26));
}

#[test]
fn the_exabeam_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("exabeam", ".exabeam");
    assert_eq!(rules.len(), 16, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Exabeam, &rules), (10, 4, 2));
    assert_eq!(
        named(LanguageId::Exabeam, &rules, QueryShape::Unknown),
        [
            "dns-tunnel-length.rule.exabeam",
            "privileged-login-outside-jump-hosts.rule.exabeam"
        ]
    );
    // One rule names its source (`vendor`); the others filter on the event, which is detection.
    assert_eq!(
        all_sources(LanguageId::Exabeam, &rules),
        [(
            "windows-log-cleared.rule.exabeam".to_owned(),
            vec!["Microsoft".to_owned()]
        )]
    );
    assert_eq!(sources_and_clocks(LanguageId::Exabeam, &rules), (1, 0));
}

#[test]
fn the_lucene_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("lucene", ".lucene");
    assert_eq!(rules.len(), 10, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Lucene, &rules), (10, 0, 0));
    assert_eq!(sources_and_clocks(LanguageId::Lucene, &rules), (0, 0));
}

#[test]
fn the_carbon_black_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("lucene-carbon-black", ".lucene");
    assert_eq!(rules.len(), 40, "the corpus has gained or lost rules");
    assert_eq!(shares(LanguageId::Lucene, &rules), (40, 0, 0));
    assert_eq!(sources_and_clocks(LanguageId::Lucene, &rules), (0, 0));
}

#[test]
fn the_eql_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("eql", ".eql");
    assert_eq!(rules.len(), 12, "the corpus has gained or lost rules");
    // Every rule is `any where <condition>`: one event query, which folds.
    assert_eq!(shares(LanguageId::Eql, &rules), (12, 0, 0));
    assert_eq!(sources_and_clocks(LanguageId::Eql, &rules), (0, 0));
}

#[test]
fn the_esql_rules_of_the_corpus_are_classified_with_these_shares() {
    let rules = rules("esql", ".esql");
    assert_eq!(rules.len(), 12, "the corpus has gained or lost rules");
    // Every rule is `FROM ... | WHERE ...` with no aggregation or limit: one pipeline of filters.
    assert_eq!(shares(LanguageId::Esql, &rules), (12, 0, 0));
    assert_eq!(sources_and_clocks(LanguageId::Esql, &rules), (0, 0));
}

/// Every `source_filter` of the corpus, per language, as its sources.
fn all_sources(language: LanguageId, rules: &[(String, String)]) -> Vec<(String, Vec<String>)> {
    rules
        .iter()
        .filter_map(|(name, text)| {
            source_filter(language, text).map(|filter| (name.clone(), filter.sources))
        })
        .collect()
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn no_text_panics_any_language(text in "\\PC{0,200}") {
        for language in [LanguageId::Cql, LanguageId::Exabeam, LanguageId::Lucene, LanguageId::Esql, LanguageId::Eql] {
            let _ = classify(language, &text);
            let _ = time_relative(language, &text);
            let _ = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
        }
        for language in [LanguageId::Kql, LanguageId::Spl, LanguageId::Cql, LanguageId::Exabeam, LanguageId::Lucene] {
            let _ = source_filter(language, &text);
        }
    }

    #[test]
    fn no_pipeline_of_kql_or_spl_source_words_panics_and_a_source_filter_is_never_a_filter_on_detection(
        words in proptest::collection::vec(
            prop::sample::select(vec![
                "T", "U", "|", "where", "let", "x", "=", "5", ";", "union", "join", "(", ")", "on", "k",
                "['q']", "Sign*", "*", "database(\"d\").T", "table(\"U\")", "lookup", "ago(1h)",
                "index=main", "index=*", "index", "IN", "sourcetype=s", "source=\"/x\"", "OR", "NOT",
                "[", "]", "search", "append", "`m`", "host=h", "stats", "count",
            ]),
            0..30,
        )
    ) {
        let text = words.join(" ");
        for language in [LanguageId::Kql, LanguageId::Spl] {
            if let Some(filter) = source_filter(language, &text) {
                prop_assert!(!filter.sources.is_empty(), "{:?} `{}`", language, text);
                prop_assert!(!filter.count_query.contains("ago("), "{:?} `{}`", language, text);
                prop_assert!(!filter.count_query.contains("host=h"), "{:?} `{}`", language, text);
                // What it counts, it classifies as a query that parses.
                prop_assert!(
                    rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap())
                        != Err(NotRebasable::Malformed),
                    "{:?} `{}`", language, text
                );
            }
        }
    }

    #[test]
    fn no_pipeline_of_cql_exabeam_or_lucene_words_panics_and_the_three_agree_on_what_is_no_query(
        words in proptest::collection::vec(
            prop::sample::select(vec![
                "#repo=x", "|", "count()", "groupBy([a])", "now()", "eval(", ")", "a:1", "AND", "OR",
                "NOT", "GROUP-BY", "SELECT", "LIMIT", "5", "FROM", "WHERE", "(", "[", "]", "TO",
                "\"x\"", "a=1", ":=", "case", "{", "}", "*", "now-1h", "b:[1", "?p", "$q()",
            ]),
            0..30,
        )
    ) {
        let text = words.join(" ");
        for language in [LanguageId::Cql, LanguageId::Exabeam, LanguageId::Lucene] {
            let shape = classify(language, &text);
            let relative = time_relative(language, &text);
            let rebased = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
            let filter = source_filter(language, &text);
            // Whatever is not told as a query is time-relative and malformed to rebase; whatever
            // has a source filter parses.
            if rebased == Err(NotRebasable::Malformed) {
                prop_assert_eq!(shape, QueryShape::Unknown, "{:?} `{}`", language, text);
                prop_assert!(relative, "{:?} `{}`", language, text);
                prop_assert!(filter.is_none(), "{:?} `{}`", language, text);
            }
            if filter.is_some() {
                prop_assert!(rebased != Err(NotRebasable::Malformed), "{:?} `{}`", language, text);
            }
        }
    }

    #[test]
    fn no_pipeline_of_esql_or_eql_words_panics_and_the_answers_agree(
        words in proptest::collection::vec(
            prop::sample::select(vec![
                "FROM", "logs-*", "METADATA", "_id", "|", "WHERE", "EVAL", "KEEP", "DROP", "STATS",
                "LIMIT", "SORT", "a", "==", "1", "NOW()", "?_tstart", "(", ")", "\"x\"", "AND",
                "process", "any", "where", "sequence", "[", "]", "by", "with", "maxspan=5m", "head",
                "5", "sample", "join", "like~", ",", "not", "//", "/*", "*/",
            ]),
            0..30,
        )
    ) {
        let text = words.join(" ");
        for language in [LanguageId::Esql, LanguageId::Eql] {
            let shape = classify(language, &text);
            let relative = time_relative(language, &text);
            let rebased = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
            match rebased {
                // Text that is no query is not told, and might read the clock.
                Err(NotRebasable::Malformed) => {
                    prop_assert_eq!(shape, QueryShape::Unknown, "{:?} `{}`", language, text);
                    prop_assert!(relative, "{:?} `{}`", language, text);
                }
                // A query that reads the clock is told, and is not rewritten.
                Err(NotRebasable::Unsupported) => {
                    prop_assert!(relative, "{:?} `{}`", language, text);
                    prop_assert!(shape != QueryShape::Unknown, "{:?} `{}`", language, text);
                }
                Err(other) => prop_assert!(false, "{language:?} `{text}`: {other}"),
                // A query that reads no clock is its own rebase.
                Ok(Rebase::Rewritten { text: same, substitutions }) => {
                    prop_assert_eq!(same, text.clone());
                    prop_assert_eq!(substitutions, 0);
                    prop_assert!(!relative, "{:?} `{}`", language, text);
                    prop_assert!(shape != QueryShape::Unknown, "{:?} `{}`", language, text);
                }
                Ok(Rebase::JobParameter) => prop_assert!(false, "{language:?} `{text}`"),
            }
            // EQL has no clock: only text that is no query is time-relative.
            if language == LanguageId::Eql {
                prop_assert_eq!(relative, shape == QueryShape::Unknown, "`{}`", text);
            }
        }
    }

    #[test]
    fn no_text_panics_kql_or_spl(text in "\\PC{0,200}") {
        for language in [LanguageId::Kql, LanguageId::Spl] {
            let _ = classify(language, &text);
            let _ = time_relative(language, &text);
            let _ = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
        }
    }

    #[test]
    fn no_pipeline_of_query_words_panics_and_a_clock_free_text_is_its_own_rebase(
        words in proptest::collection::vec(
            prop::sample::select(vec![
                "T", "|", "where", "summarize", "count()", "by", "ago(1h)", "now()", "let", "=",
                ";", "(", ")", "[", "]", "\"x\"", "`m`", "index=main", "stats", "earliest=-1h",
                "datetime(2026-12-04)", "//", "```", "take", "5", "a", "==", ",", "extend",
            ]),
            0..40,
        )
    ) {
        let text = words.join(" ");
        for language in [LanguageId::Kql, LanguageId::Spl] {
            let _ = classify(language, &text);
            let relative = time_relative(language, &text);
            let rebased = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
            // Text that reads no clock needs no rewrite: KQL gives it back, SPL leaves the
            // instant to the job.
            if !relative {
                match rebased {
                    Ok(Rebase::Rewritten { text: same, substitutions }) => {
                        prop_assert_eq!(same, text.clone());
                        prop_assert_eq!(substitutions, 0);
                    }
                    Ok(Rebase::JobParameter) => {}
                    Err(error) => prop_assert!(false, "{language:?} refused `{text}`: {error}"),
                }
            }
        }
    }

    /// Text that does not parse (an unclosed parenthesis after words that open no string, comment
    /// or macro) is not told, might read the clock, and is malformed to rebase: in both languages.
    #[test]
    fn text_that_does_not_parse_is_not_told_reads_the_clock_and_is_malformed(
        words in proptest::collection::vec(
            prop::sample::select(vec![
                "T", "|", "where", "count()", "by", "ago(1h)", "now()", "index=main", "stats",
                "earliest=-1h", "take", "5", "a", "==", ",", "extend",
            ]),
            0..20,
        )
    ) {
        let text = format!("{} | where ((a", words.join(" "));
        for language in [LanguageId::Kql, LanguageId::Spl] {
            prop_assert_eq!(classify(language, &text), QueryShape::Unknown, "{}", text);
            prop_assert!(time_relative(language, &text), "{}", text);
            prop_assert_eq!(
                rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap()),
                Err(NotRebasable::Malformed),
                "{}", text
            );
        }
    }
}
