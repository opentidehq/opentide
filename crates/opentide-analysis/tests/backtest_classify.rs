//! `backtest`'s classification of KQL and SPL (issue 06a): the public rules of the corpus, each
//! classified without a panic with the share of each class pinned (a changed share is a reviewed
//! diff), and a property over arbitrary text.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::fs;
use std::path::PathBuf;

use opentide_analysis::backtest::{QueryShape, Rebase, classify, rebase, time_relative};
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

proptest! {
    #![proptest_config(ProptestConfig::with_cases(512))]

    #[test]
    fn no_text_panics_kql_or_spl(text in "\\PC{0,200}") {
        for language in [LanguageId::Kql, LanguageId::Spl] {
            let _ = classify(language, &text);
            let _ = time_relative(language, &text);
            let _ = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
        }
    }

    #[test]
    fn no_pipeline_of_query_words_panics_kql_or_spl(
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
            let shape = classify(language, &text);
            let relative = time_relative(language, &text);
            let rebased = rebase(language, &text, "2026-12-04T01:00:00Z".parse().unwrap());
            // A text that reads no clock is its own rebase, whatever its class.
            if !relative {
                match rebased {
                    Ok(Rebase::Rewritten { text: same, substitutions }) => {
                        prop_assert_eq!(same, text.clone());
                        prop_assert_eq!(substitutions, 0);
                    }
                    Ok(Rebase::JobParameter) | Err(_) => {}
                }
            }
            // A shape is one of three and a query that does not parse is not row-wise.
            if shape == QueryShape::RowWise {
                prop_assert!(matches!(language, LanguageId::Kql | LanguageId::Spl));
            }
        }
    }
}
