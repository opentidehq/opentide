//! #3487: the `lucene` fuzz target took 4 s on a 271 KB query of Datadog's published rules,
//! JSON lines whose text between two `/` reads as one regexp body of hundreds of characters.
//! Elasticsearch 8.19's check minimized each body's automaton by Moore's rounds, quadratic in
//! its states, up to the 8,000,000 units (now 3,000,000) of `WORK_BUDGET` a body. Every dialect checks a body
//! through `regexp::elasticsearch_problems` (Graylog the copy with its PCRE syntax masked,
//! Carbon Black keeping the syntax findings only), so each is held here to the same bound on
//! the nine bodies of the issue's input that cost most, as the fuzz target's regression inputs
//! (`opentide-fuzz/regressions/lucene/lucene-regexp-long-bodies-*`) hold them: four setting bytes
//! (the mode, the platform, the profile, the stack), then the text. A count of work units, not a
//! wall clock.

use std::path::PathBuf;

use opentide_lucene::regexp::{problems_computed_here, problems_work_here};
use opentide_lucene::{Dialect, analyze_with};

/// The text of a regression input of the `lucene` target, after its four setting bytes.
fn input(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../opentide-fuzz/regressions/lucene")
        .join(name);
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    String::from_utf8(bytes.get(4..).unwrap_or_default().to_vec()).unwrap_or_default()
}

/// The work `dialect`'s analysis of the input `name` spent on its regexp bodies: each body is
/// found once (the input's bodies are its own, so none is remembered from another test).
fn regexp_work(name: &str, dialect: Dialect) -> u64 {
    let text = input(name);
    let (computed, worked) = (problems_computed_here(), problems_work_here());
    let _ = analyze_with(&text, dialect);
    assert_eq!(
        problems_computed_here() - computed,
        9,
        "{name}: nine bodies"
    );
    problems_work_here() - worked
}

/// Under a million units a body: Moore's rounds took the 632-character one past 8,000,000.
const NINE_BODIES: u64 = 9_000_000;

/// The nine bodies are checked, not skipped: each takes Hopcroft's refinement over a
/// thousand units on each stack (1.6 million in all, measured).
const CHECKED: u64 = 9 * 2 * 1_000;

#[test]
fn elastic_checks_long_bodies_in_bounded_work() {
    let work = regexp_work("lucene-regexp-long-bodies-elastic", Dialect::Elastic);
    assert!((CHECKED..NINE_BODIES).contains(&work), "{work}");
}

#[test]
fn carbon_black_checks_long_bodies_in_bounded_work() {
    let work = regexp_work(
        "lucene-regexp-long-bodies-carbon-black",
        Dialect::CarbonBlack,
    );
    assert!((CHECKED..NINE_BODIES).contains(&work), "{work}");
}

#[test]
fn graylog_checks_long_bodies_in_bounded_work() {
    let work = regexp_work("lucene-regexp-long-bodies-graylog", Dialect::Graylog);
    assert!((CHECKED..NINE_BODIES).contains(&work), "{work}");
}
