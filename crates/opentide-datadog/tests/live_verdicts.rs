//! The Datadog search syntax against recorded verdicts of a live Datadog organisation.
//!
//! `crates/testdata/oracles/datadog/*.datadog` are probes (issue #1918) that
//! `scripts/engine/oracles/datadog/live.py` sent to a Datadog organisation on datadoghq.eu
//! (December 2026): each as the query of a threshold rule to `POST /rules/test`, and to
//! Logs Search. `expected.tsv` records, per probe, the rule verdict (`rules`), the Logs Search
//! verdict (`logs`) and which of the probe's events (`events.json`) the rule's query matched.
//! This test needs no organisation. It holds the engine to those verdicts:
//!
//! - profile `rule` reports an error exactly when Datadog refused the rule (`ERR`);
//! - profile `search` reports an error exactly when Logs Search refused the query;
//!
//! except the silent never-matches the engine reports on purpose (`SILENT`) and the
//! disagreements `EXCEPTIONS` lists with their issue. A listed probe the engine
//! now agrees with fails, so the list stays exact. `CODES` names the finding a probe must get
//! whatever its severity: the probes whose query Datadog takes but never matches as written.

use opentide_core::Severity;
use opentide_datadog::{Profile, findings};
use std::fs;
use std::path::PathBuf;

/// Where the engine and Datadog disagree: (probe, profile, why). None since #3411, #3412 and
/// #3418; a new disagreement is listed here with its issue until it is fixed.
const EXCEPTIONS: &[(&str, &str, &str)] = &[];

/// Taken by Datadog, yet the query never matches what it says: the engine reports an error on
/// purpose, with a message that says so. A comparison with no colon never matches (#3411); a
/// `!` inside a term is NOT of what follows (`@a:foo!bar` is `@a:foo` without `bar`).
const SILENT: &[(&str, &str)] = &[
    (
        "comparison_no_colon.datadog",
        "datadog_comparison_without_colon",
    ),
    (
        "comparison_no_colon_tag.datadog",
        "datadog_comparison_without_colon",
    ),
    ("bang_inside_term.datadog", "datadog_unescaped_special"),
];

/// The finding a probe must get: Datadog takes the query, yet as written it never matches
/// what it reads as (`matched` in `expected.tsv`).
const CODES: &[(&str, &str)] = &[
    ("wildcard_in_phrase.datadog", "datadog_wildcard_in_phrase"),
    (
        "phrase_wrapped_in_stars.datadog",
        "datadog_wildcard_in_phrase",
    ),
    ("phrase_star_suffix.datadog", "datadog_wildcard_in_phrase"),
    ("curly_quotes.datadog", "datadog_curly_quote"),
    ("hash_tag.datadog", "datadog_calculated_field_in_rule"),
    (
        "hash_tag_wildcard.datadog",
        "datadog_calculated_field_in_rule",
    ),
    ("attribute_without_at.datadog", "datadog_unknown_attribute"),
    (
        "implicit_and_in_value_group.datadog",
        "datadog_mixed_boolean",
    ),
    ("or_then_and.datadog", "datadog_mixed_boolean"),
    ("lowercase_and.datadog", "datadog_lowercase_operator"),
    ("lowercase_not.datadog", "datadog_lowercase_operator"),
    ("lowercase_or.datadog", "datadog_lowercase_operator"),
    // The never-matches #3417 added findings for.
    ("duration_unit_s.datadog", "datadog_duration_in_rule"),
    ("duration_unit_ms.datadog", "datadog_duration_in_rule"),
    ("cidr_as_value.datadog", "datadog_cidr_as_value"),
    ("slash_regex.datadog", "datadog_slash_regex"),
    ("value_or_full_text.datadog", "datadog_or_free_text"),
    ("range_duration_units.datadog", "datadog_duration_in_rule"),
    // `&&` or `||` touching a term: taken, but not the operator it looks like everywhere.
    ("symbol_and_glued_value.datadog", "datadog_symbol_operator"),
    (
        "symbol_or_glued_free_text.datadog",
        "datadog_symbol_operator",
    ),
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/oracles/datadog")
}

fn errs(text: &str, profile: Profile) -> bool {
    findings(text, profile)
        .iter()
        .any(|f| f.severity == Severity::Error)
}

#[test]
fn the_engine_agrees_with_live_datadog() {
    let table = fs::read_to_string(root().join("expected.tsv")).unwrap();
    let mut rows = table.lines();
    assert_eq!(rows.next(), Some("probe\trules\tlogs\tmatched"));
    let mut checked = 0;
    let mut wrong = Vec::new();
    let mut stale = Vec::new();
    for row in rows {
        let cells: Vec<&str> = row.split('\t').collect();
        assert_eq!(cells.len(), 4, "{row}");
        let name = cells[0];
        let file = fs::read_to_string(root().join(name)).unwrap();
        let text = file.strip_suffix('\n').unwrap_or(&file);
        for (profile, label, verdict) in [
            (Profile::Rule, "rule", cells[1]),
            (Profile::Search, "search", cells[2]),
        ] {
            assert!(verdict == "OK" || verdict == "ERR", "{row}");
            let silent = SILENT.iter().any(|(n, _)| *n == name);
            let agrees = errs(text, profile) == (verdict == "ERR" || silent);
            let listed = EXCEPTIONS.iter().any(|(n, p, _)| *n == name && *p == label);
            match (agrees, listed) {
                (false, false) => wrong.push(format!(
                    "{name} ({label}): Datadog {verdict}, engine {:?}",
                    findings(text, profile)
                )),
                (true, true) => stale.push(format!("{name} ({label})")),
                _ => {}
            }
        }
        for (_, code) in CODES.iter().chain(SILENT).filter(|(n, _)| *n == name) {
            let found = findings(text, Profile::Rule);
            assert!(
                found.iter().any(|f| f.code == *code),
                "{name}: expected {code}, found {found:?}"
            );
        }
        checked += 1;
    }
    assert!(wrong.is_empty(), "disagreements:\n{}", wrong.join("\n"));
    assert!(stale.is_empty(), "stale exceptions: {stale:?}");
    let probes = fs::read_dir(root())
        .unwrap()
        .filter(|e| {
            e.as_ref()
                .unwrap()
                .path()
                .extension()
                .is_some_and(|x| x == "datadog")
        })
        .count();
    assert_eq!(checked, probes, "every probe has a verdict");
    assert!(checked >= 60, "{checked} probes");
}
