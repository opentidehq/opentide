//! Converting many findings to LSP ranges stays linear in every dialect:
//! `analyze` places them through one line table, never by a scan of the query
//! from its start per finding (#2794: the Carbon Black dialect, which joins the
//! lines of a query into one, moved each finding back onto the source's lines
//! through `position_to_offset`, a scan each). The guard counts the scans, not
//! time.

use opentide_core::scans_from_the_start;
use opentide_lucene::{Dialect, analyze_with};

const DIALECTS: [Dialect; 3] = [Dialect::Elastic, Dialect::CarbonBlack, Dialect::Graylog];

fn findings_without_a_scan(source: &str, dialect: Dialect) -> usize {
    let before = scans_from_the_start();
    let result = analyze_with(source, dialect);
    assert_eq!(
        scans_from_the_start(),
        before,
        "{dialect:?}: a finding was placed by a scan from the start of a {}-byte query",
        source.len()
    );
    result.diagnostics.len()
}

/// Carbon Black's `analyze` runs on the query with its newlines turned into spaces: a query of
/// many lines, each with a finding, is the case that scanned.
#[test]
fn carbon_black_places_findings_of_a_multi_line_query_through_one_table() {
    let n = 500;
    let source = "procss_name:a\n".repeat(n);
    let findings = findings_without_a_scan(&source, Dialect::CarbonBlack);
    assert!(findings >= n, "{findings} findings");
}

/// The finding lands on the source's own line and column, not the joined text's.
#[test]
fn carbon_black_findings_keep_the_source_lines() {
    let result = analyze_with("a:b\r\nprocss_name:a", Dialect::CarbonBlack);
    let unknown = result
        .diagnostics
        .iter()
        .find(|d| d.code == "cbc_unknown_field")
        .expect("a misspelt field is reported");
    assert_eq!(unknown.range.start.line, 1);
    assert_eq!(unknown.range.start.character, 0);
    assert_eq!(unknown.range.end.character, 11);
}

#[test]
fn many_findings_are_converted_through_one_table_in_every_dialect() {
    let n = 500;
    for dialect in DIALECTS {
        for source in [
            "procss_name:a\n".repeat(n),
            "a AND b OR c\n".repeat(n),
            format!("{}x", "a:[1 TO 2]\nand\n".repeat(n)),
            "\u{16}[;mSX\n".to_owned(),
        ] {
            findings_without_a_scan(&source, dialect);
        }
    }
}
