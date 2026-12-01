//! The parser's trees as snapshots (`tests/snapshots/trees__*`): one tree per corpus fixture,
//! valid and invalid alike, grouped by the part of the grammar it shows (the pipeline and its
//! search terms, `where` and `eval` expressions, the commands with a rule of their own, the
//! stats family and `tstats`, the field-list commands). A fixture's first line is its `prod:`
//! tag, not part of the query. The verdicts are `parser_corpus.rs`'s.

mod support;

use std::path::Path;
use support::{body, render};

/// The SPL fixtures of the corpus.
fn corpus() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl")
}

#[test]
fn every_search_fixture_is_a_snapshot() {
    let mut count = 0;
    insta::glob!(corpus(), "*.spl", |path| {
        let name = path.file_name().expect("name").to_string_lossy();
        let searchy = [
            "bare_search",
            "search_",
            "in_clause",
            "term_clause",
            "case_clause",
            "macro",
            "comment",
            "field_value",
        ]
        .iter()
        .any(|p| name.starts_with(p));
        if !searchy {
            return;
        }
        count += 1;
        insta::assert_snapshot!(render(&body(path)));
    });
    assert!(count > 15 || count == 0, "{count} fixtures");
}

#[test]
fn the_expression_fixtures_are_snapshots() {
    insta::glob!(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl"),
        "*.spl",
        |path| {
            let name = path.file_name().expect("name").to_string_lossy();
            if [
                "where_command",
                "eval_command",
                "assignment",
                "function_call",
            ]
            .iter()
            .any(|p| name.starts_with(p))
            {
                insta::assert_snapshot!(render(&body(path)));
            }
        }
    );
}

#[test]
fn the_command_fixtures_are_snapshots() {
    insta::glob!(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl"),
        "*.spl",
        |path| {
            let name = path.file_name().expect("name").to_string_lossy();
            let listed = [
                "join_command",
                "lookup_",
                "inputlookup_command",
                "outputlookup_command",
                "foreach_command",
                "spath_command",
                "tojson_command",
                "catalog_command",
                "unknown_command",
                "command_option",
                "function_call",
            ];
            if listed.iter().any(|p| name.starts_with(p)) {
                insta::assert_snapshot!(render(&body(path)));
            }
        }
    );
}

#[test]
fn the_stats_fixtures_are_snapshots() {
    insta::glob!(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl"),
        "*.spl",
        |path| {
            let name = path.file_name().expect("name").to_string_lossy();
            if ["stats_", "chart_where", "tstats_"]
                .iter()
                .any(|p| name.starts_with(p))
            {
                insta::assert_snapshot!(render(&body(path)));
            }
        }
    );
}

#[test]
fn the_table_fixtures_are_snapshots() {
    insta::glob!(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl"),
        "*.spl",
        |path| {
            let name = path.file_name().expect("name").to_string_lossy();
            let listed = [
                "table_command",
                "fields_command",
                "rename_",
                "dedup_",
                "sort_",
                "head_command",
                "tail_command",
                "rex_command",
                "fillnull_command",
                "mvexpand_command",
                "makemv_command",
                "field_name",
            ];
            if listed.iter().any(|p| name.starts_with(p)) {
                insta::assert_snapshot!(render(&body(path)));
            }
        }
    );
}
