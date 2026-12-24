//! `cargo xtask check-duties` (`src/duties.rs`): the repository passes it, and
//! each way a cell can stop being true is reported.

#![expect(clippy::expect_used, reason = "a test: a failed set-up is a failure")]

use std::fs;
use std::path::PathBuf;

use xtask::duties::{self, Cell, Duty, Row, TABLE};

fn root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

#[test]
fn every_platform_answers_every_duty() {
    let problems = duties::check(&root(), TABLE).expect("crates/ is readable");
    assert!(
        problems.is_empty(),
        "xtask/src/duties.rs:\n  {}",
        problems.join("\n  ")
    );
}

/// The table with the Sentinel cell of its first row replaced, or removed.
fn with_sentinel(cell: Option<Cell>) -> Vec<String> {
    let mut cells = TABLE[0].cells.to_vec();
    match cell {
        Some(cell) => cells[0].1 = cell,
        None => {
            cells.remove(0);
        }
    }
    let mut table = TABLE.to_vec();
    table[0] = Row {
        duty: TABLE[0].duty,
        cells: cells.leak(),
    };
    duties::check(&root(), &table).expect("crates/ is readable")
}

#[test]
fn an_absent_cell_or_row_is_reported() {
    assert_eq!(
        with_sentinel(None),
        ["removed_rule_gone: sentinel needs exactly one cell"]
    );
    assert_eq!(
        duties::check(&root(), &TABLE[1..]).expect("crates/ is readable"),
        ["removed_rule_gone: 0 rows, not one"]
    );
}

#[test]
fn a_named_test_must_exist_be_a_test_and_mention_its_platform() {
    for (reference, problem) in [
        (
            "crates/opentide-connectors/tests/sentinel.rs::no_such_test",
            "has no test `no_such_test` that runs",
        ),
        // A helper, not a test.
        (
            "crates/opentide-connectors/tests/sentinel.rs::deploy_deleting",
            "has no test `deploy_deleting` that runs",
        ),
        // Another platform's test, whose id starts with this one's.
        (
            "crates/opentide-connectors/tests/sentinel_one_failures.rs::a_delete_of_a_rule_the_read_confirms_gone_is_gone",
            "does not mention sentinel",
        ),
    ] {
        let problems = with_sentinel(Some(Cell::Test(reference)));
        assert!(
            problems.len() == 1 && problems[0].ends_with(problem),
            "{reference}: {problems:?}"
        );
    }
}

#[test]
fn a_kept_link_must_name_a_heading_whose_section_names_the_platform() {
    assert_eq!(
        with_sentinel(Some(Cell::Kept("docs/cli/deploy.md#no-such-heading"))),
        ["removed_rule_gone: sentinel: docs/cli/deploy.md has no heading #no-such-heading"]
    );
    // Another platform's section.
    assert_eq!(
        with_sentinel(Some(Cell::Kept(
            "docs/cli/diagnostics.md#exabeam_schedule_retained"
        ))),
        [
            "removed_rule_gone: sentinel: docs/cli/diagnostics.md#exabeam_schedule_retained does \
             not mention sentinel"
        ]
    );
}

#[test]
fn a_gap_whose_test_exists_is_reported() {
    let scratch = tempfile::tempdir().expect("a scratch directory");
    let tests = scratch.path().join("crates/x/tests");
    fs::create_dir_all(&tests).expect("directories");
    let name = Duty::RemovedRuleGone.test_name("sentinel");
    fs::write(tests.join("t.rs"), format!("#[test]\nfn {name}() {{}}\n")).expect("a file");
    let table = [Row {
        duty: Duty::RemovedRuleGone,
        cells: &[("sentinel", Cell::Missing("no test"))],
    }];
    let problems = duties::check(scratch.path(), &table).expect("crates/ is readable");
    let wanted =
        format!("removed_rule_gone: sentinel: Missing, but `{name}` exists: name it in the cell");
    assert!(problems.contains(&wanted), "{problems:?}");
}

/// A scratch repository's one test, `t`, under `source`'s attributes and body,
/// as the Sentinel cell *cell* makes of it.
fn problems_of(source: &str, cell: fn(&'static str) -> Cell) -> Vec<String> {
    let scratch = tempfile::tempdir().expect("a scratch directory");
    let tests = scratch.path().join("crates/x/tests");
    fs::create_dir_all(&tests).expect("directories");
    fs::write(tests.join("x.rs"), source).expect("a file");
    let table = [Row {
        duty: Duty::RemovedRuleGone,
        cells: vec![("sentinel", cell("crates/x/tests/x.rs::t"))].leak(),
    }];
    let problems = duties::check(scratch.path(), &table).expect("crates/ is readable");
    let ours = problems
        .iter()
        .filter_map(|problem| problem.strip_prefix("removed_rule_gone: sentinel: "));
    ours.map(str::to_owned).collect()
}

#[test]
fn a_named_test_must_run_and_assert() {
    let none: [&str; 0] = [];
    let body = "fn t() {\n    assert!(sentinel());\n}\n";
    // An attribute over several lines, as rustfmt lays a long one out.
    let long = "#[test]\n#[expect(\n    clippy::too_many_lines,\n    reason = \"r\"\n)]\n";
    assert_eq!(problems_of(&format!("{long}{body}"), Cell::Test), none);
    let gone = ["crates/x/tests/x.rs has no test `t` that runs"];
    for above in [
        "#[test]\n#[ignore = \"by hand\"]\n",
        "#[test]\nfn other() {\n}\n",
        "",
    ] {
        assert_eq!(problems_of(&format!("{above}{body}"), Cell::Test), gone);
    }
    assert_eq!(
        problems_of("#[test]\nfn t() {\n    sentinel();\n}\n", Cell::Test),
        ["`crates/x/tests/x.rs::t` asserts nothing itself"]
    );
}

#[test]
fn a_walking_tests_file_must_quote_the_platforms_id() {
    let test = "#[test]\nfn t() {\n    assert!(ALL.iter().all(holds));\n}\n";
    let with = |row: &str| {
        problems_of(
            &format!("const ALL: [&str; 1] = [{row}];\n\n{test}"),
            Cell::Walks,
        )
    };
    let none: [&str; 0] = [];
    assert_eq!(with("\"sentinel\""), none);
    assert_eq!(
        with("\"sentinel_one\""),
        ["`crates/x/tests/x.rs::t` does not mention sentinel"]
    );
}
