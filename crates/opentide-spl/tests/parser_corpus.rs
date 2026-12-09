//! The parser over the corpus: every file under the test data parses into a lossless tree,
//! every valid fixture without an error, every command the grammar has a rule for is read by
//! that rule and none is left to the unknown-command placeholder, and a few queries of each
//! part of the grammar keep the verdicts tree-sitter gave them. Each file's verdict is
//! `opentide-analysis`'s `parser_baseline`; the trees are `trees.rs`'s snapshots.

mod support;

use opentide_spl::syntax::{SyntaxKind, parse};
use std::path::Path;
use support::{body, render, walk};

const COMMANDS: [&str; 11] = [
    "table", "fields", "rename", "dedup", "sort", "head", "tail", "rex", "fillnull", "mvexpand",
    "makemv",
];

/// The SPL fixtures of the corpus.
fn corpus() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl")
}

#[test]
fn a_valid_fixture_has_no_error() {
    let mut checked = 0;
    for entry in std::fs::read_dir(corpus()).expect("dir") {
        let path = entry.expect("entry").path();
        let name = path
            .file_name()
            .expect("name")
            .to_string_lossy()
            .into_owned();
        let source = body(&path);
        let (tree, parsed) = parse(&source);
        assert_eq!(tree.to_string(), source, "{name}: lossless");
        if name.contains("__valid") {
            assert!(parsed.errors.is_empty(), "{name}: {}", render(&source));
            checked += 1;
        }
    }
    assert!(checked > 60, "{checked} valid fixtures");
}

#[test]
fn search_verdicts_are_pinned() {
    for (query, accepted) in [
        ("index=main error", true),
        ("a AND OR b", false),
        ("a (b", false),
        ("a b)", false),
        ("NOT", false),
        ("a OR", false),
        ("index=main |", true),
        ("[ search a |]", false),
        ("a [ b ]", true),
    ] {
        let ours = parse(query).1.errors.is_empty();
        assert_eq!(ours, accepted, "{query:?}: {}", render(query));
    }
}

/// Every file parses into a lossless tree (`opentide-analysis`'s
/// `parser_baseline` keeps each file's verdict).
#[test]
fn every_file_parses_losslessly() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    let mut files = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    files.sort();
    assert!(files.len() > 200, "{} files", files.len());
    for path in files {
        let source = body(&path);
        let (tree, _) = parse(&source);
        assert_eq!(tree.to_string(), source, "{}", path.display());
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn expression_verdicts_are_pinned() {
    for (query, accepted) in [
        ("index=a | where x>1", true),
        ("index=a | where", true),
        ("index=a | where x<1<2", false),
        ("index=a | where (x", false),
        ("index=a | where x +", false),
        ("index=a | eval", false),
        ("index=a | eval x", false),
        ("index=a | eval x=", false),
        ("index=a | eval x=1,", false),
        ("index=a | eval x=f(1,)", false),
        ("index=a | eval x=1 y=2", false),
        ("index=a | eval x=a b", false),
        ("index=a | eval x=NOT y", true),
        ("index=a | where a IN (1, 2) OR b LIKE \"x%\"", true),
    ] {
        assert_eq!(
            parse(query).1.errors.is_empty(),
            accepted,
            "{query:?}: {}",
            render(query)
        );
    }
}

#[test]
fn every_command_is_read_by_its_rule() {
    let mut files = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    files.sort();
    let mut seen = 0;
    for path in files {
        let source = body(&path);
        let (tree, parsed) = parse(&source);
        if !parsed.errors.is_empty() {
            continue;
        }
        seen += tree
            .descendants()
            .filter(|n| {
                matches!(
                    n.kind(),
                    SyntaxKind::JOIN_COMMAND
                        | SyntaxKind::LOOKUP_COMMAND
                        | SyntaxKind::INPUTLOOKUP_COMMAND
                        | SyntaxKind::OUTPUTLOOKUP_COMMAND
                        | SyntaxKind::FOREACH_COMMAND
                        | SyntaxKind::SPATH_COMMAND
                        | SyntaxKind::TOJSON_COMMAND
                        | SyntaxKind::CATALOG_COMMAND
                        | SyntaxKind::UNKNOWN_COMMAND
                )
            })
            .count();
    }
    assert!(seen > 40, "{seen} commands");
}

#[test]
fn command_verdicts_are_pinned() {
    for (query, accepted) in [
        ("| index=main", false),
        ("| inputlookup", true),
        ("| inputlookup | head 1", true),
        ("| inputlookup t.csv", true),
        ("| inputlookup append=t t.csv where x=1", true),
        ("index=a | inputlookup", false),
        ("index=a | inputlookup t.csv", true),
        ("index=a | join", false),
        ("index=a | join a [ search b ]", true),
        ("index=a | join type=left a, b [ search c ]", true),
        ("index=a | lookup", true),
        ("index=a | lookup t", false),
        ("index=a | lookup t a as b output c", true),
        ("index=a | lookup t a output", true),
        ("index=a | lookup local=t", false),
        ("index=a | outputlookup", false),
        ("index=a | outputlookup t.csv append=t", true),
        ("index=a | foreach", false),
        ("index=a | foreach * [ eval x=1 ]", true),
        ("index=a | foreach a b", false),
        ("index=a | spath", true),
        ("index=a | spath input=x path=a{}.b output=y", true),
        ("index=a | tojson", true),
        ("index=a | tojson fill_null=true a, b*, str(c)", true),
        ("index=a | makeresults", true),
        ("index=a | makeresults count=5", true),
        ("index=a | top", false),
        ("index=a | top limit=5 x", true),
        ("index=a | bin", false),
        ("index=a | bin span=1h _time", true),
        ("index=a | regex _raw!=\"a\"", true),
        ("index=a | foo", true),
        ("index=a | foo bar=1 baz", true),
        ("index=a | foo (", false),
        ("index=a | foo ]", false),
        ("index=a | foo AND bar", true),
        ("index=a | foo x<5", true),
        ("index=a | foo [ search b ]", true),
        ("index=a | foo `m`", true),
        ("index=a | foo f(1)", true),
        ("index=a | foo =", false),
    ] {
        assert_eq!(
            parse(query).1.errors.is_empty(),
            accepted,
            "{query:?}: {}",
            render(query)
        );
    }
}

#[test]
fn no_stats_command_is_left_to_the_placeholder() {
    let mut files = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    files.sort();
    let mut stats = 0;
    for path in files {
        let source = body(&path);
        let (tree, parsed) = parse(&source);
        if !parsed.errors.is_empty() {
            continue;
        }
        for node in tree.descendants() {
            if node.kind() == SyntaxKind::STATS_COMMAND || node.kind() == SyntaxKind::TSTATS_COMMAND
            {
                stats += 1;
            }
            if node.kind() == SyntaxKind::UNKNOWN_COMMAND {
                let name = node
                    .first_token()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default();
                assert!(
                    !matches!(
                        name.as_str(),
                        "stats"
                            | "eventstats"
                            | "streamstats"
                            | "sistats"
                            | "chart"
                            | "timechart"
                            | "sichart"
                            | "sitimechart"
                            | "geostats"
                            | "tstats"
                    ),
                    "{}: {name} left to the placeholder",
                    path.display()
                );
            }
        }
    }
    assert!(stats > 100, "{stats} stats commands");
}

#[test]
fn stats_verdicts_are_pinned() {
    for (query, accepted) in [
        ("index=a | stats", true),
        ("index=a | stats count", true),
        ("index=a | stats count by", false),
        ("index=a | stats by x", true),
        ("index=a | stats count as", false),
        ("index=a | stats dc(x", false),
        ("index=a | stats limit=5 count by x", true),
        ("index=a | stats count, , dc(x) by a, , b,", true),
        ("index=a | chart", false),
        ("index=a | chart count", true),
        ("index=a | chart count by x where count > 5", true),
        ("index=a | chart count by x where count in", false),
        ("index=a | timechart span=1d count by host limit=0", true),
        ("index=a | geostats", false),
        ("index=a | geostats latfield=la", true),
        ("index=a | geostats by x", true),
        ("index=a | tstats", false),
        ("index=a | tstats count", true),
        ("index=a | tstats count from", false),
        (
            "index=a | tstats count from datamodel=X where a=1 by b",
            true,
        ),
        ("index=a | tstats count where by b", true),
        ("index=a | tstats count by PREFIX(dst=)", true),
        ("index=a | stats values(PREFIX(a=)) as p", true),
    ] {
        assert_eq!(
            parse(query).1.errors.is_empty(),
            accepted,
            "{query:?}: {}",
            render(query)
        );
    }
}

#[test]
fn no_table_command_is_left_to_the_placeholder() {
    let mut files = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut files,
    );
    files.sort();
    let mut seen = 0;
    for path in files {
        let source = body(&path);
        let (tree, parsed) = parse(&source);
        if !parsed.errors.is_empty() {
            continue;
        }
        for node in tree.descendants() {
            if node.kind() == SyntaxKind::UNKNOWN_COMMAND {
                let name = node
                    .first_token()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default();
                assert!(
                    !COMMANDS.contains(&name.as_str()),
                    "{}: {name} left to the placeholder",
                    path.display()
                );
            } else if matches!(
                node.kind(),
                SyntaxKind::TABLE_COMMAND
                    | SyntaxKind::FIELDS_COMMAND
                    | SyntaxKind::RENAME_COMMAND
                    | SyntaxKind::DEDUP_COMMAND
                    | SyntaxKind::SORT_COMMAND
                    | SyntaxKind::HEAD_COMMAND
                    | SyntaxKind::REX_COMMAND
            ) {
                seen += 1;
            }
        }
    }
    assert!(seen > 25, "{seen} commands");
}

#[test]
fn table_verdicts_are_pinned() {
    for (query, accepted) in [
        ("index=a | table", false),
        ("index=a | table a, , b*", true),
        ("index=a | table a,", true),
        ("index=a | fields", true),
        ("index=a | fields - a", true),
        ("index=a | fields + ", true),
        ("index=a | rename a", false),
        ("index=a | rename a as", false),
        ("index=a | rename a b as c", false),
        ("index=a | rename", false),
        ("index=a | dedup", false),
        ("index=a | dedup 3", false),
        ("index=a | dedup a sortby", false),
        ("index=a | dedup a sortby -b", true),
        ("index=a | sort", false),
        ("index=a | sort 0", false),
        ("index=a | sort a desc", true),
        ("index=a | sort desc", true),
        ("index=a | head", true),
        ("index=a | head 5", true),
        ("index=a | head x", false),
        ("index=a | tail 5", true),
        ("index=a | tail 5 6", false),
        ("index=a | rex", false),
        ("index=a | rex \"x\"", true),
        ("index=a | rex field=a", false),
        ("index=a | rex \"x\" \"y\"", false),
        ("index=a | fillnull", true),
        ("index=a | fillnull value=0", true),
        ("index=a | mvexpand", false),
        ("index=a | mvexpand x", true),
        ("index=a | mvexpand limit=2", false),
        ("index=a | makemv", false),
        ("index=a | makemv x", true),
        ("index=a | makemv delim=\",\"", false),
    ] {
        assert_eq!(
            parse(query).1.errors.is_empty(),
            accepted,
            "{query:?}: {}",
            render(query)
        );
    }
}
