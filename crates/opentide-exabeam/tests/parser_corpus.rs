//! The parser over every Exabeam query of the corpora: the corpus fixtures, the conformance
//! queries of the specification and the external rules with their broken twins. The tree
//! holds every byte, no toolkit guard fires on these small inputs (an error is the grammar's),
//! and a query no one broke parses without an error. The reference checker's verdicts are
//! `reference.rs`'s, each fixture's production the corpus gate's (`opentide-analysis`), the
//! trees themselves `trees.rs`'s snapshots.

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_exabeam::debug_roundtrip;
use opentide_parse::ErrorKind;

use std::path::PathBuf;

/// Every `.exabeam` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("exabeam", 100)
}

/// `(name, query)` of each corpus file: a fixture's first line is its `prod:` tag, not the
/// query.
fn queries() -> Vec<(String, String)> {
    let files = corpus();
    assert!(files.len() >= 100, "found {} corpus files", files.len());
    files
        .into_iter()
        .map(|path| {
            let name = path.to_string_lossy().replace('\\', "/");
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            let query = if name.contains("/corpus/exabeam/") {
                text.lines().skip(1).collect::<Vec<_>>().join("\n")
            } else {
                text
            };
            (name, query)
        })
        .collect()
}

/// Whether the file at `name` is broken on purpose: an invalid fixture, a broken twin or an
/// invalid conformance query.
fn broken(name: &str) -> bool {
    name.contains("__invalid") || name.contains(".broken.") || name.contains("/invalid/")
}

#[test]
fn the_tree_holds_every_byte_of_every_query() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    for (name, query) in queries() {
        let (text, _, _) = debug_roundtrip(&query);
        assert_eq!(text, query, "{name}");
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn no_guard_fires_on_the_corpora() {
    for (name, query) in queries() {
        let (_, errors, _) = debug_roundtrip(&query);
        assert!(
            errors.iter().all(|e| e.kind == ErrorKind::Syntax),
            "{name}: {errors:?}"
        );
    }
}

#[test]
fn an_unbroken_query_parses_without_an_error() {
    let mut clean = 0;
    for (name, query) in queries() {
        if !broken(&name) {
            let (_, errors, _) = debug_roundtrip(&query);
            assert!(errors.is_empty(), "{name}: {errors:?}");
            clean += 1;
        }
    }
    assert!(clean >= 40, "only {clean} unbroken queries");
}
