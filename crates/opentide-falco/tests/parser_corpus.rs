//! The grammar (`src/cst.rs`) over every Falco condition of the corpora: the corpus fixtures
//! and the external rules of falcosecurity/rules and falcosecurity/plugins with their broken
//! twins. The tree holds every byte, no toolkit guard fires on these small inputs (an error is
//! the grammar's), and a condition no one broke parses without an error. libsinsp's own
//! verdicts are `libsinsp_parser.rs`'s, each fixture's production the corpus gate's
//! (`opentide-analysis`), the trees themselves `trees.rs`'s snapshots.

#[path = "../../testdata/corpus_files.rs"]
mod corpus_files;

use opentide_falco::debug_roundtrip;
use opentide_parse::ErrorKind;

use std::path::PathBuf;

/// Every `.falco` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    corpus_files::corpus("falco", 500)
}

/// `(name, condition)` of each corpus file: a fixture's first line is its `prod:` tag, not
/// the condition.
fn conditions() -> Vec<(String, String)> {
    let files = corpus();
    assert!(files.len() >= 500, "found {} corpus files", files.len());
    files
        .into_iter()
        .map(|path| {
            let name = path.to_string_lossy().replace('\\', "/");
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            let condition = if name.contains("/corpus/falco/") {
                text.lines().skip(1).collect::<Vec<_>>().join("\n")
            } else {
                text
            };
            (name, condition)
        })
        .collect()
}

/// Whether the file at `name` is broken on purpose: an invalid fixture or a broken twin.
fn broken(name: &str) -> bool {
    name.contains("__invalid") || name.contains(".broken.")
}

#[test]
fn the_tree_holds_every_byte_of_every_condition() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    for (name, condition) in conditions() {
        let (text, _, _) = debug_roundtrip(&condition);
        assert_eq!(text, condition, "{name}");
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn no_guard_fires_on_the_corpora() {
    for (name, condition) in conditions() {
        let (_, errors, _) = debug_roundtrip(&condition);
        assert!(
            errors.iter().all(|e| e.kind == ErrorKind::Syntax),
            "{name}: {errors:?}"
        );
    }
}

#[test]
fn an_unbroken_condition_parses_without_an_error() {
    let mut clean = 0;
    for (name, condition) in conditions() {
        if !broken(&name) {
            let (_, errors, _) = debug_roundtrip(&condition);
            assert!(errors.is_empty(), "{name}: {errors:?}");
            clean += 1;
        }
    }
    assert!(clean >= 250, "only {clean} unbroken conditions");
}
