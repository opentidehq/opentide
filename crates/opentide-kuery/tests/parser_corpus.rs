//! The parser over every Kibana KQL file of the corpora: the tree holds every
//! byte, no toolkit guard fires, `parses` is the parse without an error, a
//! `__valid` fixture parses without one, and an `__invalid` one is rejected:
//! by the grammar, or by the rules Kibana adds to it (`and(` needs a space),
//! which the analysis checks, as the corpus gate reads them.

use opentide_core::Severity;
use opentide_kuery::{analyze, debug_roundtrip, parses};
use opentide_parse::ErrorKind;
use std::path::{Path, PathBuf};

/// Every `.kuery` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "kuery") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata"),
        &mut out,
    );
    out.sort();
    out
}

/// The query of a corpus file: the `# prod:<rule>` tag on its first line is
/// not part of it.
fn query(file: &str) -> &str {
    match file.split_once('\n') {
        Some((tag, rest)) if tag.starts_with("# prod:") => rest,
        _ => file,
    }
}

#[test]
fn the_tree_holds_every_byte_of_every_corpus_file() {
    // No parse takes a repair: the grammar's events are one balanced root.
    let repairs = opentide_parse::repairs();
    let files = corpus();
    assert!(files.len() >= 30, "found {} corpus files", files.len());
    for path in files {
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        for source in [file.as_str(), query(&file)] {
            assert_eq!(debug_roundtrip(source).0, source, "{}", path.display());
        }
    }
    assert_eq!(opentide_parse::repairs(), repairs, "a parse took a repair");
}

#[test]
fn no_guard_fires_on_a_corpus_file() {
    for path in corpus() {
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        let (_, errors) = debug_roundtrip(query(&file));
        assert!(
            errors.iter().all(|e| *e == ErrorKind::Syntax),
            "{}: {errors:?}",
            path.display()
        );
    }
}

#[test]
fn each_fixture_has_the_verdict_its_name_gives() {
    let (mut valid, mut invalid) = (0, 0);
    for path in corpus() {
        let name = path.to_string_lossy().into_owned();
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        let source = query(&file);
        let errors = debug_roundtrip(source).1.len();
        assert_eq!(parses(source), errors == 0, "{name}");
        if name.contains("__invalid") {
            let rejected = analyze(source, |_| false)
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error);
            assert!(rejected, "{name} is accepted");
            invalid += 1;
        } else if name.contains("__valid") {
            assert_eq!(errors, 0, "{name}");
            let accepted = analyze(source, |_| false)
                .diagnostics
                .iter()
                .all(|d| d.severity != Severity::Error);
            assert!(accepted, "{name} is rejected");
            valid += 1;
        }
    }
    assert!(
        valid >= 15 && invalid >= 15,
        "{valid} valid, {invalid} invalid"
    );
}
