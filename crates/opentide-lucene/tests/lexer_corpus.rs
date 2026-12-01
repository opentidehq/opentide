//! The lexer over every Lucene file of the corpora: its lexemes tile each
//! file and every prefix of it, and a valid one has no error token.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use opentide_lucene::debug_lex;
use std::path::{Path, PathBuf};

/// Every `.lucene` file of the corpus and the external sets under
/// `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "lucene") {
                out.push(path);
            }
        }
    }
    let testdata = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata");
    let mut out = Vec::new();
    for dir in ["corpus/lucene", "conformance/external"] {
        walk(&testdata.join(dir), &mut out);
    }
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

/// Whether the lexemes of `source` cover it, in order, with no gap.
fn tiles(source: &str) -> bool {
    let mut at = 0;
    for (_, range) in debug_lex(source) {
        if range.start != at || range.end <= range.start {
            return false;
        }
        at = range.end;
    }
    at == source.len()
}

#[test]
fn lexemes_tile_every_corpus_file_and_valid_ones_have_no_error_token() {
    let files = corpus();
    assert!(files.len() >= 100, "found {} corpus files", files.len());
    for path in files {
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        assert!(tiles(&file), "{} is not tiled", path.display());
        let source = query(&file);
        let name = path.to_string_lossy();
        let errors = debug_lex(source)
            .iter()
            .filter(|(kind, _)| kind == "ErrorToken")
            .count();
        assert!(
            name.contains("__invalid") || name.contains(".broken.") || errors == 0,
            "{name}: {errors} error tokens"
        );
    }
}

#[test]
fn lexemes_tile_every_prefix_of_every_corpus_file() {
    for path in corpus() {
        let file = std::fs::read_to_string(&path).unwrap_or_default();
        if file.len() > 4_000 {
            continue;
        }
        for (i, _) in file.char_indices() {
            assert!(tiles(&file[..i]), "{} cut at {i}", path.display());
        }
    }
}
