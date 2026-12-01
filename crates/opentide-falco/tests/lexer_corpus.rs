//! The lexer over every Falco condition of the corpora: the corpus fixtures and the external
//! rules of falcosecurity/rules and falcosecurity/plugins with their broken twins. Its lexemes
//! tile each condition, and a condition no one broke has no error token. The
//! million-character tokens on a 1 MB stack are `long_runs.rs`'s.

use opentide_falco::{SyntaxKind as K, debug_lex};

use std::path::{Path, PathBuf};

/// Every `.falco` file under `crates/testdata`.
fn corpus() -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.extension().is_some_and(|e| e == "falco") {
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

/// Whether the file at `name` is broken on purpose: an invalid fixture or a broken twin.
fn broken(name: &str) -> bool {
    name.contains("__invalid") || name.contains(".broken.")
}

/// Asserts that the lexemes of `source` tile it: each starts where the last ended, none is
/// empty, and together they are its text. The number of error tokens.
fn tiles(source: &str, what: &str) -> usize {
    let mut at = 0;
    let mut errors = 0;
    for (kind, range) in debug_lex(source) {
        assert_eq!(range.start, at, "{what}: a gap or an overlap at byte {at}");
        assert!(
            range.end > range.start,
            "{what}: an empty lexeme at byte {at}"
        );
        at = range.end;
        if kind == K::ErrorToken {
            errors += 1;
        }
    }
    assert_eq!(at, source.len(), "{what}: the lexemes stop at byte {at}");
    errors
}

#[test]
fn lexemes_tile_every_corpus_file_and_an_unbroken_one_has_no_error_token() {
    let files = corpus();
    assert!(files.len() >= 500, "found {} corpus files", files.len());
    for path in files {
        let name = path.to_string_lossy().replace('\\', "/");
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        let errors = tiles(&source, &name);
        assert!(
            broken(&name) || errors == 0,
            "{name}: {errors} error tokens"
        );
    }
}

#[test]
fn lexemes_tile_every_line_of_the_corpus() {
    // A line on its own starts and ends where no file does: inside a string, inside a list.
    for path in corpus() {
        let name = path.to_string_lossy().replace('\\', "/");
        let source = std::fs::read_to_string(&path).unwrap_or_default();
        for (n, line) in source.lines().enumerate() {
            tiles(line, &format!("{name}:{}", n + 1));
        }
    }
}

#[test]
fn an_unclosed_quote_is_the_only_error_token() {
    assert_eq!(tiles(r#"a.b = "c"#, "an unclosed double quote"), 1);
    assert_eq!(tiles("a.b = 'c", "an unclosed single quote"), 1);
    assert_eq!(tiles(r#"a.b = "c" and d.e = 'f'"#, "closed quotes"), 0);
    assert_eq!(tiles("a.b = <é> ~ ` \u{feff} {x}", "other characters"), 0);
}
