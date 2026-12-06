//! The corpus format's tag line (`tests/support/corpus.rs`): every fixture of every language
//! starts with one, and nothing else in a fixture looks like one, so the body a reader gets
//! (the corpus gate, the parser baseline, the throughput bench) is query text only.

#[path = "support/corpus.rs"]
mod corpus;

use std::fs;
use std::path::PathBuf;

/// Whether `text` starts with a `prod:` tag line.
fn has_tag_line(text: &str) -> bool {
    text.lines().next().is_some_and(|line| {
        line.split_whitespace()
            .any(|word| word.starts_with("prod:"))
    })
}

#[test]
fn every_corpus_fixture_starts_with_its_tag_line_and_only_that_one() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus");
    let mut checked = 0;
    for language in fs::read_dir(&root).unwrap() {
        let language = language.unwrap().path();
        for entry in fs::read_dir(&language).unwrap() {
            let path = entry.unwrap().path();
            let text = fs::read_to_string(&path).unwrap();
            assert!(has_tag_line(&text), "{}: no tag line", path.display());
            assert!(
                !corpus::body(&text)
                    .lines()
                    .any(|line| line.starts_with("``` prod:") || line.starts_with("// prod:")),
                "{}: a second tag line",
                path.display()
            );
            checked += 1;
        }
    }
    assert!(checked > 700, "{checked} fixtures checked");
}

#[test]
fn the_body_is_the_text_after_the_first_line() {
    assert_eq!(
        corpus::body("``` prod:x valid\nindex=a\n| head 1\n"),
        "index=a\n| head 1"
    );
    assert_eq!(
        corpus::body("// prod:x valid\r\nT | take 1\r\n"),
        "T | take 1"
    );
    assert_eq!(corpus::body("# prod:x valid"), "");
}
