//! What the tests share: a small catalogue generated from two made-up schemas, the corpus, and
//! the small stack of the browser module.

#![allow(
    dead_code,
    reason = "each test binary uses a part of what the tests share"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_leql::catalog::Catalog;
use opentide_leql::sync::generate;

/// The catalogue of the made-up event types `door_entry` and `printer_job`.
pub fn catalog() -> Catalog {
    let schemas = [
        ("door_entry", include_str!("schemas/door_entry.schema.json")),
        (
            "printer_job",
            include_str!("schemas/printer_job.schema.json"),
        ),
    ]
    .map(|(name, text)| (name.to_owned(), text.as_bytes().to_vec()));
    generate("2026-01-02", &schemas).expect("the test schemas")
}

/// The corpus directory.
pub const CORPUS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata/corpus/leql");

/// Each fixture: its file name, the rule its tag names, whether it is valid, and its query.
pub fn fixtures() -> Vec<(String, String, bool, String)> {
    let mut out = Vec::new();
    for entry in std::fs::read_dir(CORPUS).expect("the corpus") {
        let path = entry.expect("an entry").path();
        if path.extension().is_none_or(|e| e != "leql") {
            continue;
        }
        let text = std::fs::read_to_string(&path)
            .expect("a fixture")
            .replace("\r\n", "\n");
        let (tag, body) = text.split_once('\n').expect("a tag line");
        let mut words = tag.strip_prefix("# prod:").expect("a tag").split(' ');
        let rule = words.next().expect("a rule").to_owned();
        let valid = words.next() == Some("valid");
        let name = path
            .file_name()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        out.push((name, rule, valid, body.trim_end_matches('\n').to_owned()));
    }
    out.sort();
    out
}

/// Queries in the forms of Rapid7's published LEQL reference, one a line.
pub fn published() -> Vec<String> {
    std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/published.txt"))
        .expect("published.txt")
        .lines()
        .map(str::to_owned)
        .collect()
}

/// Every query of the corpus.
pub fn queries() -> Vec<String> {
    fixtures()
        .into_iter()
        .map(|f| f.3)
        .chain(published())
        .collect()
}

/// Runs `f` on a thread with a 1 MB stack, as the browser module has.
pub fn on_small_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(f)
        .expect("a thread")
        .join()
        .expect("no stack overflow, no panic");
}
