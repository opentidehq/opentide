//! Every query of the corpus reads as a plain tree with no part kept as text alone, but for
//! those listed here.
#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use std::path::Path;

use opentide_eql::reading::{Asks, Events, Expr, Key, Says, Term, read};

/// The parts of a query that no variant has.
fn others(expr: &Expr, found: &mut Vec<String>) {
    match &expr.says {
        Says::Other(text) | Says::Unnamed(text) => found.push(text.clone()),
        _ => {}
    }
    for part in expr.parts() {
        others(part, found);
    }
}

fn keys(of: &[Key], found: &mut Vec<String>) {
    for key in of {
        others(&key.of, found);
    }
}

fn events(of: &Events, found: &mut Vec<String>) {
    if let Some(condition) = &of.condition {
        others(condition, found);
    }
}

fn term(of: &Term, found: &mut Vec<String>) {
    events(of.events.as_ref().unwrap(), found);
    keys(&of.by, found);
}

/// Of each file that has one, its other parts, its unnamed fields and its `join`.
const LISTED: &[(&str, &[&str])] = &[
    (
        "join__valid.eql",
        &["join [process where true] [file where true]"],
    ),
    // A string in single quotes.
    ("string__invalid.eql", &["'C:\\Windows'"]),
];

#[test]
fn every_query_of_the_corpus_is_read() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/eql");
    let mut files: Vec<_> = std::fs::read_dir(folder)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    files.sort();
    let mut read_in_all = 0;
    for path in files {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let source = std::fs::read_to_string(&path).unwrap();
        let Ok(query) = read(&source) else { continue };
        let query = query.unwrap_or_else(|| panic!("{name}: no query"));
        read_in_all += 1;
        let mut found = Vec::new();
        match &query.asks {
            Asks::Events(of) => events(of, &mut found),
            Asks::Sequence(of) => {
                keys(&of.by, &mut found);
                for one in of.terms.iter().chain(&of.until) {
                    term(one, &mut found);
                }
            }
            Asks::Sample(of) => {
                keys(&of.by, &mut found);
                for one in &of.terms {
                    term(one, &mut found);
                }
            }
            Asks::Join(text) => found.push(text.clone()),
        }
        for arg in query.pipes.iter().flat_map(|pipe| &pipe.args) {
            others(&arg.of, &mut found);
        }
        let listed = LISTED.iter().find(|(file, _)| *file == name);
        let listed = listed.map_or(&[][..], |(_, parts)| *parts);
        assert_eq!(found, listed, "{name}");
    }
    assert!(read_in_all > 20, "{read_in_all}");
}
