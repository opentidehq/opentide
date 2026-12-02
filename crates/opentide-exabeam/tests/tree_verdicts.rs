//! The tree reads a query as the reference checker does (#1612): its first
//! error is the verdict parser's (`check`), with the same message at the same
//! offset, and the captures of the tokens it read before that error are the
//! verdict parser's tokens. Held over every `.exabeam` file of
//! `crates/testdata` and every query of `reference.json`, each with every
//! prefix and every text one character away.

mod common;

use opentide_exabeam::verdict::debug_reference_error;
use opentide_exabeam::{Profile, check, debug_read_captures, debug_tree_error};

/// What the tree and the verdict parser disagree on in `text`, if anything.
fn disagreement(text: &str) -> Option<String> {
    let tree = debug_tree_error(text);
    let reference = debug_reference_error(text);
    if tree != reference {
        return Some(format!("{text:?}: error {tree:?}, reference {reference:?}"));
    }
    let read: Vec<(usize, usize, &str)> = debug_read_captures(text)
        .into_iter()
        .map(|(span, capture)| (span.start, span.end, capture))
        .collect();
    let tokens: Vec<(usize, usize, &str)> = check(text, Profile::Search)
        .tokens
        .iter()
        .map(|t| (t.start, t.end, t.capture))
        .collect();
    (read != tokens).then(|| format!("{text:?}:\n  tree      {read:?}\n  reference {tokens:?}"))
}

#[test]
fn the_tree_reads_what_the_reference_checker_reads() {
    let texts = common::all_texts();
    assert!(texts.len() > 100_000, "{}", texts.len());
    // Both verdicts are read: about half of the texts have an error.
    let refused = texts
        .iter()
        .filter(|t| debug_tree_error(t).is_some())
        .count();
    assert!(refused > texts.len() / 4, "{refused} of {}", texts.len());
    let chunk = texts.len().div_ceil(4);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| c.iter().filter_map(|t| disagreement(t)).collect::<Vec<_>>()))
            .collect();
        runs.into_iter()
            // A worker that panicked fails the test.
            .flat_map(|r| r.join().unwrap())
            .collect()
    });
    assert!(
        wrong.is_empty(),
        "{} texts:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(20)].join("\n")
    );
}
