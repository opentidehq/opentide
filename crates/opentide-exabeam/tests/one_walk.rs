//! The checks on the tree (`check.rs`, one parse and one walk) against the
//! verdict parser they replace (`verdict.rs`, which read the text again):
//! byte for byte the same findings, in the same order, with the same messages
//! and ranges, the same tokens, and the same context lookups, under both
//! profiles. Held over every `.exabeam` file of `crates/testdata` and every
//! query of `reference.json`, each with every prefix and every text one
//! character away (#1612).

mod common;

use opentide_exabeam::check::Checked;
use opentide_exabeam::{Profile, check, highlight_captures, verdict};

/// `checked` as text, every field the two must agree on.
fn dump(checked: &Checked) -> String {
    let mut out = format!(
        "advanced {} context {:?}\n",
        checked.advanced, checked.context_tables
    );
    for f in &checked.findings {
        out.push_str(&format!(
            "{} {}..{} {}\n",
            f.code, f.start, f.end, f.message
        ));
    }
    for t in &checked.tokens {
        out.push_str(&format!("{}..{} {}\n", t.start, t.end, t.capture));
    }
    out
}

/// Where the walk and the verdict parser differ on `text`, if they do.
fn difference(text: &str) -> Option<String> {
    for profile in [Profile::Search, Profile::Rule] {
        let checked = check(text, profile);
        if profile == Profile::Search {
            // The highlight alone walks the same tree: the tokens read are
            // the first of its spans.
            let spans = highlight_captures(text);
            let read: Vec<_> = checked
                .tokens
                .iter()
                .map(|t| (t.start, t.end, t.capture))
                .collect();
            let all: Vec<_> = spans.iter().map(|(s, c)| (s.start, s.end, *c)).collect();
            if !all.starts_with(&read) {
                return Some(format!("{text:?}: highlight {all:?}, read {read:?}"));
            }
        }
        let walked = dump(&checked);
        let parsed = dump(&verdict::check(text, profile));
        if walked != parsed {
            return Some(format!(
                "{text:?} ({}):\n--- walk\n{walked}--- verdict parser\n{parsed}",
                profile.as_str()
            ));
        }
    }
    None
}

#[test]
fn the_walk_reports_what_the_verdict_parser_reports() {
    let texts = common::all_texts();
    assert!(texts.len() > 100_000, "{}", texts.len());
    let chunk = texts.len().div_ceil(4);
    let wrong: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| c.iter().filter_map(|t| difference(t)).collect::<Vec<_>>()))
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
        wrong[..wrong.len().min(10)].join("\n")
    );
}
