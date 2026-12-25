//! What the checks report and highlight over a fixed set of texts, as one
//! digest: every `.exabeam` file of `crates/testdata` and every query of
//! `reference.json`, each with every prefix and every text one character away
//! (about 230,000 texts), under both profiles. For each: every finding (code,
//! range, message, in order), every token the checks read, the context
//! lookups and every highlight span.
//!
//! The digest was first recorded from the verdict parser the checks replaced
//! (`check::Parser`, which read the text again: #1612), the last time both
//! ran: the walk on the one tree gave the same bytes. A change to any
//! finding, token or span over these texts changes it: record it again on
//! purpose (the test prints the new value), and name the change in the PR.

mod common;

use opentide_exabeam::check::Checked;
use opentide_exabeam::{Profile, check, highlight_captures};

/// The digest of the checks over [`common::all_texts`].
const DIGEST: u64 = 0x782a_9506_289e_b617;

/// FNV-1a, 64 bits: a digest that does not depend on the platform.
fn fnv(hash: u64, bytes: &[u8]) -> u64 {
    bytes.iter().fold(hash, |h, b| {
        (h ^ u64::from(*b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;

/// `checked` as text, every field the digest covers.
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

/// What the digest reads of `text`.
fn record(text: &str) -> String {
    let mut out = format!("== {text:?}\n");
    for profile in [Profile::Search, Profile::Rule] {
        out.push_str(&dump(&check(text, profile)));
    }
    for (span, capture) in highlight_captures(text) {
        out.push_str(&format!("{}..{} {capture}\n", span.start, span.end));
    }
    out
}

#[test]
fn the_checks_give_what_they_gave() {
    let texts = common::all_texts();
    assert!(texts.len() > 100_000, "{}", texts.len());
    let chunk = texts.len().div_ceil(4);
    let records: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = texts
            .chunks(chunk)
            .map(|c| s.spawn(|| c.iter().map(|t| record(t)).collect::<Vec<_>>()))
            .collect();
        runs.into_iter()
            // A worker that panicked fails the test.
            .flat_map(|r| r.join().unwrap())
            .collect()
    });
    let digest = records.iter().fold(FNV_OFFSET, |h, r| fnv(h, r.as_bytes()));
    assert_eq!(
        digest, DIGEST,
        "the checks' output changed: record DIGEST = {digest:#018x} if it is meant to"
    );
}
