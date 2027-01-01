//! How many searches the theorem of a whole search is of ([`whole`](super::whole)).
//!
//! The proof asks `told_whole` of a search, which is no code. The lowering takes another path
//! wherever that fails, and each such path leaves a note here in a test. With the two conditions
//! that no path shows (the first stage, and what follows a stage whose columns are not said), a
//! search without a note is one that the theorem is of. Two things leave none: an expression that
//! Splunk's type check refuses, and a name with `inf` or `nan` beside a point.
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::Path;

use super::plain::{Does, Pipeline};
use super::{Context, lower, read};

thread_local! {
    static NOTES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// Something of which nothing is proved was lowered.
pub(super) fn note(kind: &str, what: &str) {
    NOTES.with_borrow_mut(|all| all.push(format!("{kind}: {what}")));
}

/// Whether the columns after a stage are said (`laid::lays_out`).
fn lays_out(of: &Does) -> bool {
    matches!(
        of,
        Does::Search(_)
            | Does::Where(_)
            | Does::Regex(_)
            | Does::Head(_)
            | Does::Sort(_)
            | Does::Dedup(_)
            | Does::Unread
            | Does::Eval(_)
            | Does::Columns(_)
            | Does::Fill(_)
            | Does::Rename(_)
            | Does::Rex(_)
            | Does::Makemv(_)
            | Does::Mvexpand(_)
            | Does::Convert(_)
            | Does::Nomv(_)
            | Does::Lookup(_)
            | Does::Bin(_)
            | Does::Top(_)
            | Does::Counts(_)
    )
}

/// What keeps a search out of the theorem; nothing where it is of it.
fn kept_out(search: &str) -> Option<Vec<String>> {
    let tree = opentide_spl::syntax_tree(search)?;
    let of: Pipeline = read::query(&tree, None)?;
    NOTES.take();
    let lowered = lower(search, &Context::default()).ok()?;
    let mut all = NOTES.take();
    if !matches!(of.stages[0].does, Does::Search(Some(_)) | Does::Tstats(_)) {
        all.push(format!("begins with: {}", of.stages[0].name));
    }
    let between = of.stages.len().saturating_sub(1).max(1);
    for stage in &of.stages[1..between] {
        if !lays_out(&stage.does) {
            all.push(format!("another stage after: {}", stage.name));
        }
    }
    for (is, what) in [
        (!lowered.as_drafted, "not as drafted"),
        (!lowered.unread.is_empty(), "a part is not read"),
        (!lowered.large.is_empty(), "a part is too large"),
        (!lowered.guessed.is_empty(), "a type is guessed"),
    ] {
        if is {
            all.push(what.to_owned());
        }
    }
    all.sort();
    all.dedup();
    Some(all)
}

/// Asks that at least `least` of some searches are of the theorem.
fn at_least(least: usize, searches: &[String]) {
    let all: Vec<Vec<String>> = searches.iter().filter_map(|s| kept_out(s)).collect();
    let told = all.iter().filter(|why| why.is_empty()).count();
    let mut why: BTreeMap<&str, usize> = BTreeMap::new();
    for one in all.iter().flatten() {
        *why.entry(one).or_default() += 1;
    }
    let mut why: Vec<(usize, &str)> = why.into_iter().map(|(what, n)| (n, what)).collect();
    why.sort_by(|a, b| b.cmp(a));
    let why: Vec<String> = why
        .iter()
        .map(|(n, what)| format!("{n:>5} {what}"))
        .collect();
    println!("{told} of {} searches", all.len());
    assert!(
        told >= least,
        "the theorem of a whole search is of {told} of {} searches, fewer than {least}. \
         What keeps the others out, and how many:\n{}",
        all.len(),
        why.join("\n"),
    );
}

#[test]
fn the_measured_cases() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases/spl.json");
    let text = std::fs::read_to_string(path).expect("the cases");
    let cases: Vec<serde_json::Value> = serde_json::from_str(&text).expect("a list of cases");
    let all: Vec<String> = (cases.iter())
        .filter_map(|case| case["query"].as_str().map(str::to_owned))
        .collect();
    at_least(377, &all);
}

#[test]
fn the_corpus() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/corpus/spl");
    let mut all: Vec<String> = (std::fs::read_dir(folder).expect("the corpus"))
        .filter_map(|entry| {
            let path = entry.expect("an entry").path();
            let name = path.file_name()?.to_str()?;
            if !name.contains("__valid") {
                return None;
            }
            let text = std::fs::read_to_string(&path).expect("a search");
            // The corpus has a line of its own before the search.
            Some(match text.split_once('\n') {
                Some((head, rest)) if head.starts_with("``` prod:") => rest.to_owned(),
                _ => text,
            })
        })
        .collect();
    all.sort();
    at_least(48, &all);
}

/// Detection rules that are in use, most of which begin with `tstats`. None is of the theorem yet:
/// each has a macro that nobody gave as a stage, and the message says what else keeps it out.
#[test]
fn the_detection_rules() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/conformance/external/spl");
    let all: Vec<String> = (std::fs::read_dir(folder).expect("the rules"))
        .filter_map(|entry| {
            let path = entry.expect("an entry").path();
            let name = path.file_name()?.to_str()?;
            if !name.contains(".spl") || name.contains(".broken") {
                return None;
            }
            Some(std::fs::read_to_string(&path).expect("a rule"))
        })
        .collect();
    let begin = (all.iter())
        .filter(|rule| {
            opentide_spl::syntax_tree(rule)
                .and_then(|tree| read::query(&tree, None))
                .is_some_and(|of| matches!(of.stages[0].does, Does::Tstats(_)))
        })
        .count();
    println!("{begin} of {} rules begin with tstats", all.len());
    assert!(begin > 0, "no rule begins with tstats");
    at_least(0, &all);
}
