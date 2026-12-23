//! The name-keyed fold, row by row.

use std::path::PathBuf;

use opentide_core::splunk_macros::Sharing;
use serde_json::Map;

use super::super::inflight::FalcoEntry;
use super::*;
use crate::sysdig_falco::Kind;

const CLOSED: u64 = 41;
const OPEN: u64 = 42;
const MERGED: u64 = 43;
/// A change the forge is not asked about.
const UNASKED: u64 = 44;

fn change(number: u64, merged: bool) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://example.test/{number}"),
        version: None,
        recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
        merged,
    }
}

fn forge(change: &Change) -> Merged {
    match change.number {
        CLOSED => Merged::Closed,
        OPEN => Merged::Open,
        MERGED => Merged::MergedIntoDefault,
        _ => Merged::Unknown,
    }
}

fn key(name: &str) -> Key {
    Key {
        kind: Kind::Macro,
        name: name.to_owned(),
        append: false,
    }
}

fn falco(entries: &[(&str, &str, Option<u64>, &[Change])]) -> FalcoRecord {
    FalcoRecord {
        path: PathBuf::from("/ws/.opentide/inflight/sysdig-falco/lab.json"),
        tenant: "lab".to_owned(),
        entries: entries
            .iter()
            .map(|(name, id, version, changes)| FalcoEntry {
                key: key(name),
                id: (*id).to_owned(),
                version: *version,
                changes: changes.to_vec(),
            })
            .collect(),
        duplicates: Vec::new(),
        displaced: Vec::new(),
        extra: Map::new(),
        exists: true,
    }
}

fn state(entries: &[(&str, &str, Option<u64>)]) -> State {
    let mut state = State::empty("lab");
    for (name, id, version) in entries {
        state.put(StateEntry::new(&key(name), *id, *version));
    }
    state
}

fn fold(record: &mut FalcoRecord, state: &mut State, release: bool) -> Vec<NamedOutcome> {
    fold_falco(record, state, &forge, release)
        .unwrap()
        .into_iter()
        .map(|entry| entry.outcome)
        .collect()
}

#[test]
fn a_merged_entry_moves_into_an_empty_state_file() {
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Moved]);
    assert_eq!(held, state(&[("m", "100", Some(2))]));
    assert!(record.is_empty());
}

#[test]
fn a_merged_mark_an_earlier_fold_stored_still_moves_without_the_forge() {
    let mut record = falco(&[("m", "100", Some(2), &[change(UNASKED, true)])]);
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Moved]);
    assert_eq!(held, state(&[("m", "100", Some(2))]));
    assert!(record.is_empty());
}

#[test]
fn a_change_the_forge_is_not_asked_about_is_not_merged() {
    let original = falco(&[("m", "100", Some(2), &[change(UNASKED, false)])]);
    let mut record = original.clone();
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Kept]);
    assert_eq!(held, state(&[]));
    assert_eq!(record, original);
}

#[test]
fn an_open_change_keeps_the_entry_in_the_record() {
    let original = falco(&[("m", "100", Some(2), &[change(OPEN, false)])]);
    let mut record = original.clone();
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Kept]);
    assert_eq!(record, original);
}

#[test]
fn the_same_id_is_confirmed_and_the_state_file_left_as_it_is() {
    let mut record = falco(&[
        ("a", "100", Some(2), &[change(MERGED, false)]),
        ("b", "200", Some(5), &[change(MERGED, false)]),
        ("c", "300", None, &[change(MERGED, false)]),
    ]);
    let mut held = state(&[
        ("a", "100", Some(3)),
        ("b", "200", None),
        ("c", "300", Some(4)),
    ]);
    assert_eq!(
        fold(&mut record, &mut held, true),
        [
            NamedOutcome::Confirmed,
            NamedOutcome::Confirmed,
            NamedOutcome::Confirmed
        ]
    );
    assert_eq!(
        held,
        state(&[
            ("a", "100", Some(3)),
            ("b", "200", None),
            ("c", "300", Some(4))
        ])
    );
    assert!(record.is_empty());
}

#[test]
fn another_id_is_displaced_when_the_forge_says_merged() {
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    let mut held = state(&[("m", "90", Some(7))]);
    assert_eq!(
        fold(&mut record, &mut held, true),
        [NamedOutcome::Displaced("90".to_owned())]
    );
    assert_eq!(held, state(&[("m", "100", Some(2))]));
    assert!(record.entries.is_empty());
    assert_eq!(record.displaced, [FalcoId::new(key("m"), "90")]);
}

#[test]
fn a_displaced_id_is_inserted_in_order_once() {
    // Between two ids already listed.
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    record.displaced = vec![FalcoId::new(key("a"), "5"), FalcoId::new(key("z"), "1")];
    let mut held = state(&[("m", "90", None)]);
    fold(&mut record, &mut held, true);
    assert_eq!(
        record.displaced,
        [
            FalcoId::new(key("a"), "5"),
            FalcoId::new(key("m"), "90"),
            FalcoId::new(key("z"), "1"),
        ]
    );
    // Listed already: once.
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    record.displaced = vec![FalcoId::new(key("m"), "90")];
    let mut held = state(&[("m", "90", None)]);
    fold(&mut record, &mut held, true);
    assert_eq!(record.displaced, [FalcoId::new(key("m"), "90")]);
}

#[test]
fn the_record_saved_first_lists_each_displaced_id_and_keeps_its_entries() {
    let original = falco(&[
        ("a", "100", Some(2), &[change(MERGED, false)]),
        ("m", "200", Some(2), &[change(MERGED, false)]),
        ("n", "300", None, &[change(OPEN, false)]),
    ]);
    let mut record = original.clone();
    let mut held = state(&[("a", "10", None), ("m", "20", None)]);
    let folded = fold_falco(&mut record, &mut held, &forge, true).unwrap();
    let staged = with_displaced(&original, &folded).unwrap().unwrap();
    assert_eq!(staged.entries, original.entries);
    assert_eq!(
        staged.displaced,
        [FalcoId::new(key("a"), "10"), FalcoId::new(key("m"), "20")]
    );
    // Nothing displaced: nothing to save first.
    let mut record = original.clone();
    let mut held = state(&[]);
    let folded = fold_falco(&mut record, &mut held, &forge, true).unwrap();
    assert_eq!(with_displaced(&original, &folded).unwrap(), None);
}

#[test]
fn an_entry_with_a_merged_and_an_open_change_folds() {
    let mut record = falco(&[(
        "m",
        "100",
        Some(2),
        &[change(OPEN, false), change(MERGED, false)],
    )]);
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Moved]);
    assert!(record.is_empty());
    let mut record = macros(vec![macro_entry(
        "m",
        None,
        &[change(OPEN, false), change(MERGED, false)],
    )]);
    let folded = fold_macro_record(&mut record, &[], true);
    assert_eq!(outcomes(&folded), [NamedOutcome::Moved]);
}

/// *number*'s change recorded at *at*, merged.
fn merged_at(number: u64, at: &str) -> Change {
    Change {
        recorded_at: at.to_owned(),
        ..change(number, true)
    }
}

#[test]
fn a_preview_only_entry_keeps_its_newest_merged_change_and_the_open_ones() {
    let list = [
        merged_at(40, LATE),
        change(OPEN, false),
        merged_at(UNASKED, EARLY),
    ];
    let mut record = falco(&[("m", "100", None, &list)]);
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, false), [NamedOutcome::Kept]);
    assert_eq!(
        record.entries[0].changes,
        [merged_at(40, LATE), change(OPEN, false)]
    );
    let mut record = macros(vec![macro_entry("m", None, &list)]);
    fold_macro_record(&mut record, &[], false);
    assert_eq!(
        record.entries[0].changes,
        [merged_at(40, LATE), change(OPEN, false)]
    );
}

#[test]
fn a_stored_merged_mark_never_displaces() {
    let mut record = falco(&[("m", "100", Some(2), &[change(UNASKED, true)])]);
    let mut held = state(&[("m", "90", Some(7))]);
    assert_eq!(fold(&mut record, &mut held, true), [NamedOutcome::Kept]);
    assert_eq!(held, state(&[("m", "90", Some(7))]));
    assert_eq!(record.entries.len(), 1);
    assert!(record.displaced.is_empty());
}

#[test]
fn a_preview_only_tenant_is_never_folded_but_its_changes_are_marked() {
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    let mut held = state(&[]);
    assert_eq!(fold(&mut record, &mut held, false), [NamedOutcome::Kept]);
    assert_eq!(held, state(&[]));
    assert_eq!(record.entries[0].changes, [change(MERGED, true)]);
}

#[test]
fn closed_changes_leave_the_list_unless_none_would_be_left() {
    let mut record = falco(&[
        (
            "a",
            "100",
            Some(1),
            &[change(CLOSED, false), change(OPEN, false)],
        ),
        ("b", "200", Some(1), &[change(CLOSED, false)]),
    ]);
    let mut held = state(&[]);
    let folded = fold_falco(&mut record, &mut held, &forge, true).unwrap();
    let outcomes: Vec<_> = folded.iter().map(|entry| entry.outcome.clone()).collect();
    assert_eq!(outcomes, [NamedOutcome::Kept, NamedOutcome::Abandoned]);
    assert_eq!(folded[0].closed, [(Forge::GitHub, CLOSED)]);
    assert!(folded[1].closed.is_empty());
    assert_eq!(record.entries[0].changes, [change(OPEN, false)]);
    assert_eq!(record.entries[1].changes, [change(CLOSED, false)]);
    assert_eq!(held, state(&[]));
}

#[test]
fn the_id_the_state_file_now_binds_leaves_displaced_and_duplicates() {
    let mut record = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    record.entries.push(FalcoEntry {
        key: key("n"),
        id: "300".to_owned(),
        version: None,
        changes: vec![change(OPEN, false)],
    });
    // Another key's entries held these ids earlier; the state file binds
    // them after the fold, so the cleanup must not delete them.
    record.displaced = vec![FalcoId::new(key("k"), "100"), FalcoId::new(key("k"), "7")];
    record.duplicates = vec![FalcoId::new(key("d"), "100")];
    let mut held = state(&[]);
    assert_eq!(
        fold(&mut record, &mut held, true),
        [NamedOutcome::Moved, NamedOutcome::Kept]
    );
    assert_eq!(record.displaced, [FalcoId::new(key("k"), "7")]);
    assert!(record.duplicates.is_empty());
}

#[test]
fn every_id_the_state_file_binds_leaves_displaced_whichever_entry_bound_it() {
    // `k`'s id 7 is listed as displaced, though the state file binds it.
    let mut record = falco(&[("m", "100", Some(2), &[change(OPEN, false)])]);
    record.displaced = vec![FalcoId::new(key("k"), "7"), FalcoId::new(key("k"), "8")];
    let mut held = state(&[("k", "7", None)]);
    fold(&mut record, &mut held, true);
    assert_eq!(record.displaced, [FalcoId::new(key("k"), "8")]);
}

#[test]
fn another_tenants_state_file_is_refused_and_nothing_changes() {
    let original = falco(&[("m", "100", Some(2), &[change(MERGED, false)])]);
    let mut record = original.clone();
    let mut held = State::empty("other");
    let error = fold_falco(&mut record, &mut held, &forge, true).unwrap_err();
    assert_eq!(error.code, "deployment_state_shape");
    assert_eq!(record, original);
    assert_eq!(held, State::empty("other"));
}

#[test]
fn folding_twice_is_folding_once() {
    let mut record = falco(&[
        ("a", "100", Some(2), &[change(MERGED, false)]),
        (
            "b",
            "200",
            Some(1),
            &[change(CLOSED, false), change(OPEN, false)],
        ),
        ("c", "300", Some(1), &[change(MERGED, false)]),
    ]);
    let mut held = state(&[("c", "30", None)]);
    fold(&mut record, &mut held, true);
    let (once_record, once_state) = (record.clone(), held.clone());
    fold(&mut record, &mut held, true);
    assert_eq!((record, held), (once_record, once_state));
}

// ---- Splunk search macros. ----

fn macro_key(name: &str) -> MacroKey {
    MacroKey {
        app: "search".to_owned(),
        name: name.to_owned(),
        arity: 0,
    }
}

fn macro_entry(name: &str, updated: Option<&str>, changes: &[Change]) -> MacroEntry {
    MacroEntry {
        key: macro_key(name),
        owner: "nobody".to_owned(),
        sharing: Sharing::App,
        updated: updated.map(str::to_owned),
        changes: changes.to_vec(),
    }
}

fn macros(entries: Vec<MacroEntry>) -> MacrosRecord {
    MacrosRecord {
        path: PathBuf::from("/ws/.opentide/inflight/splunk-macros/lab.json"),
        tenant: "lab".to_owned(),
        entries,
        extra: Map::new(),
        exists: true,
    }
}

const EARLY: &str = "2026-12-20T10:00:00+00:00";
const LATE: &str = "2026-12-22T10:00:00+00:00";

/// The state file holds the macros named *held*.
fn fold_macro_record(record: &mut MacrosRecord, held: &[&str], release: bool) -> FoldedMacros {
    let held = |key: &MacroKey| held.contains(&key.name.as_str());
    fold_macros(record, &held, &forge, release).unwrap()
}

fn outcomes(folded: &FoldedMacros) -> Vec<NamedOutcome> {
    folded
        .entries
        .iter()
        .map(|entry| entry.outcome.clone())
        .collect()
}

#[test]
fn a_merged_macro_moves_into_the_state_file() {
    let mut record = macros(vec![macro_entry(
        "m",
        Some(EARLY),
        &[change(MERGED, false)],
    )]);
    let folded = fold_macro_record(&mut record, &[], true);
    assert_eq!(outcomes(&folded), [NamedOutcome::Moved]);
    assert_eq!(folded.write, [macro_entry("m", Some(EARLY), &[])]);
    assert!(record.is_empty());
}

#[test]
fn a_macro_the_state_file_holds_is_confirmed_and_never_written() {
    let mut record = macros(vec![
        macro_entry("held", Some(LATE), &[change(MERGED, false)]),
        macro_entry("new", Some(EARLY), &[change(MERGED, false)]),
    ]);
    let folded = fold_macro_record(&mut record, &["held"], true);
    assert_eq!(
        outcomes(&folded),
        [NamedOutcome::Confirmed, NamedOutcome::Moved]
    );
    assert_eq!(folded.write, [macro_entry("new", Some(EARLY), &[])]);
    assert!(record.is_empty());
}

#[test]
fn a_macro_no_merged_change_holds_stays() {
    let original = macros(vec![
        macro_entry("open", None, &[change(OPEN, false)]),
        macro_entry("unasked", None, &[change(UNASKED, false)]),
    ]);
    let mut record = original.clone();
    let folded = fold_macro_record(&mut record, &[], true);
    assert_eq!(outcomes(&folded), [NamedOutcome::Kept, NamedOutcome::Kept]);
    assert!(folded.write.is_empty());
    assert_eq!(record, original);
}

#[test]
fn a_preview_only_tenants_macro_is_never_folded_but_marked() {
    let mut record = macros(vec![macro_entry("m", None, &[change(MERGED, false)])]);
    let folded = fold_macro_record(&mut record, &[], false);
    assert_eq!(outcomes(&folded), [NamedOutcome::Kept]);
    assert!(folded.write.is_empty());
    assert_eq!(record.entries[0].changes, [change(MERGED, true)]);
}

#[test]
fn a_macro_whose_changes_all_closed_is_abandoned() {
    let mut record = macros(vec![macro_entry("m", None, &[change(CLOSED, false)])]);
    let folded = fold_macro_record(&mut record, &[], true);
    assert_eq!(outcomes(&folded), [NamedOutcome::Abandoned]);
    assert_eq!(record.entries[0].changes, [change(CLOSED, false)]);
    assert!(folded.write.is_empty());
}

#[test]
fn production_owns_an_entry_unless_the_forge_reports_every_change_closed() {
    let owns = |numbers: &[u64]| {
        let list: Vec<Change> = numbers
            .iter()
            .map(|number| change(*number, false))
            .collect();
        production_owns(&list, &forge)
    };
    assert!(owns(&[OPEN]));
    assert!(owns(&[MERGED]));
    assert!(owns(&[UNASKED]));
    assert!(owns(&[CLOSED, OPEN]));
    assert!(owns(&[CLOSED, UNASKED]));
    assert!(!owns(&[CLOSED]));
    assert!(!owns(&[]));
    // A stored merged mark the forge is not asked about.
    assert!(production_owns(&[change(UNASKED, true)], &forge));
}
