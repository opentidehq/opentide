//! The name-keyed retire plan, row by row.

use std::path::PathBuf;

use opentide_core::splunk_macros::Sharing;
use serde_json::Map;

use super::super::inflight::{FalcoEntry, MacroEntry};
use super::*;
use crate::state::inflight::Forge;
use crate::sysdig_falco::Kind;

const CLOSED: u64 = 41;
const OPEN: u64 = 42;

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

fn key(name: &str, append: bool) -> Key {
    Key {
        kind: Kind::Macro,
        name: name.to_owned(),
        append,
    }
}

fn falco(entries: &[(&str, bool, &str, &[Change])]) -> FalcoRecord {
    FalcoRecord {
        path: PathBuf::from("/ws/.opentide/inflight/sysdig-falco/lab.json"),
        tenant: "lab".to_owned(),
        entries: entries
            .iter()
            .map(|(name, append, id, changes)| FalcoEntry {
                key: key(name, *append),
                id: (*id).to_owned(),
                version: Some(1),
                changes: changes.to_vec(),
            })
            .collect(),
        duplicates: Vec::new(),
        displaced: Vec::new(),
        extra: Map::new(),
        exists: true,
    }
}

fn macro_key(name: &str) -> MacroKey {
    MacroKey {
        app: "search".to_owned(),
        name: name.to_owned(),
        arity: 0,
    }
}

fn macros(entries: &[(&str, &[Change])]) -> MacrosRecord {
    MacrosRecord {
        path: PathBuf::from("/ws/.opentide/inflight/splunk-macros/lab.json"),
        tenant: "lab".to_owned(),
        entries: entries
            .iter()
            .map(|(name, changes)| MacroEntry {
                key: macro_key(name),
                owner: "nobody".to_owned(),
                sharing: Sharing::App,
                updated: None,
                changes: changes.to_vec(),
            })
            .collect(),
        extra: Map::new(),
        exists: true,
    }
}

/// What the tenant and the tip say.
#[derive(Default)]
struct Given {
    release: bool,
    /// Names the tip's file holds for the tenant.
    tip: Vec<&'static str>,
    /// Names the tip's file holds for a production tenant of the backend.
    taken: Vec<&'static str>,
    /// Names, or ids, the state file holds.
    state: Vec<&'static str>,
}

fn closed_41(change: &Change) -> bool {
    change.number == CLOSED
}

fn falco_plan(record: &FalcoRecord, given: &Given) -> NamedPlan<FalcoRecord, Key> {
    let release = || Ok(given.release);
    let tip = |key: &Key| Ok(given.tip.contains(&key.name.as_str()));
    let owned = |key: &Key, id: Option<&str>| {
        Ok(given.state.contains(&key.name.as_str())
            || id.is_some_and(|id| given.state.contains(&id)))
    };
    plan_falco(
        record,
        &NamedFacts {
            closed: &closed_41,
            release_tenant: &release,
            tip_holds: &tip,
            production_takes: &|key| Ok(given.taken.contains(&key.name.as_str())),
            owned_elsewhere: &owned,
            id_bound: &|id| Ok(given.state.contains(&id)),
        },
    )
    .unwrap()
}

fn macros_plan(record: &MacrosRecord, given: &Given) -> NamedPlan<MacrosRecord, MacroKey> {
    let release = || Ok(given.release);
    let tip = |key: &MacroKey| Ok(given.tip.contains(&key.name.as_str()));
    let owned = |key: &MacroKey, _: Option<&str>| Ok(given.state.contains(&key.name.as_str()));
    plan_macros(
        record,
        &NamedFacts {
            closed: &closed_41,
            release_tenant: &release,
            tip_holds: &tip,
            production_takes: &|key| Ok(given.taken.contains(&key.name.as_str())),
            owned_elsewhere: &owned,
            id_bound: &|_| Ok(false),
        },
    )
    .unwrap()
}

fn actions<K>(plan: &NamedPlan<impl Sized, K>) -> Vec<(Option<String>, NamedHeld, Action)> {
    plan.retirements
        .iter()
        .map(|retirement| (retirement.id.clone(), retirement.held, retirement.action))
        .collect()
}

fn id(text: &str) -> Option<String> {
    Some(text.to_owned())
}

#[test]
fn an_entry_only_the_closed_change_holds_is_deleted_and_unbound() {
    let record = falco(&[("m", false, "7", &[change(CLOSED, false)])]);
    let plan = falco_plan(&record, &Given::default());
    assert_eq!(
        actions(&plan),
        [(id("7"), NamedHeld::Entry, Action::Delete)]
    );
    assert_eq!(plan.retirements[0].closed, [change(CLOSED, false)]);
    assert!(settle_falco(plan, &[Outcome::Deleted]).is_empty());
}

#[test]
fn an_entry_an_open_change_also_holds_keeps_only_that_change() {
    let record = falco(&[(
        "m",
        false,
        "7",
        &[change(CLOSED, false), change(OPEN, false)],
    )]);
    let plan = falco_plan(&record, &Given::default());
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.record.entries[0].changes, [change(OPEN, false)]);
}

#[test]
fn an_entry_no_closed_change_holds_is_untouched() {
    let record = falco(&[("m", false, "7", &[change(OPEN, false)])]);
    let plan = falco_plan(&record, &Given::default());
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.record, record);
}

#[test]
fn a_merged_change_reported_closed_is_kept_and_reported() {
    let record = falco(&[("m", false, "7", &[change(CLOSED, true)])]);
    let given = Given {
        release: true,
        ..Given::default()
    };
    let plan = falco_plan(&record, &given);
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.merged, [(key("m", false), change(CLOSED, true))]);
    assert_eq!(plan.record, record);
}

#[test]
fn the_state_file_naming_the_key_or_id_leaves_the_entry() {
    for state in ["m", "7"] {
        let record = falco(&[("m", false, "7", &[change(CLOSED, false)])]);
        let given = Given {
            state: vec![state],
            ..Given::default()
        };
        let plan = falco_plan(&record, &given);
        assert_eq!(
            actions(&plan),
            [(
                id("7"),
                NamedHeld::Entry,
                Action::Leave(Left::OwnedElsewhere)
            )],
            "{state}"
        );
        assert!(settle_falco(plan, &[Outcome::Left]).is_empty(), "{state}");
    }
}

#[test]
fn the_release_guard_leaves_a_key_the_tip_holds_and_only_there() {
    let record = falco(&[("m", false, "7", &[change(CLOSED, false)])]);
    let guarded = Given {
        release: true,
        tip: vec!["m"],
        ..Given::default()
    };
    let plan = falco_plan(&record, &guarded);
    assert_eq!(
        actions(&plan),
        [(id("7"), NamedHeld::Entry, Action::Leave(Left::Production))]
    );
    // Handed to production (deployment-state 1.40): left on the tenant, the
    // record keeps the entry with its closed change.
    assert_eq!(settle_falco(plan, &[Outcome::Left]), record);
    for given in [
        Given {
            release: true,
            ..Given::default()
        },
        Given {
            tip: vec!["m"],
            ..Given::default()
        },
    ] {
        assert_eq!(
            actions(&falco_plan(&record, &given)),
            [(id("7"), NamedHeld::Entry, Action::Delete)]
        );
    }
}

#[test]
fn a_failed_delete_keeps_the_entry_with_its_closed_changes() {
    let record = falco(&[("m", false, "7", &[change(CLOSED, false)])]);
    let plan = falco_plan(&record, &Given::default());
    for outcomes in [&[Outcome::Failed][..], &[Outcome::Unavailable], &[]] {
        let kept = settle_falco(plan.clone(), outcomes);
        assert_eq!(kept, record, "{outcomes:?}");
    }
}

#[test]
fn a_preview_only_entry_only_merged_changes_hold_is_pruned_once_the_tip_drops_it() {
    let merged = [change(40, true)];
    let record = falco(&[("m", false, "7", &merged)]);
    let plan = falco_plan(&record, &Given::default());
    assert_eq!(
        actions(&plan),
        [(id("7"), NamedHeld::Entry, Action::Delete)]
    );
    assert_eq!(plan.retirements[0].closed, merged);
    assert!(settle_falco(plan.clone(), &[Outcome::Deleted]).is_empty());
    assert_eq!(settle_falco(plan, &[Outcome::Failed]), record);
    // Kept: the tip still holds it, the tenant accepts `RELEASE`, or an open
    // change holds it too.
    for (given, changes) in [
        (
            Given {
                tip: vec!["m"],
                ..Given::default()
            },
            vec![change(40, true)],
        ),
        (
            Given {
                release: true,
                ..Given::default()
            },
            vec![change(40, true)],
        ),
        (
            Given::default(),
            vec![change(40, true), change(OPEN, false)],
        ),
    ] {
        let record = falco(&[("m", false, "7", &changes)]);
        let plan = falco_plan(&record, &given);
        assert!(plan.retirements.is_empty(), "{changes:?}");
        assert_eq!(plan.record, record);
    }
}

#[test]
fn a_closed_and_a_merged_change_on_a_preview_only_tenant_prune_with_both() {
    let both = [change(40, true), change(CLOSED, false)];
    let record = falco(&[("m", false, "7", &both)]);
    let plan = falco_plan(&record, &Given::default());
    assert_eq!(plan.retirements.len(), 1);
    assert_eq!(plan.retirements[0].closed, both);
    // With the tip holding it, only the closed change goes.
    let given = Given {
        tip: vec!["m"],
        ..Given::default()
    };
    let plan = falco_plan(&record, &given);
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.record.entries[0].changes, [change(40, true)]);
}

#[test]
fn appends_are_retired_before_bases() {
    let closed = [change(CLOSED, false)];
    let record = falco(&[
        ("a", false, "1", &closed),
        ("a", true, "2", &closed),
        ("b", false, "3", &closed),
    ]);
    let plan = falco_plan(&record, &Given::default());
    let ids: Vec<_> = plan.retirements.iter().map(|r| r.id.clone()).collect();
    assert_eq!(ids, [id("2"), id("1"), id("3")]);
}

#[test]
fn displaced_and_duplicate_ids_are_retired_without_the_guard() {
    let mut record = falco(&[]);
    record.displaced = vec![FalcoId::new(key("d", false), "8")];
    record.duplicates = vec![FalcoId::new(key("u", false), "9")];
    let given = Given {
        release: true,
        tip: vec!["d", "u"],
        ..Given::default()
    };
    let plan = falco_plan(&record, &given);
    assert_eq!(
        actions(&plan),
        [
            (id("8"), NamedHeld::Displaced, Action::Delete),
            (id("9"), NamedHeld::Duplicate, Action::Delete),
        ]
    );
    assert!(settle_falco(plan.clone(), &[Outcome::Deleted, Outcome::Left]).is_empty());
    let kept = settle_falco(plan.clone(), &[Outcome::Failed, Outcome::Deleted]);
    assert_eq!(kept.displaced, record.displaced);
    assert!(kept.duplicates.is_empty());
    let kept = settle_falco(plan, &[Outcome::Deleted, Outcome::Failed]);
    assert!(kept.displaced.is_empty());
    assert_eq!(kept.duplicates, record.duplicates);
    // An id the state file binds again is left.
    let given = Given {
        state: vec!["8"],
        ..Given::default()
    };
    assert_eq!(
        actions(&falco_plan(&record, &given))[0],
        (
            id("8"),
            NamedHeld::Displaced,
            Action::Leave(Left::OwnedElsewhere)
        )
    );
    // The state file holding the keys, with other ids, is why the fold
    // displaced them: deleted all the same.
    let given = Given {
        state: vec!["d", "u", "5"],
        ..Given::default()
    };
    assert_eq!(
        actions(&falco_plan(&record, &given)),
        [
            (id("8"), NamedHeld::Displaced, Action::Delete),
            (id("9"), NamedHeld::Duplicate, Action::Delete),
        ]
    );
    // An id an entry of the record binds again is left.
    let mut rebound = falco(&[("u", false, "9", &[change(OPEN, false)])]);
    rebound.duplicates = vec![FalcoId::new(key("u", false), "9")];
    assert_eq!(
        actions(&falco_plan(&rebound, &Given::default())),
        [(
            id("9"),
            NamedHeld::Duplicate,
            Action::Leave(Left::OwnedElsewhere)
        )]
    );
}

#[test]
fn displaced_and_duplicate_appends_go_before_bases() {
    let mut record = falco(&[]);
    record.displaced = vec![FalcoId::new(key("base", false), "1")];
    record.duplicates = vec![FalcoId::new(key("more", true), "2")];
    let plan = falco_plan(&record, &Given::default());
    let ids: Vec<_> = plan.retirements.iter().map(|r| r.id.clone()).collect();
    assert_eq!(ids, [id("2"), id("1")]);
}

#[test]
fn a_fact_that_cannot_be_read_fails_the_record() {
    let record = falco(&[("m", false, "7", &[change(CLOSED, false)])]);
    let ok = || Ok(false);
    let no = |_: &Key| Ok(false);
    let fail = || Err("tip unread".to_owned());
    let fail_key = |_: &Key| Err("tip unread".to_owned());
    let fail_owned = |_: &Key, _: Option<&str>| Err("state unread".to_owned());
    let owned_no = |_: &Key, _: Option<&str>| Ok(false);
    let cases: [NamedFacts<'_, Key>; 2] = [
        NamedFacts {
            closed: &closed_41,
            release_tenant: &ok,
            tip_holds: &no,
            production_takes: &|_| Ok(false),
            owned_elsewhere: &fail_owned,
            id_bound: &|_| Ok(false),
        },
        NamedFacts {
            closed: &closed_41,
            release_tenant: &fail,
            tip_holds: &no,
            production_takes: &|_| Ok(false),
            owned_elsewhere: &owned_no,
            id_bound: &|_| Ok(false),
        },
    ];
    for facts in &cases {
        assert!(plan_falco(&record, facts).is_err());
    }
    let release = || Ok(true);
    let facts = NamedFacts {
        closed: &closed_41,
        release_tenant: &release,
        tip_holds: &fail_key,
        production_takes: &|_| Ok(false),
        owned_elsewhere: &owned_no,
        id_bound: &|_| Ok(false),
    };
    assert_eq!(plan_falco(&record, &facts).unwrap_err(), "tip unread");
    // A displaced id whose binding cannot be read fails the record too.
    let mut displacing = falco(&[]);
    displacing.displaced = vec![FalcoId::new(key("d", false), "8")];
    let facts = NamedFacts {
        closed: &closed_41,
        release_tenant: &ok,
        tip_holds: &no,
        production_takes: &|_| Ok(false),
        owned_elsewhere: &owned_no,
        id_bound: &|_| Err("state unread".to_owned()),
    };
    assert_eq!(plan_falco(&displacing, &facts).unwrap_err(), "state unread");
}

#[test]
fn a_splunk_macro_is_retired_as_an_entry_with_no_id() {
    let record = macros(&[
        ("gone", &[change(CLOSED, false)]),
        ("kept", &[change(CLOSED, false), change(OPEN, false)]),
        ("theirs", &[change(CLOSED, false)]),
    ]);
    let given = Given {
        state: vec!["theirs"],
        ..Given::default()
    };
    let plan = macros_plan(&record, &given);
    assert_eq!(
        actions(&plan),
        [
            (None, NamedHeld::Entry, Action::Delete),
            (None, NamedHeld::Entry, Action::Leave(Left::OwnedElsewhere)),
        ]
    );
    let settled = settle_macros(plan.clone(), &[Outcome::Deleted, Outcome::Left]);
    assert_eq!(settled.entries.len(), 1);
    assert_eq!(settled.entries[0].key, macro_key("kept"));
    assert_eq!(settled.entries[0].changes, [change(OPEN, false)]);
    let failed = settle_macros(plan, &[Outcome::Failed, Outcome::Left]);
    let names: Vec<_> = failed.entries.iter().map(|e| e.key.name.as_str()).collect();
    assert_eq!(names, ["gone", "kept"]);
}

#[test]
fn a_splunk_macro_on_a_release_tenant_the_tip_holds_is_left() {
    let record = macros(&[("m", &[change(CLOSED, false)])]);
    let given = Given {
        release: true,
        tip: vec!["m"],
        ..Given::default()
    };
    let plan = macros_plan(&record, &given);
    assert_eq!(
        actions(&plan),
        [(None, NamedHeld::Entry, Action::Leave(Left::Production))]
    );
    // Handed to production: the record keeps the macro and its closed change.
    assert_eq!(settle_macros(plan, &[Outcome::Left]), record);
}

/// deployment-state 1.46 (#4633): on a tenant that does not accept `RELEASE`,
/// an entry the tip defines for a production tenant of the backend is left in
/// the record for production to take; another is deleted.
#[test]
fn an_entry_production_takes_through_another_tenant_is_left() {
    let given = Given {
        taken: vec!["m"],
        ..Given::default()
    };
    let changes = [change(CLOSED, false)];
    let record = falco(&[("m", false, "7", &changes), ("n", false, "8", &changes)]);
    let plan = falco_plan(&record, &given);
    assert_eq!(
        actions(&plan),
        [
            (id("7"), NamedHeld::Entry, Action::Leave(Left::Production)),
            (id("8"), NamedHeld::Entry, Action::Delete),
        ]
    );
    let plan = macros_plan(&macros(&[("m", &changes), ("n", &changes)]), &given);
    assert_eq!(
        actions(&plan),
        [
            (None, NamedHeld::Entry, Action::Leave(Left::Production)),
            (None, NamedHeld::Entry, Action::Delete),
        ]
    );
}
