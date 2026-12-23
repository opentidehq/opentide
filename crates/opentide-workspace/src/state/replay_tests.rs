//! The record replay: each rule of deployment-state "Concurrency" (publishing
//! merges per binding), and the merge's properties.

use std::collections::BTreeSet;
use std::path::Path;

use proptest::prelude::*;
use serde_json::json;

use super::*;
use crate::MemoryFs;
use crate::state::inflight::{Forge, MacroKey};
use crate::state::shard::ExternalId;
use crate::sysdig_falco::Kind;
use opentide_core::splunk_macros::Sharing;

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const PATH: &str = ".opentide/inflight/deployment/00000000-0000-4000-8003-000000000041.json";
const S1: &str = "sentinel_one";
const SPLUNK: &str = "splunk";
const T: &str = "lab";

fn at(number: u64, version: u64, minute: u32) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://example.test/{number}"),
        version: Some(version),
        recorded_at: format!("2026-12-21T10:{minute:02}:00+00:00"),
        merged: false,
    }
}

fn change(number: u64) -> Change {
    at(number, 1, 0)
}

fn numbers(list: &[Change]) -> Vec<u64> {
    list.iter().map(|change| change.number).collect()
}

fn record() -> DeploymentRecord {
    DeploymentRecord::load(&MemoryFs::new(), Path::new("/ws"), UUID).unwrap()
}

/// A record binding `(platform, T)` to *id*, held by *changes*.
fn bound(platform: &str, id: &str, changes: &[Change]) -> DeploymentRecord {
    let mut record = record();
    for change in changes {
        record
            .bind(
                platform,
                T,
                &ExternalId::Text(id.to_owned()),
                change.clone(),
            )
            .unwrap();
    }
    record
}

// --- the change lists ---

#[test]
fn a_change_the_run_added_joins_the_tips() {
    let merged = merge_changes(
        &[change(1)],
        &[change(1), change(2)],
        &[change(1), change(3)],
    );
    assert_eq!(numbers(&merged), [1, 2, 3]);
}

#[test]
fn a_change_both_sides_updated_is_the_newer_and_stays_merged() {
    let mut tip = at(1, 2, 0);
    tip.merged = true;
    // The run deployed version 3: its copy wins, the tip's merged flag stays.
    let merged = merge_changes(&[at(1, 1, 0)], &[at(1, 3, 0)], &[tip.clone()]);
    assert_eq!(merged[0].version, Some(3));
    assert!(merged[0].merged);
    // The run deployed an older version than the tip holds: the tip's stays.
    let merged = merge_changes(&[at(1, 1, 0)], &[at(1, 1, 5)], &[at(1, 2, 0)]);
    assert_eq!(
        (merged[0].version, merged[0].recorded_at.as_str()),
        (Some(2), "2026-12-21T10:00:00+00:00")
    );
}

#[test]
fn a_change_the_run_removed_leaves_the_tip_and_a_removal_wins() {
    // The run (a retire) removed 1; the tip still had it, updated.
    let merged = merge_changes(
        &[change(1), change(2)],
        &[change(2)],
        &[at(1, 2, 0), change(2)],
    );
    assert_eq!(numbers(&merged), [2]);
    // Another run removed 1; this run updated it: it stays out.
    let merged = merge_changes(
        &[change(1), change(2)],
        &[at(1, 2, 0), change(2)],
        &[change(2)],
    );
    assert_eq!(numbers(&merged), [2]);
    // A change the run did not touch keeps the tip's value, even its absence.
    let merged = merge_changes(
        &[change(1), change(2)],
        &[change(1), change(2)],
        &[change(2)],
    );
    assert_eq!(numbers(&merged), [2]);
}

// --- one binding ---

#[test]
fn a_binding_the_run_did_not_change_keeps_the_tips() {
    let base = bound(S1, "100", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(1), change(2)]);
    let conflicts = replay_deployment(&base, &base.clone(), &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), Some("200"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [1, 2]);
}

#[test]
fn a_change_added_to_the_tips_binding_keeps_the_tips_id() {
    // Another run rebound the tenant to 200 while this one only added its
    // change to 100: not a conflict, the tip's id stays.
    let base = bound(S1, "100", &[change(1)]);
    let ours = bound(S1, "100", &[change(1), change(3)]);
    let mut tip = bound(S1, "200", &[change(2)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), Some("200"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [2, 3]);
    assert!(tip.duplicates.is_empty());
}

#[test]
fn two_ids_for_one_binding_keep_this_runs_and_move_the_other_to_duplicates() {
    let base = record();
    let ours = bound(S1, "100", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(2)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(
        conflicts,
        [format!(
            "deployment_state_conflict {PATH} {S1}/{T}: kept \"100\", the default branch had \
             \"200\" (moved to duplicates)"
        )]
    );
    assert_eq!(tip.get(S1, T), Some("100"));
    // The other run's change stays, against an id it did not create.
    assert_eq!(numbers(tip.changes_of(S1, T)), [1, 2]);
    assert_eq!(tip.duplicates[S1][T], [json!("200")]);
}

#[test]
fn the_tip_holding_the_runs_old_id_is_no_conflict() {
    // The run moved 100 to duplicates itself and bound 300.
    let base = bound(S1, "100", &[change(1)]);
    let mut ours = bound(S1, "300", &[change(1)]);
    ours.set_duplicates(S1, T, vec![json!("100")]).unwrap();
    let mut tip = bound(S1, "100", &[change(1), change(2)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), Some("300"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [1, 2]);
    assert_eq!(tip.duplicates[S1][T], [json!("100")]);
}

#[test]
fn a_run_replayed_twice_conflicts_once_and_changes_nothing_more() {
    let base = record();
    let ours = bound(S1, "100", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(2)]);
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    let once = tip.clone();
    // The tip now holds this run's id: no conflict, nothing moves.
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty(), "{conflicts:?}");
    assert_eq!(tip, once);
}

#[test]
fn the_id_this_run_binds_is_taken_out_of_the_tips_duplicates() {
    let base = bound(S1, "100", &[change(1)]);
    let mut ours = bound(S1, "300", &[change(1)]);
    ours.set_duplicates(S1, T, vec![json!("100")]).unwrap();
    // Another run bound 200 and listed 300 as its duplicate.
    let mut tip = bound(S1, "200", &[change(2)]);
    tip.set_duplicates(S1, T, vec![json!("300")]).unwrap();
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip.get(S1, T), Some("300"));
    assert_eq!(tip.duplicates[S1][T], [json!("100"), json!("200")]);
}

#[test]
fn a_conflicting_id_already_displaced_stays_displaced() {
    let base = record();
    let ours = bound(S1, "100", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(2)]);
    tip.set_displaced(S1, T, vec![json!("200")]).unwrap();
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(conflicts.len(), 1);
    assert_eq!(tip.displaced[S1][T], [json!("200")]);
    assert!(tip.duplicates.is_empty());
}

#[test]
fn a_binding_the_fold_removed_is_kept_with_the_runs_new_change_only() {
    // The production fold took 100 (change 1 merged) while this run added
    // change 3 to it.
    let base = bound(S1, "100", &[change(1)]);
    let ours = bound(S1, "100", &[change(1), change(3)]);
    let mut tip = record();
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), Some("100"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [3]);
}

#[test]
fn a_binding_the_run_retired_goes_unless_another_change_joined_it() {
    let base = bound(S1, "100", &[change(1)]);
    let ours = record();
    let mut tip = base.clone();
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(tip.is_empty());
    let mut tip = bound(S1, "100", &[change(1), change(2)]);
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip.get(S1, T), Some("100"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [2]);
}

#[test]
fn ids_the_run_added_to_or_took_from_its_lists_follow_and_the_binding_never_is_one() {
    let mut base = record();
    base.set_displaced(S1, T, vec![json!("7")]).unwrap();
    base.set_duplicates(S1, T, vec![json!("8")]).unwrap();
    // The run retired 7 and 8, and a fold of the tip displaced 9.
    let ours = record();
    let mut tip = base.clone();
    tip.set_displaced(S1, T, vec![json!("7"), json!("9")])
        .unwrap();
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip.displaced[S1][T], [json!("9")]);
    assert!(tip.duplicates.is_empty());
    // A derived address the run moved to duplicates while the tip binds it
    // again is not listed.
    let base = bound(SPLUNK, "Old - Rule", &[change(1)]);
    let mut ours = bound(SPLUNK, "New - Rule", &[change(1)]);
    ours.set_duplicates(SPLUNK, T, vec![json!("Old - Rule")])
        .unwrap();
    let mut tip = record();
    tip.bind(SPLUNK, T, &ExternalId::Text("New - Rule".into()), change(2))
        .unwrap();
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip.get(SPLUNK, T), Some("New - Rule"));
    assert_eq!(tip.duplicates[SPLUNK][T], [json!("Old - Rule")]);
}

#[test]
fn a_sysdig_binding_keeps_its_object_and_its_duplicate_loses_the_replacement() {
    use crate::state::sysdig::{Recorded, Replaced, SysdigBinding};
    let sysdig = |id: &str, name: &str, replaces: Option<&str>| {
        let mut record = record();
        let mut recorded = Recorded::new(name, vec![1_i64]);
        if let Some(replaced) = replaces {
            recorded.replaces = Some(Replaced::new(replaced, "former"));
        }
        record
            .bind_sysdig(T, &SysdigBinding::new(id.to_owned(), recorded), change(2))
            .unwrap();
        record
    };
    let ours = {
        let mut record = record();
        record
            .bind_sysdig(
                T,
                &SysdigBinding::new("100".to_owned(), Recorded::new("mine", vec![1_i64])),
                change(1),
            )
            .unwrap();
        record
    };
    let mut tip = sysdig("200", "theirs", Some("50"));
    let conflicts = replay_deployment(&record(), &ours, &mut tip, PATH).unwrap();
    assert_eq!(conflicts.len(), 1);
    assert_eq!(tip.sysdig_binding(T).unwrap().recorded.name, "mine");
    let duplicate = &tip.duplicates[sysdig::PLATFORM][T][0];
    assert_eq!(duplicate["id"], "200");
    assert!(duplicate.get("replaces").is_none(), "{duplicate}");
    // The record still reads back.
    let text = tip.render().unwrap();
    let fs = MemoryFs::new();
    let path = Path::new("/ws").join(PATH);
    fs.write(&path, text);
    DeploymentRecord::from_file(&fs, &path, None).unwrap();
}

#[test]
fn a_rebind_the_fold_raced_keeps_the_new_id_with_the_runs_changes() {
    // The fold took 100 (change 1 merged) while this run recreated the rule
    // as 300 for change 1: 300 is held by no other record.
    let base = bound(S1, "100", &[change(1)]);
    let ours = bound(S1, "300", &[at(1, 2, 5)]);
    let mut tip = record();
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), Some("300"));
    assert_eq!(tip.changes_of(S1, T), [at(1, 2, 5)]);
}

#[test]
fn a_rebind_whose_changes_the_tip_lost_keeps_both_ids() {
    // The run dropped change 2 and rebound to 300 for change 1; another run
    // folded change 1 and rebound to 200 for change 2.
    let base = bound(S1, "100", &[change(1), change(2)]);
    let ours = bound(S1, "300", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(2)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(conflicts.len(), 1, "{conflicts:?}");
    assert_eq!(tip.get(S1, T), Some("300"));
    assert_eq!(numbers(tip.changes_of(S1, T)), [1]);
    assert_eq!(tip.duplicates[S1][T], [json!("200")]);
}

#[test]
fn a_binding_the_run_retired_sets_aside_the_tips_other_id() {
    // The run (a retire) removed change 1's binding to 100; another run of
    // change 1 had rebound it to 200, which the retire did not delete.
    let base = bound(S1, "100", &[change(1)]);
    let mut tip = bound(S1, "200", &[change(1)]);
    let conflicts = replay_deployment(&base, &record(), &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), None);
    assert_eq!(tip.duplicates[S1][T], [json!("200")]);
}

#[test]
fn a_binding_both_sides_emptied_is_set_aside() {
    // Each side's retire removed one closed change and left the rule, which
    // the other change still held; together they removed every change.
    let base = bound(S1, "200", &[change(2), change(3), change(4)]);
    let ours = bound(S1, "200", &[change(3)]);
    let mut tip = bound(S1, "200", &[change(4)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(S1, T), None);
    assert_eq!(tip.duplicates[S1][T], [json!("200")]);
}

#[test]
fn an_id_the_run_retired_is_not_set_aside_again() {
    // The run deleted its duplicate 100 and bound 200; the tip binds 100.
    let mut base = record();
    base.set_duplicates(S1, T, vec![json!("100")]).unwrap();
    let ours = bound(S1, "200", &[change(4)]);
    let mut tip = bound(S1, "100", &[change(3)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty(), "{conflicts:?}");
    assert_eq!(tip.get(S1, T), Some("200"));
    assert!(tip.duplicates.is_empty(), "{:?}", tip.duplicates);
    let once = tip.clone();
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip, once);
}

fn sysdig_bound(id: &str, policies: Vec<i64>, changes: &[Change]) -> DeploymentRecord {
    use crate::state::sysdig::{Recorded, SysdigBinding};
    let mut record = record();
    for change in changes {
        record
            .bind_sysdig(
                T,
                &SysdigBinding::new(id.to_owned(), Recorded::new("rule", policies.clone())),
                change.clone(),
            )
            .unwrap();
    }
    record
}

#[test]
fn a_sysdig_policy_change_is_no_rebind_of_the_tips_other_id() {
    // The run changed only 100's policies; another run rebound to 200.
    let base = sysdig_bound("100", vec![1], &[change(1)]);
    let ours = sysdig_bound("100", vec![1, 2], &[change(1), change(3)]);
    let mut tip = sysdig_bound("200", vec![1], &[change(2)]);
    let conflicts = replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert!(conflicts.is_empty(), "{conflicts:?}");
    let held = tip.sysdig_binding(T).unwrap();
    assert_eq!(
        (held.id.as_str(), held.recorded.policies.clone()),
        ("200", vec![1])
    );
    assert_eq!(numbers(tip.changes_of(S1_SYSDIG, T)), [2, 3]);
    assert!(tip.duplicates.is_empty(), "{:?}", tip.duplicates);
    // The same id on every side: the run's policies are set.
    let mut tip = sysdig_bound("100", vec![1], &[change(1), change(2)]);
    replay_deployment(&base, &ours, &mut tip, PATH).unwrap();
    assert_eq!(tip.sysdig_binding(T).unwrap().recorded.policies, vec![1, 2]);
}

const S1_SYSDIG: &str = sysdig::PLATFORM;

// --- the name-keyed records ---

fn falco(entries: &[(&str, &str, &[u64])]) -> FalcoRecord {
    let mut record = FalcoRecord::load(&MemoryFs::new(), Path::new("/ws"), "eu3").unwrap();
    for (name, id, changes) in entries {
        for number in *changes {
            record.bind(&key(name), id, None, pr(*number)).unwrap();
        }
    }
    record
}

fn key(name: &str) -> Key {
    Key {
        kind: Kind::Macro,
        name: name.to_owned(),
        append: false,
    }
}

fn pr(number: u64) -> Change {
    Change {
        version: None,
        ..change(number)
    }
}

#[test]
fn a_falco_entry_bound_to_two_ids_keeps_this_runs_and_lists_the_other() {
    let base = falco(&[]);
    let ours = falco(&[("m", "7", &[1])]);
    let mut tip = falco(&[("m", "8", &[2]), ("n", "9", &[2])]);
    let conflicts = replay_falco(&base, &ours, &mut tip, "f.json").unwrap();
    assert_eq!(
        conflicts,
        [
            "deployment_state_conflict f.json macro/m: kept \"7\", the default branch had \"8\" \
          (moved to duplicates)"
        ]
    );
    assert_eq!(tip.get(&key("m")).unwrap().id, "7");
    assert_eq!(numbers(&tip.get(&key("m")).unwrap().changes), [1, 2]);
    assert_eq!(tip.get(&key("n")).unwrap().id, "9");
    assert_eq!(tip.duplicates, [FalcoId::new(key("m"), "8")]);
}

fn versioned(name: &str, id: &str, version: u64, changes: &[u64]) -> FalcoRecord {
    let mut record = falco(&[]);
    for number in changes {
        record
            .bind(&key(name), id, Some(version), pr(*number))
            .unwrap();
    }
    record
}

#[test]
fn a_falco_version_change_is_no_rebind_of_the_tips_other_id() {
    // Every write raises the version: the run's update of 7 is not a rebind.
    let base = versioned("m", "7", 1, &[1]);
    let ours = versioned("m", "7", 2, &[1]);
    let mut tip = versioned("m", "8", 1, &[2]);
    let conflicts = replay_falco(&base, &ours, &mut tip, "f.json").unwrap();
    assert!(conflicts.is_empty(), "{conflicts:?}");
    assert_eq!(tip.get(&key("m")).unwrap().id, "8");
    assert!(tip.duplicates.is_empty(), "{:?}", tip.duplicates);
    // The same id on every side: the run's version is set.
    let mut tip = versioned("m", "7", 1, &[1, 2]);
    replay_falco(&base, &ours, &mut tip, "f.json").unwrap();
    assert_eq!(tip.get(&key("m")).unwrap().version, Some(2));
}

#[test]
fn a_falco_rebind_the_fold_raced_keeps_the_new_id() {
    let base = falco(&[("m", "7", &[1])]);
    let ours = falco(&[("m", "9", &[1])]);
    let mut tip = falco(&[]);
    let conflicts = replay_falco(&base, &ours, &mut tip, "f.json").unwrap();
    assert!(conflicts.is_empty());
    assert_eq!(tip.get(&key("m")).unwrap().id, "9");
    assert_eq!(numbers(&tip.get(&key("m")).unwrap().changes), [1]);
}

#[test]
fn a_falco_id_the_run_binds_leaves_duplicates_and_a_displaced_one_stays_displaced() {
    // Another run listed 7, the id this run binds, as its duplicate.
    let ours = falco(&[("m", "7", &[1])]);
    let mut tip = falco(&[("n", "9", &[2])]);
    tip.set_duplicates(vec![FalcoId::new(key("m"), "7")])
        .unwrap();
    replay_falco(&falco(&[]), &ours, &mut tip, "f.json").unwrap();
    assert_eq!(tip.get(&key("m")).unwrap().id, "7");
    assert!(tip.duplicates.is_empty(), "{:?}", tip.duplicates);
    // The tip's conflicting id, which this run displaced, is not listed
    // again under duplicates.
    let mut displacing = ours.clone();
    displacing
        .set_displaced(vec![FalcoId::new(key("m"), "8")])
        .unwrap();
    let mut tip = falco(&[("m", "8", &[2])]);
    let conflicts = replay_falco(&falco(&[]), &displacing, &mut tip, "f.json").unwrap();
    assert_eq!(conflicts.len(), 1);
    assert_eq!(tip.displaced, [FalcoId::new(key("m"), "8")]);
    assert!(tip.duplicates.is_empty(), "{:?}", tip.duplicates);
}

#[test]
fn a_falco_entry_the_run_retired_goes_and_its_displaced_id_with_it() {
    let mut base = falco(&[("m", "7", &[1])]);
    base.set_displaced(vec![FalcoId::new(key("x"), "5")])
        .unwrap();
    let ours = falco(&[]);
    let mut tip = base.clone();
    tip.set_duplicates(vec![FalcoId::new(key("y"), "6")])
        .unwrap();
    replay_falco(&base, &ours, &mut tip, "f.json").unwrap();
    assert!(tip.entries.is_empty());
    assert!(tip.displaced.is_empty());
    assert_eq!(tip.duplicates, [FalcoId::new(key("y"), "6")]);
}

fn macros(entries: &[(&str, Sharing, &[u64])]) -> MacrosRecord {
    let mut record = MacrosRecord::load(&MemoryFs::new(), Path::new("/ws"), "lab").unwrap();
    for (name, sharing, changes) in entries {
        for number in *changes {
            record
                .bind(&mkey(name), *sharing, None, pr(*number))
                .unwrap();
        }
    }
    record
}

fn mkey(name: &str) -> MacroKey {
    MacroKey {
        app: "search".to_owned(),
        name: name.to_owned(),
        arity: 0,
    }
}

#[test]
fn a_macro_the_run_changed_takes_its_fields_and_the_others_keep_the_tips() {
    let base = macros(&[("a", Sharing::App, &[1]), ("b", Sharing::App, &[1])]);
    let ours = macros(&[("a", Sharing::Global, &[1]), ("b", Sharing::App, &[1])]);
    let mut tip = macros(&[("a", Sharing::App, &[1, 2]), ("b", Sharing::Global, &[1])]);
    replay_macros(&base, &ours, &mut tip).unwrap();
    assert_eq!(tip.get(&mkey("a")).unwrap().sharing, Sharing::Global);
    assert_eq!(numbers(&tip.get(&mkey("a")).unwrap().changes), [1, 2]);
    assert_eq!(tip.get(&mkey("b")).unwrap().sharing, Sharing::Global);
}

// --- properties ---

/// A change list over numbers 1 to 4: each present or not, with a version,
/// a minute (written `+00:00` or `Z`, one instant either way), a url and a
/// merged flag from small sets, so sides collide.
fn list() -> impl Strategy<Value = Vec<Change>> {
    proptest::collection::vec(
        proptest::option::of((
            1..=3_u64,
            0..=1_u32,
            any::<bool>(),
            any::<bool>(),
            any::<bool>(),
        )),
        4,
    )
    .prop_map(|slots| {
        slots
            .into_iter()
            .zip(1..)
            .filter_map(|(slot, number)| {
                slot.map(|(version, minute, other_url, merged, zulu)| {
                    let mut change = at(number, version, minute);
                    if other_url {
                        change.url.push_str("/again");
                    }
                    if zulu {
                        change.recorded_at = change.recorded_at.replace("+00:00", "Z");
                    }
                    change.merged = merged;
                    change
                })
            })
            .collect()
    })
}

const IDS: [&str; 3] = ["100", "200", "300"];

/// One side's record for `(S1, T)`: a binding (one of three ids, held by a
/// non-empty change list) or none, and `displaced` and `duplicates` drawn
/// from the same ids, never the bound one.
fn side() -> impl Strategy<Value = DeploymentRecord> {
    (
        proptest::option::of((0..3_usize, list())),
        proptest::collection::btree_set(0..3_usize, 0..=2),
        proptest::collection::btree_set(0..3_usize, 0..=2),
    )
        .prop_map(|(binding, displaced, duplicates)| {
            let mut record = record();
            let mut bound_id = None;
            if let Some((id, changes)) = binding
                && !changes.is_empty()
            {
                record = bound(S1, IDS[id], &changes);
                bound_id = Some(id);
            }
            let others = |set: &BTreeSet<usize>, skip: &BTreeSet<usize>| -> Vec<Value> {
                set.iter()
                    .filter(|id| Some(**id) != bound_id && !skip.contains(id))
                    .map(|id| json!(IDS[*id]))
                    .collect()
            };
            let displaced_ids = others(&displaced, &BTreeSet::new());
            let duplicate_ids = others(&duplicates, &displaced);
            if !displaced_ids.is_empty() {
                record.set_displaced(S1, T, displaced_ids).unwrap();
            }
            if !duplicate_ids.is_empty() {
                record.set_duplicates(S1, T, duplicate_ids).unwrap();
            }
            record
        })
}

/// Every id a record holds for `(S1, T)`: its binding, `displaced` and
/// `duplicates`.
fn held_ids(record: &DeploymentRecord) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = record.get(S1, T).map(str::to_owned).into_iter().collect();
    for held in [&record.displaced, &record.duplicates] {
        out.extend(ids(held, S1, T).iter().map(|item| id_of(item).to_owned()));
    }
    out
}

proptest! {
    /// Two runs from one base, replayed in either order, give one tip.
    #[test]
    fn two_runs_replayed_in_either_order_agree(base in list(), one in list(), two in list()) {
        let first = merge_changes(&base, &two, &merge_changes(&base, &one, &base));
        let second = merge_changes(&base, &one, &merge_changes(&base, &two, &base));
        prop_assert_eq!(first, second);
    }

    /// A run replayed twice changes nothing the second time.
    #[test]
    fn a_run_replayed_twice_is_replayed_once(base in list(), ours in list(), tip in list()) {
        let once = merge_changes(&base, &ours, &tip);
        prop_assert_eq!(merge_changes(&base, &ours, &once.clone()), once);
    }

    /// The union of two lists does not depend on their order.
    #[test]
    fn the_union_commutes(a in list(), b in list()) {
        prop_assert_eq!(union(&a, &b), union(&b, &a));
    }

    /// A run that changed nothing leaves the tip as it is.
    #[test]
    fn a_run_that_changed_nothing_leaves_the_tip(base in list(), tip in list()) {
        prop_assert_eq!(merge_changes(&base, &base, &tip), tip);
    }

    /// No id is forgotten: every id *ours* or the tip holds is bound,
    /// displaced or a duplicate after the replay, unless the other side
    /// dropped one *base* held (a retire deleted it, or the fold moved it
    /// into the shard).
    #[test]
    fn a_replay_forgets_no_id(base in side(), ours in side(), tip in side()) {
        let mut merged = tip.clone();
        replay_deployment(&base, &ours, &mut merged, PATH).unwrap();
        let (before, mine, theirs) = (held_ids(&base), held_ids(&ours), held_ids(&tip));
        let after = held_ids(&merged);
        for id in mine.union(&theirs) {
            let dropped = before.contains(id) && !(mine.contains(id) && theirs.contains(id));
            prop_assert!(
                dropped || after.contains(id),
                "{id} lost: base {before:?}, ours {mine:?}, tip {theirs:?}, merged {after:?}"
            );
        }
        // Nor is one listed twice, or the bound id listed at all.
        let bound_id = merged.get(S1, T);
        for list in [ids(&merged.displaced, S1, T), ids(&merged.duplicates, S1, T)] {
            prop_assert!(list.iter().all(|item| Some(id_of(item)) != bound_id));
        }
    }

    /// A run replayed twice onto a tip changes nothing the second time.
    #[test]
    fn a_record_replayed_twice_is_replayed_once(base in side(), ours in side(), tip in side()) {
        let mut once = tip;
        replay_deployment(&base, &ours, &mut once, PATH).unwrap();
        let mut twice = once.clone();
        let conflicts = replay_deployment(&base, &ours, &mut twice, PATH).unwrap();
        prop_assert!(conflicts.is_empty(), "{conflicts:?}");
        prop_assert_eq!(twice, once);
    }
}
