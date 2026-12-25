//! The parts the proof of [`super`] trusts, held on every small slot of a
//! Sysdig rule: that [`slot_of`] reads the two files' ids, and that `fold`,
//! `plan` and `settle` write what the decisions say, in an order that forgets
//! no rule (#4597); and that a replay of two runs that each made the rule
//! keeps both.

use std::collections::BTreeSet;
use std::path::Path;

use serde_json::json;

use super::super::fold::{Merged, ProductionCopy, fold, with_displaced};
use super::super::inflight::{Change, Forge};
use super::super::replay::replay_deployment;
use super::super::retire::{Facts, Plan, plan, settle};
use super::super::sysdig::{Recorded, Replaced, SysdigBinding};
use super::*;
use crate::MemoryFs;

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const T: &str = "lab";

/// A rule's id, and the one it replaces.
type Held = Option<(&'static str, Option<&'static str>)>;
type Listed = &'static [(&'static str, Option<&'static str>)];

/// The ids of one case, as [`Slot`] names them, and whether the record's
/// binding has the name of the rule it replaces.
#[derive(Clone, Copy, Debug)]
struct Case {
    shard: Held,
    bound: Held,
    same_name: bool,
    displaced: Listed,
    duplicates: Listed,
}

fn change(number: u64) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://example.test/{number}"),
        version: Some(1),
        recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
        merged: false,
    }
}

fn binding((id, replaces): (&str, Option<&str>), name: &str, old: &str) -> SysdigBinding {
    let mut recorded = Recorded::new(name, vec![7]);
    recorded.replaces = replaces.map(|id| Replaced::new(id, old));
    SysdigBinding::new(id, recorded)
}

fn entries_of(list: Listed) -> Vec<Value> {
    list.iter()
        .map(|(id, replaces)| {
            let mut entry = json!({"id": id, "name": format!("rule {id}"), "policies": []});
            if let Some(old) = replaces {
                entry["replaces"] = json!(old);
                entry["replaces_name"] = json!(format!("rule {old}"));
            }
            entry
        })
        .collect()
}

impl Case {
    fn files(&self, changes: &[Change]) -> (DeploymentRecord, Shard) {
        let fs = MemoryFs::new();
        let mut record = DeploymentRecord::load(&fs, Path::new("/ws"), UUID).expect("a record");
        let mut shard = Shard::load(&fs, Path::new("/ws"), UUID).expect("a shard");
        if let Some(bound) = self.shard {
            let bound = binding(bound, "production", "older");
            shard.set_sysdig(T, &bound).expect("sets");
        }
        if let Some(bound) = self.bound {
            let old = if self.same_name {
                "change"
            } else {
                "production"
            };
            for change in changes {
                let bound = binding(bound, "change", old);
                record
                    .bind_sysdig(T, &bound, change.clone())
                    .expect("binds");
            }
        }
        for (list, held) in [(self.displaced, true), (self.duplicates, false)] {
            let list = entries_of(list);
            let set = if held {
                record.set_displaced(sysdig::PLATFORM, T, list)
            } else {
                record.set_duplicates(sysdig::PLATFORM, T, list)
            };
            set.expect("lists");
        }
        (record, shard)
    }
}

/// What the shard holds in the cases.
const SHARDS: [Held; 3] = [None, Some(("10", None)), Some(("10", Some("20")))];

fn cases() -> Vec<Case> {
    let lists: [Listed; 10] = [
        &[],
        &[("10", None)],
        &[("10", Some("20"))],
        &[("20", None)],
        &[("30", None)],
        &[("40", None)],
        &[("10", None), ("40", None)],
        &[("40", Some("50"))],
        &[("40", Some("50")), ("50", None)],
        &[("30", Some("40"))],
    ];
    let mut bindings = vec![(None, false)];
    for id in ["10", "20", "30"] {
        bindings.push((Some((id, None)), false));
        for old in ["10", "20", "40"] {
            if old != id {
                bindings.push((Some((id, Some(old))), false));
                bindings.push((Some((id, Some(old))), true));
            }
        }
    }
    let mut out = Vec::new();
    for shard in SHARDS {
        for (bound, same_name) in &bindings {
            for displaced in lists {
                for duplicates in lists {
                    out.push(Case {
                        shard,
                        bound: *bound,
                        same_name: *same_name,
                        displaced,
                        duplicates,
                    });
                }
            }
        }
    }
    out
}

/// Every id the two files name.
fn known(record: &DeploymentRecord, shard: &Shard) -> BTreeSet<String> {
    let slot = slot_of(record, shard, sysdig::PLATFORM, T);
    let held = [
        slot.shard,
        slot.shard_replaces,
        slot.bound,
        slot.bound_replaces,
    ];
    let entries = slot.displaced.iter().chain(&slot.duplicates);
    (held.into_iter().flatten())
        .chain(entries.flat_map(|entry| [Some(entry.id), entry.replaces].into_iter().flatten()))
        .map(str::to_owned)
        .collect()
}

#[test]
fn a_slot_holds_every_id_the_files_name() {
    let case = Case {
        shard: Some(("10", Some("20"))),
        bound: Some(("30", Some("40"))),
        same_name: false,
        displaced: &[("50", Some("60"))],
        duplicates: &[("70", Some("80"))],
    };
    let (record, shard) = case.files(&[change(1)]);
    let all = ["10", "20", "30", "40", "50", "60", "70", "80"];
    assert_eq!(known(&record, &shard), all.map(str::to_owned).into());
    let slot = slot_of(&record, &shard, sysdig::PLATFORM, T);
    assert_eq!((slot.shard, slot.shard_replaces), (Some("10"), Some("20")));
    assert_eq!((slot.bound, slot.bound_replaces), (Some("30"), Some("40")));
    assert_eq!((slot.displaced[0].id, slot.duplicates[0].id), ("50", "70"));
}

#[test]
fn no_fold_forgets_a_rule_or_moves_production_to_one_it_does_not_deploy() {
    let mut moved = 0;
    for case in cases() {
        for open in [false, true] {
            let changes = [change(1), change(2)];
            let changes = if open { &changes[..] } else { &changes[..1] };
            let (before, tenant) = case.files(changes);
            let was = known(&before, &tenant);
            let bound = before.get(sysdig::PLATFORM, T).map(str::to_owned);
            let production = tenant.get(sysdig::PLATFORM, T).map(str::to_owned);
            let runs = [Some(true), Some(false), None]
                .into_iter()
                .flat_map(|deploys| [(deploys, true), (deploys, false)]);
            for (deploys, confirmed) in runs {
                let (mut record, mut shard) = (before.clone(), tenant.clone());
                let ask = |change: &Change| match change.number {
                    1 if confirmed => Merged::MergedIntoDefault,
                    1 => Merged::Unknown,
                    _ => Merged::Open,
                };
                let deploy = |_: &str, _: &str, _: ProductionCopy<'_>| deploys;
                let says = format!("{case:?} deploys {deploys:?} {confirmed} {open}");
                let folded = fold(
                    &mut record,
                    &mut shard,
                    &ask,
                    &|_, _| true,
                    Some(1),
                    &deploy,
                )
                .expect("folds");
                record.validate().expect("a valid record");
                assert!(was.is_subset(&known(&record, &shard)), "{says}");
                let now = shard.get(sysdig::PLATFORM, T).map(str::to_owned);
                if now != production {
                    moved += 1;
                    assert_eq!(now, bound, "{says}");
                    assert_eq!(deploys, Some(true), "{says}");
                    assert!(production.is_none() || confirmed, "{says}");
                }
                // The record saved first loses none either, whichever shard
                // the next write leaves.
                let staged = with_displaced(&before, &folded).expect("stages");
                let staged = staged.as_ref().unwrap_or(&before);
                assert!(was.is_subset(&known(staged, &shard)), "{says}");
            }
        }
    }
    assert!(moved > 0);
}

fn facts_plan(record: &DeploymentRecord, shard: &Shard, bits: u8) -> Plan {
    let (release, tip, owned) = (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0);
    let facts = Facts {
        closed: &|change| change.number == 1,
        release_tenant: &|_, _| Ok(release),
        release_in_org: &|_, _| Ok(release),
        tip_deploys: &|_, _, _| Ok(tip),
        tip_targets: &|_, _| Ok(tip),
        tip_has: &|_, _| Ok(tip),
        tip_derives: &|_, _, _| Ok(tip),
        owned_elsewhere: &|_, _, _| Ok(owned),
    };
    plan(record, shard, &facts).expect("plans")
}

#[test]
fn no_cleanup_forgets_a_rule_when_the_shard_holds_none() {
    no_cleanup_forgets_a_rule_or_deletes_productions(SHARDS[0]);
}

#[test]
fn no_cleanup_forgets_a_rule_or_deletes_the_one_the_shard_holds() {
    no_cleanup_forgets_a_rule_or_deletes_productions(SHARDS[1]);
}

#[test]
fn no_cleanup_forgets_a_rule_or_deletes_the_one_the_shard_is_replacing_with() {
    no_cleanup_forgets_a_rule_or_deletes_productions(SHARDS[2]);
}

/// Every case with *held* in the shard: a test for each of [`SHARDS`], so that
/// each is short enough for a pull request.
fn no_cleanup_forgets_a_rule_or_deletes_productions(held: Held) {
    let mut deleted = 0;
    for case in cases().into_iter().filter(|case| case.shard == held) {
        for open in [false, true] {
            let changes = [change(1), change(2)];
            let changes = if open { &changes[..] } else { &changes[..1] };
            let (record, shard) = case.files(changes);
            let was = known(&record, &shard);
            for bits in 0..8_u8 {
                let plan = facts_plan(&record, &shard, bits);
                // Every delete is accepted; then each in turn fails.
                for failed in std::iter::once(None).chain((0..plan.retirements.len()).map(Some)) {
                    let says = format!("{case:?} facts {bits} {open} fails {failed:?}");
                    let outcomes: Vec<Outcome> = (0..plan.retirements.len())
                        .map(|at| match failed {
                            Some(failed) if failed == at => Outcome::Failed,
                            _ => Outcome::Deleted,
                        })
                        .collect();
                    let after = settle(&plan, &outcomes).expect("settles");
                    after.validate().expect("a valid record");
                    let now = known(&after, &shard);
                    for id in &was {
                        let retired = plan
                            .retirements
                            .iter()
                            .zip(&outcomes)
                            .find(|(retirement, _)| retirement.id == *id);
                        let gone = match retired.map(|(at, outcome)| (at.action, outcome)) {
                            Some((Action::Delete, outcome)) => {
                                deleted += 1;
                                let production = shard.get(sysdig::PLATFORM, T);
                                assert_ne!(production, Some(id.as_str()), "{says}");
                                *outcome == Outcome::Deleted
                            }
                            Some((Action::Leave(left), _)) => left != Left::Unfinished,
                            // What the binding replaced: another record's.
                            None => bits & 4 != 0,
                        };
                        assert!(gone || now.contains(id), "{id} is forgotten: {says}");
                    }
                }
            }
        }
    }
    assert!(deleted > 0);
}

/// A rule named twice: the fold saved `displaced` before the shard, then the
/// record's save failed and the rule was listed again mid-rename.
#[test]
fn a_listed_rule_keeps_what_its_second_entry_replaces_when_that_delete_fails() {
    let case = Case {
        shard: Some(("30", None)),
        bound: None,
        same_name: false,
        displaced: &[("10", None)],
        duplicates: &[("10", Some("20"))],
    };
    let (record, shard) = case.files(&[]);
    let plan = facts_plan(&record, &shard, 0);
    let ids: Vec<&str> = plan.retirements.iter().map(|r| r.id.as_str()).collect();
    assert_eq!(ids, ["20", "10"], "the replaced rule first, each once");
    let after = settle(&plan, &[Outcome::Failed, Outcome::Deleted]).expect("settles");
    let known = known(&after, &shard);
    assert!(known.contains("20") && known.contains("10"), "{known:?}");
    let after = settle(&plan, &[Outcome::Deleted; 2]).expect("settles");
    assert!(after.is_empty(), "{after:?}");
}

/// The `displaced` entry an interrupted fold left says nothing of the rename
/// production began since: the fold that displaces the shard's rule again
/// lists the rule that rename replaces.
#[test]
fn a_fold_lists_what_the_shards_rule_replaces_when_its_old_entry_does_not() {
    let case = Case {
        shard: Some(("10", Some("20"))),
        bound: Some(("30", None)),
        same_name: false,
        displaced: &[("10", None)],
        duplicates: &[],
    };
    let (mut record, mut shard) = case.files(&[change(1)]);
    let before = record.clone();
    let folded = fold(
        &mut record,
        &mut shard,
        &|_| Merged::MergedIntoDefault,
        &|_, _| true,
        Some(1),
        &|_, _, _| Some(true),
    )
    .expect("folds");
    assert_eq!(shard.get(sysdig::PLATFORM, T), Some("30"));
    assert!(known(&record, &shard).contains("20"), "{record:?}");
    // And the record saved before the shard names it already.
    let staged = with_displaced(&before, &folded).expect("stages");
    let staged = staged.expect("a staged record");
    assert!(known(&staged, &shard).contains("20"), "{staged:?}");
}

/// Two runs that each created the rule under an id of their own, whatever
/// the base held: the replay binds this run's and lists the other's.
#[test]
fn a_replay_of_two_runs_keeps_both_ids() {
    let shard = Shard::load(&MemoryFs::new(), Path::new("/ws"), UUID).expect("a shard");
    let of = |bound, number| {
        let case = Case {
            shard: None,
            bound,
            same_name: false,
            displaced: &[],
            duplicates: &[],
        };
        case.files(&[change(number)]).0
    };
    for base in [None, Some(("10", None)), Some(("10", Some("40")))] {
        for ours_binds in [("20", None), ("20", Some("10")), ("20", Some("40"))] {
            for theirs in [("30", None), ("30", Some("10")), ("30", Some("40"))] {
                let (ours, mut tip) = (of(Some(ours_binds), 1), of(Some(theirs), 2));
                let lines = replay_deployment(&of(base, 1), &ours, &mut tip, "r").expect("replays");
                let slot = slot_of(&tip, &shard, sysdig::PLATFORM, T);
                assert_eq!((slot.bound, lines.len()), (Some("20"), 1));
                assert!(slot.names("30"), "{base:?} {tip:?}");
                // The rule the other run was replacing, unless this one ended it.
                let ended = |old| {
                    base.is_some_and(|(id, older)| id == old || older == Some(old))
                        && ours_binds.1 != Some(old)
                };
                let old = theirs.1.filter(|old| !ended(*old));
                assert!(old.is_none_or(|old| slot.names(old)), "{tip:?}");
            }
        }
    }
}

/// A slot whose record binds nothing is left as it is, and nothing is asked.
#[test]
fn a_slot_with_no_record_binding_is_kept() {
    let slot = Slot {
        shard: Some("7"),
        shard_replaces: None,
        bound: None,
        bound_replaces: None,
        displaced: Vec::new(),
        duplicates: Vec::new(),
    };
    let merge = Merge {
        sysdig: false,
        stored: true,
        confirmed: true,
        open: false,
    };
    let folding = fold_slot(&slot, merge, None);
    assert!(
        matches!(
            folding,
            Folding::Step(FoldStep {
                fate: Fate::Kept,
                list_replaced: false,
                list_unfinished: false,
                release_shards: false,
            })
        ),
        "{folding:?}"
    );
}
