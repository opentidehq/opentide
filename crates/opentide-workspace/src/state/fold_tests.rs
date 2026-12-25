//! The fold: each rule of deployment-state "On merge (fold)".

use std::path::Path;

use serde_json::json;

use super::*;
use crate::MemoryFs;
use crate::state::sysdig::{Recorded, Replaced};

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const OTHER: &str = "00000000-0000-4000-8003-000000000042";
const S1: &str = "sentinel_one";
const T: &str = "lab";

fn record() -> DeploymentRecord {
    DeploymentRecord::load(&MemoryFs::new(), Path::new("/ws"), UUID).expect("an empty record")
}

fn shard() -> Shard {
    Shard::load(&MemoryFs::new(), Path::new("/ws"), UUID).expect("an empty shard")
}

fn change(number: u64, version: u64) -> Change {
    Change {
        forge: Forge::GitHub,
        number,
        url: format!("https://example.test/{number}"),
        version: Some(version),
        recorded_at: "2026-12-21T10:00:00+00:00".to_owned(),
        merged: false,
    }
}

fn flagged(number: u64, version: u64) -> Change {
    Change {
        merged: true,
        ..change(number, version)
    }
}

fn text(id: &str) -> ExternalId {
    ExternalId::Text(id.to_owned())
}

/// A record binding `(platform, T)` to `id`, held by *changes*.
fn bound(platform: &str, id: &str, changes: &[Change]) -> DeploymentRecord {
    let mut record = record();
    for change in changes {
        record
            .bind(platform, T, &text(id), change.clone())
            .expect("binds");
    }
    record
}

fn holding(platform: &str, id: &str) -> Shard {
    let mut shard = shard();
    shard.set(platform, T, &text(id)).expect("sets");
    shard
}

/// Folds with the forge's answer by change number, and checks the record is
/// one that can be written.
fn run(
    record: &mut DeploymentRecord,
    shard: &mut Shard,
    answers: &[(u64, Merged)],
    release: bool,
    tip: Option<u64>,
) -> Folded {
    run_deriving(record, shard, answers, (release, tip), &|_, _, _| true)
}

/// [`run`], *derives* saying which addresses production derives.
fn run_deriving(
    record: &mut DeploymentRecord,
    shard: &mut Shard,
    answers: &[(u64, Merged)],
    (release, tip): (bool, Option<u64>),
    derives: &dyn Fn(&str, &str, &str) -> bool,
) -> Folded {
    let folded = fold(
        record,
        shard,
        &|change| {
            answers
                .iter()
                .find(|(number, _)| *number == change.number)
                .expect("an answer")
                .1
        },
        &|_, _| release,
        tip,
        &|platform, tenant, copy| match copy {
            ProductionCopy::Address(address) => Some(derives(platform, tenant, address)),
            ProductionCopy::SysdigRule { .. } | ProductionCopy::Rule => Some(true),
        },
    )
    .expect("folds");
    record.validate().expect("a valid record");
    folded
}

fn outcome(folded: &Folded) -> Outcome {
    assert_eq!(folded.bindings.len(), 1);
    folded.bindings[0].outcome.clone()
}

fn states(record: &DeploymentRecord) -> Vec<(u64, bool)> {
    record
        .changes_of(S1, T)
        .iter()
        .map(|c| (c.number, c.merged))
        .collect()
}

#[test]
fn a_merged_binding_fills_an_empty_slot_or_confirms_the_same_id() {
    for (mut shard, expected) in [
        (shard(), Outcome::Moved),
        (holding(S1, "41"), Outcome::Confirmed),
    ] {
        // The open change goes with the binding.
        let mut record = bound(S1, "41", &[change(1, 2), change(2, 3)]);
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault), (2, Merged::Open)],
            true,
            None,
        );
        assert_eq!(outcome(&folded), expected);
        assert_eq!(folded.bindings[0].platform, S1);
        assert_eq!(folded.bindings[0].tenant, T);
        assert_eq!(shard.get(S1, T), Some("41"));
        assert!(record.is_empty() && record.changes.is_empty());
    }
}

#[test]
fn a_confirmed_merge_displaces_the_shards_other_id() {
    let mut record = bound(S1, "41", &[change(1, 2)]);
    let mut shard = holding(S1, "7");
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Displaced(json!("7")));
    assert_eq!(shard.get(S1, T), Some("41"));
    assert_eq!(record.displaced[S1][T], [json!("7")]);
    assert!(record.duplicates.is_empty() && record.platforms.is_empty());
}

#[test]
fn one_confirmed_change_beside_a_fallback_one_still_displaces() {
    let mut record = bound(S1, "41", &[change(1, 2), change(2, 2)]);
    let mut shard = holding(S1, "7");
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault), (2, Merged::Unknown)],
        true,
        Some(2),
    );
    assert_eq!(outcome(&folded), Outcome::Displaced(json!("7")));
}

#[test]
fn displaced_and_duplicate_lists_stay_sorted_with_one_entry_per_id() {
    for (held, expected) in [
        (vec!["5", "9"], vec!["5", "7", "9"]),
        (vec!["7"], vec!["7"]),
    ] {
        let list: Vec<Value> = held.iter().map(|id| json!(id)).collect();
        let mut record = bound(S1, "41", &[change(1, 2)]);
        record.set_displaced(S1, T, list.clone()).expect("sets");
        run(
            &mut record,
            &mut holding(S1, "7"),
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(json!(record.displaced[S1][T]), json!(expected));

        let mut record = bound(S1, "7", &[change(1, 2)]);
        record.set_duplicates(S1, T, list).expect("sets");
        run(
            &mut record,
            &mut holding(S1, "41"),
            &[(1, Merged::Unknown)],
            true,
            Some(2),
        );
        assert_eq!(json!(record.duplicates[S1][T]), json!(expected));
    }
}

#[test]
fn a_fallback_merge_never_displaces_and_records_a_duplicate() {
    // Marked now by the version, or flagged earlier: the forge was not asked.
    for (held, tip) in [(change(1, 2), Some(2)), (flagged(1, 2), None)] {
        let mut record = bound(S1, "41", &[held]);
        let mut shard = holding(S1, "7");
        let folded = run(&mut record, &mut shard, &[(1, Merged::Unknown)], true, tip);
        assert_eq!(outcome(&folded), Outcome::Duplicate(json!("41")));
        assert_eq!(shard.get(S1, T), Some("7"));
        assert_eq!(record.duplicates[S1][T], [json!("41")]);
        assert!(record.displaced.is_empty() && record.platforms.is_empty());
    }
}

#[test]
fn a_fallback_merge_may_fill_an_empty_slot_or_confirm() {
    for (mut shard, expected) in [
        (shard(), Outcome::Moved),
        (holding(S1, "41"), Outcome::Confirmed),
    ] {
        let mut record = bound(S1, "41", &[change(1, 2)]);
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::Unknown)],
            true,
            Some(3),
        );
        assert_eq!(outcome(&folded), expected);
        assert_eq!(shard.get(S1, T), Some("41"));
        assert!(record.is_empty());
    }
}

#[test]
fn only_the_forge_or_a_tip_at_the_version_marks_a_change() {
    for (answer, tip, merged) in [
        (Merged::Unknown, None, false),
        (Merged::Unknown, Some(2), false),
        (Merged::Unknown, Some(3), true),
        (Merged::Unknown, Some(4), true),
        (Merged::Open, Some(9), false),
        (Merged::MergedIntoDefault, None, true),
    ] {
        // A `PREVIEW`-only tenant, so the list stays to be read.
        let mut record = bound(S1, "41", &[change(1, 3)]);
        run(&mut record, &mut shard(), &[(1, answer)], false, tip);
        assert_eq!(states(&record), [(1, merged)], "{answer:?} {tip:?}");
    }
}

#[test]
fn a_merged_flag_is_kept_unless_the_forge_says_otherwise() {
    for (answer, merged) in [
        (Merged::Unknown, true),
        (Merged::MergedIntoDefault, true),
        (Merged::Open, false),
    ] {
        let mut record = bound(S1, "41", &[flagged(1, 3)]);
        run(&mut record, &mut shard(), &[(1, answer)], false, None);
        assert_eq!(states(&record), [(1, merged)], "{answer:?}");
    }
}

#[test]
fn open_changes_alone_never_reach_the_shard() {
    for mut shard in [shard(), holding(S1, "7")] {
        let before = shard.clone();
        let mut record = bound(S1, "41", &[change(1, 2)]);
        let kept = record.clone();
        let folded = run(&mut record, &mut shard, &[(1, Merged::Open)], true, Some(2));
        assert_eq!(outcome(&folded), Outcome::Kept);
        assert_eq!(record, kept);
        assert_eq!(shard, before);
    }
}

#[test]
fn a_preview_tenant_never_folds_and_keeps_the_newest_merged_and_every_open_change() {
    let later = |number, version, at: &str| Change {
        recorded_at: at.to_owned(),
        ..change(number, version)
    };
    // The newest by version, then by instant (`Z` is +00:00), not by number
    // or by text.
    for (changes, newest) in [
        (vec![change(1, 3), change(2, 2)], 1),
        (vec![change(1, 2), change(2, 3)], 2),
        (
            vec![
                later(1, 2, "2026-12-21T11:00:00Z"),
                later(2, 2, "2026-12-21T11:30:00+02:00"),
            ],
            1,
        ),
    ] {
        let mut all = changes;
        all.push(change(3, 1));
        all.push(change(4, 9));
        let mut record = bound(S1, "41", &all);
        let mut shard = holding(S1, "7");
        let folded = run(
            &mut record,
            &mut shard,
            &[
                (1, Merged::MergedIntoDefault),
                (2, Merged::MergedIntoDefault),
                (3, Merged::Open),
                (4, Merged::Open),
            ],
            false,
            None,
        );
        assert_eq!(outcome(&folded), Outcome::Kept);
        assert_eq!(states(&record), [(newest, true), (3, false), (4, false)]);
        assert_eq!(record.get(S1, T), Some("41"));
        assert_eq!(shard.get(S1, T), Some("7"));
    }
}

#[test]
fn a_derived_address_is_only_removed_from_the_record() {
    let mut record = bound("sentinel", "rule-1", &[change(1, 2), change(2, 2)]);
    let mut shard = shard();
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::Unknown), (2, Merged::Open)],
        true,
        Some(2),
    );
    assert_eq!(outcome(&folded), Outcome::Dropped);
    assert!(record.is_empty() && record.changes.is_empty());
    assert!(shard.platforms.is_empty());
}

/// deployment-state 1.25: a merged change's derived address is dropped only
/// when production derives the same address on the tenant (asked with the
/// binding's platform, tenant and address); otherwise the copy is the
/// change's and moves to `duplicates` for the staging cleanup.
#[test]
fn a_derived_address_production_does_not_derive_moves_to_duplicates() {
    let mut record = bound("splunk", "Old name", &[change(1, 2)]);
    let asked = std::cell::RefCell::new(Vec::new());
    let folded = run_deriving(
        &mut record,
        &mut shard(),
        &[(1, Merged::Unknown)],
        (true, Some(2)),
        &|platform, tenant, address| {
            asked
                .borrow_mut()
                .push((platform.to_owned(), tenant.to_owned(), address.to_owned()));
            false
        },
    );
    assert_eq!(
        asked.into_inner(),
        [("splunk".to_owned(), T.to_owned(), "Old name".to_owned())]
    );
    assert_eq!(outcome(&folded), Outcome::Duplicate(json!("Old name")));
    assert_eq!(record.get("splunk", T), None);
    assert_eq!(record.duplicates["splunk"][T], [json!("Old name")]);
    // Its changes go with the binding; the list stays for the cleanup.
    assert!(record.changes.is_empty());
    record.validate().expect("valid");
}

#[test]
fn a_closed_change_leaves_the_list() {
    let mut record = bound(S1, "41", &[flagged(1, 2), change(2, 2)]);
    let folded = run(
        &mut record,
        &mut shard(),
        &[(1, Merged::Closed), (2, Merged::Open)],
        true,
        Some(2),
    );
    assert_eq!(outcome(&folded), Outcome::Kept);
    assert_eq!(folded.bindings[0].closed, [(Forge::GitHub, 1)]);
    assert_eq!(states(&record), [(2, false)]);
}

#[test]
fn a_binding_whose_changes_are_all_closed_stays_unmerged_for_retire() {
    for release in [true, false] {
        let mut record = bound(S1, "41", &[flagged(1, 2), change(2, 2)]);
        let mut shard = shard();
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::Closed), (2, Merged::Closed)],
            release,
            Some(2),
        );
        assert_eq!(outcome(&folded), Outcome::Abandoned);
        assert!(folded.bindings[0].closed.is_empty());
        assert_eq!(states(&record), [(1, false), (2, false)]);
        assert_eq!(record.get(S1, T), Some("41"));
        assert!(shard.platforms.is_empty());
    }
}

#[test]
fn each_binding_is_folded_by_its_own_tenant() {
    let mut record = bound(S1, "41", &[change(1, 2)]);
    record
        .bind(S1, "staging", &text("42"), change(1, 2))
        .expect("binds");
    let mut shard = shard();
    let folded = fold(
        &mut record,
        &mut shard,
        &|_| Merged::MergedIntoDefault,
        &|platform, tenant| platform == S1 && tenant == T,
        None,
        &|_, _, _| Some(true),
    )
    .expect("folds");
    let outcomes: Vec<(&str, &Outcome)> = folded
        .bindings
        .iter()
        .map(|b| (b.tenant.as_str(), &b.outcome))
        .collect();
    assert_eq!(
        outcomes,
        [(T, &Outcome::Moved), ("staging", &Outcome::Kept)]
    );
    assert_eq!(shard.get(S1, "staging"), None);
    assert_eq!(record.get(S1, "staging"), Some("42"));
    assert_eq!(record.get(S1, T), None);
    record.validate().expect("valid");
}

fn sysdig_binding(id: &str, name: &str) -> SysdigBinding {
    SysdigBinding::new(
        id,
        Recorded::new(name, [7]).replacing(Some(Replaced::new("3", "Old"))),
    )
}

#[test]
fn a_sysdig_binding_moves_and_displaces_as_an_object() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("20", "New"), change(1, 2))
        .expect("binds");
    let mut shard = shard();
    shard
        .set_sysdig(T, &sysdig_binding("10", "Former"))
        .expect("sets");
    let former = shard.sysdig[T].clone();
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Displaced(former.clone()));
    assert_eq!(shard.sysdig_binding(T), Some(sysdig_binding("20", "New")));
    assert_eq!(record.displaced[sysdig::PLATFORM][T], [former]);
}

/// Production took 43 back from `duplicates` and retired 42, which the
/// record still binds for another change (deployment-state 1.39). That
/// change's merge displaces nothing: the shard keeps 43, which leaves the
/// list, and 42 joins it, with the rule it says it replaces. A shard's rule the
/// record does not list is displaced as ever.
#[test]
fn a_sysdig_rule_production_took_back_is_not_displaced_by_a_stale_binding() {
    let of = |id: &str, replaces: Option<&str>| {
        let old = replaces.map(|id| Replaced::new(id, "Old"));
        SysdigBinding::new(id, Recorded::new("Rule", [7]).replacing(old))
    };
    let entry = |id: &str| json!({"id": id, "name": "Rule", "policies": [7]});
    for (replaces, listed, shards, displaced, duplicates) in [
        (None, "43", "43", None, vec![entry("42")]),
        (
            Some("41"),
            "43",
            "43",
            None,
            vec![
                json!({"id": "41", "name": "Old", "policies": []}),
                entry("42"),
            ],
        ),
        (None, "44", "42", Some("43"), vec![entry("44")]),
        (Some("41"), "44", "42", Some("43"), vec![entry("44")]),
    ] {
        let mut record = record();
        record
            .bind_sysdig(T, &of("42", replaces), change(1, 2))
            .expect("binds");
        record
            .set_duplicates(sysdig::PLATFORM, T, vec![entry(listed)])
            .expect("lists");
        let mut shard = shard();
        shard.set_sysdig(T, &of("43", None)).expect("sets");
        run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(shard.sysdig_binding(T).expect("bound").id, shards);
        let held = record.displaced.get(sysdig::PLATFORM);
        assert_eq!(
            held.map(|tenants| id_of(&tenants[T][0])),
            displaced,
            "{replaces:?} {listed}"
        );
        assert_eq!(record.duplicates[sysdig::PLATFORM][T], duplicates);
        assert_eq!(record.get(sysdig::PLATFORM, T), None);
    }
}

/// A merged change that bound the rule the shard binds already leaves the
/// policies it alone put the rule in known: the production run after the fold
/// takes the rule out of those its file does not name (#4781).
#[test]
fn a_confirmed_sysdig_binding_leaves_its_policies_known() {
    let of = |policies: &[i64]| SysdigBinding::new("42", Recorded::new("A", policies));
    let mut record = record();
    record.bind_sysdig(T, &of(&[7, 8]), change(1, 2)).unwrap();
    let mut shard = shard();
    shard.set_sysdig(T, &of(&[7])).unwrap();
    let answers = [(1, Merged::MergedIntoDefault)];
    run(&mut record, &mut shard, &answers, true, None);
    assert_eq!(shard.sysdig_binding(T), Some(of(&[7])));
    assert_eq!(record.get(sysdig::PLATFORM, T), None);
    let left = json!({"id": "42", "name": "A", "policies": [8]});
    assert_eq!(record.joined[sysdig::PLATFORM][T], [left]);
}

/// A rule the shard binds and the record lists as displaced, as a fold whose
/// shard did not save leaves it (or production, once it took the rule back):
/// a merged binding of the name production deploys still displaces it, and
/// any other is set aside, the shard's rule leaving the list.
#[test]
fn a_sysdig_rule_displaced_and_still_bound_is_displaced_again_or_released() {
    let of = |id: &str| SysdigBinding::new(id, Recorded::new(id, [7]));
    let entry = |id: &str| json!({"id": id, "name": id, "policies": [7]});
    for (production, shards, displaced, duplicates) in [
        ("43", "43", Some("42"), None),
        ("42", "42", None, Some("43")),
    ] {
        let mut record = record();
        record.bind_sysdig(T, &of("43"), change(1, 2)).unwrap();
        record
            .set_displaced(sysdig::PLATFORM, T, vec![entry("42")])
            .unwrap();
        let mut shard = shard();
        shard.set_sysdig(T, &of("42")).unwrap();
        fold(
            &mut record,
            &mut shard,
            &|_| Merged::MergedIntoDefault,
            &|_, _| true,
            None,
            &|_, _, copy| {
                Some(matches!(copy, ProductionCopy::SysdigRule { name, .. } if name == production))
            },
        )
        .unwrap();
        assert_eq!(shard.get(sysdig::PLATFORM, T), Some(shards));
        for (list, held) in [
            (&record.displaced, displaced),
            (&record.duplicates, duplicates),
        ] {
            let list = list.get(sysdig::PLATFORM).map(|tenants| &tenants[T]);
            assert_eq!(
                list,
                held.map(|id| vec![entry(id)]).as_ref(),
                "{production}"
            );
        }
    }
}

/// A pending replacement the record holds (a kept rename) reaches an empty
/// shard whole, for the production run to finish.
#[test]
fn a_sysdig_replacement_moves_into_an_empty_shard_with_its_replaces() {
    let binding = SysdigBinding::new(
        "43",
        Recorded::new("New", []).replacing(Some(Replaced::new("42", "Old").with_tuning(true))),
    );
    let mut record = record();
    record
        .bind_sysdig(T, &binding, change(1, 2))
        .expect("binds");
    let mut shard = shard();
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Moved);
    assert_eq!(shard.sysdig_binding(T), Some(binding));
    let object = &shard.sysdig[T];
    assert_eq!(object["replaces"], json!("42"));
    assert_eq!(object["replaces_name"], json!("Old"));
    assert_eq!(object["replaces_tuning"], json!(true));
}

/// #4644: a Sysdig binding the empty shard does not take stays whole in the
/// record, its `replaces` and `replaces_tuning` with it.
#[test]
fn a_sysdig_binding_of_a_rule_production_does_not_have_is_kept_whole() {
    let replaced = Replaced::new("42", "Old").with_tuning(true);
    let binding = SysdigBinding::new("43", Recorded::new("New", [7]).replacing(Some(replaced)));
    let mut record = record();
    record
        .bind_sysdig(T, &binding, change(1, 2))
        .expect("binds");
    let mut shard = shard();
    let folded = fold(
        &mut record,
        &mut shard,
        &|_| Merged::MergedIntoDefault,
        &|_, _| true,
        None,
        &|_, _, copy| Some(copy != ProductionCopy::Rule),
    )
    .expect("folds");
    assert_eq!(outcome(&folded), Outcome::Kept);
    assert_eq!(shard.sysdig_binding(T), None);
    assert_eq!(record.sysdig_binding(T), Some(binding));
    assert!(record.duplicates.is_empty() && record.displaced.is_empty());
    let changes = record.changes_of(sysdig::PLATFORM, T);
    assert!(changes.iter().all(|change| change.merged), "{changes:?}");
}

/// deployment-state 1.43: the shard's binding was still replacing 42 when a
/// merged one took its place with a `replaces` of its own. 42 is listed, in
/// the record saved before the shard too, unless something else names it.
#[test]
fn a_rule_the_former_binding_was_replacing_is_listed() {
    let replacing = |id: &str, name: &str, old: &str| {
        let recorded = Recorded::new(name, [7]).replacing(Some(Replaced::new(old, "Before")));
        SysdigBinding::new(id, recorded)
    };
    for (own, displaced, listed) in [
        ("44", false, true),
        ("44", true, false),
        ("42", false, false),
    ] {
        let mut record = record();
        record
            .bind_sysdig(T, &replacing(own, "Third", "43"), change(1, 2))
            .expect("binds");
        if displaced {
            let entry = json!({"id": "42", "name": "Before", "policies": []});
            record
                .set_displaced(sysdig::PLATFORM, T, vec![entry])
                .expect("lists");
        }
        let mut shard = shard();
        shard
            .set_sysdig(T, &replacing("43", "New", "42"))
            .expect("sets");
        let before = record.clone();
        let answers = [(1, Merged::MergedIntoDefault)];
        let folded = run(&mut record, &mut shard, &answers, true, None);
        assert_eq!(outcome(&folded), Outcome::Moved, "{own} {displaced}");
        assert_eq!(shard.get(sysdig::PLATFORM, T), Some(own));
        let list = |record: &DeploymentRecord| -> Vec<Value> {
            let tenants = record.duplicates.get(sysdig::PLATFORM);
            tenants.and_then(|t| t.get(T)).cloned().unwrap_or_default()
        };
        let entry = json!({"id": "42", "name": "Before", "policies": []});
        let expected = if listed { vec![entry] } else { Vec::new() };
        assert_eq!(list(&record), expected, "{own} {displaced}");
        let staged = with_displaced(&before, &folded).expect("stages");
        assert_eq!(staged.is_some(), listed, "{own} {displaced}");
        if let Some(staged) = staged {
            assert_eq!(list(&staged), expected);
            assert_eq!(staged.get(sysdig::PLATFORM, T), Some(own));
        }
    }
}

#[test]
fn a_sysdig_duplicate_is_the_records_object() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("20", "New"), change(1, 2))
        .expect("binds");
    let own = record.sysdig[T].clone();
    let mut shard = shard();
    shard
        .set_sysdig(T, &SysdigBinding::new("10", Recorded::new("Former", [7])))
        .expect("sets");
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::Unknown)],
        true,
        Some(2),
    );
    // Listed to be deleted only: the replacement it was making is dropped
    // from the entry (deployment-state 1.25).
    let mut listed = own.clone();
    for key in ["replaces", "replaces_name"] {
        assert!(
            listed.as_object_mut().unwrap().remove(key).is_some(),
            "{key}"
        );
    }
    assert_eq!(outcome(&folded), Outcome::Duplicate(listed.clone()));
    // The rule it replaced is not the shard's, so nothing else names it: it
    // is listed too (deployment-state 1.39).
    let replaced = serde_json::json!({"id": "3", "name": "Old", "policies": []});
    assert_eq!(
        record.duplicates[sysdig::PLATFORM][T],
        [listed, replaced.clone()]
    );
    assert!(record.sysdig.is_empty());
    record.validate().expect("valid");
}

/// The rule a binding the fold sets aside, or finds in the shard, replaced is
/// listed once, and only while nothing else names it: not when the shard's
/// own binding is replacing it (production retires it), nor when `displaced`
/// or `duplicates` lists it (deployment-state 1.39).
#[test]
fn a_rule_a_sysdig_duplicate_replaced_is_named_once() {
    let listed = serde_json::json!({"id": "3", "name": "As listed", "policies": [9]});
    let other = serde_json::json!({"id": "4", "name": "Another", "policies": []});
    let shards = |id: &str, replaces: &str| {
        SysdigBinding::new(
            id,
            Recorded::new("Former", [7]).replacing(Some(Replaced::new(replaces, "Old"))),
        )
    };
    let cases = [
        ("3", vec![], vec![], vec!["20"]),
        ("4", vec![], vec![], vec!["20", "3"]),
        ("4", vec![listed.clone()], vec![], vec!["20"]),
        ("4", vec![other.clone()], vec![], vec!["20", "3"]),
        ("4", vec![], vec![listed.clone()], vec!["20", "3"]),
    ];
    // Set aside beside the shard's rule, or the rule the shard binds.
    let cases = cases
        .into_iter()
        .flat_map(|case| [("10", case.clone()), ("20", case)]);
    for (bound, (shard_replaces, displaced, duplicates, expected)) in cases {
        let case = format!("{bound} {shard_replaces} {displaced:?} {duplicates:?}");
        let mut record = record();
        record
            .bind_sysdig(T, &sysdig_binding("20", "New"), change(1, 2))
            .expect("binds");
        record
            .set_displaced(sysdig::PLATFORM, T, displaced.clone())
            .expect("sets");
        record
            .set_duplicates(sysdig::PLATFORM, T, duplicates.clone())
            .expect("sets");
        let mut shard = shard();
        shard
            .set_sysdig(T, &shards(bound, shard_replaces))
            .expect("sets");
        run(
            &mut record,
            &mut shard,
            &[(1, Merged::Unknown)],
            true,
            Some(2),
        );
        let list = record
            .duplicates
            .get(sysdig::PLATFORM)
            .map_or(&[][..], |tenants| tenants[T].as_slice());
        let ids: Vec<&str> = list
            .iter()
            .map(|entry| entry["id"].as_str().unwrap())
            .collect();
        // The shard's own rule is never listed.
        let expected: Vec<&str> = expected.into_iter().filter(|id| *id != bound).collect();
        assert_eq!(ids, expected, "{case}");
        if !duplicates.is_empty() {
            assert!(list.contains(&listed), "{case}: the entry stays as it was");
        }
        record.validate().expect("valid");
    }
}

/// A Sysdig binding that replaces the very rule the shard binds (row 3c:
/// {20, replaces 10} over 10) is production's replacement once the forge
/// says it merged: the shard takes it, `replaces` and all, and 10 is not
/// displaced, so the cleanup never deletes what production retires. The rule
/// that 10 was itself replacing, 3, is listed: nothing names it any more.
#[test]
fn a_merged_sysdig_replacement_of_the_shards_rule_moves_with_nothing_displaced() {
    for tuning in [false, true] {
        let replacing = SysdigBinding::new(
            "20",
            Recorded::new("New", [7])
                .replacing(Some(Replaced::new("10", "Former").with_tuning(tuning))),
        );
        let mut record = record();
        record
            .bind_sysdig(T, &replacing, change(1, 2))
            .expect("binds");
        let own = record.sysdig[T].clone();
        let mut shard = shard();
        shard
            .set_sysdig(T, &sysdig_binding("10", "Former"))
            .expect("sets");
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(outcome(&folded), Outcome::Moved, "{tuning}");
        assert_eq!(shard.sysdig_binding(T), Some(replacing));
        assert!(record.displaced.is_empty(), "{tuning}");
        let listed = &record.duplicates[sysdig::PLATFORM][T];
        assert_eq!(listed.iter().map(id_of).collect::<Vec<_>>(), ["3"]);
        assert!(record.sysdig.is_empty(), "{tuning}");
        // Without the forge (the version fallback), production's rule is
        // never acted on: the shard keeps 10, and 20 is only listed to be
        // deleted, without the replacement.
        let mut record = record_with_sysdig(&own);
        let mut shard = shard_with("10");
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::Unknown)],
            true,
            Some(2),
        );
        let mut listed = own.clone();
        let object = listed.as_object_mut().unwrap();
        object.remove("replaces");
        object.remove("replaces_name");
        object.remove("replaces_tuning");
        assert_eq!(
            outcome(&folded),
            Outcome::Duplicate(listed.clone()),
            "{tuning}"
        );
        assert_eq!(record.duplicates[sysdig::PLATFORM][T], [listed]);
        assert_eq!(
            shard.sysdig_binding(T),
            Some(sysdig_binding("10", "Former"))
        );
        assert!(record.displaced.is_empty());
        record.validate().expect("valid");
    }
}

/// A record whose Sysdig binding on `T` is *object*, for change 1 at
/// version 2.
fn record_with_sysdig(object: &serde_json::Value) -> DeploymentRecord {
    let binding = sysdig::read(object).expect("a binding");
    let mut record = record();
    record
        .bind_sysdig(T, &SysdigBinding::new(binding.0, binding.1), change(1, 2))
        .expect("binds");
    record
}

/// A shard binding `T` to the Sysdig rule *id*, `Former`.
fn shard_with(id: &str) -> Shard {
    let mut shard = shard();
    shard
        .set_sysdig(T, &sysdig_binding(id, "Former"))
        .expect("sets");
    shard
}

#[test]
fn a_fold_that_fails_changes_neither_side() {
    // The second binding cannot be written over: the shard's Sysdig id has no
    // object to displace.
    let mut record = bound(S1, "41", &[change(1, 2)]);
    record
        .bind_sysdig(T, &sysdig_binding("20", "New"), change(1, 2))
        .expect("binds");
    let mut shard = holding(sysdig::PLATFORM, "10");
    let (record_before, shard_before) = (record.clone(), shard.clone());
    let error = fold(
        &mut record,
        &mut shard,
        &|_| Merged::MergedIntoDefault,
        &|_, _| true,
        None,
        &|_, _, _| Some(true),
    )
    .expect_err("refused");
    assert_eq!(error.code, "deployment_state_shape");
    assert_eq!(record, record_before);
    assert_eq!(shard, shard_before);
}

#[test]
fn another_rules_shard_and_an_invalid_record_are_refused() {
    let fold_with = |record: &mut DeploymentRecord, shard: &mut Shard| {
        fold(
            record,
            shard,
            &|_| Merged::Open,
            &|_, _| true,
            None,
            &|_, _, _| Some(true),
        )
        .expect_err("refused")
        .code
    };
    let mut other = shard();
    other.object_uuid = OTHER.to_owned();
    assert_eq!(
        fold_with(&mut bound(S1, "41", &[change(1, 2)]), &mut other),
        "deployment_state_uuid_mismatch"
    );
    let mut invalid = bound(S1, "41", &[change(1, 2)]);
    invalid.changes.clear();
    assert_eq!(
        fold_with(&mut invalid, &mut shard()),
        "deployment_state_shape"
    );
}

/// `--change-states` names each change by forge and number; a change it
/// does not name, or names on another forge, is unknown.
#[test]
fn the_change_states_file_answers_each_named_change_and_no_other() {
    let states = ChangeStates::parse(
        r#"{"github": {"41": "merged", "7": "closed", "8": "open"}, "gitlab": {"41": "open"}}"#,
    )
    .unwrap();
    let on = |forge, number| Change {
        forge,
        ..change(number, 1)
    };
    assert_eq!(
        states.ask(&on(Forge::GitHub, 41)),
        Merged::MergedIntoDefault
    );
    assert_eq!(states.ask(&on(Forge::GitHub, 7)), Merged::Closed);
    assert_eq!(states.ask(&on(Forge::GitHub, 8)), Merged::Open);
    assert_eq!(states.ask(&on(Forge::GitLab, 41)), Merged::Open);
    assert_eq!(states.ask(&on(Forge::GitHub, 9)), Merged::Unknown);
    assert_eq!(states.ask(&on(Forge::Azure, 41)), Merged::Unknown);
    assert_eq!(ChangeStates::parse("{}").unwrap(), ChangeStates::default());
}

/// Anything but the documented shape fails, naming what is wrong.
#[test]
fn the_change_states_file_refuses_every_other_shape() {
    for (text, says) in [
        ("not json", "it is not JSON"),
        ("[]", "not a JSON object of forges"),
        (r#"{"bitbucket": {}}"#, "`bitbucket` is not a forge"),
        (r#"{"GitHub": {}}"#, "`GitHub` is not a forge"),
        (r#"{"github": []}"#, "`github` is not an object"),
        (
            r#"{"github": {"0": "open"}}"#,
            "`github.0` is not a change number",
        ),
        (
            r#"{"github": {"07": "open"}}"#,
            "`github.07` is not a change number",
        ),
        (
            r#"{"github": {"+7": "open"}}"#,
            "`github.+7` is not a change number",
        ),
        (
            r#"{"github": {"x": "open"}}"#,
            "`github.x` is not a change number",
        ),
        (r#"{"github": {"7": "MERGED"}}"#, "`github.7` is \"MERGED\""),
        (
            r#"{"github": {"7": "completed"}}"#,
            "`github.7` is \"completed\"",
        ),
        (r#"{"github": {"7": true}}"#, "`github.7` is true"),
        (r#"{"github": {"7": null}}"#, "`github.7` is null"),
        // A key written twice is refused, not read as its last value.
        (
            r#"{"github": {"7": "open", "7": "merged"}}"#,
            "the key `7` is written twice",
        ),
        (
            r#"{"github": {"7": "open"}, "github": {"8": "merged"}}"#,
            "the key `github` is written twice",
        ),
    ] {
        let error = ChangeStates::parse(text).unwrap_err();
        assert!(error.contains(says), "{text}: {error}");
    }
}

/// A displaced Sysdig binding whose id `displaced` already holds keeps the
/// entry there, though its object differs: the first one recorded is kept,
/// and takes only the rule the binding replaces.
#[test]
fn a_displaced_id_already_listed_keeps_its_first_entry() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("20", "New"), change(1, 2))
        .expect("binds");
    let earlier = json!({"id": "10", "name": "Earlier", "policies": []});
    record
        .set_displaced(sysdig::PLATFORM, T, vec![earlier.clone()])
        .expect("sets");
    let mut shard = shard();
    shard
        .set_sysdig(T, &sysdig_binding("10", "Former"))
        .expect("sets");
    let former = shard.sysdig[T].clone();
    assert_ne!(former, earlier);
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Displaced(former));
    let mut kept = earlier;
    kept["replaces"] = json!("3");
    kept["replaces_name"] = json!("Old");
    assert_eq!(record.displaced[sysdig::PLATFORM][T], [kept]);
}

/// `displaced` lists the shard's rule 10 without the rule the shard says it
/// replaces: the fold displaces 10 and keeps 20 named, in the entry, or under
/// `duplicates` when the entry replaces another rule (#4753).
#[test]
fn a_displaced_id_already_listed_takes_the_rule_the_shards_binding_replaces() {
    use crate::state::sysdig::Replaced;
    let renaming = |id: &str, old: &str| {
        let mut binding = sysdig_binding(id, "Former");
        binding.recorded.replaces = Some(Replaced::new(old, "Oldest"));
        binding
    };
    let mut on_20 = shard();
    on_20.set_sysdig(T, &renaming("10", "20")).expect("sets");
    let mut on_30 = shard();
    on_30.set_sysdig(T, &renaming("10", "30")).expect("sets");
    let bare = json!({"id": "10", "name": "Former", "policies": []});
    let old = json!({"id": "20", "name": "Oldest", "policies": []});
    for (listed, unfinished) in [(bare, None), (on_30.sysdig[T].clone(), Some(old.clone()))] {
        let mut record = record();
        record
            .bind_sysdig(T, &sysdig_binding("40", "New"), change(1, 2))
            .expect("binds");
        record
            .set_displaced(sysdig::PLATFORM, T, vec![listed.clone()])
            .expect("sets");
        let before = record.clone();
        let mut shard = on_20.clone();
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(shard.get(sysdig::PLATFORM, T), Some("40"));
        assert_eq!(folded.bindings[0].unfinished, unfinished);
        // What is saved before the shard names 20 as well.
        let staged = with_displaced(&before, &folded)
            .expect("stages")
            .expect("changed");
        for record in [&record, &staged] {
            let entry = &record.displaced[sysdig::PLATFORM][T][0];
            if unfinished.is_some() {
                assert_eq!(*entry, listed);
                assert_eq!(
                    record.duplicates[sysdig::PLATFORM][T],
                    std::slice::from_ref(&old)
                );
            } else {
                assert_eq!(
                    (&entry["id"], &entry["replaces"]),
                    (&json!("10"), &json!("20"))
                );
                assert_eq!(entry["replaces_name"], json!("Oldest"));
                assert!(record.duplicates.is_empty(), "{:?}", record.duplicates);
            }
        }
    }
}

/// An entry the fold takes out, because the shard binds its id now, leaves
/// the rule it was replacing under `duplicates` (#4753).
#[test]
fn the_rule_a_released_entry_was_replacing_is_listed() {
    for displaced in [true, false] {
        let mut record = record();
        record
            .bind_sysdig(T, &sysdig_binding("10", "New"), change(1, 2))
            .expect("binds");
        let entry = json!({
            "id": "10", "name": "New", "policies": [],
            "replaces": "20", "replaces_name": "Oldest"
        });
        if displaced {
            record
                .set_displaced(sysdig::PLATFORM, T, vec![entry])
                .expect("sets");
        } else {
            record
                .set_duplicates(sysdig::PLATFORM, T, vec![entry])
                .expect("sets");
        }
        let mut shard = shard();
        run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(shard.get(sysdig::PLATFORM, T), Some("10"));
        assert!(record.displaced.is_empty(), "{:?}", record.displaced);
        assert_eq!(
            record.duplicates[sysdig::PLATFORM][T],
            [json!({"id": "20", "name": "Oldest", "policies": []})]
        );
    }
}

/// The id the fold binds in the shard leaves the record's `displaced` and
/// `duplicates` on its tenant, whether it fills a slot, confirms one or
/// displaces another: the staging cleanup would delete it. Other ids, and
/// other tenants' lists, stay.
#[test]
fn the_id_the_fold_binds_leaves_displaced_and_duplicates() {
    for (mut shard, expected) in [
        (shard(), Outcome::Moved),
        (holding(S1, "41"), Outcome::Confirmed),
        (holding(S1, "7"), Outcome::Displaced(json!("7"))),
    ] {
        let mut record = bound(S1, "41", &[change(1, 2)]);
        record
            .set_displaced(S1, T, vec![json!("41"), json!("5")])
            .expect("sets");
        record
            .set_duplicates(S1, T, vec![json!("41")])
            .expect("sets");
        record
            .set_displaced(S1, "other", vec![json!("41")])
            .expect("sets");
        let folded = run(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            true,
            None,
        );
        assert_eq!(outcome(&folded), expected);
        assert_eq!(shard.get(S1, T), Some("41"));
        let displaced: Vec<&str> = record.displaced[S1][T]
            .iter()
            .filter_map(Value::as_str)
            .collect();
        let mut kept = vec!["5"];
        if expected == Outcome::Displaced(json!("7")) {
            kept.push("7");
        }
        assert_eq!(displaced, kept, "{expected:?}");
        assert!(!record.duplicates.contains_key(S1), "{expected:?}");
        assert_eq!(record.displaced[S1]["other"], [json!("41")]);
    }
    // A duplicate is the record's own id: it is listed, not released.
    let mut record = bound(S1, "41", &[change(1, 2)]);
    let folded = run(
        &mut record,
        &mut holding(S1, "7"),
        &[(1, Merged::Unknown)],
        true,
        Some(2),
    );
    assert_eq!(outcome(&folded), Outcome::Duplicate(json!("41")));
    assert_eq!(record.duplicates[S1][T], [json!("41")]);
}

/// Folding the result again changes nothing: what moved is gone from the
/// record, and what stayed stays.
#[test]
fn folding_twice_is_folding_once() {
    let mut record = bound(S1, "41", &[change(1, 2), change(2, 3)]);
    record
        .bind(S1, "staging", &text("42"), change(1, 2))
        .expect("binds");
    let mut shard = holding(S1, "7");
    let answers = |change: &Change| match change.number {
        1 => Merged::MergedIntoDefault,
        _ => Merged::Open,
    };
    let release = |platform: &str, tenant: &str| platform == S1 && tenant == T;
    fold(
        &mut record,
        &mut shard,
        &answers,
        &release,
        None,
        &|_, _, _| Some(true),
    )
    .expect("folds");
    let (once, once_shard) = (record.clone(), shard.clone());
    let again = fold(
        &mut record,
        &mut shard,
        &answers,
        &release,
        None,
        &|_, _, _| Some(true),
    )
    .expect("folds");
    assert_eq!(record, once);
    assert_eq!(shard, once_shard);
    assert!(
        again
            .bindings
            .iter()
            .all(|binding| binding.outcome == Outcome::Kept),
        "{again:?}"
    );
}

/// A record left holding only `displaced` is saved, read back and rendered
/// as it was.
#[test]
fn a_displaced_only_record_round_trips() {
    let fs = MemoryFs::new();
    let mut record = DeploymentRecord::load(&fs, Path::new("/ws"), UUID).expect("empty");
    record
        .bind(S1, T, &text("41"), change(1, 2))
        .expect("binds");
    let mut shard = holding(S1, "7");
    run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert!(record.platforms.is_empty() && record.changes.is_empty());
    assert!(!record.is_empty());
    let text = record.render().expect("renders");
    record.save(&fs).expect("saves");
    let read = DeploymentRecord::load(&fs, Path::new("/ws"), UUID).expect("reads");
    assert_eq!(read.displaced, record.displaced);
    assert_eq!(read.render().expect("renders"), text);
}

/// On a `RELEASE` tenant, a binding with one merged and one closed change
/// moves: the closed change is reported, and nothing is left behind.
#[test]
fn a_merged_and_a_closed_change_move_the_binding() {
    let mut record = bound(S1, "41", &[change(1, 2), change(2, 3)]);
    let mut shard = shard();
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault), (2, Merged::Closed)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Moved);
    assert_eq!(folded.bindings[0].closed, [(Forge::GitHub, 2)]);
    assert_eq!(shard.get(S1, T), Some("41"));
    assert!(record.is_empty());
}

/// The specification's change-states fixtures (deployment-state 1.25): each
/// valid file is read, each invalid one refused.
#[test]
fn the_specifications_change_states_fixtures_read_as_specified() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../testdata/conformance/specifications-change-states");
    for (folder, valid) in [("valid", true), ("invalid", false)] {
        let mut seen = 0;
        for entry in std::fs::read_dir(root.join(folder)).expect("the fixtures") {
            let path = entry.expect("an entry").path();
            let text = std::fs::read_to_string(&path).expect("UTF-8");
            let read = ChangeStates::parse(&text);
            assert_eq!(read.is_ok(), valid, "{}: {read:?}", path.display());
            seen += 1;
        }
        assert!(seen >= 2, "{folder}: {seen}");
    }
    let all = std::fs::read_to_string(root.join("valid/all-forges.json")).expect("the fixture");
    let states = ChangeStates::parse(&all).expect("valid");
    let on = |forge, number| {
        states.ask(&Change {
            forge,
            ..change(number, 1)
        })
    };
    assert_eq!(on(Forge::Azure, 12), Merged::Closed);
    assert_eq!(on(Forge::Azure, 13), Merged::MergedIntoDefault);
    assert_eq!(on(Forge::GitHub, 57), Merged::Open);
    assert_eq!(on(Forge::GitLab, 9), Merged::MergedIntoDefault);
}

/// HarfangLab keeps an id for a YARA file alone (deployment-state 1.24): a binding that is the
/// rule's own uuid is a Sigma rule's derived address, folded as one (here, production does not
/// derive it, so it moves to `duplicates` and the shard stays empty), and any other id is the
/// tenant's, which moves to the shard.
#[test]
fn a_harfanglab_binding_equal_to_the_uuid_folds_as_derived_and_another_as_stored() {
    let mut record = bound("harfanglab", UUID, &[change(1, 2)]);
    let mut shard = shard();
    let folded = run_deriving(
        &mut record,
        &mut shard,
        &[(1, Merged::Unknown)],
        (true, Some(2)),
        &|_, _, _| false,
    );
    assert_eq!(outcome(&folded), Outcome::Duplicate(json!(UUID)));
    assert_eq!(shard.get("harfanglab", T), None);
    assert_eq!(record.duplicates["harfanglab"][T], [json!(UUID)]);

    let mut record = bound("harfanglab", "yara-7", &[change(1, 2)]);
    let mut shard = self::shard();
    let folded = run_deriving(
        &mut record,
        &mut shard,
        &[(1, Merged::Unknown)],
        (true, Some(2)),
        &|_, _, _| false,
    );
    assert_eq!(outcome(&folded), Outcome::Moved);
    assert_eq!(shard.get("harfanglab", T), Some("yara-7"));
    assert_eq!(record.get("harfanglab", T), None);
}

/// A HarfangLab YARA file's id is stored like any state-backed platform's
/// (deployment-state, "On merge (fold)", 2): a merge the forge confirms
/// replaces the shard's other id, which goes to `displaced`. The id is shaped
/// like a uuid but is not the rule's: only the rule's own uuid is a derived
/// address.
#[test]
fn a_confirmed_merge_displaces_the_shards_harfanglab_yara_id() {
    let mut record = bound("harfanglab", OTHER, &[change(1, 2)]);
    let mut shard = holding("harfanglab", "yara-7");
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::MergedIntoDefault)],
        true,
        None,
    );
    assert_eq!(outcome(&folded), Outcome::Displaced(json!("yara-7")));
    assert_eq!(shard.get("harfanglab", T), Some(OTHER));
    assert_eq!(record.displaced["harfanglab"][T], [json!("yara-7")]);
    assert!(record.duplicates.is_empty() && record.platforms.is_empty());
}

/// Without the forge, a merged YARA binding never displaces the shard's: the
/// shard keeps its id and the record's goes to `duplicates`.
#[test]
fn a_fallback_merge_never_displaces_the_shards_harfanglab_yara_id() {
    let mut record = bound("harfanglab", "yara-8", &[change(1, 2)]);
    let mut shard = holding("harfanglab", "yara-7");
    let folded = run(
        &mut record,
        &mut shard,
        &[(1, Merged::Unknown)],
        true,
        Some(2),
    );
    assert_eq!(outcome(&folded), Outcome::Duplicate(json!("yara-8")));
    assert_eq!(shard.get("harfanglab", T), Some("yara-7"));
    assert_eq!(record.duplicates["harfanglab"][T], [json!("yara-8")]);
    assert!(record.displaced.is_empty() && record.platforms.is_empty());
}

/// A HarfangLab binding equal to the rule's uuid is a derived address even
/// where the shard holds a YARA file's id: a confirmed merge neither writes it
/// to the shard nor displaces that id. Production deploys the address, so the
/// binding is dropped; it does not, so the address is listed as a duplicate.
#[test]
fn a_harfanglab_binding_equal_to_the_uuid_never_replaces_the_shards_yara_id() {
    for (derives, expected) in [
        (true, Outcome::Dropped),
        (false, Outcome::Duplicate(json!(UUID))),
    ] {
        let mut record = bound("harfanglab", UUID, &[change(1, 2)]);
        let mut shard = holding("harfanglab", "yara-7");
        let folded = run_deriving(
            &mut record,
            &mut shard,
            &[(1, Merged::MergedIntoDefault)],
            (true, None),
            &|_, _, _| derives,
        );
        assert_eq!(outcome(&folded), expected);
        assert_eq!(shard.get("harfanglab", T), Some("yara-7"), "{expected:?}");
        assert!(record.displaced.is_empty(), "{expected:?}");
        assert!(record.platforms.is_empty(), "{expected:?}");
        assert_eq!(record.duplicates.is_empty(), derives, "{expected:?}");
        if !derives {
            assert_eq!(record.duplicates["harfanglab"][T], [json!(UUID)]);
        }
    }
}

/// #4590 (deployment-state 1.42): a merged Sysdig binding takes the shard's
/// place only when production deploys the rule under its name and as its
/// kind. A change that took its rename back leaves the shard as it is, and
/// its copy to the cleanup, whether that copy replaces the shard's rule or an
/// older one.
#[test]
fn a_merged_sysdig_binding_production_does_not_deploy_leaves_the_shard() {
    let production = |name: &'static str, tunes: bool| {
        move |platform: &str, tenant: &str, copy: ProductionCopy<'_>| {
            assert_eq!((platform, tenant), (sysdig::PLATFORM, T));
            Some(
                copy == ProductionCopy::SysdigRule {
                    name,
                    tuning: tunes,
                },
            )
        }
    };
    for (old, name, tunes, moves) in [
        ("10", "New", false, true),
        ("10", "Former", false, false),
        // The same name as the other kind is another rule.
        ("10", "New", true, false),
        ("9", "New", false, true),
        ("9", "Former", false, false),
    ] {
        let case = format!("{old} {name} {tunes}");
        let binding = SysdigBinding::new(
            "20",
            Recorded::new("New", [7]).replacing(Some(Replaced::new(old, "Older"))),
        );
        let former = sysdig_binding("10", "Former");
        let mut record = record();
        record
            .bind_sysdig(T, &binding, change(1, 2))
            .expect("binds");
        let mut shard = shard();
        shard.set_sysdig(T, &former).expect("sets");
        let folded = fold(
            &mut record,
            &mut shard,
            &|_| Merged::MergedIntoDefault,
            &|_, _| true,
            None,
            &production(name, tunes),
        )
        .expect("folds");
        record.validate().expect("a valid record");
        let bound = shard.sysdig_binding(T).expect("bound");
        let listed: Vec<&str> = record
            .duplicates
            .get(sysdig::PLATFORM)
            .map(|tenants| tenants[T].iter().map(id_of).collect())
            .unwrap_or_default();
        if moves {
            assert_eq!(bound, binding, "{case}");
            // The rule the former binding was replacing: listed, unless that
            // binding went to `displaced` with it.
            let expected: &[&str] = if old == "10" { &["3"] } else { &[] };
            assert_eq!(listed, expected, "{case}");
        } else {
            assert_eq!(bound, former, "{case}");
            assert!(
                matches!(outcome(&folded), Outcome::Duplicate(_)),
                "{case}: {folded:?}"
            );
            // The rule the copy was replacing is listed too, but for the
            // shard's own.
            let expected: &[&str] = if old == "9" { &["20", "9"] } else { &["20"] };
            assert_eq!(listed, expected, "{case}");
            assert!(record.displaced.is_empty(), "{case}");
        }
        assert_eq!(record.get(sysdig::PLATFORM, T), None, "{case}");
    }
}

/// #4590 (deployment-state 1.42): a merged Sysdig binding production does not
/// deploy stays with a change that has not merged, which alone still holds
/// it; one production deploys moves whoever else holds it.
#[test]
fn a_dropped_sysdig_rename_stays_with_the_changes_that_did_not_merge() {
    for (productions, confirmed, back) in [
        (false, true, false),
        (false, false, false),
        // Production took the shard's rule back: still the open change's.
        (false, true, true),
        (true, true, false),
    ] {
        let case = format!("{productions} {confirmed} {back}");
        let binding = SysdigBinding::new(
            "20",
            Recorded::new("New", [7]).replacing(Some(Replaced::new("10", "Former"))),
        );
        let former = sysdig_binding("10", "Former");
        let mut record = record();
        for number in [1, 2] {
            record
                .bind_sysdig(T, &binding, change(number, number))
                .expect("binds");
        }
        let mut shard = shard();
        shard.set_sysdig(T, &former).expect("sets");
        let listed = if back {
            vec![json!({"id": "10", "name": "Former", "policies": []})]
        } else {
            vec![]
        };
        if back {
            record
                .set_duplicates(sysdig::PLATFORM, T, listed.clone())
                .expect("lists");
        }
        let folded = fold(
            &mut record,
            &mut shard,
            &|change| match (change.number, confirmed) {
                (1, true) => Merged::MergedIntoDefault,
                (1, false) => Merged::Unknown,
                _ => Merged::Open,
            },
            &|_, _| true,
            Some(1),
            &|_, _, _| Some(productions),
        )
        .expect("folds");
        record.validate().expect("a valid record");
        let bound = shard.sysdig_binding(T).expect("bound");
        if productions {
            assert_eq!(bound, binding, "{case}");
            assert_eq!(record.get(sysdig::PLATFORM, T), None, "{case}");
        } else {
            assert_eq!(bound, former, "{case}");
            assert!(
                matches!(outcome(&folded), Outcome::Kept),
                "{case}: {folded:?}"
            );
            assert_eq!(record.get(sysdig::PLATFORM, T), Some("20"), "{case}");
            assert_eq!(
                record.changes[sysdig::PLATFORM][T],
                [change(2, 2)],
                "{case}"
            );
            let duplicates = record.duplicates.get(sysdig::PLATFORM);
            let duplicates = duplicates.map_or(&[][..], |tenants| &tenants[T]);
            assert_eq!(duplicates, listed, "{case}");
        }
    }
}

/// #4614 (deployment-state 1.44): when production's rule cannot be read, a
/// merged Sysdig binding keeps every change on its list, whoever else holds
/// it, and the shard its rule. The next fold that reads it decides.
#[test]
fn a_sysdig_binding_stays_whole_while_productions_rule_cannot_be_read() {
    for numbers in [&[1][..], &[1, 2]] {
        let binding = SysdigBinding::new(
            "20",
            Recorded::new("New", [7]).replacing(Some(Replaced::new("10", "Former"))),
        );
        let former = sysdig_binding("10", "Former");
        let mut record = record();
        for number in numbers {
            record
                .bind_sysdig(T, &binding, change(*number, *number))
                .expect("binds");
        }
        let mut shard = shard();
        shard.set_sysdig(T, &former).expect("sets");
        let mut folds = |answer: Option<bool>| {
            let folded = fold(
                &mut record,
                &mut shard,
                &|change| match change.number {
                    1 => Merged::MergedIntoDefault,
                    _ => Merged::Open,
                },
                &|_, _| true,
                None,
                &|_, _, _| answer,
            )
            .expect("folds");
            record.validate().expect("a valid record");
            (
                outcome(&folded).clone(),
                record.changes_of(sysdig::PLATFORM, T).to_vec(),
                record.duplicates.is_empty(),
                shard.sysdig_binding(T).expect("bound"),
            )
        };
        let (kept, list, unlisted, bound) = folds(None);
        assert_eq!(kept, Outcome::Kept, "{numbers:?}");
        let held: Vec<u64> = list.iter().map(|change| change.number).collect();
        assert_eq!(held, numbers);
        // Marked merged, 1 would never be asked of the forge again.
        assert!(list.iter().all(|change| !change.merged), "{list:?}");
        assert!(unlisted, "{numbers:?}");
        assert_eq!(bound, former);
        let (moved, list, _, bound) = folds(Some(true));
        assert_eq!(moved, Outcome::Moved, "{numbers:?}");
        assert!(list.is_empty(), "{numbers:?}");
        assert_eq!(bound, binding);
    }
}

/// #4644 (deployment-state 1.47): a merged binding fills an empty shard slot
/// only when production has the rule for the tenant. Without it (its change
/// took the rule back before the merge, or merged after the commit this push
/// deploys) the binding stays with all its changes, and a later push that has
/// the rule moves it. So does one whose rule cannot be read.
#[test]
fn a_merged_binding_of_a_rule_production_does_not_have_stays_out_of_the_shard() {
    let merged = (1, Merged::MergedIntoDefault);
    let fold_with = |record: &mut DeploymentRecord, shard: &mut Shard, has: Option<bool>| {
        let folded = fold(
            record,
            shard,
            &|change| {
                if change.number == merged.0 {
                    merged.1
                } else {
                    Merged::Open
                }
            },
            &|_, _| true,
            None,
            &|platform, tenant, copy| {
                assert_eq!((platform, tenant), (S1, T));
                assert_eq!(copy, ProductionCopy::Rule);
                has
            },
        )
        .expect("folds");
        record.validate().expect("a valid record");
        outcome(&folded)
    };
    for has in [Some(false), None] {
        let (mut record, mut empty) = (bound(S1, "41", &[change(1, 2)]), shard());
        assert_eq!(fold_with(&mut record, &mut empty, has), Outcome::Kept);
        assert_eq!(empty.get(S1, T), None, "{has:?}");
        assert_eq!(record.get(S1, T), Some("41"), "{has:?}");
        assert_eq!(states(&record), [(1, true)], "{has:?}");
        assert!(record.duplicates.is_empty(), "{has:?}");
        let moved = fold_with(&mut record, &mut empty, Some(true));
        assert_eq!(moved, Outcome::Moved, "{has:?}");
        assert_eq!(empty.get(S1, T), Some("41"), "{has:?}");
        assert!(record.is_empty(), "{has:?}");
    }
    let mut empty = shard();
    // Another open change deploys the rule still.
    let mut record = bound(S1, "41", &[change(1, 2), change(2, 3)]);
    assert_eq!(
        fold_with(&mut record, &mut empty, Some(false)),
        Outcome::Kept
    );
    assert_eq!(empty.get(S1, T), None);
    assert_eq!(record.get(S1, T), Some("41"));
    assert_eq!(states(&record), [(1, true), (2, false)]);
    assert!(record.duplicates.is_empty());
}

/// A state that is a number is refused as the number it is, negative and
/// fraction too.
#[test]
fn a_change_state_that_is_a_number_is_refused_as_written() {
    for state in ["-1", "1.5"] {
        let error = ChangeStates::parse(&format!(r#"{{"github": {{"7": {state}}}}}"#)).unwrap_err();
        assert_eq!(
            error,
            format!("`github.7` is {state}, not `merged`, `open` or `closed`")
        );
    }
}

/// The reader of unique keys says what it takes when handed what no JSON holds.
#[test]
fn a_value_no_json_holds_is_refused_by_what_is_expected() {
    use serde::Deserialize as _;
    use serde::de::value::{BytesDeserializer, Error};
    let refused = Unique::deserialize(BytesDeserializer::<Error>::new(b"7"))
        .err()
        .expect("refused");
    assert_eq!(
        refused.to_string(),
        "invalid type: byte array, expected a JSON value"
    );
}
