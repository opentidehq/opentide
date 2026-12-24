//! Retire: each rule of deployment-state "Closed without merging", its
//! ownership check and its `RELEASE`-tenant guard.

use std::path::Path;

use serde_json::json;

use super::*;
use crate::MemoryFs;
use crate::state::inflight::Forge;
use crate::state::shard::ExternalId;
use crate::state::sysdig::{Recorded, Replaced, SysdigBinding};

const UUID: &str = "00000000-0000-4000-8003-000000000041";
const S1: &str = "sentinel_one";
const T: &str = "lab";

fn record() -> DeploymentRecord {
    DeploymentRecord::load(&MemoryFs::new(), Path::new("/ws"), UUID).expect("an empty record")
}

fn shard() -> Shard {
    Shard::load(&MemoryFs::new(), Path::new("/ws"), UUID).expect("an empty shard")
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

/// A record binding `(platform, T)` to `id`, held by *changes*.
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
            .expect("binds");
    }
    record
}

/// What the tests vary of [`Facts`]: change 7 is the closed one.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per fact a test varies"
)]
struct Given {
    release: bool,
    /// Another tenant of the organization accepts `RELEASE`: the guard
    /// reaches this tenant, its own prune does not change.
    org: bool,
    tip_deploys: bool,
    /// The tip no longer routes the rule to a `PREVIEW`-only tenant, or does
    /// not have it for one that accepts `RELEASE`.
    tip_misses: bool,
    tip_derives: bool,
    owned_elsewhere: bool,
}

fn planned(record: &DeploymentRecord, shard: &Shard, given: &Given) -> Plan {
    planned_with(record, shard, given, &|_, _, _| Ok(given.tip_deploys))
}

/// The plan of *given* where the tip deploys what *deploys* answers.
fn planned_with(
    record: &DeploymentRecord,
    shard: &Shard,
    given: &Given,
    deploys: &dyn Fn(&str, &str, TipCopy<'_>) -> Answer,
) -> Plan {
    let facts = Facts {
        closed: &|change| change.number == 7,
        release_tenant: &|_, _| Ok(given.release),
        release_in_org: &|_, _| Ok(given.release || given.org),
        tip_deploys: deploys,
        tip_targets: &|_, _| Ok(!given.tip_misses),
        tip_has: &|_, _| Ok(!given.tip_misses),
        tip_derives: &|_, _, _| Ok(given.tip_derives),
        owned_elsewhere: &|_, _, _| Ok(given.owned_elsewhere),
    };
    plan(record, shard, &facts).expect("plans")
}

fn actions(plan: &Plan) -> Vec<(Held, &str, Action)> {
    plan.retirements
        .iter()
        .map(|retirement| (retirement.held, retirement.id.as_str(), retirement.action))
        .collect()
}

#[test]
fn a_closed_change_leaves_a_list_that_keeps_another_and_nothing_is_retired() {
    let record = bound(S1, "41", &[change(7), change(8)]);
    let plan = planned(&record, &shard(), &Given::default());
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.record.changes_of(S1, T), [change(8)]);
    assert_eq!(plan.record.get(S1, T), Some("41"));
}

#[test]
fn a_binding_its_closed_change_empties_is_deleted_and_forgotten() {
    let record = bound(S1, "41", &[change(7)]);
    let plan = planned(&record, &shard(), &Given::default());
    assert_eq!(actions(&plan), [(Held::Binding, "41", Action::Delete)]);
    let retirement = &plan.retirements[0];
    assert!(retirement.marker_required);
    assert_eq!(retirement.closed, [change(7)]);
    assert_eq!(retirement.binding, json!("41"));
    // Deleted, or left by a check the caller made: forgotten.
    for outcome in [Outcome::Deleted, Outcome::Left] {
        let settled = settle(&plan, &[outcome]).expect("settles");
        assert!(settled.is_empty(), "{outcome:?}");
    }
    // A failed delete keeps the binding, its list the closed change, for the
    // next run; so does one the run never reached, and one its platform
    // cannot yet check (deployment-state 1.27).
    for outcomes in [&[Outcome::Failed][..], &[], &[Outcome::Unavailable]] {
        let settled = settle(&plan, outcomes).expect("settles");
        assert_eq!(settled.get(S1, T), Some("41"));
        assert_eq!(settled.changes_of(S1, T), [change(7)]);
        settled.validate().expect("valid");
    }
}

#[test]
fn a_binding_an_unclosed_change_holds_is_kept() {
    // An open change and a merged one alike: neither is closed.
    for kept in [
        change(8),
        Change {
            merged: true,
            ..change(8)
        },
    ] {
        let record = bound(S1, "41", std::slice::from_ref(&kept));
        let plan = planned(&record, &shard(), &Given::default());
        assert!(plan.retirements.is_empty());
        assert_eq!(plan.record, record);
    }
}

#[test]
fn an_id_a_shard_or_another_record_binds_is_left() {
    let record = bound(S1, "41", &[change(7)]);
    let mut own = shard();
    own.set(S1, T, &ExternalId::Text("41".to_owned()))
        .expect("sets");
    let left = Action::Leave(Left::OwnedElsewhere);
    assert_eq!(
        actions(&planned(&record, &own, &Given::default()))[0].2,
        left
    );
    let elsewhere = Given {
        owned_elsewhere: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard(), &elsewhere);
    assert_eq!(actions(&plan)[0].2, left);
    // The rule is left and the record forgets the id.
    assert!(settle(&plan, &[]).expect("settles").is_empty());
}

#[test]
fn the_release_guard_leaves_a_binding_the_tip_deploys_on_a_release_tenant_only() {
    let record = bound(S1, "41", &[change(7)]);
    let deploys = |release| Given {
        release,
        tip_deploys: true,
        ..Given::default()
    };
    assert_eq!(
        actions(&planned(&record, &shard(), &deploys(true)))[0].2,
        Action::Leave(Left::Production)
    );
    // A PREVIEW-only tenant is never production's.
    assert_eq!(
        actions(&planned(&record, &shard(), &deploys(false)))[0].2,
        Action::Delete
    );
    // A tip that does not deploy it there leaves it the change's.
    let release = Given {
        release: true,
        ..Given::default()
    };
    assert_eq!(
        actions(&planned(&record, &shard(), &release))[0].2,
        Action::Delete
    );
}

#[test]
fn displaced_and_duplicate_ids_are_retired_whatever_the_changes_say() {
    let mut record = bound(S1, "41", &[change(8)]);
    record
        .set_displaced(S1, T, vec![json!("10")])
        .expect("displaced");
    record
        .set_duplicates(S1, T, vec![json!("20"), json!("30")])
        .expect("duplicates");
    // The guard covers a state-backed platform's record bindings only.
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard(), &given);
    assert_eq!(
        actions(&plan),
        [
            (Held::Displaced, "10", Action::Delete),
            (Held::Duplicate, "20", Action::Delete),
            (Held::Duplicate, "30", Action::Delete),
        ]
    );
    let required: Vec<bool> = plan
        .retirements
        .iter()
        .map(|retirement| retirement.marker_required)
        .collect();
    assert_eq!(required, [false, true, true]);
    // 10 deleted, 20 failed, 30 deleted: only 20 stays, and the binding.
    let settled = settle(
        &plan,
        &[Outcome::Deleted, Outcome::Failed, Outcome::Deleted],
    )
    .expect("settles");
    assert!(settled.displaced.is_empty());
    assert_eq!(settled.duplicates[S1][T], [json!("20")]);
    // An entry its platform cannot yet check stays where it was.
    let settled = settle(
        &plan,
        &[Outcome::Unavailable, Outcome::Deleted, Outcome::Unavailable],
    )
    .expect("settles");
    assert_eq!(settled.displaced[S1][T], [json!("10")]);
    assert_eq!(settled.duplicates[S1][T], [json!("30")]);
    assert_eq!(settled.get(S1, T), Some("41"));
    settled.validate().expect("valid");
}

#[test]
fn a_derived_address_the_tip_deploys_is_left_as_a_binding_and_as_a_duplicate() {
    let mut record = bound("splunk", "New name", &[change(7)]);
    record
        .set_duplicates("splunk", T, vec![json!("Old name")])
        .expect("duplicates");
    let given = |release, tip_derives| Given {
        release,
        tip_derives,
        // Whether the tip deploys this rule does not decide a derived
        // platform: the address does.
        tip_deploys: !tip_derives,
        ..Given::default()
    };
    let production = Action::Leave(Left::Production);
    assert_eq!(
        actions(&planned(&record, &shard(), &given(true, true))),
        [
            (Held::Binding, "New name", production),
            (Held::Duplicate, "Old name", production),
        ]
    );
    for (release, tip_derives) in [(true, false), (false, true)] {
        let plan = planned(&record, &shard(), &given(release, tip_derives));
        assert!(
            plan.retirements
                .iter()
                .all(|retirement| retirement.action == Action::Delete),
            "{release} {tip_derives}"
        );
    }
    // Left by the guard: removed from the list, the record emptied.
    let plan = planned(&record, &shard(), &given(true, true));
    assert!(settle(&plan, &[]).expect("settles").is_empty());
}

fn sysdig_binding(id: &str, replaces: Option<&str>) -> SysdigBinding {
    SysdigBinding::new(
        id,
        Recorded::new("New", [7]).replacing(replaces.map(|id| Replaced::new(id, "Former"))),
    )
}

/// The rule a Sysdig binding replaces takes the `RELEASE`-tenant guard: an
/// empty shard does not prove it a staging copy (production's write-back
/// may be lost or racing, and its copy carries the same marker). The tip
/// deploying the rule there leaves it, listed for production to take
/// (deployment-state 1.39); otherwise it is deleted first.
#[test]
fn the_rule_a_sysdig_binding_replaces_is_left_where_the_tip_deploys_it() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("99", Some("42")), change(7))
        .expect("binds");
    for (release, tip_deploys) in [(true, true), (true, false), (false, true)] {
        let given = Given {
            release,
            tip_deploys,
            ..Given::default()
        };
        let plan = planned(&record, &shard(), &given);
        if release && tip_deploys {
            assert_eq!(actions(&plan), []);
            assert_eq!(plan.record.get(sysdig::PLATFORM, T), None);
            let listed = &plan.record.duplicates[sysdig::PLATFORM][T];
            assert_eq!(listed.iter().map(id_of).collect::<Vec<_>>(), ["42", "99"]);
            continue;
        }
        assert_eq!(
            actions(&plan),
            [
                (Held::Replaced, "42", Action::Delete),
                (Held::Binding, "99", Action::Delete),
            ],
            "{release} {tip_deploys}"
        );
        assert_eq!(plan.retirements[1].replaces, ["42"]);
    }
}

/// A Sysdig rule or tuning production is about to take back from
/// `duplicates` (deployment-state 1.39) is neither deleted nor forgotten on
/// a `RELEASE` tenant while the tip deploys its name, asked for by name and
/// kind. One whose name the record's binding has, or whose name and kind the
/// shard's or another entry has, is deleted: production takes none of those.
/// The shard's here is a rule, so a tuning of its name is still taken.
#[test]
fn a_sysdig_duplicate_production_takes_back_stays_listed_while_the_tip_has_its_name() {
    let named = |id: &str, name: &str| SysdigBinding::new(id, Recorded::new(name, []));
    for tuning in [false, true] {
        let entry = |id: &str, name: &str| {
            let mut entry = serde_json::json!({"id": id, "name": name, "policies": []});
            if tuning {
                entry["tuning"] = true.into();
            }
            entry
        };
        let new = TipCopy::SysdigRule {
            name: "New",
            tuning,
        };
        let other_kind = TipCopy::SysdigRule {
            name: "New",
            tuning: !tuning,
        };
        for (release, tip, own, shards, other, kept) in [
            (true, new, Some("Third"), Some("Old"), None, true),
            (true, new, None, Some("Old"), None, true),
            (true, new, None, None, None, true),
            (true, other_kind, Some("Third"), Some("Old"), None, false),
            (false, new, Some("Third"), Some("Old"), None, false),
            (true, new, Some("New"), Some("Old"), None, false),
            (true, new, Some("Third"), Some("New"), None, tuning),
            (true, new, Some("Third"), Some("Old"), Some("New"), false),
            (true, new, Some("Third"), Some("Old"), Some("Fourth"), true),
        ] {
            let mut record = record();
            if let Some(own) = own {
                record
                    .bind_sysdig(T, &named("44", own), change(8))
                    .expect("binds");
            }
            let mut list = vec![entry("43", "New")];
            list.extend(other.map(|name| entry("45", name)));
            record
                .set_duplicates(sysdig::PLATFORM, T, list)
                .expect("lists");
            let mut shard = shard();
            if let Some(name) = shards {
                shard.set_sysdig(T, &named("42", name)).expect("sets");
            }
            let facts = Facts {
                closed: &|_| false,
                release_tenant: &|_, _| Ok(release),
                release_in_org: &|_, _| Ok(release),
                tip_deploys: &|_, _, copy| Ok(copy == tip),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let plan = plan(&record, &shard, &facts).expect("plans");
            let deleted: Vec<&str> = plan.retirements.iter().map(|r| r.id.as_str()).collect();
            let mut expected = Vec::new();
            expected.extend((!kept).then_some("43"));
            expected.extend(other.map(|_| "45"));
            assert_eq!(deleted, expected, "{tip:?} {own:?} {shards:?} {other:?}");
            assert!(plan.retirements.iter().all(|r| r.action == Action::Delete));
            let done = vec![Outcome::Deleted; deleted.len()];
            let left = settle(&plan, &done).expect("settles");
            let listed = left.duplicates.get(sysdig::PLATFORM).map(|held| &held[T]);
            assert_eq!(listed, kept.then(|| vec![entry("43", "New")]).as_ref());
            // Another rule's id is not this production's to take.
            let elsewhere = Facts {
                owned_elsewhere: &|_, _, _| Ok(true),
                ..facts
            };
            let plan = super::plan(&record, &shard, &elsewhere).expect("plans");
            let left = Action::Leave(Left::OwnedElsewhere);
            assert!(plan.retirements.iter().all(|r| r.action == left));
            assert_eq!(plan.retirements.len(), 1 + usize::from(other.is_some()));
        }
    }
}

/// #4702: a displaced Sysdig rule or tuning stays listed as a duplicate does
/// while production is about to take it back: not when the tip deploys
/// another name, the shard's rule has its name and kind, or a duplicate does.
/// One the shard binds again is left there and forgotten.
#[test]
fn a_displaced_sysdig_rule_production_takes_back_stays_listed() {
    let of = |id: &str, name: &str, tuning: bool| {
        SysdigBinding::new(id, Recorded::new(name, []).with_tuning(tuning))
    };
    for tuning in [false, true] {
        let entry = |id: &str| sysdig::object(id, &of(id, "Old", tuning).recorded);
        for (tip, shards, duplicate, kept) in [
            ("Old", of("43", "New", tuning), false, true),
            ("New", of("43", "New", tuning), false, false),
            ("Old", of("43", "Old", tuning), false, false),
            ("Old", of("43", "New", tuning), true, false),
            ("Old", of("42", "Old", tuning), false, false),
        ] {
            let mut record = record();
            record
                .set_displaced(sysdig::PLATFORM, T, vec![entry("42")])
                .unwrap();
            if duplicate {
                record
                    .set_duplicates(sysdig::PLATFORM, T, vec![entry("44")])
                    .unwrap();
            }
            let mut shard = shard();
            shard.set_sysdig(T, &shards).unwrap();
            let facts = Facts {
                closed: &|_| false,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: &|_, _, copy| Ok(copy == TipCopy::SysdigRule { name: tip, tuning }),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let plan = plan(&record, &shard, &facts).unwrap();
            let case = format!("{tip} {shards:?} {duplicate}");
            let bound = shards.id == "42";
            let action = if bound {
                Action::Leave(Left::OwnedElsewhere)
            } else {
                Action::Delete
            };
            let expected = Vec::from_iter((!kept).then_some(("42", action)));
            let displaced: Vec<_> = plan
                .retirements
                .iter()
                .filter(|retirement| retirement.held == Held::Displaced)
                .map(|retirement| (retirement.id.as_str(), retirement.action))
                .collect();
            assert_eq!(displaced, expected, "{case}");
            let done = vec![Outcome::Deleted; plan.retirements.len()];
            let left = settle(&plan, &done).unwrap();
            assert_eq!(left.displaced.is_empty(), !kept, "{case}");
        }
    }
}

/// The policies a pull request joined the shard's rule to stay recorded while
/// the shard binds that rule, and go once it binds another or none (#4780).
#[test]
fn joined_policies_stay_while_the_shard_binds_their_rule() {
    let joined = |id: &str| json!({"id": id, "name": "A", "policies": [7]});
    for (bound, kept) in [(Some("42"), true), (Some("43"), false), (None, false)] {
        let mut record = record();
        record.set_joined(T, vec![joined("42")]).unwrap();
        let mut shard = shard();
        if let Some(id) = bound {
            let binding = SysdigBinding::new(id, Recorded::new("A", []));
            shard.set_sysdig(T, &binding).unwrap();
        }
        let plan = planned(&record, &shard, &Given::default());
        assert!(plan.retirements.is_empty(), "{bound:?}");
        let left = settle(&plan, &[]).unwrap();
        assert_eq!(left.is_empty(), !kept, "{bound:?}");
    }
}

/// Where two tenants are one backend, a closed change's binding of the rule
/// the shard binds on the other goes, and what it alone knew of the rule's
/// policies stays, on its own tenant, until production settles it (#4780).
#[test]
fn a_closed_changes_binding_of_production_s_rule_leaves_its_policies_known() {
    let entry = |policies: &[i64]| json!({"id": "42", "name": "A", "policies": policies});
    let of = |policies: &[i64]| SysdigBinding::new("42", Recorded::new("A", policies));
    // Beside what the shard names, and joined to what was known already.
    for (shards, before, left) in [
        (Some(&[7][..]), &[][..], Some(entry(&[8]))),
        (Some(&[7]), &[9], Some(entry(&[8, 9]))),
        (Some(&[7, 8]), &[], None),
        (None, &[9], None),
    ] {
        let mut record = record();
        record.bind_sysdig(T, &of(&[7, 8]), change(7)).unwrap();
        if !before.is_empty() {
            record.set_joined(T, vec![entry(before)]).unwrap();
        }
        let mut shard = shard();
        if let Some(policies) = shards {
            shard.set_sysdig("prod", &of(policies)).unwrap();
        }
        let given = Given {
            owned_elsewhere: true,
            ..Given::default()
        };
        let plan = planned(&record, &shard, &given);
        let settled = settle(&plan, &[Outcome::Left]).unwrap();
        assert_eq!(settled.get(sysdig::PLATFORM, T), None);
        let joined = settled.joined.get(sysdig::PLATFORM).map(|held| &held[T]);
        assert_eq!(joined, left.map(|entry| vec![entry]).as_ref(), "{shards:?}");
    }
}

/// A rule the shard binds stays under `duplicates` only while the record
/// binds another, which tells the fold that binding is the older one: not
/// with none, nor with one this plan retires.
#[test]
fn a_sysdig_duplicate_the_shard_binds_stays_listed_beside_a_binding() {
    let of = |id: &str| SysdigBinding::new(id, Recorded::new(id, []));
    for (bound, held_by, kept) in [(true, 8, true), (true, 7, false), (false, 8, false)] {
        let mut record = record();
        if bound {
            record
                .bind_sysdig(T, &of("42"), change(held_by))
                .expect("binds");
        }
        let entry = serde_json::json!({"id": "43", "name": "43", "policies": []});
        record
            .set_duplicates(sysdig::PLATFORM, T, vec![entry])
            .expect("lists");
        let mut shard = shard();
        shard.set_sysdig(T, &of("43")).expect("sets");
        let given = Given {
            release: true,
            ..Given::default()
        };
        let plan = planned(&record, &shard, &given);
        let left = (Held::Duplicate, "43", Action::Leave(Left::OwnedElsewhere));
        let retired = (Held::Binding, "42", Action::Delete);
        let expected = match (bound, kept) {
            (_, true) => vec![],
            (true, false) => vec![retired, left],
            (false, false) => vec![left],
        };
        assert_eq!(actions(&plan), expected, "{bound} {held_by}");
    }
}

/// deployment-state 1.43: while the shard's binding still replaces a rule,
/// any earlier rule may be the one that runs. On a tenant that accepts
/// `RELEASE` none is deleted, wherever the record holds it, and each stays in
/// the record; they go once production has finished.
#[test]
fn a_sysdig_rule_waits_for_productions_own_replacement() {
    let entry = |id: &str| json!({"id": id, "name": id, "policies": [], "replaces": "9", "replaces_name": "9"});
    for (pending, release, waits) in [
        (true, true, true),
        (true, false, false),
        (false, true, false),
    ] {
        let mut record = record();
        record
            .set_displaced(sysdig::PLATFORM, T, vec![entry("45")])
            .expect("lists");
        record
            .set_duplicates(sysdig::PLATFORM, T, vec![without_replaces(entry("46"))])
            .expect("lists");
        let staged = Recorded::new("Staged", [7]).replacing(Some(Replaced::new("44", "Third")));
        record
            .bind_sysdig(T, &SysdigBinding::new("47", staged), change(7))
            .expect("binds");
        let mut shard = shard();
        let replaces = pending.then(|| Replaced::new("43", "New"));
        let bound = Recorded::new("Third", [7]).replacing(replaces);
        shard
            .set_sysdig(T, &SysdigBinding::new("44", bound))
            .expect("sets");
        let given = Given {
            release,
            ..Given::default()
        };
        let plan = planned(&record, &shard, &given);
        let case = format!("{pending} {release}: {:?}", plan.retirements);
        for id in ["45", "46", "47", "9"] {
            let found = plan.retirements.iter().find(|one| one.id == id);
            let action = if waits {
                Action::Leave(Left::Unfinished)
            } else {
                Action::Delete
            };
            assert_eq!(found.map(|one| one.action), Some(action), "{id} {case}");
        }
        let outcomes = vec![Outcome::Deleted; plan.retirements.len()];
        let settled = settle(&plan, &outcomes).expect("settles");
        if waits {
            assert_eq!(settled, record, "{case}");
        } else {
            assert!(settled.is_empty(), "{case}: {settled:?}");
        }
    }
}

/// Only a Sysdig rule stays listed: another platform's duplicate of the same
/// id and tenant is retired, though production is about to take the Sysdig one.
#[test]
fn another_platforms_duplicate_of_a_listed_sysdig_id_is_retired() {
    let mut record = record();
    let entry = serde_json::json!({"id": "43", "name": "New", "policies": []});
    record
        .set_duplicates(sysdig::PLATFORM, T, vec![entry])
        .expect("lists");
    record
        .set_duplicates("sentinel_one", T, vec!["43".into()])
        .expect("lists");
    let new = TipCopy::SysdigRule {
        name: "New",
        tuning: false,
    };
    let facts = Facts {
        closed: &|_| false,
        release_tenant: &|_, _| Ok(true),
        release_in_org: &|_, _| Ok(true),
        tip_deploys: &|_, _, copy| Ok(copy == new),
        tip_targets: &|_, _| Ok(true),
        tip_has: &|_, _| Ok(true),
        tip_derives: &|_, _, _| Ok(false),
        owned_elsewhere: &|_, _, _| Ok(false),
    };
    let plan = plan(&record, &shard(), &facts).expect("plans");
    let retired: Vec<_> = plan
        .retirements
        .iter()
        .map(|retirement| (retirement.platform.as_str(), retirement.action))
        .collect();
    assert_eq!(retired, [("sentinel_one", Action::Delete)]);
}

/// The binding retired beside it must be that tenant's: another tenant's
/// binding, retired by the same plan, leaves the entry listed.
#[test]
fn a_sysdig_duplicate_the_shard_binds_stays_listed_when_another_tenants_binding_goes() {
    let of = |id: &str| SysdigBinding::new(id, Recorded::new(id, []));
    let mut record = record();
    record.bind_sysdig(T, &of("42"), change(8)).expect("binds");
    record
        .bind_sysdig("elsewhere", &of("52"), change(7))
        .expect("binds");
    let entry = serde_json::json!({"id": "43", "name": "43", "policies": []});
    record
        .set_duplicates(sysdig::PLATFORM, T, vec![entry])
        .expect("lists");
    let mut shard = shard();
    shard.set_sysdig(T, &of("43")).expect("sets");
    let given = Given {
        release: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard, &given);
    assert_eq!(actions(&plan), [(Held::Binding, "52", Action::Delete)]);
}

/// The rule a retirement names as replaced is a Sysdig binding the
/// connector can read: the state's own reader takes it.
#[test]
fn the_replaced_rule_is_a_binding_the_state_reads() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("99", Some("42")), change(7))
        .expect("binds");
    let plan = planned(&record, &shard(), &Given::default());
    let replaced = &plan.retirements[0];
    assert_eq!(replaced.held, Held::Replaced);
    let (id, _) = sysdig::read(&replaced.binding).expect("a Sysdig binding");
    assert_eq!(id, "42");
    for retirement in &plan.retirements {
        sysdig::read(&retirement.binding).expect("a Sysdig binding");
    }
}

/// A shard binding the fold displaced mid-rename ({50, replaces 30}): its
/// replaced rule is retired first, without the marker check as the entry
/// is, guarded the same way; a failure keeps the entry, which is retired
/// again next run, and a success forgets both.
#[test]
fn a_displaced_sysdig_entry_mid_rename_retires_its_replaced_rule_first() {
    let mut on_50 = shard();
    on_50
        .set_sysdig(T, &sysdig_binding("50", Some("30")))
        .expect("sets");
    let displaced = on_50.sysdig[T].clone();
    let mut record = record();
    record
        .set_displaced(sysdig::PLATFORM, T, vec![displaced])
        .expect("displaced");
    let plan = planned(&record, &shard(), &Given::default());
    assert_eq!(
        actions(&plan),
        [
            (Held::Replaced, "30", Action::Delete),
            (Held::Displaced, "50", Action::Delete)
        ]
    );
    assert!(
        plan.retirements
            .iter()
            .all(|retirement| !retirement.marker_required)
    );
    assert_eq!(plan.retirements[1].replaces, ["30"]);
    for kept in [Outcome::Failed, Outcome::Unavailable] {
        let settled = settle(&plan, &[kept, Outcome::Deleted]).expect("settles");
        assert_eq!(settled, record, "{kept:?}");
    }
    let settled = settle(&plan, &[Outcome::Deleted, Outcome::Deleted]).expect("settles");
    assert!(settled.is_empty());

    // The tip deploys the rule on a `RELEASE` tenant: 30 is not guarded,
    // since the displaced entry is its ownership proof (deployment-state
    // 1.28), and guarding it would leak it for good, as nothing else ever
    // retires it. 50 stays for production, which no shard binds a rule for, to
    // take back (#4702).
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    assert_eq!(
        actions(&planned(&record, &shard(), &given)),
        [(Held::Replaced, "30", Action::Delete)]
    );
    // A shard that binds 30 again: production's, never retired.
    let mut on_30 = shard();
    on_30
        .set_sysdig(T, &sysdig_binding("30", None))
        .expect("sets");
    assert_eq!(
        actions(&planned(&record, &on_30, &Given::default())),
        [(Held::Displaced, "50", Action::Delete)]
    );
}

/// A `displaced` entry of the binding's own id, which opentide never writes:
/// the binding, and the rule it says it replaces, keep the guard and are
/// listed; the rule only the entry names is deleted, as any `displaced`
/// entry's is, since the shard had moved on from it, and is listed until that
/// delete succeeds (#4859).
#[test]
fn the_guard_does_not_reach_a_rule_only_a_displaced_entry_of_the_binding_names() {
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    for (own, moved) in [
        (Some("42"), vec!["30", "42", "99"]),
        (None, vec!["30", "99"]),
    ] {
        let mut from = shard();
        from.set_sysdig(T, &sysdig_binding("99", Some("30")))
            .expect("sets");
        let mut record = record();
        record
            .set_displaced(sysdig::PLATFORM, T, vec![from.sysdig[T].clone()])
            .expect("displaced");
        record
            .bind_sysdig(T, &sysdig_binding("99", own), change(7))
            .expect("binds");
        let plan = planned(&record, &shard(), &given);
        assert_eq!(actions(&plan), [(Held::Replaced, "30", Action::Delete)]);
        assert_eq!(plan.record.get(sysdig::PLATFORM, T), None);
        let listed = &plan.record.duplicates[sysdig::PLATFORM][T];
        assert_eq!(listed.iter().map(id_of).collect::<Vec<_>>(), moved);
    }
}

/// The record lists 10 twice, and only its duplicate says that 10 replaces
/// 20: 10 is retired once, after 20, and kept while 20 is, or nothing would
/// name 20 any more (#4753).
#[test]
fn an_id_listed_twice_waits_for_the_rule_either_entry_replaces() {
    let entry = |replaces: Option<&str>| {
        let mut shard = shard();
        shard
            .set_sysdig(T, &sysdig_binding("10", replaces))
            .expect("sets");
        shard.sysdig[T].clone()
    };
    for (displaced, duplicate, waits) in [
        (None, Some("20"), vec!["20"]),
        (Some("20"), None, vec!["20"]),
        (Some("20"), Some("30"), vec!["20", "30"]),
    ] {
        let mut record = record();
        record
            .set_displaced(sysdig::PLATFORM, T, vec![entry(displaced)])
            .expect("displaced");
        record
            .set_duplicates(sysdig::PLATFORM, T, vec![entry(duplicate)])
            .expect("duplicates");
        let plan = planned(&record, &shard(), &Given::default());
        let mut order: Vec<&str> = plan.retirements.iter().map(|r| r.id.as_str()).collect();
        assert_eq!(order.pop(), Some("10"), "{waits:?}");
        assert_eq!(order, waits);
        assert_eq!(plan.retirements[waits.len()].replaces, waits);
        // Any one of them that fails keeps both entries of 10.
        for failed in 0..waits.len() {
            let mut outcomes = vec![Outcome::Deleted; plan.retirements.len()];
            outcomes[failed] = Outcome::Failed;
            assert_eq!(settle(&plan, &outcomes).expect("settles"), record);
        }
        let all = vec![Outcome::Deleted; plan.retirements.len()];
        assert!(settle(&plan, &all).expect("settles").is_empty());
    }
}

/// A chain, binding {99 replaces 50} over displaced [{50 replaces 30}]: 50
/// is retired as the record's own displaced entry (no marker check, no
/// guard), not as a guarded replaced rule, and the plan goes deepest first,
/// 30, 50, 99, each linked to the one before, so a failure keeps everything
/// after it for the next run.
#[test]
fn a_chain_of_replacements_is_retired_deepest_first() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("99", Some("50")), change(7))
        .expect("binds");
    let mut on_50 = shard();
    on_50
        .set_sysdig(T, &sysdig_binding("50", Some("30")))
        .expect("sets");
    record
        .set_displaced(sysdig::PLATFORM, T, vec![on_50.sysdig[T].clone()])
        .expect("displaced");
    let plan = planned(&record, &shard(), &Given::default());
    assert_eq!(
        actions(&plan),
        [
            (Held::Replaced, "30", Action::Delete),
            (Held::Displaced, "50", Action::Delete),
            (Held::Binding, "99", Action::Delete)
        ]
    );
    let links: Vec<Option<&str>> = plan
        .retirements
        .iter()
        .map(|retirement| retirement.replaces.first().map(String::as_str))
        .collect();
    assert_eq!(links, [None, Some("30"), Some("50")]);
    let markers: Vec<bool> = plan
        .retirements
        .iter()
        .map(|retirement| retirement.marker_required)
        .collect();
    assert_eq!(markers, [false, false, true]);

    let deleted = Outcome::Deleted;
    // 30 failed: 50 and 99 stay, whatever their own outcomes.
    let settled = settle(&plan, &[Outcome::Failed, deleted, deleted]).expect("settles");
    assert_eq!(settled, record);
    // 50 failed: 99 stays with it; 30 is gone.
    let settled = settle(&plan, &[deleted, Outcome::Unavailable, deleted]).expect("settles");
    assert_eq!(settled, record);
    assert!(
        settle(&plan, &[deleted, deleted, deleted])
            .expect("settles")
            .is_empty()
    );

    // On a `RELEASE` tenant the tip deploys the rule on, only the binding is
    // guarded: 30 and 50 go, 99 is listed for production.
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard(), &given);
    assert_eq!(
        actions(&plan),
        [
            (Held::Replaced, "30", Action::Delete),
            (Held::Displaced, "50", Action::Delete)
        ]
    );
    let listed = &plan.record.duplicates[sysdig::PLATFORM][T];
    assert_eq!(listed.iter().map(id_of).collect::<Vec<_>>(), ["99"]);
}

/// A Sysdig binding that replaces the shard's own rule ({43, replaces 42}
/// over 42) is deleted on abandon, and 42 left, unless the tip deploys a rule
/// of its name and kind: a production run may have just taken it and not
/// written the shard yet, so it is listed for production (deployment-state
/// 1.49). Under the name and kind of 42 itself, production deploys 42.
#[test]
fn a_sysdig_replacement_of_the_shards_rule_is_deleted_on_a_release_tenant() {
    let mut on_42 = shard();
    on_42
        .set_sysdig(T, &sysdig_binding("42", None))
        .expect("sets");
    let mut record = record();
    for (name, tuning, tip, kept) in [
        ("New", false, "Old", false),
        ("New", false, "New", true),
        ("New", true, "New", true),
        ("Old", true, "Old", true),
        // The tip's rule is 42 as much as 43.
        ("Old", false, "Old", false),
    ] {
        let own = Recorded::new(name, [])
            .with_tuning(tuning)
            .replacing(Some(Replaced::new("42", "Old")));
        record
            .bind_sysdig(T, &SysdigBinding::new("43", own), change(7))
            .expect("binds");
        let deploys = move |_: &str, _: &str, copy: TipCopy<'_>| {
            Ok(
                matches!(copy, TipCopy::SysdigRule { name, tuning: kind } if (name, kind) == (tip, tuning)),
            )
        };
        let given = Given {
            release: true,
            ..Given::default()
        };
        let plan = planned_with(&record, &on_42, &given, &deploys);
        if kept {
            assert_eq!(actions(&plan), [], "{name} {tuning}");
            let listed = &plan.record.duplicates[sysdig::PLATFORM][T];
            assert_eq!(id_of(&listed[0]), "43", "{name} {tuning}");
            assert_eq!(listed[0].get("replaces"), None, "{name} {tuning}");
        } else {
            assert_eq!(actions(&plan), [(Held::Binding, "43", Action::Delete)]);
            assert_eq!(plan.retirements[0].binding["id"], json!("43"));
        }
    }
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    // One that replaces nothing, of the name the tip deploys, is listed for
    // production to take, not forgotten (deployment-state 1.39).
    record
        .bind_sysdig(T, &sysdig_binding("43", None), change(7))
        .expect("binds");
    let plan = planned(&record, &on_42, &given);
    assert_eq!(actions(&plan), []);
    assert_eq!(plan.record.get(sysdig::PLATFORM, T), None);
    assert_eq!(id_of(&plan.record.duplicates[sysdig::PLATFORM][T][0]), "43");
    // So is one over a shard that binds nothing, a rule or a tuning: the tip
    // deploying the rule does not show that production has this one.
    for tuning in [false, true] {
        let own = Recorded::new("Own", []).with_tuning(tuning);
        record
            .bind_sysdig(T, &SysdigBinding::new("43", own), change(7))
            .expect("binds");
        let plan = planned(&record, &shard(), &given);
        assert_eq!(actions(&plan), [], "{tuning}");
        assert_eq!(plan.record.get(sysdig::PLATFORM, T), None);
        let listed = &plan.record.duplicates[sysdig::PLATFORM][T];
        assert_eq!(listed.iter().map(id_of).collect::<Vec<_>>(), ["43"]);
    }
}

/// A Sysdig binding beside the rule the shard binds, whose `replaces` is not
/// that rule (production has moved on to another since), is production's only
/// when the tip deploys a rule of its name and kind; so is the rule it
/// replaces. It is then listed under `duplicates`, for production to take or
/// a later cleanup to delete; else both are deleted (deployment-state 1.39).
/// An empty shard still proves nothing: both are listed for production.
#[test]
fn a_sysdig_binding_beside_another_shard_rule_is_guarded_by_its_name() {
    let tip = |tip: &'static str, kind: bool| {
        move |_: &str, _: &str, copy: TipCopy<'_>| {
            Ok(match copy {
                TipCopy::SysdigRule { name, tuning } => (name, tuning) == (tip, kind),
                _ => true,
            })
        }
    };
    let old = |action| (Held::Replaced, "43", action);
    let own = |action| (Held::Binding, "44", action);
    let both = vec![old(Action::Delete), own(Action::Delete)];
    // The plan, what the record lists once all of it is deleted, and when
    // every delete fails.
    for (bound, name, tuning, expected, listed, failed) in [
        (Some("50"), "Another", false, both.clone(), vec![], vec![]),
        (
            Some("50"),
            "Third",
            false,
            vec![old(Action::Delete)],
            vec!["44"],
            vec!["43", "44"],
        ),
        (Some("50"), "Third", true, both.clone(), vec![], vec![]),
        (
            Some("50"),
            "Second",
            true,
            vec![own(Action::Delete)],
            vec!["43"],
            vec!["43"],
        ),
        (Some("50"), "Second", false, both, vec![], vec![]),
        (
            None,
            "Another",
            false,
            vec![],
            vec!["43", "44"],
            vec!["43", "44"],
        ),
    ] {
        let case = format!("{bound:?} {name} {tuning}");
        let mut record = record();
        let replaced = Replaced::new("43", "Second").with_tuning(true);
        let binding =
            SysdigBinding::new("44", Recorded::new("Third", [7]).replacing(Some(replaced)));
        record.bind_sysdig(T, &binding, change(7)).expect("binds");
        let mut shard = shard();
        if let Some(id) = bound {
            shard
                .set_sysdig(T, &sysdig_binding(id, None))
                .expect("sets");
        }
        let facts = Facts {
            closed: &|_| true,
            release_tenant: &|_, _| Ok(true),
            release_in_org: &|_, _| Ok(true),
            tip_deploys: &tip(name, tuning),
            tip_targets: &|_, _| Ok(true),
            tip_has: &|_, _| Ok(true),
            tip_derives: &|_, _, _| Ok(false),
            owned_elsewhere: &|_, _, _| Ok(false),
        };
        let planned = plan(&record, &shard, &facts).expect("plans");
        assert_eq!(actions(&planned), expected, "{case}");
        for (outcome, ids) in [(Outcome::Deleted, listed), (Outcome::Failed, failed)] {
            let outcomes = vec![outcome; planned.retirements.len()];
            let settled = settle(&planned, &outcomes).expect("settles");
            settled.validate().expect("valid");
            let held: Vec<(&str, bool)> = settled
                .duplicates
                .get(sysdig::PLATFORM)
                .map_or(&[][..], |tenants| tenants[T].as_slice())
                .iter()
                .map(|entry| (id_of(entry), entry.get("replaces").is_some()))
                .collect();
            let ids: Vec<(&str, bool)> = ids.into_iter().map(|id| (id, false)).collect();
            assert_eq!(held, ids, "{case} {outcome:?}");
        }
    }
}

/// The path that deletes a closed change's Sysdig rule 43 on a tenant that
/// accepts `RELEASE`, once production has moved on to 50 (deployment-state
/// 1.39). It is deleted only when the tip is known not to deploy its name and
/// kind: left when the tip does, or 50 still replaces it; and a tip or a
/// tenant that cannot be read plans nothing at all.
#[test]
fn a_closed_sysdig_binding_beside_production_is_deleted_only_on_a_tip_that_was_read() {
    for tuning in [false, true] {
        let mut record = record();
        let own = SysdigBinding::new("43", Recorded::new("New", []).with_tuning(tuning));
        record.bind_sysdig(T, &own, change(7)).expect("binds");
        let same_kind = |_: &str, _: &str, copy: TipCopy<'_>| {
            Ok(copy
                == TipCopy::SysdigRule {
                    name: "New",
                    tuning,
                })
        };
        let other_kind = |_: &str, _: &str, copy: TipCopy<'_>| {
            Ok(copy
                == TipCopy::SysdigRule {
                    name: "New",
                    tuning: !tuning,
                })
        };
        let unread_copy =
            |_: &str, _: &str, _: TipCopy<'_>| Err("origin/main not fetched".to_owned());
        let accepts = |_: &str, _: &str| Ok(true);
        let unread_tenant = |_: &str, _: &str| Err("unreadable".to_owned());
        type Deploys<'f> = &'f dyn Fn(&str, &str, TipCopy<'_>) -> Answer;
        type Accepts<'f> = &'f dyn Fn(&str, &str) -> Answer;
        let deleted = Some(vec![(Held::Binding, "43", Action::Delete)]);
        let elsewhere = Action::Leave(Left::OwnedElsewhere);
        for (what, pending, tip_deploys, release_tenant, expected) in [
            // Listed for production, so not a retirement.
            (
                "same kind",
                false,
                &same_kind as Deploys<'_>,
                &accepts as Accepts<'_>,
                Some(vec![]),
            ),
            ("other kind", false, &other_kind, &accepts, deleted),
            ("tip unread", false, &unread_copy, &accepts, None),
            ("tenant unread", false, &other_kind, &unread_tenant, None),
            (
                "50 replaces 43",
                true,
                &other_kind,
                &accepts,
                Some(vec![(Held::Binding, "43", elsewhere)]),
            ),
        ] {
            let case = format!("{what} {tuning}");
            let mut shard = shard();
            let shards = sysdig_binding("50", pending.then_some("43"));
            shard.set_sysdig(T, &shards).expect("sets");
            let facts = Facts {
                closed: &|_| true,
                release_tenant,
                release_in_org: release_tenant,
                tip_deploys,
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            match (plan(&record, &shard, &facts), expected) {
                (Ok(plan), Some(expected)) => assert_eq!(actions(&plan), expected, "{case}"),
                (Err(error), None) => assert_eq!(error.code, "staging_retire_failed", "{case}"),
                (planned, expected) => panic!("{case}: {planned:?}, not {expected:?}"),
            }
        }
    }
}

/// The rule a retired Sysdig binding replaces never reaches the delete
/// through the binding: its `replaces` keys are taken out. It is retired as
/// its own entry, first and with the marker check, only when no shard (its
/// binding, or the rule its own binding replaces) and no other record binds
/// it (sysdig-1.1, "The inflight id record"); a failure keeps the binding.
#[test]
fn the_rule_a_sysdig_binding_replaces_is_retired_first_only_when_nobody_holds_it() {
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("43", Some("42")), change(7))
        .expect("binds");
    let sysdig_shard = |binding: Option<SysdigBinding>| {
        let mut shard = shard();
        if let Some(binding) = binding {
            shard.set_sysdig(T, &binding).expect("sets");
        }
        shard
    };
    let delete_43 = (Held::Binding, "43", Action::Delete);
    let retire_42 = (Held::Replaced, "42", Action::Delete);
    for (what, shard, owned_elsewhere, expected) in [
        (
            "the shard binds 42",
            sysdig_shard(Some(sysdig_binding("42", None))),
            false,
            vec![delete_43],
        ),
        (
            "the shard's binding replaces 42",
            sysdig_shard(Some(sysdig_binding("50", Some("42")))),
            false,
            vec![delete_43],
        ),
        (
            "another record binds 42 (and 43)",
            sysdig_shard(None),
            true,
            vec![(Held::Binding, "43", Action::Leave(Left::OwnedElsewhere))],
        ),
        (
            "the shard moved on to 50",
            sysdig_shard(Some(sysdig_binding("50", None))),
            false,
            vec![retire_42, delete_43],
        ),
        (
            "the shard is empty",
            sysdig_shard(None),
            false,
            vec![retire_42, delete_43],
        ),
    ] {
        let given = Given {
            owned_elsewhere,
            ..Given::default()
        };
        let plan = planned(&record, &shard, &given);
        assert_eq!(actions(&plan), expected, "{what}");
        for retirement in &plan.retirements {
            for key in REPLACES {
                assert!(
                    retirement.binding.get(key).is_none(),
                    "{what}: {retirement:?}"
                );
            }
            assert!(retirement.marker_required, "{what}");
        }
        let last = plan.retirements.last().expect("43");
        assert_eq!(last.binding["name"], json!("New"), "{what}");
        if plan.retirements.len() == 2 {
            assert_eq!(
                plan.retirements[0].binding,
                json!({"id": "42", "name": "Former", "policies": []}),
                "{what}"
            );
            // 42 failed or cannot be checked: the binding stays, so the next
            // run retires 42 again, whatever became of 43.
            for kept in [Outcome::Failed, Outcome::Unavailable] {
                let settled = settle(&plan, &[kept, Outcome::Deleted]).expect("settles");
                assert_eq!(settled.get(sysdig::PLATFORM, T), Some("43"), "{what}");
                settled.validate().expect("valid");
            }
            for done in [Outcome::Deleted, Outcome::Left] {
                let settled = settle(&plan, &[done, Outcome::Deleted]).expect("settles");
                assert!(settled.is_empty(), "{what}");
            }
        }
    }
}

#[test]
fn an_id_held_twice_in_the_record_is_retired_once() {
    let mut record = record();
    record
        .set_displaced(S1, T, vec![json!("10")])
        .expect("displaced");
    record
        .set_duplicates(S1, T, vec![json!("10")])
        .expect("duplicates");
    let plan = planned(&record, &shard(), &Given::default());
    assert_eq!(actions(&plan), [(Held::Displaced, "10", Action::Delete)]);
    // Settled, both entries go; failed, both stay.
    assert!(
        settle(&plan, &[Outcome::Deleted])
            .expect("settles")
            .is_empty()
    );
    let kept = settle(&plan, &[Outcome::Failed]).expect("settles");
    assert_eq!(
        (&kept.displaced[S1][T], &kept.duplicates[S1][T]),
        (&vec![json!("10")], &vec![json!("10")])
    );
}

/// A `displaced` or `duplicates` entry naming the id the record still binds
/// there is left, never deleted: the kept binding survives it. One naming a
/// binding retired in the same run is retired with it, once.
#[test]
fn the_records_own_kept_binding_is_never_deleted_through_its_lists() {
    // A derived address is never listed beside its binding: the record is
    // refused (`DeploymentRecord::validate`).
    for (platform, displaced) in [(S1, true), (S1, false)] {
        let listed = |record: &mut DeploymentRecord| {
            if displaced {
                record
                    .set_displaced(platform, T, vec![json!("41")])
                    .expect("sets");
            } else {
                record
                    .set_duplicates(platform, T, vec![json!("41")])
                    .expect("sets");
            }
        };
        let held = if displaced {
            Held::Displaced
        } else {
            Held::Duplicate
        };
        let mut kept = bound(platform, "41", &[change(8)]);
        listed(&mut kept);
        let plan = planned(&kept, &shard(), &Given::default());
        assert_eq!(
            actions(&plan),
            [(held, "41", Action::Leave(Left::OwnedElsewhere))],
            "{platform} {displaced}"
        );
        let settled = settle(&plan, &[]).expect("settles");
        assert_eq!(settled.get(platform, T), Some("41"));
        assert!(settled.displaced.is_empty() && settled.duplicates.is_empty());

        let mut retired = bound(platform, "41", &[change(7)]);
        listed(&mut retired);
        let plan = planned(&retired, &shard(), &Given::default());
        assert_eq!(
            actions(&plan),
            [(Held::Binding, "41", Action::Delete)],
            "{platform} {displaced}"
        );
        assert!(
            settle(&plan, &[Outcome::Deleted])
                .expect("settles")
                .is_empty()
        );
    }
}

/// A change the record marks merged is never retired as closed, whatever
/// the caller says of it: it stays, and the plan names it for the log.
#[test]
fn a_merged_change_reported_closed_is_kept_and_named() {
    let merged = Change {
        merged: true,
        ..change(7)
    };
    let record = bound(S1, "41", std::slice::from_ref(&merged));
    let plan = planned(&record, &shard(), &Given::default());
    assert!(plan.retirements.is_empty());
    assert_eq!(plan.record, record);
    assert_eq!(plan.merged, [(S1.to_owned(), T.to_owned(), merged)]);
}

/// A HarfangLab YARA binding (an id HarfangLab gives, not the rule's UUID)
/// takes the state-backed guard; a HarfangLab Sigma address (the UUID) is
/// derived.
#[test]
fn a_harfanglab_yara_binding_takes_the_state_backed_guard() {
    let tip_deploys_only = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    let tip_derives_only = Given {
        release: true,
        tip_derives: true,
        ..Given::default()
    };
    let production = Action::Leave(Left::Production);
    for (id, given, expected) in [
        ("yara-17", &tip_deploys_only, production),
        ("yara-17", &tip_derives_only, Action::Delete),
        (UUID, &tip_derives_only, production),
        (UUID, &tip_deploys_only, Action::Delete),
    ] {
        let record = bound("harfanglab", id, &[change(7)]);
        assert_eq!(
            actions(&planned(&record, &shard(), given)),
            [(Held::Binding, id, expected)],
            "{id}"
        );
    }
}

/// The tip deploys a HarfangLab copy only when its block has the copy's kind
/// (harfanglab-1.0 1.25). A YARA file, bound or duplicate, is deleted while
/// the tip's block is a Sigma rule and left while it is a `yara` one.
#[test]
fn a_harfanglab_yara_file_is_guarded_only_by_a_yara_block() {
    let binding = bound("harfanglab", "yara-2", &[change(7)]);
    let mut duplicate = record();
    duplicate
        .set_duplicates("harfanglab", T, vec![json!("yara-2")])
        .expect("duplicates");
    for (record, held) in [(&binding, Held::Binding), (&duplicate, Held::Duplicate)] {
        for (tip_is_yara, expected) in [
            (false, Action::Delete),
            (true, Action::Leave(Left::Production)),
        ] {
            let facts = Facts {
                closed: &|change| change.number == 7,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: &|_, _, copy| Ok(copy == TipCopy::Any || tip_is_yara),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(!tip_is_yara),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let plan = plan(record, &shard(), &facts).expect("plans");
            assert_eq!(
                actions(&plan),
                [(held, "yara-2", expected)],
                "{held:?} {tip_is_yara}"
            );
        }
    }
    // Another platform asks for the rule's block, whatever it holds.
    let asked_any = std::cell::Cell::new(false);
    let facts = Facts {
        closed: &|change| change.number == 7,
        release_tenant: &|_, _| Ok(true),
        release_in_org: &|_, _| Ok(true),
        tip_deploys: &|_, _, copy| {
            asked_any.set(copy == TipCopy::Any);
            Ok(true)
        },
        tip_targets: &|_, _| Ok(true),
        tip_has: &|_, _| Ok(true),
        tip_derives: &|_, _, _| Ok(false),
        owned_elsewhere: &|_, _, _| Ok(false),
    };
    plan(&bound(S1, "41", &[change(7)]), &shard(), &facts).expect("plans");
    assert!(asked_any.get());
}

/// A HarfangLab YARA `duplicates` entry is left while the tip deploys the
/// rule on a `RELEASE` tenant and no shard binds it there (harfanglab-1.0
/// 1.24); a Sigma (derived) one is guarded by its address alone.
#[test]
fn a_harfanglab_yara_duplicate_is_guarded_while_no_shard_binds_the_rule() {
    let production = Action::Leave(Left::Production);
    let duplicate = |id: &str| {
        let mut record = record();
        record
            .set_duplicates("harfanglab", T, vec![json!(id)])
            .expect("duplicates");
        record
    };
    let mut bound_shard = shard();
    bound_shard
        .set("harfanglab", T, &ExternalId::Text("yara-1".to_owned()))
        .expect("sets");
    let mut elsewhere = shard();
    elsewhere
        .set(
            "harfanglab",
            "other",
            &ExternalId::Text("yara-1".to_owned()),
        )
        .expect("sets");
    let given = |release, tip_deploys, tip_derives| Given {
        release,
        tip_deploys,
        tip_derives,
        ..Given::default()
    };
    for (id, shard, given, expected) in [
        ("yara-2", &shard(), given(true, true, false), production),
        ("yara-2", &elsewhere, given(true, true, false), production),
        (
            "yara-2",
            &bound_shard,
            given(true, true, false),
            Action::Delete,
        ),
        ("yara-2", &shard(), given(true, false, true), Action::Delete),
        (
            "yara-2",
            &shard(),
            given(false, true, false),
            Action::Delete,
        ),
        (UUID, &shard(), given(true, true, false), Action::Delete),
        (UUID, &shard(), given(true, false, true), production),
        (UUID, &bound_shard, given(true, false, true), production),
    ] {
        assert_eq!(
            actions(&planned(&duplicate(id), shard, &given)),
            [(Held::Duplicate, id, expected)],
            "{id}"
        );
    }
    // Another platform's duplicate stays unguarded.
    let mut record = record();
    record
        .set_duplicates(S1, T, vec![json!("30")])
        .expect("duplicates");
    assert_eq!(
        actions(&planned(&record, &shard(), &given(true, true, false))),
        [(Held::Duplicate, "30", Action::Delete)]
    );
}

#[test]
fn another_rules_shard_is_refused() {
    let record = bound(S1, "41", &[change(7)]);
    let other = Shard::load(
        &MemoryFs::new(),
        Path::new("/ws"),
        "00000000-0000-4000-8003-000000000042",
    )
    .expect("a shard");
    let facts = Facts {
        closed: &|_| true,
        release_tenant: &|_, _| Ok(false),
        release_in_org: &|_, _| Ok(false),
        tip_deploys: &|_, _, _| Ok(false),
        tip_targets: &|_, _| Ok(true),
        tip_has: &|_, _| Ok(true),
        tip_derives: &|_, _, _| Ok(false),
        owned_elsewhere: &|_, _, _| Ok(false),
    };
    let error = plan(&record, &other, &facts).expect_err("refused");
    assert_eq!(error.code, "deployment_state_uuid_mismatch");
}

/// An unreadable tip or ownership index is an error for the record, never
/// "nobody owns it": nothing is planned and the record stays whole. The tip
/// is asked only about a tenant that accepts `RELEASE`: a `PREVIEW`-only
/// tenant's binding is planned without it.
#[test]
fn what_cannot_be_read_fails_the_record_never_counts_as_unowned() {
    let unread: &dyn Fn(&str, &str) -> Answer = &|_, _| Err("origin/main not fetched".to_owned());
    let unread3: &dyn Fn(&str, &str, &str) -> Answer = &|_, _, _| Err("unreadable".to_owned());
    let none3: &dyn Fn(&str, &str, &str) -> Answer = &|_, _, _| Ok(false);
    let no_copy: &dyn Fn(&str, &str, TipCopy) -> Answer = &|_, _, _| Ok(false);
    let unread_copy: &dyn Fn(&str, &str, TipCopy) -> Answer =
        &|_, _, _| Err("origin/main not fetched".to_owned());
    let mut derived = bound("splunk", "Staged search", &[change(7)]);
    derived
        .set_duplicates("splunk", T, vec![json!("Old name")])
        .expect("duplicates");
    let cases: Vec<(&str, DeploymentRecord, Facts<'_>)> = vec![
        (
            "index",
            bound(S1, "41", &[change(7)]),
            Facts {
                closed: &|_| true,
                release_tenant: &|_, _| Ok(false),
                release_in_org: &|_, _| Ok(false),
                tip_deploys: no_copy,
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: none3,
                owned_elsewhere: unread3,
            },
        ),
        (
            "tip, state-backed",
            bound(S1, "41", &[change(7)]),
            Facts {
                closed: &|_| true,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: unread_copy,
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: none3,
                owned_elsewhere: none3,
            },
        ),
        (
            "tenant configuration",
            bound(S1, "41", &[change(7)]),
            Facts {
                closed: &|_| true,
                release_tenant: unread,
                release_in_org: unread,
                tip_deploys: no_copy,
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: none3,
                owned_elsewhere: none3,
            },
        ),
        (
            "tip, derived",
            derived.clone(),
            Facts {
                closed: &|_| true,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: no_copy,
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: unread3,
                owned_elsewhere: none3,
            },
        ),
    ];
    for (what, record, facts) in &cases {
        let error = plan(record, &shard(), facts).expect_err(what);
        assert_eq!(error.code, "staging_retire_failed", "{what}");
    }
    let preview_only = Facts {
        closed: &|_| true,
        release_tenant: &|_, _| Ok(false),
        release_in_org: &|_, _| Ok(false),
        tip_deploys: unread_copy,
        tip_targets: &|_, _| Ok(true),
        tip_has: &|_, _| Ok(true),
        tip_derives: unread3,
        owned_elsewhere: none3,
    };
    let plan = plan(&derived, &shard(), &preview_only).expect("the tip is not asked");
    assert!(
        plan.retirements
            .iter()
            .all(|retirement| retirement.action == Action::Delete)
    );
}

/// A `PREVIEW`-only tenant's own prune (step 5): a binding only merged
/// changes hold, whose rule the tip no longer routes to that tenant, is
/// retired with every change of its list; one the tip still routes there,
/// and one an open change also lists, are kept. So is one on a tenant that
/// accepts `RELEASE`, for the fold to move, unless the tip does not have the
/// rule for it and no shard binds one there: its change took the rule back
/// before it merged (#4644, deployment-state 1.47).
#[test]
fn a_preview_only_binding_the_tip_no_longer_routes_there_is_pruned() {
    let merged = Change {
        merged: true,
        ..change(8)
    };
    let record = bound(S1, "41", std::slice::from_ref(&merged));
    let gone = Given {
        tip_misses: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard(), &gone);
    assert_eq!(actions(&plan), [(Held::Binding, "41", Action::Delete)]);
    assert!(plan.retirements[0].marker_required);
    assert_eq!(plan.retirements[0].closed, std::slice::from_ref(&merged));
    let settled = settle(&plan, &[Outcome::Deleted]).expect("settles");
    assert_eq!(settled.get(S1, T), None);
    // A failed delete keeps the binding and its list for the next run.
    let kept = settle(&plan, &[Outcome::Failed]).expect("settles");
    assert_eq!(kept.get(S1, T), Some("41"));
    assert_eq!(kept.changes_of(S1, T), std::slice::from_ref(&merged));

    let targeted = planned(&record, &shard(), &Given::default());
    assert!(targeted.retirements.is_empty());
    let release = Given {
        release: true,
        ..gone
    };
    let taken_back = planned(&record, &shard(), &release);
    assert_eq!(
        actions(&taken_back),
        [(Held::Binding, "41", Action::Delete)]
    );
    let mut bound_there = shard();
    bound_there
        .set(S1, T, &ExternalId::Text("40".into()))
        .expect("a valid id");
    assert!(
        planned(&record, &bound_there, &release)
            .retirements
            .is_empty()
    );
    let has = Given {
        release: true,
        ..Given::default()
    };
    assert!(planned(&record, &shard(), &has).retirements.is_empty());
    let open = bound(S1, "41", &[merged.clone(), change(9)]);
    let gone = Given {
        tip_misses: true,
        ..Given::default()
    };
    assert!(planned(&open, &shard(), &gone).retirements.is_empty());
    // With a closed change beside the merged one, the closed change leaves
    // the list and the prune still applies.
    let both = bound(S1, "41", &[change(7), merged.clone()]);
    let plan = planned(&both, &shard(), &gone);
    assert_eq!(actions(&plan), [(Held::Binding, "41", Action::Delete)]);
    assert_eq!(plan.retirements[0].closed, [change(7), merged]);
}

/// A `PREVIEW`-only tenant's own prune reads that tenant alone: a `RELEASE`
/// tenant of one organization with it (Carbon Black Cloud) does not make the
/// fold its, so the binding is still pruned; the guard reads the
/// organization, so a copy production still deploys there is left
/// (platform-carbon-black-cloud 1.10).
#[test]
fn a_preview_only_prune_runs_when_another_tenant_of_its_organization_takes_release() {
    let merged = Change {
        merged: true,
        ..change(8)
    };
    let record = bound(S1, "41", std::slice::from_ref(&merged));
    let gone = Given {
        org: true,
        tip_misses: true,
        ..Given::default()
    };
    let plan = planned(&record, &shard(), &gone);
    assert_eq!(actions(&plan), [(Held::Binding, "41", Action::Delete)]);
    let deployed = Given {
        tip_deploys: true,
        ..gone
    };
    let plan = planned(&record, &shard(), &deployed);
    assert_eq!(
        actions(&plan),
        [(Held::Binding, "41", Action::Leave(Left::Production))]
    );
}

/// The prune's facts that cannot be read fail the record: a tenant whose
/// configuration is unread, or a tip that cannot be routed.
#[test]
fn the_prune_fails_the_record_when_its_facts_cannot_be_read() {
    let merged = Change {
        merged: true,
        ..change(8)
    };
    let record = bound(S1, "41", &[merged]);
    let unread: &dyn Fn(&str, &str) -> Answer = &|_, _| Err("unreadable".to_owned());
    let no: &dyn Fn(&str, &str) -> Answer = &|_, _| Ok(false);
    let no_copy: &dyn Fn(&str, &str, TipCopy) -> Answer = &|_, _, _| Ok(false);
    let yes: &dyn Fn(&str, &str) -> Answer = &|_, _| Ok(true);
    for (release_tenant, tip_targets, tip_has) in
        [(unread, no, no), (no, unread, no), (yes, no, unread)]
    {
        let facts = Facts {
            closed: &|_| false,
            release_tenant,
            release_in_org: no,
            tip_deploys: no_copy,
            tip_targets,
            tip_has,
            tip_derives: &|_, _, _| Ok(false),
            owned_elsewhere: &|_, _, _| Ok(false),
        };
        let error = plan(&record, &shard(), &facts).expect_err("unread");
        assert_eq!(error.code, "staging_retire_failed");
    }
}

mod properties {
    //! The plan's invariants over generated records, shards and facts.

    use std::cell::Cell;
    use std::collections::BTreeSet;

    use proptest::prelude::*;

    use super::*;

    const PLATFORMS: [&str; 4] = [S1, "splunk", sysdig::PLATFORM, "harfanglab"];
    const TENANTS: [&str; 2] = ["lab", "prod"];
    const IDS: [&str; 4] = ["41", "42", "43", UUID];

    /// A fact: `false`, `true`, or unreadable.
    fn fact() -> impl Strategy<Value = Option<bool>> {
        prop_oneof![
            4 => Just(Some(false)),
            3 => Just(Some(true)),
            1 => Just(None),
        ]
    }

    /// A Sysdig binding as the record and the shard hold it.
    fn sysdig_json(id: &str, replaces: Option<&str>) -> Value {
        let mut shard = shard();
        shard
            .set_sysdig(T, &sysdig_binding(id, replaces))
            .expect("a Sysdig binding");
        shard.sysdig[T].clone()
    }

    /// One entry of a generated record: platform, tenant, id, where, its
    /// change (closed or not, merged or not), and the id it replaces.
    type Entry = (usize, usize, usize, u8, bool, bool, Option<usize>);

    fn entry() -> impl Strategy<Value = Entry> {
        (
            0..PLATFORMS.len(),
            0..TENANTS.len(),
            0..IDS.len(),
            0..3u8,
            any::<bool>(),
            any::<bool>(),
            prop::option::of(0..IDS.len()),
        )
    }

    /// What the facts answer: per tenant whether it accepts `RELEASE`, per
    /// platform and tenant whether the tip deploys the rule, and for each id
    /// the tip's and the index's answers.
    #[derive(Clone, Debug)]
    struct Answers {
        release: [Option<bool>; 2],
        tip_deploys: [[Option<bool>; 2]; 4],
        tip_derives: [Option<bool>; 4],
        owned_elsewhere: [Option<bool>; 4],
        /// Whether the tip's HarfangLab block is a `yara` one, per tenant.
        tip_yara: [bool; 2],
    }

    fn answers() -> impl Strategy<Value = Answers> {
        (
            [fact(), fact()],
            [
                [fact(), fact()],
                [fact(), fact()],
                [fact(), fact()],
                [fact(), fact()],
            ],
            [fact(), fact(), fact(), fact()],
            [fact(), fact(), fact(), fact()],
            any::<[bool; 2]>(),
        )
            .prop_map(
                |(release, tip_deploys, tip_derives, owned_elsewhere, tip_yara)| Answers {
                    release,
                    tip_deploys,
                    tip_derives,
                    owned_elsewhere,
                    tip_yara,
                },
            )
    }

    /// The id at *index* as *platform* can hold it: a state-backed
    /// platform's ids here are numbers; a derived one takes the UUID (a
    /// HarfangLab Sigma address) as it is.
    fn id_on(platform: &str, index: usize) -> &'static str {
        if stores_ids(platform) && IDS[index] == UUID {
            "44"
        } else {
            IDS[index]
        }
    }

    fn at(id: &str) -> usize {
        IDS.iter().position(|known| *known == id).unwrap_or(0)
    }

    fn build(
        entries: &[Entry],
        held: &[(usize, usize, usize, Option<usize>)],
    ) -> (DeploymentRecord, Shard) {
        let mut shard = shard();
        for &(platform, tenant, id, replaces) in held {
            let (platform, tenant, id) = (
                PLATFORMS[platform],
                TENANTS[tenant],
                id_on(PLATFORMS[platform], id),
            );
            if !stores_ids(platform) {
                // A shard holds no derived address.
                continue;
            }
            if platform == sysdig::PLATFORM {
                let binding = sysdig_binding(
                    id,
                    replaces.map(|at| id_on(platform, at)).filter(|r| *r != id),
                );
                shard.set_sysdig(tenant, &binding).expect("sets");
            } else {
                shard
                    .set(platform, tenant, &ExternalId::Text(id.to_owned()))
                    .expect("sets");
            }
        }
        let mut record = record();
        for &(platform, tenant, id, place, closed, merged, replaces) in entries {
            let (platform, tenant, id) = (
                PLATFORMS[platform],
                TENANTS[tenant],
                id_on(PLATFORMS[platform], id),
            );
            let change = Change {
                merged,
                ..change(if closed { 7 } else { 8 })
            };
            let replaces = replaces
                .map(|at| id_on(platform, at))
                .filter(|replaces| *replaces != id);
            let value = if platform == sysdig::PLATFORM {
                sysdig_json(id, replaces)
            } else {
                json!(id)
            };
            let listed = |list: Option<&Vec<Value>>| {
                let mut list = list.cloned().unwrap_or_default();
                list.push(value.clone());
                list
            };
            // An entry the record cannot hold (a displaced id on a derived
            // platform, a second binding) is skipped; the plan is asked only
            // of records that validate.
            match place {
                0 if platform == sysdig::PLATFORM => {
                    let binding = sysdig_binding(id, replaces);
                    let _ = record.bind_sysdig(tenant, &binding, change);
                }
                0 => {
                    let _ = record.bind(platform, tenant, &ExternalId::Text(id.to_owned()), change);
                }
                1 => {
                    let list = listed(record.displaced.get(platform).and_then(|t| t.get(tenant)));
                    let _ = record.set_displaced(platform, tenant, list);
                }
                _ => {
                    let list = listed(record.duplicates.get(platform).and_then(|t| t.get(tenant)));
                    let _ = record.set_duplicates(platform, tenant, list);
                }
            }
        }
        (record, shard)
    }

    fn scenario() -> impl Strategy<Value = (DeploymentRecord, Shard, Answers, Vec<u8>)> {
        (
            prop::collection::vec(entry(), 0..8),
            prop::collection::vec(
                (
                    0..PLATFORMS.len(),
                    0..TENANTS.len(),
                    0..IDS.len(),
                    prop::option::of(0..IDS.len()),
                ),
                0..4,
            ),
            answers(),
            prop::collection::vec(0..4u8, 0..12),
            any::<bool>(),
        )
            .prop_map(|(mut entries, held, answers, outcomes, chain)| {
                if chain {
                    // A chain on Sysdig's first tenant: a closed binding
                    // {43 replaces 42} over displaced [{42 replaces 41}].
                    let sysdig = PLATFORMS
                        .iter()
                        .position(|p| *p == sysdig::PLATFORM)
                        .unwrap_or(0);
                    entries.splice(
                        0..0,
                        [
                            (sysdig, 0, 2, 0, true, false, Some(1)),
                            (sysdig, 0, 1, 1, true, false, Some(0)),
                        ],
                    );
                }
                let (record, shard) = build(&entries, &held);
                (record, shard, answers, outcomes)
            })
    }

    fn outcome(code: u8) -> Outcome {
        [
            Outcome::Deleted,
            Outcome::Left,
            Outcome::Failed,
            Outcome::Unavailable,
        ][usize::from(code) % 4]
    }

    /// The rules the record's own JSON says *retirement*'s id replaces, in
    /// each place that holds it; none for a replaced rule, which the record
    /// holds no entry for.
    fn expected_replaces(record: &DeploymentRecord, retirement: &Retirement) -> Vec<String> {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        if platform != sysdig::PLATFORM {
            return Vec::new();
        }
        let binding = (retirement.held == Held::Binding).then(|| record.sysdig.get(tenant));
        let listed = [&record.displaced, &record.duplicates]
            .into_iter()
            .filter_map(|section| section.get(platform)?.get(tenant))
            .flatten();
        let mut out: Vec<String> = Vec::new();
        for entry in binding.flatten().into_iter().chain(listed) {
            let replaces = entry.get("replaces").and_then(Value::as_str);
            if let Some(replaces) = replaces.filter(|_| id_of(entry) == retirement.id)
                && !out.iter().any(|held| held == replaces)
            {
                out.push(replaces.to_owned());
            }
        }
        out
    }

    /// The rule the record's Sysdig binding on *tenant* itself says it
    /// replaces, whatever its lists say of the same id.
    fn binding_replaces<'r>(record: &'r DeploymentRecord, tenant: &str) -> Option<&'r str> {
        record.sysdig.get(tenant)?.get("replaces")?.as_str()
    }

    /// Whether *list* holds *id*.
    fn lists(list: Option<&Vec<Value>>, id: &str) -> bool {
        list.is_some_and(|list| list.iter().any(|item| id_of(item) == id))
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(512))]

        #[test]
        fn the_plan_holds_its_invariants((record, shard, answers, codes) in scenario()) {
            prop_assume!(record.validate().is_ok());
            let unread = Cell::new(false);
            let answer = |fact: Option<bool>| {
                fact.ok_or_else(|| {
                    unread.set(true);
                    "unreadable".to_owned()
                })
            };
            let tenant_at = |tenant: &str| usize::from(tenant == TENANTS[1]);
            let platform_at = |platform: &str| {
                PLATFORMS.iter().position(|known| *known == platform).unwrap_or(0)
            };
            let deploys = |platform: &str, tenant: &str| {
                answers.tip_deploys[platform_at(platform)][tenant_at(tenant)]
            };
            // What the tip deploys of *copy*: a YARA file only through a
            // `yara` block, a Sysdig rule of any name.
            let deploys_copy = |platform: &str, tenant: &str, copy: TipCopy| {
                deploys(platform, tenant).map(|deploys| {
                    deploys && (copy != TipCopy::YaraFile || answers.tip_yara[tenant_at(tenant)])
                })
            };
            // HarfangLab's ids here that are not derived are YARA files'.
            let copy_of = |platform: &str| {
                if platform == "harfanglab" {
                    TipCopy::YaraFile
                } else {
                    TipCopy::Any
                }
            };
            let asked_wrong = Cell::new(false);
            let facts = Facts {
                closed: &|change| change.number == 7,
                release_tenant: &|_, tenant| answer(answers.release[tenant_at(tenant)]),
                release_in_org: &|_, tenant| answer(answers.release[tenant_at(tenant)]),
                tip_deploys: &|platform, tenant, copy| {
                    let named = platform == sysdig::PLATFORM
                        && matches!(copy, TipCopy::SysdigRule { tuning: false, .. });
                    asked_wrong.set(asked_wrong.get() || (!named && copy != copy_of(platform)));
                    answer(deploys_copy(platform, tenant, copy))
                },
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, id| answer(answers.tip_derives[at(id)]),
                owned_elsewhere: &|_, _, id| answer(answers.owned_elsewhere[at(id)]),
            };
            let planned = plan(&record, &shard, &facts);
            prop_assert!(!asked_wrong.get());
            // A fact that cannot be read fails the record, and only then.
            prop_assert_eq!(planned.is_err(), unread.get(), "{:?}", planned);
            let Ok(planned) = planned else {
                return Ok(());
            };
            let mut seen = BTreeSet::new();
            for (index, retirement) in planned.retirements.iter().enumerate() {
                let (platform, tenant, id) =
                    (retirement.platform.as_str(), retirement.tenant.as_str(), retirement.id.as_str());
                prop_assert!(seen.insert((platform, tenant, id)), "{:?} twice", retirement);
                // A binding or a duplicate is never deleted unmarked.
                if !retirement.marker_required {
                    prop_assert!(
                        matches!(retirement.held, Held::Displaced | Held::Replaced),
                        "{:?}", retirement
                    );
                }
                for key in REPLACES {
                    prop_assert!(retirement.binding.get(key).is_none(), "{:?}", retirement);
                }
                prop_assert!(retirement.closed.iter().all(|change| !change.merged));
                // The link is the record's own, and the rule an entry
                // replaces is deleted before it, if at all.
                let expected = expected_replaces(&record, retirement);
                prop_assert_eq!(&retirement.replaces, &expected, "{:?}", retirement);
                // A cycle (each replacing the other) has no order to keep:
                // follow the links from this entry and see whether they come
                // back to it.
                let next = |at: &str| -> Vec<String> {
                    planned
                        .retirements
                        .iter()
                        .filter(|other| {
                            (other.platform.as_str(), other.tenant.as_str(), other.id.as_str())
                                == (platform, tenant, at)
                        })
                        .flat_map(|other| expected_replaces(&record, other))
                        .collect()
                };
                let mut reached: BTreeSet<String> = BTreeSet::new();
                let mut todo = expected.clone();
                while let Some(at) = todo.pop() {
                    if reached.insert(at.clone()) {
                        todo.extend(next(&at));
                    }
                }
                for replaces in expected.iter().filter(|_| !reached.contains(id)) {
                    let deleted_at = planned.retirements.iter().position(|other| {
                        (other.platform.as_str(), other.tenant.as_str(), other.id.as_str())
                            == (platform, tenant, replaces)
                            && other.action == Action::Delete
                    });
                    prop_assert!(deleted_at.is_none_or(|at| at < index), "{:?}", retirement);
                }
                // A kind mismatch is not production's: never left for it.
                if platform == "harfanglab"
                    && !derived(&record, platform, id)
                    && !answers.tip_yara[tenant_at(tenant)]
                {
                    prop_assert_ne!(retirement.action, Action::Leave(Left::Production));
                }
                if retirement.action != Action::Delete {
                    continue;
                }
                // Never the shard's: its binding, or the rule its Sysdig
                // binding replaces.
                prop_assert_ne!(shard.get(platform, tenant), Some(id));
                if platform == sysdig::PLATFORM {
                    let shard_replaces = shard.sysdig.get(tenant)
                        .and_then(|binding| binding.get("replaces"))
                        .and_then(Value::as_str);
                    prop_assert_ne!(shard_replaces, Some(id));
                    // Nor any while production's own replacement is pending.
                    prop_assert!(
                        shard_replaces.is_none()
                            || answers.release[tenant_at(tenant)] == Some(false),
                        "{:?}", retirement
                    );
                }
                prop_assert_ne!(answers.owned_elsewhere[at(id)], Some(true));
                // Never the record's own binding but through that binding.
                if retirement.held != Held::Binding {
                    prop_assert_ne!(record.get(platform, tenant), Some(id));
                }
                // Never what the tip deploys on a `RELEASE` tenant.
                if answers.release[tenant_at(tenant)] == Some(true) {
                    if derived(&record, platform, id) {
                        prop_assert_eq!(answers.tip_derives[at(id)], Some(false));
                    } else if retirement.held == Held::Duplicate
                        && platform == "harfanglab"
                        && shard.get(platform, tenant).is_none()
                    {
                        // A YARA duplicate production may yet adopt.
                        prop_assert_eq!(
                            deploys_copy(platform, tenant, TipCopy::YaraFile),
                            Some(false),
                            "{:?}", retirement
                        );
                    } else if retirement.held == Held::Binding
                        || (retirement.held == Held::Replaced
                            && planned.retirements.iter().any(|other| {
                                other.held == Held::Binding
                                    && (other.platform.as_str(), other.tenant.as_str()) == (platform, tenant)
                            })
                            && binding_replaces(&record, tenant) == Some(id))
                    {
                        // A binding, or the rule a retired binding replaces
                        // (planned first, so guarded even when a listed
                        // entry names it too): a listed entry's alone is its
                        // own ownership proof, also when it lists the
                        // binding's own id (#4859).
                        let replaces_shard = retirement.held == Held::Binding
                            && platform == sysdig::PLATFORM
                            && binding_replaces(&record, tenant) == shard.get(platform, tenant)
                            && shard.get(platform, tenant).is_some();
                        prop_assert!(
                            replaces_shard
                                || deploys_copy(platform, tenant, copy_of(platform)) == Some(false),
                            "{:?}", retirement
                        );
                    }
                }
            }
            // A merged change reported closed stays in its list.
            for (platform, tenant, change) in &planned.merged {
                prop_assert!(planned.record.changes_of(platform, tenant).contains(change));
            }
            // Settled whatever the outcomes, the record validates; an entry
            // whose delete failed or could not be checked is kept, and so is
            // the entry whose replaced rule it is; any other is forgotten.
            let outcomes: Vec<Outcome> = codes.iter().copied().map(outcome).collect();
            let settled = settle(&planned, &outcomes).expect("settles");
            if !settled.is_empty() {
                prop_assert!(settled.validate().is_ok(), "{:?}", settled.validate());
            }
            let kept_at = |index: usize| {
                match planned.retirements[index].action {
                    Action::Delete => matches!(
                        outcomes.get(index).copied().unwrap_or(Outcome::Failed),
                        Outcome::Failed | Outcome::Unavailable
                    ),
                    Action::Leave(left) => left == Left::Unfinished,
                }
            };
            // Kept down a chain: an entry whose replaced rule's retire was
            // kept is kept, and so is what replaces it.
            let mut kept_ids: BTreeSet<(String, String, String)> = BTreeSet::new();
            for (index, retirement) in planned.retirements.iter().enumerate() {
                let (platform, tenant, id) =
                    (retirement.platform.as_str(), retirement.tenant.as_str(), retirement.id.as_str());
                let expected = expected_replaces(&record, retirement);
                let kept = kept_at(index)
                    || expected.into_iter().any(|replaces| {
                        kept_ids.contains(&(platform.to_owned(), tenant.to_owned(), replaces))
                    });
                if kept {
                    kept_ids.insert((platform.to_owned(), tenant.to_owned(), id.to_owned()));
                }
                let displaced = lists(settled.displaced.get(platform).and_then(|t| t.get(tenant)), id);
                let duplicate = lists(settled.duplicates.get(platform).and_then(|t| t.get(tenant)), id);
                let held = match retirement.held {
                    Held::Binding => settled.get(platform, tenant) == Some(id),
                    Held::Displaced => displaced,
                    Held::Duplicate => duplicate,
                    // Not the record's: nothing holds it but the entry that
                    // replaces it.
                    Held::Replaced => continue,
                };
                if kept {
                    prop_assert!(held, "{:?} not kept", retirement);
                } else {
                    prop_assert!(!displaced && !duplicate, "{:?} not forgotten", retirement);
                    if retirement.held == Held::Binding {
                        prop_assert_ne!(settled.get(platform, tenant), Some(id));
                    }
                }
            }
        }
    }
}
