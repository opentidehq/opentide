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
    tip_deploys: bool,
    tip_derives: bool,
    owned_elsewhere: bool,
}

fn planned(record: &DeploymentRecord, shard: &Shard, given: &Given) -> Plan {
    let facts = Facts {
        closed: &|change| change.number == 7,
        release_tenant: &|_, _| given.release,
        tip_deploys: &|_, _| Ok(given.tip_deploys),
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

/// A Sysdig binding that replaces the shard's own rule ({43, replaces 42}
/// over 42) is not protected by the guard: production deploys the shard's
/// id, so the record's new rule is deleted on abandon, and 42 is left.
#[test]
fn a_sysdig_replacement_of_the_shards_rule_is_deleted_on_a_release_tenant() {
    let given = Given {
        release: true,
        tip_deploys: true,
        ..Given::default()
    };
    let mut on_42 = shard();
    on_42
        .set_sysdig(T, &sysdig_binding("42", None))
        .expect("sets");
    for (replaces, expected) in [
        (Some("42"), Action::Delete),
        (Some("41"), Action::Leave(Left::Production)),
        (None, Action::Leave(Left::Production)),
    ] {
        let mut record = record();
        record
            .bind_sysdig(T, &sysdig_binding("43", replaces), change(7))
            .expect("binds");
        let plan = planned(&record, &on_42, &given);
        assert_eq!(
            actions(&plan),
            [(Held::Binding, "43", expected)],
            "{replaces:?}"
        );
        assert_eq!(plan.retirements[0].binding["id"], json!("43"));
    }
    // Over a shard that binds nothing, a new rule the tip deploys is
    // production's: no replacement to match.
    let mut record = record();
    record
        .bind_sysdig(T, &sysdig_binding("43", None), change(7))
        .expect("binds");
    assert_eq!(
        actions(&planned(&record, &shard(), &given)),
        [(Held::Binding, "43", Action::Leave(Left::Production))]
    );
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
        release_tenant: &|_, _| false,
        tip_deploys: &|_, _| Ok(false),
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
    let none2: &dyn Fn(&str, &str) -> Answer = &|_, _| Ok(false);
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
                release_tenant: &|_, _| false,
                tip_deploys: none2,
                tip_derives: none3,
                owned_elsewhere: unread3,
            },
        ),
        (
            "tip, state-backed",
            bound(S1, "41", &[change(7)]),
            Facts {
                closed: &|_| true,
                release_tenant: &|_, _| true,
                tip_deploys: unread,
                tip_derives: none3,
                owned_elsewhere: none3,
            },
        ),
        (
            "tip, derived",
            derived.clone(),
            Facts {
                closed: &|_| true,
                release_tenant: &|_, _| true,
                tip_deploys: none2,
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
        release_tenant: &|_, _| false,
        tip_deploys: unread,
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

mod properties {
    //! The plan's invariants over generated records and shards.

    use proptest::prelude::*;

    use super::*;

    const PLATFORMS: [&str; 3] = [S1, "splunk", sysdig::PLATFORM];
    const IDS: [&str; 3] = ["41", "42", "43"];

    /// A record and a shard over three platforms, two tenants and three ids.
    fn record_and_shard() -> impl Strategy<Value = (DeploymentRecord, Shard, bool)> {
        let binding = (0..3usize, 0..2usize, 0..3usize, any::<bool>(), 0..4usize);
        (
            prop::collection::vec(binding, 0..6),
            prop::collection::vec((0..3usize, 0..2usize, 0..3usize), 0..4),
            any::<bool>(),
        )
            .prop_map(|(bindings, held, release)| {
                let tenant = |at: usize| ["lab", "prod"][at];
                let mut shard = shard();
                for (platform, at, id) in held {
                    let (platform, id) = (PLATFORMS[platform], IDS[id]);
                    if platform == sysdig::PLATFORM {
                        let _ = shard.set_sysdig(tenant(at), &sysdig_binding(id, None));
                    } else {
                        let _ = shard.set(platform, tenant(at), &ExternalId::Text(id.to_owned()));
                    }
                }
                let mut record = record();
                for (platform, at, id, closed, extra) in bindings {
                    let (platform, id) = (PLATFORMS[platform], IDS[id]);
                    let number = if closed { 7 } else { 8 };
                    match extra {
                        0 if platform == sysdig::PLATFORM => {
                            let replaces = shard.get(platform, tenant(at)).map(str::to_owned);
                            let _ = record.bind_sysdig(
                                tenant(at),
                                &sysdig_binding(id, replaces.as_deref()),
                                change(number),
                            );
                        }
                        1 if platform != "splunk" => {
                            let _ = record.set_displaced(platform, tenant(at), vec![json!(id)]);
                        }
                        2 => {
                            let _ = record.set_duplicates(platform, tenant(at), vec![json!(id)]);
                        }
                        _ if platform == sysdig::PLATFORM => {
                            let _ = record.bind_sysdig(
                                tenant(at),
                                &sysdig_binding(id, None),
                                change(number),
                            );
                        }
                        _ => {
                            let _ = record.bind(
                                platform,
                                tenant(at),
                                &ExternalId::Text(id.to_owned()),
                                change(number),
                            );
                        }
                    }
                }
                (record, shard, release)
            })
    }

    proptest! {
        /// Never the shard's id on its platform and tenant; never without
        /// the marker check but for a `displaced` id; and a delete only once
        /// per id.
        #[test]
        fn the_plan_never_deletes_what_the_shard_binds((record, shard, release) in record_and_shard()) {
            prop_assume!(record.validate().is_ok());
            let facts = Facts {
                closed: &|change| change.number == 7,
                release_tenant: &|_, _| release,
                tip_deploys: &|_, _| Ok(false),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            };
            let plan = plan(&record, &shard, &facts).expect("plans");
            let mut seen = std::collections::HashSet::new();
            for retirement in &plan.retirements {
                let key = (&retirement.platform, &retirement.tenant, &retirement.id);
                prop_assert!(seen.insert(key), "{retirement:?} twice");
                prop_assert_eq!(retirement.marker_required, retirement.held != Held::Displaced);
                if retirement.action == Action::Delete {
                    prop_assert_ne!(
                        shard.get(&retirement.platform, &retirement.tenant),
                        Some(retirement.id.as_str()),
                        "{:?}", retirement
                    );
                }
            }
        }
    }
}
