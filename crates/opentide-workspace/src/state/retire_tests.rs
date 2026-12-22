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
                json!({"id": "42", "name": "Former"}),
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

    /// What the facts answer: per tenant whether it accepts `RELEASE`, and
    /// for each id (and the rule) the tip's and the index's answers.
    #[derive(Clone, Debug)]
    struct Answers {
        release: [bool; 2],
        tip_deploys: Option<bool>,
        tip_derives: [Option<bool>; 4],
        owned_elsewhere: [Option<bool>; 4],
    }

    fn answers() -> impl Strategy<Value = Answers> {
        (
            any::<[bool; 2]>(),
            fact(),
            [fact(), fact(), fact(), fact()],
            [fact(), fact(), fact(), fact()],
        )
            .prop_map(
                |(release, tip_deploys, tip_derives, owned_elsewhere)| Answers {
                    release,
                    tip_deploys,
                    tip_derives,
                    owned_elsewhere,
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
        )
            .prop_map(|(entries, held, answers, outcomes)| {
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
            let facts = Facts {
                closed: &|change| change.number == 7,
                release_tenant: &|_, tenant| answers.release[tenant_at(tenant)],
                tip_deploys: &|_, _| answer(answers.tip_deploys),
                tip_derives: &|_, _, id| answer(answers.tip_derives[at(id)]),
                owned_elsewhere: &|_, _, id| answer(answers.owned_elsewhere[at(id)]),
            };
            let planned = plan(&record, &shard, &facts);
            // A fact that cannot be read fails the record, and only then.
            prop_assert_eq!(planned.is_err(), unread.get(), "{:?}", planned);
            let Ok(planned) = planned else {
                return Ok(());
            };
            let mut seen = BTreeSet::new();
            for retirement in &planned.retirements {
                let (platform, tenant, id) =
                    (retirement.platform.as_str(), retirement.tenant.as_str(), retirement.id.as_str());
                prop_assert!(seen.insert((platform, tenant, id)), "{:?} twice", retirement);
                prop_assert_eq!(retirement.marker_required, retirement.held != Held::Displaced);
                for key in REPLACES {
                    prop_assert!(retirement.binding.get(key).is_none(), "{:?}", retirement);
                }
                prop_assert!(retirement.closed.iter().all(|change| !change.merged));
                if retirement.action != Action::Delete {
                    continue;
                }
                // Never the shard's: its binding, or the rule it replaces.
                prop_assert!(!shard_holds(&shard, (platform, tenant, id)), "{:?}", retirement);
                prop_assert_ne!(answers.owned_elsewhere[at(id)], Some(true));
                // Never the record's own binding but through that binding.
                if retirement.held != Held::Binding {
                    prop_assert_ne!(planned.record.get(platform, tenant), Some(id));
                }
                // Never what the tip deploys on a `RELEASE` tenant.
                if answers.release[tenant_at(tenant)] {
                    if derived(&record, platform, id) {
                        prop_assert_eq!(answers.tip_derives[at(id)], Some(false));
                    } else if retirement.held == Held::Binding {
                        let replaces_shard = platform == sysdig::PLATFORM
                            && record.sysdig.get(tenant).and_then(|b| b.get("replaces")).and_then(Value::as_str)
                                == shard.get(platform, tenant)
                            && shard.get(platform, tenant).is_some();
                        prop_assert!(replaces_shard || answers.tip_deploys == Some(false), "{:?}", retirement);
                    }
                }
            }
            // A merged change reported closed stays in its list.
            for (platform, tenant, change) in &planned.merged {
                prop_assert!(planned.record.changes_of(platform, tenant).contains(change));
            }
            // Settled whatever the outcomes, the record validates, and an
            // entry whose delete failed or could not be checked is kept.
            let outcomes: Vec<Outcome> = codes.iter().copied().map(outcome).collect();
            let settled = settle(&planned, &outcomes).expect("settles");
            if !settled.is_empty() {
                prop_assert!(settled.validate().is_ok(), "{:?}", settled.validate());
            }
            for (index, retirement) in planned.retirements.iter().enumerate() {
                let kept = retirement.action == Action::Delete
                    && matches!(
                        outcomes.get(index).copied().unwrap_or(Outcome::Failed),
                        Outcome::Failed | Outcome::Unavailable
                    );
                if !kept {
                    continue;
                }
                let (platform, tenant, id) =
                    (retirement.platform.as_str(), retirement.tenant.as_str(), retirement.id.as_str());
                let held = match retirement.held {
                    Held::Binding => settled.get(platform, tenant) == Some(id),
                    Held::Replaced => settled.get(platform, tenant).is_some(),
                    Held::Displaced => lists(settled.displaced.get(platform).and_then(|t| t.get(tenant)), id),
                    Held::Duplicate => lists(settled.duplicates.get(platform).and_then(|t| t.get(tenant)), id),
                };
                prop_assert!(held, "{:?} not kept", retirement);
            }
        }
    }
}
