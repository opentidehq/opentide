//! Random histories of deploys, against tenants that remember.
//!
//! **What is checked.** People open, push, merge and close pull requests on a
//! rules repository, and each time the job that `opentide setup ci github`
//! writes runs: the real `opentide deploy` and `opentide deploy
//! retire-staging`, with the real connectors, on a git repository. Only the
//! tenants are not real: each is a vendor in memory
//! (`crates/testdata/vendors/`) that keeps the rules it is sent, so that what
//! one job leaves behind, the next one finds. After every job the laws of
//! `deploy_model/laws.rs` must hold, in short:
//!
//! 1. a rule a person made is left alone;
//! 2. no job stops a rule production runs, not for a moment;
//! 3. a tenant has one copy of a rule for each branch that deploys it;
//! 4. the deployment state names every copy;
//! 5. production holds what an empty tenant would, deployed from the default
//!    branch;
//! 6. a job run again changes nothing;
//! 7. staging holds nothing of a closed pull request;
//! 8. after a crash, one more run reaches what a run that never crashed
//!    does;
//! 9. the report says what happened;
//! 10. staging holds what the open pull requests say;
//! 11. the deployment state names every policy a job put a rule in.
//!
//! Law 8 has no code of its own: `next job: request 2 killed` cuts a job off
//! in the middle, the history ends by running it again, and the other laws
//! must then hold.
//!
//! **When it fails**, the message holds the shortest history that still
//! breaks the same law, one step a line, what every job of it sent and said,
//! and the command that plays it again. The history can be pasted into
//! `deploy_model/pinned.rs` as it is: under `KNOWN` while the bug is open (the
//! entry must then fail, so it cannot outlive its bug), under `FIXED` once it
//! is not.
//!
//! A history that loses an answer is played again with a gateway's `504` in
//! its place (`ops::behind_a_gateway`): the tenant took the request there too,
//! and the connector sends it again where it may.
//!
//! **How many.** A pull request plays the same few histories each time
//! ([`FEW`] for each platform and layout), and a push to a base branch
//! [`HISTORIES`]. The nightly plays others:
//! `OPENTIDE_DEPLOY_MODEL_HISTORIES` is their number, and
//! `OPENTIDE_DEPLOY_MODEL_SEED` the seed of the first. A seed plays another
//! history on each platform and layout, and a run plays every kind of step
//! ([`FLOOR`]).
//!
//! **To add a platform**: a vendor in `crates/testdata/vendors/`, written
//! from what the vendor answers and never from what its connector reads, a
//! row in `deploy_model/platforms.rs`, and a test below.
//!
//! **What it cannot find**, since the model leaves it out: jobs that run at
//! once, GitLab's and Azure's pipelines, a pull request that edits the
//! configuration, the name-keyed definitions (Sysdig's Falco macros and lists,
//! Splunk's macros), a person who edits a policy or tunes a rule in Sysdig's
//! console, and whatever a vendor does that its recordings and specification
//! do not say.
//!
//! **Whether it finds bugs** was checked by putting fixed ones back, one at a
//! time: `deploy_model/pinned.rs`, `FIXED`.

#![cfg(unix)]
#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test: a failed set-up is a failure"
)]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "../../testdata/vendors/mod.rs"]
mod vendors;

#[path = "deploy_model/laws.rs"]
mod laws;
#[path = "deploy_model/ops.rs"]
mod ops;
#[path = "deploy_model/pinned.rs"]
mod pinned;
#[path = "deploy_model/pipeline.rs"]
mod pipeline;
#[path = "deploy_model/platforms.rs"]
mod platforms;
#[path = "deploy_model/repository.rs"]
mod repository;
#[path = "deploy_model/rules.rs"]
mod rules;
#[path = "deploy_model/wire.rs"]
mod wire;
#[path = "deploy_model/world.rs"]
mod world;

use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Mutex, PoisonError};

use laws::Fault;
use ops::{Op, draw, text};
use pinned::{FIXED, KNOWN, Known};
use pipeline::Layout;
use platforms::{
    BITDEFENDER, CARBON_BLACK_CLOUD, CROWDSTRIKE, DATADOG, ELASTIC, EXABEAM, GOOGLE_SECOPS,
    GRAYLOG, HARFANGLAB, MICROSOFT_DEFENDER, Platform, SENTINEL, SENTINEL_ONE, SPLUNK, SYSDIG,
};
use world::World;

/// Histories played for each platform and layout, unless the environment
/// says otherwise.
const HISTORIES: u64 = 12;
/// Of them, those a test of its own plays: short enough for a pull request
/// (`scripts/ci/slow_tests.py`).
const FEW: u64 = 3;
/// How many tests share [`FIXED`]: each stays short enough for a pull request.
const FIXED_PARTS: usize = 8;
/// Steps of a random history.
const STEPS: usize = 8;
/// How often a run of [`HISTORIES`] or more plays each kind of step at
/// least, for each platform: a step that never applies checks nothing.
const FLOOR: usize = 2;

/// A law a history broke.
struct Broken {
    /// Which.
    law: &'static str,
    /// How.
    how: String,
    /// What every job of the history did, up to there.
    story: String,
}

impl std::fmt::Display for Broken {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let Self { law, how, story } = self;
        write!(f, "law {law}\n{how}\n\nwhat happened:\n{story}")
    }
}

/// How often each kind of step applied, by its word.
type Applied = BTreeMap<&'static str, usize>;

/// Held while a history plays: its wire is every connector's of the process.
static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

/// Plays *history*, brings it to rest, and checks the laws after each job:
/// the first law broken, if any. A panic of the code under test, or of a
/// vendor asked something it does not model, breaks them all.
fn broken(platform: &'static Platform, layout: Layout, history: &[Op]) -> Option<Broken> {
    broken_counting(platform, layout, history, &mut Applied::new())
}

/// [`broken`], which adds the steps that applied to *applied*.
fn broken_counting(
    platform: &'static Platform,
    layout: Layout,
    history: &[Op],
    applied: &mut Applied,
) -> Option<Broken> {
    let _alone = ONE_AT_A_TIME.lock().unwrap_or_else(PoisonError::into_inner);
    let mut story = String::new();
    let played = catch_unwind(AssertUnwindSafe(|| {
        let mut world = World::new(platform, layout);
        for op in history {
            // A step that does not apply is skipped.
            let Ok(ran) = world.play(*op) else {
                continue;
            };
            // Trouble counts when a job meets it.
            if !matches!(op, Op::Trouble(..)) {
                *applied.entry(op.word()).or_default() += 1;
            }
            if let Some(ran) = ran {
                if let Some(met) = ran.met {
                    *applied.entry(ops::trouble(met)).or_default() += 1;
                }
                story.push_str(&format!("{op}, {ran}"));
                laws::after_a_job(&world, &ran)?;
            }
        }
        while let Some(ran) = world.rest() {
            story.push_str(&format!("at the end, {ran}"));
            laws::after_a_job(&world, &ran)?;
        }
        laws::at_rest(&world)
    }));
    let Fault { law, how } = match played {
        Ok(verdict) => verdict.err()?,
        Err(panic) => {
            let text = panic.downcast_ref::<String>().cloned();
            let text = text.or_else(|| panic.downcast_ref::<&str>().map(ToString::to_string));
            Fault {
                law: "nothing panics",
                how: text.unwrap_or_default(),
            }
        }
    };
    Some(Broken { law, how, story })
}

/// The bug of [`KNOWN`] that *broken* shows, after *history* on *platform*:
/// without any one kind of step the bug takes, the history does not show it.
fn known(
    platform: &'static Platform,
    layout: Layout,
    history: &[Op],
    found: &Broken,
) -> Option<&'static Known> {
    let mut known = KNOWN.iter();
    known.find(|known| {
        known.explains(platform, history, &found.how)
            && known.needed().into_iter().all(|kind| {
                let others = history.iter().copied().filter(|op| op.kind() != kind);
                let without = broken(platform, layout, &others.collect::<Vec<_>>());
                without.is_none_or(|it| !known.says.iter().all(|part| it.how.contains(part)))
            })
    })
}

/// The shortest history found by dropping steps one at a time while it
/// breaks the same law as *found* and for no reason [`KNOWN`] holds, and how
/// it breaks it: an unknown bug must not shrink into another.
fn shrink(
    platform: &'static Platform,
    layout: Layout,
    mut history: Vec<Op>,
    mut found: Broken,
) -> (Vec<Op>, Broken) {
    let mut at = 0;
    while at < history.len() {
        let mut shorter = history.clone();
        shorter.remove(at);
        let same = broken(platform, layout, &shorter).filter(|broken| {
            broken.law == found.law && known(platform, layout, &shorter, broken).is_none()
        });
        if let Some(broken) = same {
            (history, found) = (shorter, broken);
            at = 0;
        } else {
            at += 1;
        }
    }
    (history, found)
}

/// The number the environment's *variable* holds, or *otherwise*.
fn number(variable: &str, otherwise: u64) -> u64 {
    let given = std::env::var(variable).ok();
    given.map_or(otherwise, |text| text.parse().unwrap())
}

/// Plays random histories of *platform*, and fails on the first that breaks
/// a law for a reason [`KNOWN`] does not hold, or when a kind of step was
/// hardly played.
fn random_histories_keep_the_laws(platform: &'static Platform) {
    let first = number("OPENTIDE_DEPLOY_MODEL_SEED", 0);
    let count = number("OPENTIDE_DEPLOY_MODEL_HISTORIES", HISTORIES);
    histories_keep_the_laws(platform, first, count);
}

/// Plays the *count* histories of *platform* from the seed *first* on.
fn histories_keep_the_laws(platform: &'static Platform, first: u64, count: u64) {
    let mut applied = Applied::new();
    for layout in platform.layouts() {
        for seed in first..first + count {
            let drawn = draw(platform, layout, seed, STEPS);
            let behind = ops::behind_a_gateway(&drawn);
            for history in std::iter::once(drawn).chain(behind) {
                let Some(broken) = broken_counting(platform, layout, &history, &mut applied) else {
                    continue;
                };
                if let Some(known) = known(platform, layout, &history, &broken) {
                    println!("{layout:?}, seed {seed}: known. {}", known.bug);
                    continue;
                }
                let (history, broken) = shrink(platform, layout, history, broken);
                panic!(
                    "{id}, {layout:?}, seed {seed}: this history breaks a law\n\n{}\n{broken}\n\
                     play it again: OPENTIDE_DEPLOY_MODEL_SEED={seed} \
                     OPENTIDE_DEPLOY_MODEL_HISTORIES=1 cargo test --locked -p opentide-cli --test \
                     deploy_model random_histories_of_{id}",
                    text(&history),
                    id = platform.id,
                );
            }
        }
    }
    println!("{}: steps played: {applied:?}", platform.id);
    if count < HISTORIES {
        return;
    }
    for step in ops::words().chain([ops::GATEWAY]) {
        let times = applied.get(step).copied().unwrap_or_default();
        assert!(
            times >= FLOOR,
            "{}: `{step}` applied {times} times in {count} histories a layout, of {FLOOR} at \
             least: `draw` deals steps that do not apply",
            platform.id
        );
    }
}

/// Two tests for each platform: its first [`FEW`] histories, and all of them.
macro_rules! platforms {
    ($($few:ident, $all:ident = $platform:ident),+ $(,)?) => {
        $(
            #[test]
            fn $few() {
                histories_keep_the_laws(&$platform, 0, FEW);
            }

            #[test]
            fn $all() {
                random_histories_keep_the_laws(&$platform);
            }
        )+
    };
}

platforms! {
    a_few_histories_of_bitdefender, random_histories_of_bitdefender = BITDEFENDER,
    a_few_histories_of_carbon_black_cloud, random_histories_of_carbon_black_cloud = CARBON_BLACK_CLOUD,
    a_few_histories_of_crowdstrike, random_histories_of_crowdstrike = CROWDSTRIKE,
    a_few_histories_of_datadog, random_histories_of_datadog = DATADOG,
    a_few_histories_of_sentinel, random_histories_of_sentinel = SENTINEL,
    a_few_histories_of_sentinel_one, random_histories_of_sentinel_one = SENTINEL_ONE,
    a_few_histories_of_elastic, random_histories_of_elastic = ELASTIC,
    a_few_histories_of_exabeam, random_histories_of_exabeam = EXABEAM,
    a_few_histories_of_google_secops, random_histories_of_google_secops = GOOGLE_SECOPS,
    a_few_histories_of_microsoft_defender, random_histories_of_microsoft_defender = MICROSOFT_DEFENDER,
    a_few_histories_of_harfanglab, random_histories_of_harfanglab = HARFANGLAB,
    a_few_histories_of_splunk, random_histories_of_splunk = SPLUNK,
    a_few_histories_of_graylog, random_histories_of_graylog = GRAYLOG,
    a_few_histories_of_sysdig, random_histories_of_sysdig = SYSDIG,
}

/// Sysdig finds a rule by its name: a copy left under an old name when the state
/// was lost is an orphan its specification accepts, so "disabled" is no lie.
#[test]
fn a_copy_lost_under_an_old_name_makes_no_report_a_lie() {
    let history = "push 1: new a
                   merge 1
                   push 1: rename 3 a
                   lose the state
                   push 1: disable a
                   merge 1";
    let broken = broken(&SYSDIG, Layout::TwoNames, &ops::history(history));
    assert!(broken.is_none(), "{}", broken.unwrap());
}

/// opentide leaves no policy that no deployment state records: a rule disabled
/// after the state was lost goes on running there, and the job warns of it
/// (`sysdig_policy_unrecorded`), so "disabled" is no lie.
#[test]
fn a_policy_lost_with_the_state_makes_no_report_a_lie() {
    let history = "push 1: new a
                   lose the state
                   push 1: edit a
                   push 1: disable a
                   merge 1";
    let broken = broken(&SYSDIG, Layout::TwoNames, &ops::history(history));
    assert!(broken.is_none(), "{}", broken.unwrap());
}

/// A pull request puts a rule on the tenant again that the branch retired, and
/// the state is lost. Nothing names that copy any more: not the branch's file
/// either, where a rule's address comes from it, since the rule is retired.
#[test]
fn a_copy_of_a_retired_rule_is_lost_with_the_state() {
    let history = "push 1: new a
                   push 1: retire a
                   merge 1
                   push 3: edit a
                   lose the state";
    let platforms = [
        &SENTINEL,
        &MICROSOFT_DEFENDER,
        &SPLUNK,
        &ELASTIC,
        &HARFANGLAB,
        &CARBON_BLACK_CLOUD,
    ];
    for platform in platforms {
        for layout in platform.layouts() {
            let broken = broken(platform, layout, &ops::history(history));
            assert!(broken.is_none(), "{}: {}", platform.id, broken.unwrap());
        }
    }
}

/// Production's rule turned from Sigma to YARA, and its Sigma rule there is a
/// person's to remove. It stays so while a pull request turns the rule back:
/// that job writes to staging alone.
#[test]
fn a_change_of_kind_that_a_pull_request_takes_back_leaves_production_alone() {
    let history = "push 1: new a
                   merge 1
                   push 1: toggle field a
                   merge 1
                   push 1: toggle field a";
    for layout in HARFANGLAB.layouts() {
        for history in [history, &format!("{history}\nmerge 1")] {
            let broken = broken(&HARFANGLAB, layout, &ops::history(history));
            assert!(broken.is_none(), "{layout:?}: {}", broken.unwrap());
        }
    }
}

/// A pull request makes a rule again that a person deleted, and closes. While
/// production's shard is lost, the cleanup leaves that copy to production, and
/// the record forgets it (docs/cli/deploy-cleanup.md, "deploy retire-staging", 3). The
/// rule's next production job finds it by its marker, and makes no second one.
#[test]
fn a_copy_left_to_production_after_a_lost_state_is_found_again() {
    let left = "push 1: new a
                merge 1
                push 1: edit a
                lose the state
                a person deletes a on tenant 0
                run again
                close 1";
    let found = format!("{left}\npush 2: edit a\nmerge 2");
    let platforms = [
        &SENTINEL_ONE,
        &GRAYLOG,
        &BITDEFENDER,
        &EXABEAM,
        &DATADOG,
        &CROWDSTRIKE,
    ];
    for platform in platforms {
        for history in [left, &found] {
            let broken = broken(platform, Layout::TwoNames, &ops::history(history));
            assert!(broken.is_none(), "{}: {}", platform.id, broken.unwrap());
        }
    }
}

#[test]
fn known_failures_still_fail() {
    for known in &KNOWN {
        for platform in known.platforms {
            let history = ops::history(known.history);
            let broken = broken(platform, known.layout, &history);
            let as_known = |broken: &Broken| known.explains(platform, &history, &broken.how);
            assert!(
                broken.as_ref().is_some_and(as_known),
                "{}: fixed? Then move this entry of `KNOWN` to `FIXED`: {}\n\n{}",
                platform.id,
                known.bug,
                broken.map_or("no law is broken".to_owned(), |broken| broken.to_string())
            );
        }
    }
}

/// One test for each part of [`FIXED`].
macro_rules! fixed {
    ($($name:ident = $part:literal),+ $(,)?) => {
        $(
            #[test]
            fn $name() {
                fixed_bugs_stay_fixed($part);
            }
        )+

        /// Every fixed bug is in a part that a test plays.
        #[test]
        fn the_parts_are_every_fixed_bug() {
            let parts: Vec<usize> = vec![$($part),+];
            assert_eq!(parts, (0..FIXED_PARTS).collect::<Vec<_>>());
        }
    };
}

fixed! {
    fixed_bugs_stay_fixed_part_0 = 0,
    fixed_bugs_stay_fixed_part_1 = 1,
    fixed_bugs_stay_fixed_part_2 = 2,
    fixed_bugs_stay_fixed_part_3 = 3,
    fixed_bugs_stay_fixed_part_4 = 4,
    fixed_bugs_stay_fixed_part_5 = 5,
    fixed_bugs_stay_fixed_part_6 = 6,
    fixed_bugs_stay_fixed_part_7 = 7,
}

/// Plays each history of [`FIXED`], on each of its platforms, whose place in
/// the list is *part* modulo [`FIXED_PARTS`].
fn fixed_bugs_stay_fixed(part: usize) {
    let all = FIXED.iter().flat_map(|fixed| {
        fixed
            .platforms
            .iter()
            .map(move |platform| (fixed, platform))
    });
    for (fixed, platform) in all.skip(part).step_by(FIXED_PARTS) {
        let history = ops::history(fixed.history);
        if let Some(broken) = broken(platform, fixed.layout, &history) {
            panic!(
                "{}, {:?}: back again: {}\n\n{}\n{broken}\nplay it again: cargo test \
                 --locked -p opentide-cli --test deploy_model fixed_bugs_stay_fixed_part_{part}",
                platform.id,
                fixed.layout,
                fixed.bug,
                text(&history)
            );
        }
    }
}

#[test]
fn a_history_reads_back_from_its_text() {
    for seed in 0..500 {
        let history = draw(&SYSDIG, Layout::Separate, seed, 40);
        assert_eq!(ops::history(&text(&history)), history);
    }
}
