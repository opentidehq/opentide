//! A rule's inflight id record: the fold into its shard, the replay onto the
//! default branch's copy, and the retire of what closed changes held
//! (deployment-state, "Folding into the shards", "Concurrency", "Closed
//! without merging").

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use opentide_workspace::MemoryFs;
use opentide_workspace::state::fold::{self, ChangeStates, Folded, Merged, Outcome as Fate};
use opentide_workspace::state::inflight::{Change, DeploymentRecord};
use opentide_workspace::state::replay::replay_deployment;
use opentide_workspace::state::retire::{self, Action, Held, Left, Outcome, Plan, Retirement};
use opentide_workspace::state::shard::StateError;
use opentide_workspace::state::shard::{Shard, state_dir};
use opentide_workspace::state::{stores_ids, sysdig};
use serde_json::Value;

use super::{
    ROOT, Verdict, ensure, hold, id_of, keeps, leaves, load, no_id_lost, open_kept, outcomes,
    read_deployment, record_path, replaces_of,
};
use crate::generate::Draw;
use crate::generate::inflight::{self, Facts, PLACES, UUID, state_text, worn};

/// A platform, a tenant and an id (or an address) there.
type Id = (String, String, String);

/// A record's lists of ids.
#[derive(Clone, Copy)]
enum List {
    Displaced,
    Duplicates,
}

/// What the forge, the tenants and the tip say of a record.
struct Answers {
    facts: Facts,
    states: ChangeStates,
}

impl Answers {
    fn draw(draw: &mut Draw<'_, '_>) -> Self {
        Self::of(inflight::facts(draw))
    }

    fn of(facts: Facts) -> Self {
        let states = ChangeStates::parse(&facts.text).unwrap_or_default();
        Self { facts, states }
    }

    fn ask(&self, change: &Change) -> Merged {
        self.states.ask(change)
    }

    fn closed(&self, change: &Change) -> bool {
        self.ask(change) == Merged::Closed
    }

    fn release(&self, platform: &str, tenant: &str) -> Option<bool> {
        self.facts.answer(&format!("release|{platform}|{tenant}"))
    }

    fn deploys(&self, platform: &str, tenant: &str) -> Option<bool> {
        self.facts.answer(&format!("deploys|{platform}|{tenant}"))
    }

    fn targets(&self, platform: &str, tenant: &str) -> Option<bool> {
        self.facts.answer(&format!("targets|{platform}|{tenant}"))
    }

    fn derives(&self, platform: &str, tenant: &str, id: &str) -> Option<bool> {
        self.facts
            .answer(&format!("derives|{platform}|{tenant}|{id}"))
    }

    fn elsewhere(&self, platform: &str, tenant: &str, id: &str) -> Option<bool> {
        self.facts
            .answer(&format!("elsewhere|{platform}|{tenant}|{id}"))
    }

    fn fold(&self, record: &mut DeploymentRecord, shard: &mut Shard) -> Result<Folded, StateError> {
        fold::fold(
            record,
            shard,
            &|change| self.ask(change),
            &|platform, tenant| self.release(platform, tenant) == Some(true),
            self.facts.tip_version,
            &|platform, tenant, id| self.derives(platform, tenant, id) == Some(true),
        )
    }

    /// The retire's plan, and whether a fact it asked for could not be read.
    fn plan(&self, record: &DeploymentRecord, shard: &Shard) -> (Result<Plan, StateError>, bool) {
        let unread = Cell::new(false);
        let answer = |fact: Option<bool>| {
            fact.ok_or_else(|| {
                unread.set(true);
                "it could not be read".to_owned()
            })
        };
        let plan = retire::plan(
            record,
            shard,
            &retire::Facts {
                closed: &|change| self.closed(change),
                release_tenant: &|p, t| answer(self.release(p, t)),
                tip_deploys: &|p, t| answer(self.deploys(p, t)),
                tip_targets: &|p, t| answer(self.targets(p, t)),
                tip_derives: &|p, t, id| answer(self.derives(p, t, id)),
                owned_elsewhere: &|p, t, id| answer(self.elsewhere(p, t, id)),
            },
        );
        (plan, unread.get())
    }
}

/// A rule's record, its shard (another run's state of the same places) and
/// the answers; `None` when the record does not read.
fn scene(draw: &mut Draw<'_, '_>) -> Option<(DeploymentRecord, Shard, Answers)> {
    let side = inflight::side(draw, PLACES);
    let held = inflight::related(draw, &side, PLACES);
    let answers = Answers::draw(draw);
    let shard = read_shard(inflight::shard_json(&held).map(|value| state_text(&value)));
    hold(
        "inflight_reader",
        shard.as_ref().map(|_| ()).map_err(ToString::to_string),
    );
    let file = worn(draw, &inflight::deployment_json(&side)?);
    let record = load(read_deployment, &file)?;
    Some((record, shard.ok()?, answers))
}

/// The rule's shard, `text`, or the one a rule has with no file.
fn read_shard(text: Option<String>) -> Result<Shard, StateError> {
    let fs = MemoryFs::new();
    if let Some(text) = text {
        fs.write(
            state_dir(Path::new(ROOT)).join(format!("{UUID}.json")),
            text,
        );
    }
    Shard::load(&fs, Path::new(ROOT), UUID)
}

fn triple(platform: &str, tenant: &str, id: &str) -> Id {
    (platform.to_owned(), tenant.to_owned(), id.to_owned())
}

/// Each `(platform, tenant, binding)` of a list.
fn listed(record: &DeploymentRecord, list: List) -> Vec<(&str, &str, &Value)> {
    let section = match list {
        List::Displaced => &record.displaced,
        List::Duplicates => &record.duplicates,
    };
    let mut out = Vec::new();
    for (platform, tenants) in section {
        for (tenant, bindings) in tenants {
            out.extend(
                bindings
                    .iter()
                    .map(|binding| (platform.as_str(), tenant.as_str(), binding)),
            );
        }
    }
    out
}

/// Whether `list` holds `id` on `tenant` of `platform`.
fn lists(
    record: &DeploymentRecord,
    list: List,
    (platform, tenant, id): (&str, &str, &str),
) -> bool {
    listed(record, list)
        .iter()
        .any(|(p, t, binding)| (*p, *t, id_of(binding)) == (platform, tenant, id))
}

/// Every id a record holds: bound, `displaced` or in `duplicates`.
fn held(record: &DeploymentRecord) -> BTreeSet<Id> {
    let bound = record.platforms.iter().flat_map(|(platform, tenants)| {
        tenants
            .iter()
            .map(move |(tenant, id)| triple(platform, tenant, id))
    });
    let lists = [List::Displaced, List::Duplicates]
        .into_iter()
        .flat_map(|list| listed(record, list))
        .map(|(platform, tenant, binding)| triple(platform, tenant, id_of(binding)));
    bound.chain(lists).collect()
}

/// The rules the Sysdig objects of `bindings` replace, by tenant.
fn replaced<'v>(bindings: impl Iterator<Item = (&'v String, &'v Value)>) -> BTreeSet<Id> {
    bindings
        .filter_map(|(tenant, object)| Some(triple(sysdig::PLATFORM, tenant, replaces_of(object)?)))
        .collect()
}

/// Every id a shard holds: bound, or replaced by a Sysdig binding.
fn held_by_shard(shard: &Shard) -> BTreeSet<Id> {
    let mut out = replaced(shard.sysdig.iter());
    for (platform, tenants) in &shard.platforms {
        out.extend(
            tenants
                .iter()
                .map(|(tenant, id)| triple(platform, tenant, id)),
        );
    }
    out
}

/// `record` and `shard` as their files are: `None` is no file.
fn files(record: &DeploymentRecord, shard: &Shard) -> (Option<String>, Option<String>) {
    let bound = !shard.platforms.is_empty();
    (record.render().ok(), shard.render().ok().filter(|_| bound))
}

// ---- The fold ----

pub(super) fn fold(draw: &mut Draw<'_, '_>) {
    let Some((record, shard, answers)) = scene(draw) else {
        return;
    };
    let (mut next, mut next_shard) = (record.clone(), shard.clone());
    let folded = match answers.fold(&mut next, &mut next_shard) {
        Ok(folded) => folded,
        Err(error) => {
            return hold(
                "inflight_fold",
                Err(format!("a record that reads: {error}")),
            );
        }
    };
    let (before, after) = ((&record, &shard), (&next, &next_shard));
    hold("inflight_fold_ids", keeps_ids(before, after, &folded));
    hold(
        "inflight_fold_rules",
        by_the_rules(before, after, &folded, &answers),
    );
    hold("inflight_fold_form", leaves(read_deployment, &next));
    let mut twice = (next.clone(), next_shard.clone());
    let again = answers.fold(&mut twice.0, &mut twice.1);
    hold(
        "inflight_fold_twice",
        same_again(after, (&twice.0, &twice.1), again.as_ref()),
    );
    hold(
        "inflight_fold_interrupted",
        saves_safely(before, after, &folded, &|record, shard| {
            answers.fold(record, shard).map(|_| ())
        }),
    );
    hold("inflight_fold_refused", refuses(&record, &shard, &answers));
}

/// No id is forgotten: what the record or the shard held is, after the fold,
/// in one of them, but for an address production derives itself (the copy is
/// its own: `Dropped`).
fn keeps_ids(
    before: (&DeploymentRecord, &Shard),
    after: (&DeploymentRecord, &Shard),
    folded: &Folded,
) -> Verdict {
    let mut kept = held(after.0);
    kept.extend(held_by_shard(after.1));
    kept.extend(replaced(after.0.sysdig.iter()));
    for binding in &folded.bindings {
        if binding.outcome == Fate::Dropped
            && let Some(id) = before.0.get(&binding.platform, &binding.tenant)
        {
            kept.insert(triple(&binding.platform, &binding.tenant, id));
        }
    }
    let mut had = held(before.0);
    for (platform, tenants) in &before.1.platforms {
        had.extend(
            tenants
                .iter()
                .map(|(tenant, id)| triple(platform, tenant, id)),
        );
    }
    let lost: Vec<&Id> = had.difference(&kept).collect();
    ensure(lost.is_empty(), || {
        format!(
            "the fold loses {lost:?}: {folded:?}\nrecord {:?}\n shard {:?}",
            before.0, before.1
        )
    })
}

/// Each binding's outcome is one its answers allow, and the shard changes
/// where it says and nowhere else.
fn by_the_rules(
    before: (&DeploymentRecord, &Shard),
    after: (&DeploymentRecord, &Shard),
    folded: &Folded,
    answers: &Answers,
) -> Verdict {
    let mut written = BTreeSet::new();
    for binding in &folded.bindings {
        let (platform, tenant) = (binding.platform.as_str(), binding.tenant.as_str());
        let list = before.0.changes_of(platform, tenant);
        let own = before.0.get(platform, tenant);
        let stays = matches!(binding.outcome, Fate::Kept | Fate::Abandoned);
        let wrong = |what: &str| format!("{what}: {binding:?}\nof {list:?}");
        let release = answers.release(platform, tenant) == Some(true);
        ensure(release || stays, || {
            wrong("a PREVIEW-only tenant is folded")
        })?;
        ensure(stays == (after.0.get(platform, tenant) == own), || {
            wrong("the record keeps a folded binding, or loses a kept one")
        })?;
        let closed = list.iter().all(|change| answers.closed(change));
        ensure(closed == (binding.outcome == Fate::Abandoned), || {
            wrong("abandoned is what every change closed")
        })?;
        if stays {
            let kept = after.0.changes_of(platform, tenant);
            ensure(open_kept(list, kept, &|change| answers.ask(change)), || {
                wrong("an open change is gone")
            })?;
        }
        if matches!(binding.outcome, Fate::Displaced(_)) {
            let merged = list
                .iter()
                .any(|change| answers.ask(change) == Merged::MergedIntoDefault);
            ensure(merged, || wrong("displaced without the forge's word"))?;
        }
        if matches!(binding.outcome, Fate::Moved | Fate::Displaced(_)) {
            written.insert((platform, tenant));
        }
        // What the shard binds now is not the staging cleanup's to delete.
        if matches!(
            binding.outcome,
            Fate::Moved | Fate::Displaced(_) | Fate::Confirmed
        ) {
            let id = own.unwrap_or_default();
            ensure(after.1.get(platform, tenant) == own, || {
                wrong("the shard does not bind the folded id")
            })?;
            let listed = lists(after.0, List::Displaced, (platform, tenant, id))
                || lists(after.0, List::Duplicates, (platform, tenant, id));
            ensure(!listed, || {
                wrong("the folded id is still listed for the cleanup")
            })?;
        }
    }
    let rest = |shard: &Shard| -> BTreeSet<Id> {
        held_by_shard(shard)
            .into_iter()
            .filter(|(platform, tenant, _)| {
                !written.contains(&(platform.as_str(), tenant.as_str()))
            })
            .collect()
    };
    ensure(rest(before.1) == rest(after.1), || {
        format!("the shard changes elsewhere than {written:?}")
    })
}

/// Folding what a fold left, with the same answers, changes nothing.
fn same_again(
    once: (&DeploymentRecord, &Shard),
    twice: (&DeploymentRecord, &Shard),
    folded: Result<&Folded, &StateError>,
) -> Verdict {
    let folded = folded.map_err(|error| format!("a folded record is refused: {error}"))?;
    ensure(once == twice, || {
        format!("folding again changes something: {folded:?}\n once {once:?}\ntwice {twice:?}")
    })
}

/// The files a fold saves, in the order the spec gives: the record with the
/// displaced ids added (when there are any), the shard, the folded record.
/// Stopped after any of them, no id is lost and the next fold ends where this
/// one would have.
fn saves_safely(
    before: (&DeploymentRecord, &Shard),
    after: (&DeploymentRecord, &Shard),
    folded: &Folded,
    again: &dyn Fn(&mut DeploymentRecord, &mut Shard) -> Result<(), StateError>,
) -> Verdict {
    let staged = fold::with_displaced(before.0, folded).map_err(|error| error.to_string())?;
    let displaces = folded
        .bindings
        .iter()
        .any(|binding| matches!(binding.outcome, Fate::Displaced(_)));
    ensure(staged.is_some() == displaces, || {
        format!("a staged record without a displaced id, or none with one: {folded:?}")
    })?;
    let fs = MemoryFs::new();
    let failed = |error: std::io::Error| error.to_string();
    before.0.clone().save(&fs).map_err(failed)?;
    before.1.clone().save(&fs).map_err(failed)?;
    for step in 0..3 {
        match step {
            0 => {
                if let Some(staged) = &staged {
                    staged.clone().save(&fs).map_err(failed)?;
                }
            }
            1 => after.1.clone().save(&fs).map_err(failed)?,
            _ => after.0.clone().save(&fs).map_err(failed)?,
        }
        let refused = |error: StateError| format!("stopped after {step}, refused: {error}");
        let mut record = DeploymentRecord::load(&fs, Path::new(ROOT), UUID).map_err(refused)?;
        let mut shard = Shard::load(&fs, Path::new(ROOT), UUID).map_err(refused)?;
        keeps_ids(before, (&record, &shard), folded)
            .map_err(|lost| format!("stopped after {step}, {lost}"))?;
        again(&mut record, &mut shard).map_err(refused)?;
        ensure(files(&record, &shard) == files(after.0, after.1), || {
            format!(
                "stopped after {step}, the next fold ends elsewhere:\n{:?}\n{:?}",
                files(&record, &shard),
                files(after.0, after.1)
            )
        })?;
    }
    Ok(())
}

/// A fold it refuses (another rule's shard, a record with an empty list)
/// changes neither side.
fn refuses(record: &DeploymentRecord, shard: &Shard, answers: &Answers) -> Verdict {
    let mut other = shard.clone();
    other.object_uuid = String::from("0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9c");
    let mut invalid = record.clone();
    invalid
        .displaced
        .entry("sentinel_one".to_owned())
        .or_default()
        .clear();
    for (record, shard) in [(record, &other), (&invalid, shard)] {
        let (mut next, mut next_shard) = (record.clone(), shard.clone());
        let folded = answers.fold(&mut next, &mut next_shard);
        ensure(folded.is_err(), || {
            format!("folds: {record:?}\ninto {shard:?}")
        })?;
        ensure(next == *record && next_shard == *shard, || {
            "a refused fold changed something".to_owned()
        })?;
    }
    Ok(())
}

// ---- The replay ----

pub(super) fn replay(draw: &mut Draw<'_, '_>) {
    let base = inflight::side(draw, PLACES);
    let ours = inflight::related(draw, &base, PLACES);
    let tip = inflight::related(draw, &base, PLACES);
    let mut read = |side| {
        let file = worn(draw, &inflight::deployment_json(side)?);
        load(read_deployment, &file)
    };
    let (base, ours, tip) = (read(&base), read(&ours), read(&tip));
    let (Some(base), Some(ours), Some(tip)) = (base, ours, tip) else {
        return;
    };
    let path = record_path().display().to_string();
    let run = |base: &DeploymentRecord, ours: &DeploymentRecord, tip: &DeploymentRecord| {
        let mut after = tip.clone();
        replay_deployment(base, ours, &mut after, &path).map(|conflicts| (after, conflicts))
    };
    // A list that names the id its place binds, which opentide never writes
    // and the reader takes: the replay's result is still one it reads.
    match run(&base, &ours, &tip) {
        Ok((after, _)) => hold("inflight_replay_form", leaves(read_deployment, &after)),
        Err(error) => hold(
            "inflight_replay",
            Err(format!("records that read: {error}")),
        ),
    }
    let [base, ours, tip] = [base, ours, tip].map(unlisted);
    let after = match run(&base, &ours, &tip) {
        Ok((after, _)) => after,
        Err(error) => {
            return hold(
                "inflight_replay",
                Err(format!("records that read: {error}")),
            );
        }
    };
    let ids = [&base, &ours, &tip].map(|record| {
        let mut ids = held(record);
        ids.extend(replacements(&base, record));
        ids
    });
    let mut left = held(&after);
    left.extend(replaced(after.sysdig.iter()));
    hold(
        "inflight_replay_ids",
        no_id_lost([&ids[0], &ids[1], &ids[2], &left]),
    );
    hold(
        "inflight_replay_changes",
        merges_changes([&base, &ours, &tip, &after]),
    );
    hold(
        "inflight_replay_unlisted",
        ensure(after == unlisted(after.clone()), || {
            format!("a list names the id its place binds: {after:?}")
        }),
    );
    hold(
        "inflight_replay_twice",
        replayed_once(&after, run(&base, &ours, &after)),
    );
    hold(
        "inflight_replay_unchanged",
        replayed_once(&with_extra(&tip, &base), run(&base, &base, &tip)),
    );
}

/// Where every side binds one id, the replay's changes are the tip's with the
/// run's delta: what either side added is there, what either removed is not
/// (a retire or a fold took it, and a replay never brings it back).
fn merges_changes([base, ours, tip, after]: [&DeploymentRecord; 4]) -> Verdict {
    for (platform, tenants) in &base.platforms {
        for (tenant, id) in tenants {
            let same = |record: &DeploymentRecord| record.get(platform, tenant) == Some(id);
            if !(same(ours) && same(tip)) {
                continue;
            }
            let [was, run, held, now] = [base, ours, tip, after].map(|record| {
                let list = record.changes_of(platform, tenant).iter();
                list.map(|change| (change.forge, change.number))
                    .collect::<BTreeSet<_>>()
            });
            let either: BTreeSet<_> = run.union(&held).copied().collect();
            let expected: BTreeSet<_> = either
                .into_iter()
                .filter(|change| {
                    !was.contains(change) || (run.contains(change) && held.contains(change))
                })
                .collect();
            ensure(now == expected, || {
                format!("{platform} on {tenant} lists {now:?}, not {expected:?}")
            })?;
        }
    }
    Ok(())
}

/// The rules the Sysdig bindings of `record` replace. A replacement makes a
/// new rule, so a binding of the rule `base` binds says no more than `base`.
fn replacements(base: &DeploymentRecord, record: &DeploymentRecord) -> BTreeSet<Id> {
    let made = record.sysdig.iter().filter(|(tenant, object)| {
        base.sysdig
            .get(*tenant)
            .is_none_or(|was| id_of(was) != id_of(object) || was == *object)
    });
    replaced(made)
}

/// `tip` with the root keys of `ours` it does not have: a replay keeps an
/// unknown key wherever it is.
fn with_extra(tip: &DeploymentRecord, ours: &DeploymentRecord) -> DeploymentRecord {
    let mut out = tip.clone();
    for (key, value) in &ours.extra {
        out.extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    out
}

/// `record` without the listed ids its own place binds, which a replay takes
/// out ("neither list holds the id its slot binds").
fn unlisted(mut record: DeploymentRecord) -> DeploymentRecord {
    let DeploymentRecord {
        platforms,
        displaced,
        duplicates,
        ..
    } = &mut record;
    for section in [displaced, duplicates] {
        for (platform, tenants) in section.iter_mut() {
            for (tenant, list) in tenants.iter_mut() {
                let bound = platforms.get(platform).and_then(|held| held.get(tenant));
                list.retain(|binding| bound.is_none_or(|bound| id_of(binding) != bound));
            }
            tenants.retain(|_, list| !list.is_empty());
        }
        section.retain(|_, tenants| !tenants.is_empty());
    }
    record
}

/// A replay that has nothing to bring (the run's delta is in the tip already,
/// or empty) reports no conflict and leaves the tip.
pub(super) fn replayed_once<R: PartialEq + std::fmt::Debug>(
    tip: &R,
    replayed: Result<(R, Vec<String>), StateError>,
) -> Verdict {
    let (after, conflicts) = replayed.map_err(|error| format!("is refused: {error}"))?;
    ensure(conflicts.is_empty() && *tip == after, || {
        format!("changes the tip, with {conflicts:?}:\n was {tip:?}\n now {after:?}")
    })
}

// ---- The retire ----

pub(super) fn retire(draw: &mut Draw<'_, '_>) {
    let Some((record, shard, answers)) = scene(draw) else {
        return;
    };
    let (plan, unread) = answers.plan(&record, &shard);
    hold(
        "inflight_retire_unread",
        ensure(plan.is_err() == unread, || {
            format!("a plan fails when, and only when, a fact cannot be read: {plan:?}")
        }),
    );
    let Ok(plan) = plan else {
        return;
    };
    hold(
        "inflight_retire_owned",
        spares(&record, &shard, &answers, &plan),
    );
    hold("inflight_retire_order", in_order(&record, &plan));
    let drawn = outcomes(draw, plan.retirements.len());
    match retire::settle(&plan, &drawn) {
        Ok(settled) => {
            hold("inflight_retire_form", leaves(read_deployment, &settled));
            hold(
                "inflight_retire_settled",
                settles(&record, &plan, &drawn, &settled),
            );
        }
        Err(error) => hold(
            "inflight_retire_settled",
            Err(format!("does not settle: {error}")),
        ),
    }
    // Everything retired: a second run finds nothing to do.
    let all = vec![Outcome::Deleted; plan.retirements.len()];
    let done = retire::settle(&plan, &all).map(|settled| answers.plan(&settled, &shard).0);
    hold("inflight_retire_twice", nothing_left(done));
}

fn nothing_left(plan: Result<Result<Plan, StateError>, StateError>) -> Verdict {
    match plan {
        Ok(Ok(plan)) => ensure(plan.retirements.is_empty(), || {
            format!("a retired record retires again: {:?}", plan.retirements)
        }),
        Ok(Err(error)) | Err(error) => Err(format!("a retired record: {error}")),
    }
}

/// Whether `id` is a derived address: its platform keeps no id, or it is the
/// rule's own UUID on HarfangLab (a Sigma rule; deployment-state 1.24).
fn derived(platform: &str, id: &str) -> bool {
    if platform == "harfanglab" {
        id == UUID
    } else {
        !stores_ids(platform)
    }
}

/// The binding of the record `retirement` is of, `None` for a replaced rule,
/// which the record holds no entry for.
fn entry<'r>(record: &'r DeploymentRecord, retirement: &Retirement) -> Option<&'r Value> {
    let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
    let list = match retirement.held {
        Held::Binding => {
            return record
                .sysdig
                .get(tenant)
                .filter(|_| platform == sysdig::PLATFORM);
        }
        Held::Replaced => return None,
        Held::Displaced => List::Displaced,
        Held::Duplicate => List::Duplicates,
    };
    listed(record, list)
        .into_iter()
        .find(|(p, t, binding)| *p == platform && *t == tenant && id_of(binding) == retirement.id)
        .map(|(_, _, binding)| binding)
}

/// A plan never deletes what another record or a shard binds, what the record
/// itself still binds, or what production deploys on a `RELEASE` tenant; and
/// it asks for the marker wherever the record is not its own proof.
fn spares(record: &DeploymentRecord, shard: &Shard, answers: &Answers, plan: &Plan) -> Verdict {
    for retirement in &plan.retirements {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let id = retirement.id.as_str();
        let wrong = |what: &str| format!("{what}: {retirement:?}\nof {record:?}\nshard {shard:?}");
        // A displaced id, and the rule it replaces: the shard proved them.
        ensure(
            retirement.marker_required
                || matches!(retirement.held, Held::Displaced | Held::Replaced),
            || wrong("no marker asked for"),
        )?;
        ensure(
            retirement.closed.iter().all(|change| {
                retirement.held == Held::Binding
                    && record.changes_of(platform, tenant).contains(change)
            }),
            || wrong("closed changes the binding does not list"),
        )?;
        let shards = shard.get(platform, tenant) == Some(id)
            || (platform == sysdig::PLATFORM
                && shard.sysdig.get(tenant).and_then(replaces_of) == Some(id));
        let elsewhere = shards || answers.elsewhere(platform, tenant, id) == Some(true);
        let own = retirement.held != Held::Binding && record.get(platform, tenant) == Some(id);
        let release = answers.release(platform, tenant) == Some(true);
        if retirement.action != Action::Delete {
            let held = elsewhere || own;
            ensure(
                (retirement.action != Action::Leave(Left::OwnedElsewhere) || held)
                    && (retirement.action != Action::Leave(Left::Production) || release),
                || wrong("left for no reason"),
            )?;
            continue;
        }
        ensure(!elsewhere, || {
            wrong("deletes what a shard or another record binds")
        })?;
        ensure(!own, || {
            wrong("deletes the record's own binding through a list")
        })?;
        if !release {
            continue;
        }
        if derived(platform, id) {
            ensure(answers.derives(platform, tenant, id) == Some(false), || {
                wrong("deletes an address the tip deploys")
            })?;
        } else if retirement.held == Held::Binding {
            // A replacement of the shard's own rule: production deploys the
            // shard's id, not this one.
            let of_shards = record.replaces_shards(shard, platform, tenant);
            ensure(
                of_shards || answers.deploys(platform, tenant) == Some(false),
                || wrong("deletes a rule the tip deploys"),
            )?;
        }
    }
    Ok(())
}

/// Each id is retired once, and the rule an entry replaces before the entry,
/// unless they replace one another.
fn in_order(record: &DeploymentRecord, plan: &Plan) -> Verdict {
    let mut at = BTreeMap::new();
    for (index, retirement) in plan.retirements.iter().enumerate() {
        let id = triple(&retirement.platform, &retirement.tenant, &retirement.id);
        ensure(at.insert(id, index).is_none(), || {
            format!("retired twice: {retirement:?}")
        })?;
    }
    let next = |retirement: &Retirement| -> Option<usize> {
        let replaces = replaces_of(entry(record, retirement)?)?;
        at.get(&triple(&retirement.platform, &retirement.tenant, replaces))
            .copied()
    };
    for (index, retirement) in plan.retirements.iter().enumerate() {
        let expected = entry(record, retirement).and_then(replaces_of);
        ensure(retirement.replaces.as_deref() == expected, || {
            format!("replaces {expected:?}: {retirement:?}")
        })?;
        ensure(
            ["replaces", "replaces_name", "replaces_tuning"]
                .iter()
                .all(|key| retirement.binding.get(key).is_none()),
            || format!("the binding to delete names another rule: {retirement:?}"),
        )?;
        let Some(first) = next(retirement) else {
            continue;
        };
        // Following the links: do they come back here?
        let mut probe = Some(first);
        let mut hops = 0;
        while probe.is_some_and(|probe| probe != index) && hops < plan.retirements.len() {
            probe = probe.and_then(|probe| next(&plan.retirements[probe]));
            hops += 1;
        }
        ensure(first < index || probe == Some(index), || {
            format!("retired before the rule it replaces: {retirement:?}\nin {plan:?}")
        })?;
    }
    Ok(())
}

/// The settled record keeps each entry whose delete failed or could not be
/// checked, and each that replaces a kept one, forgets every other retired
/// entry, and holds whatever the plan did not retire.
fn settles(
    record: &DeploymentRecord,
    plan: &Plan,
    outcomes: &[Outcome],
    settled: &DeploymentRecord,
) -> Verdict {
    for (platform, tenant, change) in &plan.merged {
        ensure(
            plan.record.changes_of(platform, tenant).contains(change),
            || format!("a merged change reported closed is gone: {change:?}"),
        )?;
    }
    let mut kept: BTreeSet<Id> = BTreeSet::new();
    let mut retired: BTreeSet<Id> = BTreeSet::new();
    for (index, retirement) in plan.retirements.iter().enumerate() {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let id = retirement.id.as_str();
        let failed = retirement.action == Action::Delete && keeps(outcomes.get(index));
        let waits = retirement
            .replaces
            .as_deref()
            .is_some_and(|replaces| kept.contains(&triple(platform, tenant, replaces)));
        retired.insert(triple(platform, tenant, id));
        let bound = settled.get(platform, tenant) == Some(id);
        let displaced = lists(settled, List::Displaced, (platform, tenant, id));
        let duplicate = lists(settled, List::Duplicates, (platform, tenant, id));
        let holds = match retirement.held {
            Held::Binding => bound,
            Held::Displaced => displaced,
            Held::Duplicate => duplicate,
            Held::Replaced => failed,
        };
        if failed || waits {
            kept.insert(triple(platform, tenant, id));
            ensure(holds, || {
                format!("not kept for the next run: {retirement:?}")
            })?;
        } else {
            let own = bound && retirement.held == Held::Binding;
            ensure(!displaced && !duplicate && !own, || {
                format!("not forgotten: {retirement:?}")
            })?;
        }
    }
    let left = held(settled);
    let had = held(record);
    ensure(
        had.iter()
            .all(|id| retired.contains(id) || left.contains(id)),
        || format!("an id the plan does not retire is gone: {had:?}\nleft {left:?}"),
    )?;
    ensure(left.is_subset(&had), || {
        format!("an id from nowhere: {left:?}")
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    const S1: &str = "sentinel_one";

    fn change(number: u64) -> Value {
        json!([{"platform": "github", "number": number, "url": "u", "version": 1,
                "recorded_at": "2026-12-20T10:00:00Z"}])
    }

    /// The record with `platforms`, held by change `number`, and `duplicates`.
    fn record(platforms: &Value, number: u64, lists: &Value) -> DeploymentRecord {
        let mut held = platforms.clone();
        for tenants in held
            .as_object_mut()
            .into_iter()
            .flat_map(|held| held.values_mut())
        {
            for binding in tenants
                .as_object_mut()
                .into_iter()
                .flat_map(|held| held.values_mut())
            {
                *binding = change(number);
            }
        }
        let mut value = json!({"schema": "inflight.deployment::1.0", "object_uuid": UUID,
            "platforms": platforms, "changes": held});
        for (key, list) in lists.as_object().into_iter().flatten() {
            value[key] = list.clone();
        }
        read_deployment(&value.to_string()).expect("reads")
    }

    fn shard(platforms: &Value) -> Shard {
        let value = json!({"schema": "deployment.state::1.0", "object_uuid": UUID,
            "platforms": platforms});
        read_shard(Some(value.to_string())).expect("reads")
    }

    /// Change 1 is merged, 2 open and 3 closed; every other question has the
    /// answer `all`.
    fn answers(all: bool) -> Answers {
        Answers::of(Facts {
            states: Vec::new(),
            text: r#"{"github": {"1": "merged", "2": "open", "3": "closed"}}"#.to_owned(),
            answers: vec![Some(all)],
            tip_version: None,
        })
    }

    fn folded(
        record: &DeploymentRecord,
        shard: &Shard,
        answers: &Answers,
    ) -> (DeploymentRecord, Shard, Folded) {
        let (mut next, mut next_shard) = (record.clone(), shard.clone());
        let folded = answers.fold(&mut next, &mut next_shard).expect("folds");
        (next, next_shard, folded)
    }

    /// The name of an outcome or an action, without what it carries.
    fn named(value: &impl std::fmt::Debug) -> String {
        let text = format!("{value:?}");
        text.split('(').next().unwrap_or_default().to_owned()
    }

    /// What is drawn reaches every outcome of the fold, and every kind of
    /// entry the retire deletes or leaves.
    #[test]
    fn every_outcome_is_reached() {
        let (mut fates, mut left) = (BTreeSet::new(), BTreeSet::new());
        for seed in 0..1_500 {
            let bytes = crate::generate::workspace::spread(seed);
            let mut input = arbitrary::Unstructured::new(&bytes);
            let Some((record, shard, answers)) = scene(&mut Draw::new(&mut input)) else {
                continue;
            };
            if let Ok(plan) = answers.plan(&record, &shard).0 {
                left.extend(plan.retirements.iter().map(|retirement| {
                    format!(
                        "{:?} {}",
                        retirement.held,
                        match retirement.action {
                            Action::Delete => "Delete".to_owned(),
                            Action::Leave(why) => named(&why),
                        }
                    )
                }));
            }
            let (_, _, folds) = folded(&record, &shard, &answers);
            fates.extend(folds.bindings.iter().map(|binding| named(&binding.outcome)));
        }
        let of = |set: &BTreeSet<String>| set.iter().cloned().collect::<Vec<_>>().join(", ");
        assert_eq!(
            of(&fates),
            "Abandoned, Confirmed, Displaced, Dropped, Duplicate, Kept, Moved"
        );
        assert_eq!(
            of(&left),
            "Binding Delete, Binding OwnedElsewhere, Binding Production, Displaced Delete, \
             Displaced OwnedElsewhere, Duplicate Delete, Duplicate OwnedElsewhere, \
             Duplicate Production, Replaced Delete"
        );
    }

    #[test]
    fn a_fold_that_loses_an_id_is_seen() {
        let (record, shard) = (
            record(&json!({S1: {"lab": "41"}}), 1, &json!({})),
            shard(&json!({S1: {"lab": "7"}})),
        );
        let answers = answers(true);
        let (next, next_shard, folded) = folded(&record, &shard, &answers);
        let (before, after) = ((&record, &shard), (&next, &next_shard));
        assert_eq!(keeps_ids(before, after, &folded), Ok(()));
        assert_eq!(by_the_rules(before, after, &folded, &answers), Ok(()));
        // The displaced id written nowhere.
        let mut lost = next.clone();
        lost.displaced.clear();
        assert!(keeps_ids(before, (&lost, &next_shard), &folded).is_err());
        // The shard not written.
        assert!(keeps_ids(before, (&next, &shard), &folded).is_err());
        assert!(by_the_rules(before, (&next, &shard), &folded, &answers).is_err());
        // The folded id left for the cleanup.
        let mut listed = next.clone();
        listed
            .set_duplicates(S1, "lab", vec![json!("41")])
            .expect("sets");
        assert!(by_the_rules(before, (&listed, &next_shard), &folded, &answers).is_err());
        // The binding left in the record.
        assert!(by_the_rules(before, (&record, &next_shard), &folded, &answers).is_err());
        // Another tenant of the shard written.
        let mut other = next_shard.clone();
        other
            .set(
                S1,
                "prod",
                &opentide_workspace::state::shard::ExternalId::Int(9),
            )
            .expect("sets");
        assert!(by_the_rules(before, (&next, &other), &folded, &answers).is_err());
        // On a tenant that takes no RELEASE.
        let preview = super::tests::answers(false);
        assert!(by_the_rules(before, after, &folded, &preview).is_err());
        // With no change merged.
        let mut open = answers;
        open.states = ChangeStates::parse(r#"{"github": {"1": "open"}}"#).expect("reads");
        assert!(by_the_rules(before, after, &folded, &open).is_err());
        open.states = ChangeStates::parse(r#"{"github": {"1": "closed"}}"#).expect("reads");
        assert!(by_the_rules(before, after, &folded, &open).is_err());
    }

    #[test]
    fn a_dropped_address_is_no_loss_and_an_open_change_that_goes_is() {
        let answers = answers(true);
        let empty = shard(&json!({}));
        let address = record(&json!({"splunk": {"lab": "Rule A"}}), 1, &json!({}));
        let (next, next_shard, mut folds) = folded(&address, &empty, &answers);
        assert_eq!(folds.bindings[0].outcome, Fate::Dropped);
        let (before, after) = ((&address, &empty), (&next, &next_shard));
        assert_eq!(keeps_ids(before, after, &folds), Ok(()));
        folds.bindings[0].outcome = Fate::Confirmed;
        assert!(keeps_ids(before, after, &folds).is_err());

        let open = record(&json!({S1: {"lab": "41"}}), 2, &json!({}));
        let (next, next_shard, folds) = folded(&open, &empty, &answers);
        let mut lost = next.clone();
        lost.changes[S1]["lab"][0].number = 1;
        let before = (&open, &empty);
        assert_eq!(
            by_the_rules(before, (&next, &next_shard), &folds, &answers),
            Ok(())
        );
        assert!(by_the_rules(before, (&lost, &next_shard), &folds, &answers).is_err());
    }

    #[test]
    fn a_fold_whose_saves_are_not_safe_is_seen() {
        let (record, shard) = (
            record(&json!({S1: {"lab": "41"}}), 1, &json!({})),
            shard(&json!({S1: {"lab": "7"}})),
        );
        let answers = answers(true);
        let (next, next_shard, folds) = folded(&record, &shard, &answers);
        let (before, after) = ((&record, &shard), (&next, &next_shard));
        let again = |record: &mut DeploymentRecord, shard: &mut Shard| {
            answers.fold(record, shard).map(|_| ())
        };
        assert_eq!(saves_safely(before, after, &folds, &again), Ok(()));
        // The next fold does nothing: it does not end where this one did.
        assert!(saves_safely(before, after, &folds, &|_, _| Ok(())).is_err());
        assert!(
            saves_safely(before, after, &folds, &|_, _| Err(StateError::new(
                "x", "y"
            )))
            .is_err()
        );
        // The displaced id is not saved before the shard.
        let mut silent = folds.clone();
        silent.bindings[0].outcome = Fate::Moved;
        assert!(saves_safely(before, after, &silent, &again).is_err());

        assert_eq!(same_again(after, after, Ok(&folds)), Ok(()));
        assert!(same_again(after, before, Ok(&folds)).is_err());
        assert!(same_again(after, after, Err(&StateError::new("x", "y"))).is_err());
        assert_eq!(refuses(&record, &shard, &answers), Ok(()));
        let mut mismatched = record.clone();
        mismatched.object_uuid = String::from("0b4d0e4e-1c33-4f53-8a6b-4c5b6e7f8a9c");
        assert!(refuses(&mismatched, &shard, &answers).is_err());
    }

    #[test]
    fn only_the_id_its_place_binds_is_unlisted() {
        let of = |lab: &Value| {
            record(
                &json!({S1: {"lab": "41"}}),
                1,
                &json!({"displaced": {S1: lab.clone()}}),
            )
        };
        let both = of(&json!({"lab": ["41", "7"], "prod": ["41"]}));
        assert_eq!(unlisted(both), of(&json!({"lab": ["7"], "prod": ["41"]})));
        assert!(unlisted(of(&json!({"lab": ["41"]}))).displaced.is_empty());
    }

    #[test]
    fn a_replay_that_changes_what_it_should_not_is_seen() {
        assert_eq!(replayed_once(&1, Ok((1, Vec::new()))), Ok(()));
        assert!(replayed_once(&1, Ok((2, Vec::new()))).is_err());
        assert!(replayed_once(&1, Ok((1, vec!["conflict".into()]))).is_err());
        assert!(replayed_once(&1, Err(StateError::new("x", "y"))).is_err());
    }

    #[test]
    fn a_change_that_comes_back_or_goes_is_seen() {
        let of = |numbers: &[u64]| {
            let mut out = record(&json!({S1: {"lab": "41"}}), 1, &json!({}));
            let change = out.changes_of(S1, "lab")[0].clone();
            out.changes[S1]["lab"] = numbers
                .iter()
                .map(|number| Change {
                    number: *number,
                    ..change.clone()
                })
                .collect();
            out
        };
        let judged = |ours: &[u64], tip: &[u64], after: &[u64]| {
            merges_changes([&of(&[1, 2]), &of(ours), &of(tip), &of(after)])
        };
        assert_eq!(judged(&[1, 2, 3], &[2, 4], &[2, 3, 4]), Ok(()));
        // The change the tip removed, or the run removed, is back.
        assert!(judged(&[1, 2], &[2], &[1, 2]).is_err());
        assert!(judged(&[2], &[1, 2], &[1, 2]).is_err());
        // An added one is gone.
        assert!(judged(&[1, 2, 3], &[1, 2], &[1, 2]).is_err());
        assert!(judged(&[1, 2], &[1, 2, 4], &[1, 2]).is_err());
    }

    #[test]
    fn a_replacement_is_of_a_new_rule() {
        let of = |id: &str, replaces: Option<&str>| {
            let mut object = json!({"id": id, "name": "n", "policies": []});
            if let Some(replaces) = replaces {
                object["replaces"] = replaces.into();
                object["replaces_name"] = "m".into();
            }
            record(&json!({"sysdig": {"lab": object}}), 1, &json!({}))
        };
        let base = of("41", None);
        let seven = BTreeSet::from([triple("sysdig", "lab", "7")]);
        assert_eq!(replacements(&base, &of("42", Some("7"))), seven);
        assert_eq!(
            replacements(&of("42", Some("7")), &of("42", Some("7"))),
            seven
        );
        assert!(replacements(&base, &of("41", Some("7"))).is_empty());

        let mut noted = base.clone();
        noted.extra.insert("note".into(), json!(1));
        assert_eq!(with_extra(&base, &noted), noted);
        assert_eq!(with_extra(&noted, &base), noted);
    }

    /// A record with a closed binding and a displaced id, its plan with
    /// nothing in the way.
    fn planned() -> (DeploymentRecord, Shard, Answers, Plan) {
        let record = record(
            &json!({S1: {"lab": "41"}}),
            3,
            &json!({"displaced": {S1: {"lab": ["42"]}}}),
        );
        let (shard, answers) = (shard(&json!({})), answers(false));
        let (plan, unread) = answers.plan(&record, &shard);
        assert!(!unread);
        (record, shard, answers, plan.expect("plans"))
    }

    #[test]
    fn a_plan_that_deletes_what_is_not_its_own_is_seen() {
        let (record, empty, none, plan) = planned();
        assert_eq!(plan.retirements.len(), 2);
        assert_eq!(spares(&record, &empty, &none, &plan), Ok(()));
        // The shard binds it, another record does, the tip deploys it.
        assert!(spares(&record, &shard(&json!({S1: {"lab": "41"}})), &none, &plan).is_err());
        assert!(spares(&record, &empty, &answers(true), &plan).is_err());
        // Only the release and the tip's answers are yes.
        let facts = |yes: &str| {
            let mut found = None;
            for bits in 0..4096_u32 {
                let table: Vec<Option<bool>> =
                    (0..12).map(|at| Some(bits >> at & 1 == 1)).collect();
                let answers = Answers::of(Facts {
                    answers: table,
                    ..none.facts.clone()
                });
                if answers.release(S1, "lab") == Some(true)
                    && answers.deploys(S1, "lab") == Some(yes == "deploys")
                    && answers.elsewhere(S1, "lab", "41") == Some(false)
                    && answers.elsewhere(S1, "lab", "42") == Some(false)
                {
                    found = Some(answers);
                    break;
                }
            }
            found.expect("the questions have answers of their own")
        };
        assert!(spares(&record, &empty, &facts("deploys"), &plan).is_err());
        assert_eq!(spares(&record, &empty, &facts(""), &plan), Ok(()));
        let edited = |edit: &dyn Fn(&mut Retirement)| {
            let mut plan = plan.clone();
            for retirement in &mut plan.retirements {
                edit(retirement);
            }
            spares(&record, &empty, &none, &plan)
        };
        assert!(edited(&|retirement| retirement.marker_required = false).is_err());
        assert!(edited(&|retirement| retirement.held = Held::Duplicate).is_err());
        assert!(edited(&|r| r.action = Action::Leave(Left::OwnedElsewhere)).is_err());
        assert!(edited(&|r| r.action = Action::Leave(Left::Production)).is_err());
        // The record's own binding, through a list.
        assert!(
            edited(&|r| {
                r.id = "41".into();
                r.held = Held::Displaced;
                r.closed.clear();
            })
            .is_err()
        );
    }

    #[test]
    fn a_plan_out_of_order_is_seen() {
        let object = |id: &str, replaces: &str| {
            json!({"id": id, "name": "n", "policies": [], "replaces": replaces,
                   "replaces_name": "m"})
        };
        let chain = record(
            &json!({"sysdig": {"lab": object("42", "41")}}),
            3,
            &json!({"displaced": {"sysdig": {"lab": [object("41", "7")]}}}),
        );
        let (empty, answers) = (shard(&json!({})), answers(false));
        let plan = answers.plan(&chain, &empty).0.expect("plans");
        assert_eq!(plan.retirements.len(), 3);
        assert_eq!(in_order(&chain, &plan), Ok(()));
        let mut turned = plan.clone();
        turned.retirements.reverse();
        assert!(in_order(&chain, &turned).is_err());
        let mut twice = plan.clone();
        twice.retirements.push(plan.retirements[0].clone());
        assert!(in_order(&chain, &twice).is_err());
        let mut unlinked = plan.clone();
        unlinked.retirements[2].replaces = None;
        assert!(in_order(&chain, &unlinked).is_err());
        let mut whole = plan;
        whole.retirements[2].binding = object("42", "41");
        assert!(in_order(&chain, &whole).is_err());
        // Two that replace one another have no order.
        let cycle = record(
            &json!({"sysdig": {"lab": object("42", "41")}}),
            3,
            &json!({"displaced": {"sysdig": {"lab": [object("41", "42")]}}}),
        );
        let plan = answers.plan(&cycle, &empty).0.expect("plans");
        assert_eq!(in_order(&cycle, &plan), Ok(()));
    }

    #[test]
    fn a_record_settled_wrongly_is_seen() {
        let (record, empty, none, plan) = planned();
        let settle = |outcomes: &[Outcome]| retire::settle(&plan, outcomes).expect("settles");
        let (failed, deleted) = ([Outcome::Failed; 2], [Outcome::Deleted; 2]);
        let (kept, gone) = (settle(&failed), settle(&deleted));
        assert_eq!(settles(&record, &plan, &failed, &kept), Ok(()));
        assert_eq!(settles(&record, &plan, &deleted, &gone), Ok(()));
        assert!(settles(&record, &plan, &failed, &gone).is_err());
        assert!(settles(&record, &plan, &deleted, &kept).is_err());
        // An id nobody retired goes, or one comes from nowhere.
        let mut fewer = plan.clone();
        fewer.retirements.pop();
        assert!(settles(&record, &fewer, &deleted, &gone).is_err());
        let mut more = gone.clone();
        more.set_duplicates(S1, "lab", vec![json!("9")])
            .expect("sets");
        assert!(settles(&record, &plan, &deleted, &more).is_err());
        let mut merged = plan.clone();
        let mut change = record.changes_of(S1, "lab")[0].clone();
        change.merged = true;
        merged.merged.push((S1.into(), "lab".into(), change));
        assert!(settles(&record, &merged, &failed, &kept).is_err());

        assert_eq!(nothing_left(Ok(none.plan(&gone, &empty).0)), Ok(()));
        assert!(nothing_left(Ok(Ok(plan.clone()))).is_err());
        assert!(nothing_left(Err(StateError::new("x", "y"))).is_err());
        assert!(nothing_left(Ok(Err(StateError::new("x", "y")))).is_err());
    }
}
