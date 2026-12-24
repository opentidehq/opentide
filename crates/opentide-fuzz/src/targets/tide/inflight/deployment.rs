//! A rule's inflight id record: the fold into its shard, the replay onto the
//! default branch's copy, and the retire of what closed changes held
//! (deployment-state, "Folding into the shards", "Concurrency", "Closed
//! without merging").

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use opentide_workspace::MemoryFs;
use opentide_workspace::state::fold::{
    self, ChangeStates, Folded, Merged, Outcome as Fate, ProductionCopy,
};
use opentide_workspace::state::inflight::{Change, DeploymentRecord};
use opentide_workspace::state::replay::replay_deployment;
use opentide_workspace::state::retire::{
    self, Action, Held, Left, Outcome, Plan, Retirement, TipCopy,
};
use opentide_workspace::state::shard::StateError;
use opentide_workspace::state::shard::{Shard, state_dir};
use opentide_workspace::state::{stores_ids, sysdig};
use serde_json::Value;

use super::{
    Marked, ROOT, Taken, Verdict, ensure, hold, id_of, keeps, leaves, load, merged_closed,
    no_id_lost, outcomes, read_deployment, record_path, replaces_of, reported, slot_merges, taken,
};
use crate::generate::Draw;
use crate::generate::inflight::{self, Facts, PLACES, UUID, state_text, worn};

/// A platform, a tenant and an id (or an address) there.
type Id = (String, String, String);

/// The keys of a Sysdig binding that name the rule it replaces.
const REPLACES: [&str; 3] = ["replaces", "replaces_name", "replaces_tuning"];

/// A record's lists of ids.
#[derive(Clone, Copy, PartialEq, Eq)]
enum List {
    Displaced,
    Duplicates,
}

/// The platform whose YARA files production finds by their marker.
const HARFANGLAB: &str = "harfanglab";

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

    fn deploys(&self, platform: &str, tenant: &str, copy: TipCopy) -> Option<bool> {
        let question = match copy {
            TipCopy::Any => "deploys".to_owned(),
            TipCopy::YaraFile => "deploys a file".to_owned(),
            TipCopy::SysdigRule { name, tuning } => format!("deploys {name} {tuning}"),
        };
        self.facts
            .answer(&format!("{question}|{platform}|{tenant}"))
    }

    fn targets(&self, platform: &str, tenant: &str) -> Option<bool> {
        self.facts.answer(&format!("targets|{platform}|{tenant}"))
    }

    /// Whether the rule is there for the tenant, whatever its status: in the
    /// pushed workspace for the fold, at the tip for the retire.
    fn has(&self, platform: &str, tenant: &str) -> Option<bool> {
        self.facts.answer(&format!("has|{platform}|{tenant}"))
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
            &|platform, tenant, copy| match copy {
                ProductionCopy::Address(id) => self.derives(platform, tenant, id),
                ProductionCopy::SysdigRule { name, tuning } => {
                    self.deploys(platform, tenant, TipCopy::SysdigRule { name, tuning })
                }
                ProductionCopy::Rule => self.has(platform, tenant),
            },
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
                release_in_org: &|p, t| answer(self.release(p, t)),
                tip_deploys: &|p, t, copy| answer(self.deploys(p, t, copy)),
                tip_targets: &|p, t| answer(self.targets(p, t)),
                tip_has: &|p, t| answer(self.has(p, t)),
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

/// The Sysdig entries of a record's lists, by tenant.
fn sysdig_entries(record: &DeploymentRecord) -> impl Iterator<Item = (&String, &Value)> {
    [&record.displaced, &record.duplicates]
        .into_iter()
        .filter_map(|section| section.get(sysdig::PLATFORM))
        .flatten()
        .flat_map(|(tenant, entries)| entries.iter().map(move |entry| (tenant, entry)))
}

/// Whether a Sysdig binding or listed entry of a record replaces the rule `id`.
fn replaces(record: &DeploymentRecord, id: &Id) -> bool {
    replaced(record.sysdig.iter().chain(sysdig_entries(record))).contains(id)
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
/// its own: `Dropped`, which [`fate`] allows for nothing else). Nor is the
/// rule a Sysdig binding was replacing, one the fold removes or sets aside
/// without its `replaces` included (deployment-state 1.39).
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
    had.extend(replaced(before.0.sysdig.iter()));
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

/// What the fold makes of the binding of `platform` on `tenant` ("On merge
/// (fold)", step 2).
fn fate(
    before: (&DeploymentRecord, &Shard),
    (platform, tenant): (&str, &str),
    marked: &Marked,
    answers: &Answers,
) -> &'static str {
    let id = before.0.get(platform, tenant).unwrap_or_default();
    let shards = before.1.get(platform, tenant);
    if marked.abandoned() {
        "Abandoned"
    } else if !marked.folds(answers.release(platform, tenant) == Some(true)) {
        "Kept"
    } else if derived(platform, id) {
        if answers.derives(platform, tenant, id).unwrap_or(true) {
            "Dropped"
        } else {
            "Duplicate"
        }
    } else if not_yet_productions(before, (platform, tenant), answers) {
        "Kept"
    } else if shards.is_none() {
        "Moved"
    } else if shards == Some(id) {
        "Confirmed"
    } else if productions(before.0, platform, tenant, answers).is_none()
        || left_to_open(before, (platform, tenant), marked, answers)
    {
        "Kept"
    } else if !marked.confirmed || productions(before.0, platform, tenant, answers) == Some(false) {
        "Duplicate"
    } else if before.0.replaces_shards(before.1, platform, tenant) {
        "Moved"
    } else if platform == sysdig::PLATFORM
        && shards.is_some_and(|id| lists(before.0, List::Duplicates, (platform, tenant, id)))
    {
        // Production took the shard's rule back (deployment-state 1.39).
        "Duplicate"
    } else {
        "Displaced"
    }
}

/// Whether a merged binding stays in the record with all its changes: the
/// shard binds nothing there, and production does not have the rule for the
/// tenant (deployment-state 1.47).
fn not_yet_productions(
    before: (&DeploymentRecord, &Shard),
    (platform, tenant): (&str, &str),
    answers: &Answers,
) -> bool {
    let id = before.0.get(platform, tenant).unwrap_or_default();
    !derived(platform, id)
        && before.1.get(platform, tenant).is_none()
        && answers.has(platform, tenant) != Some(true)
}

/// Whether a merged binding of another id than the shard's stays with the
/// changes that did not merge: production does not deploy it
/// (deployment-state 1.42).
fn left_to_open(
    before: (&DeploymentRecord, &Shard),
    (platform, tenant): (&str, &str),
    marked: &Marked,
    answers: &Answers,
) -> bool {
    let shards = before.1.get(platform, tenant);
    shards.is_some()
        && shards != before.0.get(platform, tenant)
        && productions(before.0, platform, tenant, answers) == Some(false)
        && marked.list.iter().any(|change| !change.merged)
}

/// The changes a merged binding the shard did not take lists: those that did
/// not merge, when it is theirs, else all of them, marked as before, since
/// this fold decided nothing.
fn unfold(
    before: (&DeploymentRecord, &Shard),
    (platform, tenant): (&str, &str),
    marked: &mut Marked,
    answers: &Answers,
) {
    if left_to_open(before, (platform, tenant), marked, answers) {
        marked.list.retain(|change| !change.merged);
        return;
    }
    let list = before.0.changes_of(platform, tenant);
    for change in &mut marked.list {
        let was =
            |old: &Change| old.merged && (old.forge, old.number) == (change.forge, change.number);
        change.merged &= list.iter().any(was);
    }
}

/// Whether a merged binding is a rule production deploys: a Sysdig one only
/// under its name and kind (deployment-state 1.42), any other always. `None`
/// when that cannot be read (1.44).
fn productions(
    record: &DeploymentRecord,
    platform: &str,
    tenant: &str,
    answers: &Answers,
) -> Option<bool> {
    if platform != sysdig::PLATFORM {
        return Some(true);
    }
    let Some(object) = record.sysdig.get(tenant) else {
        return Some(false);
    };
    let name = object
        .get("name")
        .and_then(Value::as_str)
        .unwrap_or_default();
    let tuning = object.get("tuning").is_some();
    answers.deploys(platform, tenant, TipCopy::SysdigRule { name, tuning })
}

/// The name of an outcome or an action, without what it carries.
fn named(value: &impl std::fmt::Debug) -> String {
    let text = format!("{value:?}");
    text.split('(').next().unwrap_or_default().to_owned()
}

/// What a record lists for the shard's binding: a Sysdig one's object, or the
/// id.
fn shard_binding(shard: &Shard, platform: &str, tenant: &str) -> Option<Value> {
    if platform == sysdig::PLATFORM {
        return shard.sysdig.get(tenant).cloned();
    }
    shard.get(platform, tenant).map(Value::from)
}

/// Each binding's outcome is the one its answers call for ([`fate`]), a kept
/// one lists the changes it should, no binding is left out, and the shard
/// changes only where one is folded.
fn by_the_rules(
    before: (&DeploymentRecord, &Shard),
    after: (&DeploymentRecord, &Shard),
    folded: &Folded,
    answers: &Answers,
) -> Verdict {
    let had: BTreeSet<(&str, &str)> = (before.0.platforms.iter())
        .flat_map(|(platform, tenants)| {
            tenants
                .keys()
                .map(|tenant| (platform.as_str(), tenant.as_str()))
        })
        .collect();
    let told: BTreeSet<(&str, &str)> = (folded.bindings.iter())
        .map(|binding| (binding.platform.as_str(), binding.tenant.as_str()))
        .collect();
    ensure(had == told && told.len() == folded.bindings.len(), || {
        format!("the fold answers for {told:?}, not {had:?}")
    })?;
    let mut written = BTreeSet::new();
    for binding in &folded.bindings {
        let (platform, tenant) = (binding.platform.as_str(), binding.tenant.as_str());
        let list = before.0.changes_of(platform, tenant);
        let own = before.0.get(platform, tenant);
        let stays = matches!(binding.outcome, Fate::Kept | Fate::Abandoned);
        let wrong = |what: &str| format!("{what}: {binding:?}\nof {list:?}");
        let release = answers.release(platform, tenant) == Some(true);
        let mut marked = Marked::of(
            list,
            &|change| answers.ask(change),
            answers.facts.tip_version,
        );
        let expected = fate(before, (platform, tenant), &marked, answers);
        if expected == "Kept"
            && marked.folds(release)
            && !not_yet_productions(before, (platform, tenant), answers)
        {
            unfold(before, (platform, tenant), &mut marked, answers);
        }
        ensure(named(&binding.outcome) == expected, || {
            wrong(&format!("not {expected}"))
        })?;
        ensure(stays == (after.0.get(platform, tenant) == own), || {
            wrong("the record keeps a folded binding, or loses a kept one")
        })?;
        if stays {
            let kept = after.0.changes_of(platform, tenant);
            marked
                .relisted(release, kept, &binding.closed)
                .map_err(|what| wrong(&what))?;
        }
        if let Fate::Duplicate(own_binding) = &binding.outcome {
            let id = own.unwrap_or_default();
            let clean = REPLACES.iter().all(|key| own_binding.get(key).is_none());
            ensure(
                clean && lists(after.0, List::Duplicates, (platform, tenant, id)),
                || wrong("a duplicate is not listed, or still replaces a rule"),
            )?;
        }
        if let Fate::Displaced(former) = &binding.outcome {
            let whole = shard_binding(before.1, platform, tenant);
            let id = id_of(former);
            let known = lists(before.0, List::Displaced, (platform, tenant, id));
            let listed = listed(after.0, List::Displaced)
                .iter()
                .any(|(p, t, held)| (*p, *t) == (platform, tenant) && *held == former);
            ensure(whole.as_ref() == Some(former) && (listed || known), || {
                wrong("the shard's binding is not displaced whole")
            })?;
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
/// displaced ids, and those of unfinished replacements, added (when there
/// are any), the shard, the folded record.
/// Stopped after any of them, no id is lost and the next fold ends where this
/// one would have.
fn saves_safely(
    before: (&DeploymentRecord, &Shard),
    after: (&DeploymentRecord, &Shard),
    folded: &Folded,
    again: &dyn Fn(&mut DeploymentRecord, &mut Shard) -> Result<(), StateError>,
) -> Verdict {
    let staged = fold::with_displaced(before.0, folded).map_err(|error| error.to_string())?;
    let lists = folded.bindings.iter().any(|binding| {
        matches!(binding.outcome, Fate::Displaced(_)) || binding.unfinished.is_some()
    });
    ensure(staged.is_some() == lists, || {
        format!("a staged record without an id to list, or none with one: {folded:?}")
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
    // A list that names the id its place binds, or an id in both lists, which
    // the reader takes and opentide does not mean to write (a displaced id
    // stays under `displaced`): the replay's result is still one it reads.
    match run(&base, &ours, &tip) {
        Ok((after, _)) => hold("inflight_replay_form", leaves(read_deployment, &after)),
        Err(error) => hold(
            "inflight_replay",
            Err(format!("records that read: {error}")),
        ),
    }
    let [base, ours, tip] = [base, ours, tip].map(|record| listed_once(unlisted(record)));
    let (after, conflicts) = match run(&base, &ours, &tip) {
        Ok(replayed) => replayed,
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
        ids.retain(|id| !delisted(&base, record, id));
        ids
    });
    // The rule a listed entry replaces is named too: the cleanup deletes it
    // with the entry (#4958).
    let mut left = held(&after);
    left.extend(replaced(after.sysdig.iter()));
    left.extend(replaced(sysdig_entries(&after)));
    hold(
        "inflight_replay_ids",
        no_id_lost([&ids[0], &ids[1], &ids[2], &left]),
    );
    hold(
        "inflight_replay_rules",
        by_the_replay([&base, &ours, &tip, &after], &conflicts),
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

/// Each slot after a replay ("Concurrency"): a run that bound another rule
/// takes it, and the third one it met there is the one true conflict; a run
/// that did not leaves the tip's; where both sides bind one rule its changes
/// merge; and an id either side took out of a list does not come back to it.
fn by_the_replay(
    [base, ours, tip, after]: [&DeploymentRecord; 4],
    conflicts: &[String],
) -> Verdict {
    let mut expected = Vec::new();
    for (platform, _) in inflight::PLATFORMS {
        for tenant in inflight::TENANTS {
            let [was, run, held, now] =
                [base, ours, tip, after].map(|record| record.get(platform, tenant));
            let wrong = |what: &str| {
                format!("{what}: {platform} on {tenant}\n{base:?}\n{ours:?}\n{tip:?}\n{after:?}")
            };
            let rebound = run.is_some() && run != was;
            let right = if rebound || held.is_none() {
                now == run || (!rebound && now.is_none())
            } else {
                now == held || now.is_none()
            };
            ensure(right, || wrong("binds another rule"))?;
            if let (true, Some(run), Some(held)) = (rebound, run, held)
                && held != run
                && Some(held) != was
                && !delisted(base, ours, &triple(platform, tenant, held))
            {
                expected.push(vec![
                    format!("{platform}/{tenant}:"),
                    format!("kept \"{run}\""),
                    format!("had \"{held}\""),
                ]);
            }
            slot_merges(
                [was, run, held],
                [base, ours, tip, after].map(|record| record.changes_of(platform, tenant)),
            )
            .map_err(|what| wrong(&what))?;
            if platform == sysdig::PLATFORM && run == held && (was.is_none() || was == run) {
                let sides = [base, ours, tip, after].map(|record| record.sysdig.get(tenant));
                beside_the_id(sides).map_err(|what| wrong(&what))?;
            }
        }
    }
    joined_merge([base, ours, tip, after])?;
    for id in held(base) {
        let place = (id.0.as_str(), id.1.as_str(), id.2.as_str());
        let lists = |record, list| lists(record, list, place);
        // One the run names only as the rule another replaces is listed again
        // when the replay keeps no such word of it: else it is forgotten
        // (#4958).
        let unnamed = !held(ours).contains(&id) && replaces(ours, &id) && !replaces(after, &id);
        for list in [List::Displaced, List::Duplicates] {
            let removed = lists(base, list) && !lists(ours, list);
            // One the run lists elsewhere now, or binds, may be set aside.
            let gone = removed
                && !unnamed
                && (matches!(list, List::Displaced) || delisted(base, ours, &id));
            ensure(!(gone && lists(after, list)), || {
                format!("{id:?} is listed again: {base:?}\n{ours:?}\n{tip:?}\n{after:?}")
            })?;
        }
    }
    reported(conflicts, &expected)
}

/// Each policy of `joined`, by tenant and rule.
fn joined(record: &DeploymentRecord) -> BTreeSet<(String, String, i64)> {
    let tenants = record.joined.values().flatten();
    tenants
        .flat_map(|(tenant, entries)| entries.iter().map(move |entry| (tenant, entry)))
        .filter_map(|(tenant, entry)| Some((tenant, sysdig::read(entry).ok()?)))
        .flat_map(|(tenant, (id, rule))| {
            (rule.policies.into_iter()).map(move |policy| (tenant.clone(), id.clone(), policy))
        })
        .collect()
}

/// `joined` after a replay: the tip's policies, with those the run added and
/// without those it took out.
fn joined_merge([base, ours, tip, after]: [&DeploymentRecord; 4]) -> Verdict {
    let [base, ours, tip, after] = [base, ours, tip, after].map(joined);
    let expected: BTreeSet<_> = &(&tip - &(&base - &ours)) | &(&ours - &base);
    ensure(after == expected, || {
        format!("joined {after:?}, not {expected:?}")
    })
}

/// What the Sysdig binding of one rule says beside its id after a replay: what
/// the run set, or, when it set nothing, what the default branch has. A
/// replacement the run finished does not come back.
fn beside_the_id([base, ours, tip, after]: [Option<&Value>; 4]) -> Verdict {
    let Some(after) = after else {
        return Ok(());
    };
    let own = |binding: Option<&Value>| {
        let mut binding = binding.cloned().unwrap_or_default();
        if let Value::Object(object) = &mut binding {
            object.retain(|key, _| !REPLACES.contains(&key.as_str()));
        }
        binding
    };
    let expected = if base == ours { tip } else { ours };
    ensure(own(Some(after)) == own(expected), || {
        format!("the binding is {after}, not {expected:?}")
    })?;
    let finished = base
        .and_then(replaces_of)
        .filter(|_| ours.is_some_and(|ours| replaces_of(ours).is_none()));
    ensure(finished.is_none() || replaces_of(after) != finished, || {
        format!("{after} replaces a rule the run finished replacing")
    })
}

/// Whether `record` retired `id`: `base` lists it, and `record` holds it
/// nowhere, though a binding may still say it replaces it.
fn delisted(base: &DeploymentRecord, record: &DeploymentRecord, id: &Id) -> bool {
    let place = (id.0.as_str(), id.1.as_str(), id.2.as_str());
    let listed = [List::Displaced, List::Duplicates]
        .into_iter()
        .any(|list| lists(base, list, place));
    listed && !held(record).contains(id)
}

/// The rules the Sysdig bindings of `record` replace. A replacement makes a
/// new rule, so a binding of the rule `base` binds says no more than `base`.
fn replacements(base: &DeploymentRecord, record: &DeploymentRecord) -> BTreeSet<Id> {
    let made = record.sysdig.iter().filter(|(tenant, object)| {
        base.sysdig.get(*tenant).is_none_or(|was| {
            id_of(was) != id_of(object) || replaces_of(was) == replaces_of(object)
        })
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

/// `record` with an id both lists name under `displaced` alone.
fn listed_once(mut record: DeploymentRecord) -> DeploymentRecord {
    let displaced = record.displaced.clone();
    for (platform, tenants) in &mut record.duplicates {
        for (tenant, list) in tenants.iter_mut() {
            let first = displaced
                .get(platform)
                .and_then(|tenants| tenants.get(tenant));
            list.retain(|binding| {
                first.is_none_or(|first| first.iter().all(|held| id_of(held) != id_of(binding)))
            });
        }
        tenants.retain(|_, list| !list.is_empty());
    }
    record.duplicates.retain(|_, tenants| !tenants.is_empty());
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
    let Some((drawn, shard, answers)) = scene(draw) else {
        return;
    };
    // A list that names the id its place binds, which the reader takes and no
    // run writes: the plan is made, deletes nothing that somebody holds, and
    // settles. What becomes of each entry is asked of the record without it,
    // since there is no telling which one counts.
    let (plan, unread) = answers.plan(&drawn, &shard);
    hold("inflight_retire_unread", fails_unread(&plan, unread));
    if let Ok(plan) = plan {
        hold(
            "inflight_retire_held",
            deletes_nothing_held(&drawn, &shard, &answers, &plan),
        );
        let all = vec![Outcome::Deleted; plan.retirements.len()];
        let settled = retire::settle(&plan, &all).map_err(|error| error.to_string());
        hold(
            "inflight_retire_form",
            settled.and_then(|settled| leaves(read_deployment, &settled)),
        );
    }
    let record = unlisted(drawn);
    let (plan, unread) = answers.plan(&record, &shard);
    hold("inflight_retire_unread", fails_unread(&plan, unread));
    let Ok(plan) = plan else {
        return;
    };
    hold(
        "inflight_retire_owned",
        spares(&record, &shard, &answers, &plan),
    );
    hold(
        "inflight_retire_rules",
        complete(&record, &shard, &answers, &plan),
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
    let done = match retire::settle(&plan, &all).map(|settled| answers.plan(&settled, &shard)) {
        // It asks about an id the first run listed, which cannot be read.
        Ok((Err(_), true)) if plan.record.duplicates != record.duplicates => return,
        Ok((again, _)) => Ok(again),
        Err(error) => Err(error),
    };
    hold(
        "inflight_retire_twice",
        nothing_left(&record, &plan, &answers, done),
    );
}

/// A plan fails when, and only when, a fact cannot be read.
fn fails_unread(plan: &Result<Plan, StateError>, unread: bool) -> Verdict {
    ensure(plan.is_err() == unread, || {
        format!("a plan fails when, and only when, a fact cannot be read: {plan:?}")
    })
}

/// Whatever the record lists, a plan deletes no id that the shard, another
/// record or the binding this record keeps holds.
fn deletes_nothing_held(
    record: &DeploymentRecord,
    shard: &Shard,
    answers: &Answers,
    plan: &Plan,
) -> Verdict {
    for retirement in &plan.retirements {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let id = retirement.id.as_str();
        let settles = (plan.retirements.iter()).any(|other| {
            other.held == Held::Binding
                && (other.platform.as_str(), other.tenant.as_str()) == (platform, tenant)
        });
        let kept = !settles && plan.record.get(platform, tenant) == Some(id);
        let elsewhere = owned(
            (record, shard, answers),
            (platform, tenant, id),
            Held::Binding,
        );
        ensure(
            retirement.action != Action::Delete || !(kept || elsewhere),
            || format!("deletes what is held: {retirement:?}\nof {record:?}\nshard {shard:?}"),
        )?;
    }
    Ok(())
}

/// A second run finds nothing to retire, but for the rule a listed one that
/// stays still replaces, and for a Sysdig rule the first run moved to
/// `duplicates` (the shard binds none, so any block at the tip may be its)
/// whose name the tip does not deploy: production takes back only a rule it
/// deploys by name, so "a later cleanup deletes it" (deployment-state 1.39).
/// What waits for production stays too, with each entry that replaces it.
fn nothing_left(
    record: &DeploymentRecord,
    first: &Plan,
    answers: &Answers,
    plan: Result<Result<Plan, StateError>, StateError>,
) -> Verdict {
    let moved = |again: &Retirement| {
        let place = (&*again.platform, &*again.tenant, &*again.id);
        let named = sysdig::read(&again.binding).ok().and_then(|(_, rule)| {
            let copy = TipCopy::SysdigRule {
                name: &rule.name,
                tuning: rule.tuning,
            };
            answers.deploys(place.0, place.1, copy)
        });
        again.held == Held::Duplicate
            && place.0 == sysdig::PLATFORM
            && !lists(record, List::Duplicates, place)
            && lists(&first.record, List::Duplicates, place)
            && named == Some(false)
    };
    match plan {
        // The plan has the replaced rule first.
        Ok(Ok(plan)) => {
            let mut waits = BTreeSet::new();
            for again in &plan.retirements {
                let at = |id| (&again.platform, &again.tenant, id);
                let waiting = again.action == Action::Leave(Left::Unfinished)
                    || (again.replaces.iter()).any(|old| waits.contains(&at(old)));
                if waiting {
                    waits.insert(at(&again.id));
                }
                ensure(
                    waiting || moved(again) || again.held == Held::Replaced,
                    || format!("a retired record retires again: {:?}", plan.retirements),
                )?;
            }
            Ok(())
        }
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

/// Whether the cleanup leaves the Sysdig rule `binding` under `duplicates` or
/// `displaced` (deployment-state 1.39, 1.50): production is about to take it
/// back, or, under `duplicates` alone, it has, and the record still binds
/// another rule that this plan does not retire.
fn stays(
    (record, shard, answers): (&DeploymentRecord, &Shard, &Answers),
    plan: &Plan,
    (platform, tenant, binding): (&str, &str, &Value),
) -> bool {
    let id = id_of(binding);
    let place = (platform, tenant, id);
    if platform != sysdig::PLATFORM {
        return false;
    }
    let bound = record.get(platform, tenant);
    if bound == Some(id) && plan.record.get(platform, tenant).is_none() {
        // The binding, which the plan moved to the list it was on already.
        return moves((record, shard, answers), place);
    }
    if shard.get(platform, tenant) == Some(id) {
        if !lists(record, List::Duplicates, place) {
            return false;
        }
        // A binding the plan moved to the list is no longer beside it.
        return bound.is_some_and(|bound| bound != id)
            && plan.record.get(platform, tenant) == bound
            && !plan.retirements.iter().any(|retirement| {
                retirement.held == Held::Binding
                    && (&*retirement.platform, &*retirement.tenant) == (platform, tenant)
            });
    }
    // An id in both lists, which opentide never writes, is the `displaced`
    // entry's: the kind it gives counts.
    let entry = listed(record, List::Displaced)
        .into_iter()
        .find(|(on, at, held)| (*on, *at, id_of(held)) == place)
        .map_or(binding, |(_, _, held)| held);
    let Ok((_, listed)) = sysdig::read(entry) else {
        return false;
    };
    // The generator names each rule for its id, so no two share a name.
    answers.release(platform, tenant) == Some(true)
        && !owned((record, shard, answers), place, Held::Duplicate)
        && answers.deploys(
            platform,
            tenant,
            TipCopy::SysdigRule {
                name: &listed.name,
                tuning: listed.tuning,
            },
        ) == Some(true)
}

/// The rules the record's Sysdig entries of `retirement`'s id replace: the
/// binding it retires, then its entry under each list, a rule once.
fn replacings<'r>(record: &'r DeploymentRecord, retirement: &Retirement) -> Vec<&'r str> {
    let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
    let binding = (retirement.held == Held::Binding && platform == sysdig::PLATFORM)
        .then(|| record.sysdig.get(tenant))
        .flatten();
    let lists = [List::Displaced, List::Duplicates]
        .into_iter()
        .flat_map(|list| listed(record, list))
        .filter(|(p, t, binding)| *p == platform && *t == tenant && id_of(binding) == retirement.id)
        .map(|(_, _, binding)| binding);
    let mut out = Vec::new();
    for replaces in binding.into_iter().chain(lists).filter_map(replaces_of) {
        if !out.contains(&replaces) {
            out.push(replaces);
        }
    }
    out
}

/// The rule's shard or another record holds `id`, or a list of `record` names
/// the one `record` itself binds (`held` elsewhere than in the binding).
fn owned(
    (record, shard, answers): (&DeploymentRecord, &Shard, &Answers),
    (platform, tenant, id): (&str, &str, &str),
    held: Held,
) -> bool {
    let replaced = shard
        .sysdig
        .get(tenant)
        .filter(|_| platform == sysdig::PLATFORM)
        .and_then(replaces_of);
    shard.get(platform, tenant) == Some(id)
        || replaced == Some(id)
        || answers.elsewhere(platform, tenant, id) == Some(true)
        || (held != Held::Binding && record.get(platform, tenant) == Some(id))
}

/// Where the record holds the entry that replaces the [`Held::Replaced`] rule
/// `id`: the binding the plan retires, else a list.
fn source(record: &DeploymentRecord, plan: &Plan, place: (&str, &str, &str)) -> Option<Held> {
    let (platform, tenant, id) = place;
    let binding = plan.retirements.iter().any(|retirement| {
        retirement.held == Held::Binding
            && (retirement.platform.as_str(), retirement.tenant.as_str()) == (platform, tenant)
            && retirement.replaces.iter().any(|old| old == id)
    });
    // Or the binding the plan moved to `duplicates`.
    let moved = plan.record.get(platform, tenant).is_none()
        && record.sysdig.get(tenant).and_then(replaces_of) == Some(id);
    if binding || (moved && platform == sysdig::PLATFORM) {
        return Some(Held::Binding);
    }
    [
        (Held::Displaced, List::Displaced),
        (Held::Duplicate, List::Duplicates),
    ]
    .into_iter()
    .find(|(_, list)| {
        listed(record, *list).iter().any(|(p, t, binding)| {
            (*p, *t) == (platform, tenant) && replaces_of(binding) == Some(id)
        })
    })
    .map(|(held, _)| held)
}

/// The name and kind of the Sysdig rule `id`, as the binding of `tenant` or
/// what that binding replaces.
fn name_in(record: &DeploymentRecord, tenant: &str, id: &str) -> Option<(String, bool)> {
    let (own, held) = sysdig::read(record.sysdig.get(tenant)?).ok()?;
    if own == id {
        return Some((held.name, held.tuning));
    }
    let old = held.replaces.filter(|old| old.id == id)?;
    Some((old.name, old.tuning))
}

/// Whether the record's binding is the shard's own rule created again, under
/// its name and kind: the tip deploys the shard's by them, and says nothing of
/// the copy (deployment-state 1.49).
fn recreates(record: &DeploymentRecord, shard: &Shard, platform: &str, tenant: &str) -> bool {
    record.replaces_shards(shard, platform, tenant)
        && record.sysdig_binding(tenant).is_some_and(|bound| {
            let own = bound.recorded;
            (own.replaces).is_some_and(|old| old.name == own.name && old.tuning == own.tuning)
        })
}

/// Whether the cleanup moves the Sysdig rule `id`, the record's binding or
/// the rule that replaces, to `duplicates`: nobody holds it, and the tip
/// deploys it on a `RELEASE` tenant, by its name when the shard binds another
/// (deployment-state 1.39).
fn moves(
    (record, shard, answers): (&DeploymentRecord, &Shard, &Answers),
    (platform, tenant, id): (&str, &str, &str),
) -> bool {
    let own = record.get(platform, tenant) == Some(id);
    let held = if own { Held::Binding } else { Held::Replaced };
    let place = (platform, tenant, id);
    if platform != sysdig::PLATFORM
        || shard.get(platform, tenant) == Some(id)
        || (own && recreates(record, shard, platform, tenant))
        // A binding the record lists too, which opentide never writes, is
        // moved as any other; a listed rule it replaces is that entry's.
        || (!own
            && (lists(record, List::Displaced, place) || lists(record, List::Duplicates, place)))
        || owned((record, shard, answers), place, held)
    {
        return false;
    }
    let beside = shard.get(platform, tenant).is_some();
    name_in(record, tenant, id).is_some_and(|(name, tuning)| {
        // With no rule of the shard's, any at the tip may be this one.
        let copy = if beside {
            TipCopy::SysdigRule {
                name: &name,
                tuning,
            }
        } else {
            TipCopy::Any
        };
        answers.release(platform, tenant) == Some(true)
            && answers.deploys(platform, tenant, copy) == Some(true)
    })
}

/// A plan deletes an id exactly when no shard, no other record and not the
/// record's own binding holds it, and production does not deploy it on a
/// `RELEASE` tenant ("The ownership check", "The `RELEASE`-tenant guard"); and
/// it asks for the marker wherever the shard has not proved the rule.
fn spares(record: &DeploymentRecord, shard: &Shard, answers: &Answers, plan: &Plan) -> Verdict {
    for retirement in &plan.retirements {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let id = retirement.id.as_str();
        let wrong = |what: &str| format!("{what}: {retirement:?}\nof {record:?}\nshard {shard:?}");
        let place = (platform, tenant, id);
        let from = if retirement.held == Held::Replaced {
            source(record, plan, place)
        } else {
            Some(retirement.held)
        };
        let from = from.ok_or_else(|| wrong("no entry replaces it"))?;
        ensure(
            retirement.marker_required == (from != Held::Displaced),
            || wrong("the marker is asked for, or not"),
        )?;
        let production = answers.release(platform, tenant) == Some(true)
            && if derived(platform, id) {
                answers.derives(platform, tenant, id) == Some(true)
            } else {
                // A listed entry, and the rule it replaces, is its own proof; a
                // replacement of the shard's own rule is not what production
                // deploys, which is the shard's id.
                // Production finds a HarfangLab YARA file (what is not a
                // Sigma rule's address) by its marker: with no shard, a
                // duplicate can be the one it adopts.
                let file = platform == HARFANGLAB;
                let adopted = file
                    && retirement.held == Held::Duplicate
                    && shard.get(platform, tenant).is_none();
                let bound = from == Held::Binding
                    && !(retirement.held == Held::Binding
                        && recreates(record, shard, platform, tenant));
                let copy = if file {
                    TipCopy::YaraFile
                } else {
                    TipCopy::Any
                };
                (bound || adopted) && answers.deploys(platform, tenant, copy) == Some(true)
            };
        // A Sysdig rule left to production is listed, not planned
        // (deployment-state 1.39), but for one a listed entry replaces, which
        // that entry retires whatever the binding replaces too (1.28).
        let beside = platform == sysdig::PLATFORM && from == Held::Binding;
        ensure(
            from != Held::Binding || !moves((record, shard, answers), place),
            || wrong("a rule to list is retired"),
        )?;
        let production = production && !beside;
        let expected = if owned((record, shard, answers), place, retirement.held) {
            Action::Leave(Left::OwnedElsewhere)
        } else if production {
            Action::Leave(Left::Production)
        } else if unfinished(shard, answers, platform, tenant) {
            Action::Leave(Left::Unfinished)
        } else {
            Action::Delete
        };
        ensure(retirement.action == expected, || {
            wrong(&format!("not {expected:?}"))
        })?;
    }
    Ok(())
}

/// Whether production has not finished replacing a Sysdig rule on `tenant`,
/// which accepts `RELEASE`: the shard's binding still names the older one
/// (deployment-state 1.43).
fn unfinished(shard: &Shard, answers: &Answers, platform: &str, tenant: &str) -> bool {
    platform == sysdig::PLATFORM
        && answers.release(platform, tenant) == Some(true)
        && shard
            .sysdig
            .get(tenant)
            .is_some_and(|bound| bound.get("replaces").is_some())
}

/// A plan retires what it should and nothing else: a binding once no open and
/// no merged change holds it (or only merged ones do, and the tip no longer
/// sends the rule to a `PREVIEW`-only tenant, or does not have it for another
/// one no shard binds it on), every listed id, and the
/// rule each of them replaces. Every other binding keeps its other changes.
#[expect(
    clippy::too_many_lines,
    reason = "one plan, its bindings then its lists, held against the same entries"
)]
fn complete(record: &DeploymentRecord, shard: &Shard, answers: &Answers, plan: &Plan) -> Verdict {
    let closed = |change: &Change| answers.closed(change);
    let retired = |(platform, tenant, id): (&str, &str, &str)| {
        plan.retirements.iter().find(|retirement| {
            (
                retirement.platform.as_str(),
                retirement.tenant.as_str(),
                retirement.id.as_str(),
            ) == (platform, tenant, id)
        })
    };
    let mut bindings = 0;
    let mut merged = Vec::new();
    let mut entries: Vec<(&str, &str, &Value)> = Vec::new();
    for (platform, tenants) in &record.changes {
        for (tenant, list) in tenants {
            let id = record.get(platform, tenant).unwrap_or_default();
            let taken = taken(list, &closed, || {
                if answers.release(platform, tenant) == Some(false) {
                    answers.targets(platform, tenant) == Some(false)
                } else {
                    shard.get(platform, tenant).is_none()
                        && answers.has(platform, tenant) == Some(false)
                }
            });
            merged.extend(
                merged_closed(list, &closed)
                    .into_iter()
                    .map(|change| (platform.clone(), tenant.clone(), change)),
            );
            let wrong = |what: &str| {
                format!(
                    "{what}: {platform} on {tenant}, {taken:?}\n{plan:?}\nof {record:?}\nshard {shard:?}"
                )
            };
            let binding =
                retired((platform, tenant, id)).filter(|found| found.held == Held::Binding);
            let left = plan.record.changes_of(platform, tenant);
            match &taken {
                Taken::Stays(kept) => {
                    ensure(binding.is_none(), || wrong("retires what a change holds"))?;
                    ensure(left == kept, || wrong("keeps other changes"))?;
                }
                Taken::Retires(_) if moves((record, shard, answers), (platform, tenant, id)) => {
                    let listed = lists(&plan.record, List::Duplicates, (platform, tenant, id));
                    let bound = plan.record.get(platform, tenant).is_some();
                    ensure(listed && !bound && binding.is_none(), || {
                        wrong("does not list what production may take")
                    })?;
                    entries.extend(
                        record
                            .sysdig
                            .get(tenant)
                            .map(|object| (platform.as_str(), tenant.as_str(), object)),
                    );
                }
                Taken::Retires(gone) => {
                    bindings += 1;
                    ensure(binding.is_some_and(|found| found.closed == *gone), || {
                        wrong("does not retire what no change holds")
                    })?;
                    ensure(left == list, || wrong("loses the changes to settle"))?;
                    entries.extend(
                        record
                            .sysdig
                            .get(tenant)
                            .filter(|_| platform == sysdig::PLATFORM)
                            .map(|object| (platform.as_str(), tenant.as_str(), object)),
                    );
                }
            }
        }
    }
    let others = plan
        .retirements
        .iter()
        .all(|retirement| retirement.held == Held::Binding || retirement.closed.is_empty());
    let all = plan.retirements.iter().filter(|r| r.held == Held::Binding);
    ensure(others && all.count() == bindings, || {
        format!("not {bindings} bindings, or closed changes of a listed id: {plan:?}")
    })?;
    ensure(plan.merged == merged, || {
        format!(
            "reports {:?} merged and closed, not {merged:?}",
            plan.merged
        )
    })?;
    for list in [List::Displaced, List::Duplicates] {
        for (platform, tenant, binding) in listed(record, list) {
            let stays = stays((record, shard, answers), plan, (platform, tenant, binding));
            ensure(
                retired((platform, tenant, id_of(binding))).is_some() != stays,
                || {
                    format!(
                        "a listed id is retired, or not (it stays: {stays}): {binding:?} of \
                         {tenant}\n{plan:?}"
                    )
                },
            )?;
            entries.push((platform, tenant, binding));
        }
    }
    for (platform, tenant, binding) in entries {
        let Some(replaces) = replaces_of(binding) else {
            continue;
        };
        let place = (platform, tenant, replaces);
        ensure(
            retired(place).is_some()
                || owned((record, shard, answers), place, Held::Replaced)
                || lists(record, List::Displaced, place)
                || lists(record, List::Duplicates, place)
                || lists(&plan.record, List::Duplicates, place),
            || format!("the rule {binding:?} of {tenant} replaces is not retired: {plan:?}"),
        )?;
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
    let next = |retirement: &Retirement| -> Vec<usize> {
        replacings(record, retirement)
            .into_iter()
            .filter_map(|replaces| {
                at.get(&triple(&retirement.platform, &retirement.tenant, replaces))
                    .copied()
            })
            .collect()
    };
    for (index, retirement) in plan.retirements.iter().enumerate() {
        let expected = replacings(record, retirement);
        ensure(retirement.replaces == expected, || {
            format!("replaces {expected:?}: {retirement:?}")
        })?;
        ensure(
            REPLACES
                .iter()
                .all(|key| retirement.binding.get(key).is_none()),
            || format!("the binding to delete names another rule: {retirement:?}"),
        )?;
        for first in next(retirement) {
            // Following the links: do they come back here?
            let mut reached = BTreeSet::new();
            let mut todo = vec![first];
            while let Some(probe) = todo.pop() {
                if reached.insert(probe) {
                    todo.extend(next(&plan.retirements[probe]));
                }
            }
            ensure(first < index || reached.contains(&index), || {
                format!("retired before the rule it replaces: {retirement:?}\nin {plan:?}")
            })?;
        }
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
    let mut kept: BTreeSet<Id> = BTreeSet::new();
    let mut retired: BTreeSet<Id> = BTreeSet::new();
    for (index, retirement) in plan.retirements.iter().enumerate() {
        let (platform, tenant) = (retirement.platform.as_str(), retirement.tenant.as_str());
        let id = retirement.id.as_str();
        let failed = match retirement.action {
            Action::Delete => keeps(outcomes.get(index)),
            Action::Leave(left) => left == Left::Unfinished,
        };
        let waits = retirement
            .replaces
            .iter()
            .any(|replaces| kept.contains(&triple(platform, tenant, replaces)));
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
    let mut had = held(record);
    ensure(
        had.iter()
            .all(|id| retired.contains(id) || left.contains(id)),
        || format!("an id the plan does not retire is gone: {had:?}\nleft {left:?}"),
    )?;
    // A binding moved to `duplicates` may list the rule it replaces too.
    had.extend(replaced(record.sysdig.iter()));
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

    /// What is drawn reaches every outcome of the fold, and every kind of
    /// entry the retire deletes or leaves.
    #[test]
    fn every_outcome_is_reached() {
        let (mut fates, mut left) = (BTreeSet::new(), BTreeSet::new());
        for seed in 0..6_000 {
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
             Displaced OwnedElsewhere, Displaced Production, Duplicate Delete, \
             Duplicate OwnedElsewhere, Duplicate Production, Duplicate Unfinished, Replaced Delete, Replaced Unfinished"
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
        let mut twice = of(&json!({"lab": ["7"]}));
        for (tenant, list) in [("lab", vec!["7", "8"]), ("prod", vec!["7"])] {
            let list = list.into_iter().map(Value::from).collect();
            twice.set_duplicates(S1, tenant, list).expect("sets");
        }
        let once = listed_once(twice.clone());
        assert_eq!(once.displaced, twice.displaced);
        assert_eq!(once.duplicates[S1]["lab"], ["8"]);
        assert_eq!(once.duplicates[S1]["prod"], ["7"]);
        twice
            .set_duplicates(S1, "lab", vec![json!("7")])
            .expect("sets");
        twice.set_duplicates(S1, "prod", Vec::new()).expect("sets");
        assert!(listed_once(twice).duplicates.is_empty());
    }

    #[test]
    fn a_replay_that_changes_what_it_should_not_is_seen() {
        assert_eq!(replayed_once(&1, Ok((1, Vec::new()))), Ok(()));
        assert!(replayed_once(&1, Ok((2, Vec::new()))).is_err());
        assert!(replayed_once(&1, Ok((1, vec!["conflict".into()]))).is_err());
        assert!(replayed_once(&1, Err(StateError::new("x", "y"))).is_err());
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
                    && answers.deploys(S1, "lab", TipCopy::Any) == Some(yes == "deploys")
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
    fn a_plan_that_retires_too_much_or_too_little_is_seen() {
        let (closed, empty, none, plan) = planned();
        let judged = |record: &DeploymentRecord, plan: &Plan| complete(record, &empty, &none, plan);
        assert_eq!(judged(&closed, &plan), Ok(()));
        for at in 0..2 {
            let mut fewer = plan.clone();
            fewer.retirements.remove(at);
            assert!(judged(&closed, &fewer).is_err());
        }
        let mut lost = plan.clone();
        lost.record.changes[S1]["lab"].clear();
        assert!(judged(&closed, &lost).is_err());
        // An open change holds it: the plan of the closed one deletes it.
        let lists = json!({"displaced": {S1: {"lab": ["42"]}}});
        let open = record(&json!({S1: {"lab": "41"}}), 2, &lists);
        let kept = none.plan(&open, &empty).0.expect("plans");
        assert_eq!(judged(&open, &kept), Ok(()));
        let mut deletes = kept.clone();
        deletes.retirements.insert(0, plan.retirements[0].clone());
        assert!(judged(&open, &deletes).is_err());
        // Held by a merged change on a PREVIEW-only tenant the tip still sends
        // the rule to (every other answer no).
        let mut merged = record(&json!({S1: {"lab": "41"}}), 3, &lists);
        merged.changes[S1]["lab"][0].merged = true;
        let pruned = none.plan(&merged, &empty).0.expect("plans");
        assert_eq!(judged(&merged, &pruned), Ok(()));
        assert!(judged(&merged, &kept).is_err());
        let mut silent = pruned.clone();
        silent.merged.clear();
        assert!(judged(&merged, &silent).is_err());
        let targeted = (0..256_u32)
            .map(|bits| {
                Answers::of(Facts {
                    answers: (0..8).map(|at| Some(bits >> at & 1 == 1)).collect(),
                    ..none.facts.clone()
                })
            })
            .find(|answers| {
                answers.release(S1, "lab") == Some(false)
                    && answers.targets(S1, "lab") == Some(true)
            })
            .expect("the questions have answers of their own");
        assert!(complete(&merged, &empty, &targeted, &pruned).is_err());
        // The rule a retired binding replaces.
        let object = json!({"id": "42", "name": "n", "policies": [], "replaces": "41",
            "replaces_name": "m"});
        let renamed = record(&json!({"sysdig": {"lab": object}}), 3, &json!({}));
        let plan = none.plan(&renamed, &empty).0.expect("plans");
        assert_eq!(judged(&renamed, &plan), Ok(()));
        let mut alone = plan;
        alone.retirements.remove(0);
        assert!(judged(&renamed, &alone).is_err());
    }

    #[test]
    fn a_replaced_rule_is_judged_by_what_replaces_it() {
        let object = json!({"id": "42", "name": "n", "policies": [], "replaces": "41",
            "replaces_name": "m"});
        let (empty, none, all) = (shard(&json!({})), answers(false), answers(true));
        // Production deploys what the binding replaces.
        let bound = record(&json!({"sysdig": {"lab": object}}), 3, &json!({}));
        let plan = none.plan(&bound, &empty).0.expect("plans");
        assert_eq!(plan.retirements[0].held, Held::Replaced);
        assert_eq!(spares(&bound, &empty, &none, &plan), Ok(()));
        assert!(spares(&bound, &empty, &all, &plan).is_err());
        let unmarked = |record: &DeploymentRecord, plan: &Plan| {
            let mut plan = plan.clone();
            plan.retirements[0].marker_required ^= true;
            spares(record, &empty, &none, &plan)
        };
        assert!(unmarked(&bound, &plan).is_err());
        // A displaced entry proved it, a duplicate did not.
        for (list, marker) in [("displaced", false), ("duplicates", true)] {
            let lists = json!({list: {"sysdig": {"lab": [object]}}});
            let listed = record(&json!({}), 3, &lists);
            let plan = none.plan(&listed, &empty).0.expect("plans");
            assert_eq!(plan.retirements[0].marker_required, marker);
            assert_eq!(spares(&listed, &empty, &none, &plan), Ok(()));
            assert!(unmarked(&listed, &plan).is_err());
        }
    }

    #[test]
    fn a_harfanglab_file_production_adopts_is_guarded_by_its_kind() {
        let told = |file: bool| {
            (0..65_536_u32)
                .map(|bits| {
                    Answers::of(Facts {
                        answers: (0..16).map(|at| Some(bits >> at & 1 == 1)).collect(),
                        ..answers(false).facts
                    })
                })
                .find(|told| {
                    let deploys = |copy| told.deploys(HARFANGLAB, "lab", copy);
                    told.release(HARFANGLAB, "lab") == Some(true)
                        && told.elsewhere(HARFANGLAB, "lab", "5a") == Some(false)
                        && deploys(TipCopy::YaraFile) == Some(file)
                        && deploys(TipCopy::Any) == Some(!file)
                })
                .expect("the questions have answers of their own")
        };
        let lists = json!({"duplicates": {HARFANGLAB: {"lab": ["5a"]}}});
        let (listed, empty) = (record(&json!({}), 1, &lists), shard(&json!({})));
        let binds = shard(&json!({HARFANGLAB: {"lab": "6b"}}));
        for (shard, file, expected) in [
            (&empty, true, Action::Leave(Left::Production)),
            (&empty, false, Action::Delete),
            (&binds, true, Action::Delete),
        ] {
            let told = told(file);
            let mut plan = told.plan(&listed, shard).0.expect("plans");
            assert_eq!(plan.retirements[0].action, expected);
            assert_eq!(spares(&listed, shard, &told, &plan), Ok(()));
            plan.retirements[0].action = match expected {
                Action::Delete => Action::Leave(Left::Production),
                Action::Leave(_) => Action::Delete,
            };
            assert!(spares(&listed, shard, &told, &plan).is_err());
        }
    }

    #[test]
    fn a_fold_that_leaves_a_binding_or_part_of_one_out_is_seen() {
        let answers = answers(true);
        let own = json!({"id": "41", "name": "n", "policies": []});
        let bound = record(&json!({"sysdig": {"lab": own}}), 1, &json!({}));
        let replacing = json!({"id": "7", "name": "n", "policies": [], "replaces": "42",
            "replaces_name": "m"});
        let binds = shard(&json!({"sysdig": {"lab": replacing}}));
        // Only the forge's word puts the shard's rule aside.
        let answers = Answers {
            states: ChangeStates::parse(r#"{"github": {"1": "merged"}}"#).expect("parses"),
            ..answers
        };
        let (next, next_shard, folds) = folded(&bound, &binds, &answers);
        let judged = |next: &DeploymentRecord, folds: &Folded| {
            by_the_rules((&bound, &binds), (next, &next_shard), folds, &answers)
        };
        assert_eq!(named(&folds.bindings[0].outcome), "Displaced");
        assert_eq!(judged(&next, &folds), Ok(()));
        assert!(judged(&next, &Folded::default()).is_err());
        // The entry forgets rule 42.
        let bare = json!({"id": "7", "name": "n", "policies": []});
        let mut stripped = next.clone();
        stripped
            .set_displaced("sysdig", "lab", vec![bare.clone()])
            .expect("sets");
        assert!(judged(&stripped, &folds).is_err());
        let mut told = folds.clone();
        told.bindings[0].outcome = Fate::Displaced(bare);
        assert!(judged(&stripped, &told).is_err());
    }

    #[test]
    fn a_replayed_binding_with_the_wrong_object_is_seen() {
        let of = |policy: u64, replaces: Option<&str>| {
            let mut object = json!({"id": "41", "name": "n", "policies": [policy]});
            if let Some(id) = replaces {
                object["replaces"] = json!(id);
                object["replaces_name"] = json!("m");
            }
            object
        };
        let (one, two, three) = (of(1, None), of(2, None), of(3, None));
        let judged = |base: Option<&Value>, ours, now| {
            beside_the_id([base, Some(ours), Some(&three), Some(now)])
        };
        // The run's policies, or the default branch's when it set none.
        assert_eq!(judged(Some(&one), &two, &two), Ok(()));
        assert!(judged(Some(&one), &two, &three).is_err());
        assert_eq!(judged(None, &two, &two), Ok(()));
        assert_eq!(judged(Some(&one), &one, &three), Ok(()));
        assert!(judged(Some(&one), &one, &one).is_err());
        // A finished replacement comes back; one only the tip knows stays.
        let (had, again) = (of(1, Some("7")), of(2, Some("7")));
        assert!(judged(Some(&had), &two, &again).is_err());
        assert_eq!(judged(Some(&one), &two, &again), Ok(()));
    }

    #[test]
    fn an_open_or_wrongly_named_fold_is_seen() {
        let answers = answers(true);
        let judged = |record: &DeploymentRecord, shard: &Shard, wrong: Fate| {
            let (next, next_shard, mut folds) = folded(record, shard, &answers);
            let (before, after) = ((record, shard), (&next, &next_shard));
            assert_eq!(by_the_rules(before, after, &folds, &answers), Ok(()));
            folds.bindings[0].outcome = wrong;
            by_the_rules(before, after, &folds, &answers)
        };
        let of = |number| record(&json!({S1: {"lab": "41"}}), number, &json!({}));
        let empty = shard(&json!({}));
        assert!(judged(&of(1), &empty, Fate::Confirmed).is_err());
        assert!(judged(&of(1), &shard(&json!({S1: {"lab": "41"}})), Fate::Moved).is_err());
        assert!(judged(&of(2), &empty, Fate::Moved).is_err());
        assert!(judged(&of(3), &empty, Fate::Kept).is_err());
        // Folded into an empty place with the change still open.
        let (open, mut moved) = (of(2), empty.clone());
        moved
            .set(
                S1,
                "lab",
                &opentide_workspace::state::shard::ExternalId::Int(41),
            )
            .expect("sets");
        let mut gone = open.clone();
        gone.unbind(S1, "lab");
        let (_, _, mut folds) = folded(&open, &empty, &answers);
        folds.bindings[0].outcome = Fate::Moved;
        assert!(by_the_rules((&open, &empty), (&gone, &moved), &folds, &answers).is_err());
        // An address production does not derive is a duplicate, not dropped.
        let address = record(&json!({"splunk": {"lab": "Rule A"}}), 1, &json!({}));
        let marked = Marked::of(
            address.changes_of("splunk", "lab"),
            &|c| answers.ask(c),
            None,
        );
        let of = |derives: bool| {
            let told = (0..4096_u32)
                .map(|bits| {
                    Answers::of(Facts {
                        answers: (0..12).map(|at| Some(bits >> at & 1 == 1)).collect(),
                        ..answers.facts.clone()
                    })
                })
                .find(|told| {
                    told.release("splunk", "lab") == Some(true)
                        && told.derives("splunk", "lab", "Rule A") == Some(derives)
                })
                .expect("the questions have answers of their own");
            fate((&address, &empty), ("splunk", "lab"), &marked, &told)
        };
        assert_eq!((of(true), of(false)), ("Dropped", "Duplicate"));
    }

    #[test]
    fn a_replay_that_breaks_a_rule_is_seen() {
        let of = |id: &str, number, lists: &Value| record(&json!({S1: {"lab": id}}), number, lists);
        let (none, no) = (
            record(&json!({}), 1, &json!({"duplicates": {S1: {"lab": ["9"]}}})),
            json!({}),
        );
        let (ours, tip) = (of("41", 1, &no), of("42", 2, &no));
        let run = |base: &DeploymentRecord, ours: &DeploymentRecord, tip: &DeploymentRecord| {
            let mut after = tip.clone();
            let conflicts = replay_deployment(base, ours, &mut after, "p").expect("replays");
            (after, conflicts)
        };
        let (after, conflicts) = run(&none, &ours, &tip);
        assert_eq!(conflicts.len(), 1);
        let judged = |after: &DeploymentRecord, conflicts: &[String]| {
            by_the_replay([&none, &ours, &tip, after], conflicts)
        };
        assert_eq!(judged(&after, &conflicts), Ok(()));
        assert!(judged(&after, &[]).is_err());
        assert!(judged(&tip, &conflicts).is_err());
        // The id the run retired is back in its list.
        for list in ["displaced", "duplicates"] {
            let listed = of("41", 1, &json!({list: {S1: {"lab": ["7"]}}}));
            let back =
                |after: &DeploymentRecord| by_the_replay([&listed, &ours, &listed, after], &[]);
            assert_eq!(back(&run(&listed, &ours, &listed).0), Ok(()));
            assert!(back(&listed).is_err());
            assert!(delisted(&listed, &ours, &triple(S1, "lab", "7")));
            assert!(!delisted(&listed, &listed, &triple(S1, "lab", "7")));
        }
        // A change of the binding both hold is gone.
        let (one, two) = (of("41", 1, &no), of("41", 2, &no));
        let (after, _) = run(&none, &one, &two);
        let shared = |after: &DeploymentRecord| by_the_replay([&none, &one, &two, after], &[]);
        assert_eq!(shared(&after), Ok(()));
        assert!(shared(&two).is_err());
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
        unlinked.retirements[2].replaces.clear();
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

        let left = |again| nothing_left(&record, &plan, &none, again);
        assert_eq!(left(Ok(none.plan(&gone, &empty).0)), Ok(()));
        assert!(left(Ok(Ok(plan.clone()))).is_err());
        assert!(left(Err(StateError::new("x", "y"))).is_err());
        assert!(left(Ok(Err(StateError::new("x", "y")))).is_err());
    }

    /// #4620: the cleanup lists the staging copy of a rule the tip may
    /// deploy; when the tip has it under another name, the next one deletes it.
    #[test]
    fn a_rule_moved_to_the_list_may_retire_next() {
        let (empty, yes, no) = (shard(&json!({})), answers(true), answers(false));
        let object = json!({"id": "42", "name": "m", "policies": [1]});
        let bound = record(&json!({"sysdig": {"lab": object}}), 3, &json!({}));
        let first = retire::plan(
            &bound,
            &empty,
            &retire::Facts {
                closed: &|_| true,
                release_tenant: &|_, _| Ok(true),
                release_in_org: &|_, _| Ok(true),
                tip_deploys: &|_, _, copy| Ok(copy == TipCopy::Any),
                tip_targets: &|_, _| Ok(true),
                tip_has: &|_, _| Ok(true),
                tip_derives: &|_, _, _| Ok(false),
                owned_elsewhere: &|_, _, _| Ok(false),
            },
        )
        .expect("plans");
        let settled = retire::settle(&first, &[]).expect("settles");
        assert!(lists(&settled, List::Duplicates, ("sysdig", "lab", "42")));
        let again = || Ok(no.plan(&settled, &empty).0);
        assert_eq!(
            again().map(|plan| plan.map(|plan| plan.retirements.len())),
            Ok(Ok(1))
        );
        assert_eq!(nothing_left(&bound, &first, &no, again()), Ok(()));
        // The tip deploys its name: production is to take it back.
        assert!(nothing_left(&bound, &first, &yes, again()).is_err());
        // It was listed already, or this plan did not list it.
        assert!(nothing_left(&settled, &first, &no, again()).is_err());
        let mut unlisted = first.clone();
        unlisted.record.duplicates.clear();
        assert!(nothing_left(&bound, &unlisted, &no, again()).is_err());
    }

    /// #4620: whatever the lists name, no plan deletes what somebody holds.
    #[test]
    fn a_plan_that_deletes_a_held_id_is_seen() {
        let (empty, no) = (shard(&json!({})), answers(false));
        let refused = || Err(StateError::new("x", "y"));
        assert_eq!(fails_unread(&refused(), true), Ok(()));
        assert!(fails_unread(&refused(), false).is_err());
        let lists = json!({"duplicates": {S1: {"lab": ["41", "9"]}}});
        let open = record(&json!({S1: {"lab": "41"}}), 2, &lists);
        let plan = no.plan(&open, &empty).0.expect("plans");
        assert_eq!(deletes_nothing_held(&open, &empty, &no, &plan), Ok(()));
        let mut wrong = plan.clone();
        for retirement in &mut wrong.retirements {
            retirement.action = Action::Delete;
        }
        assert!(deletes_nothing_held(&open, &empty, &no, &wrong).is_err());
        let holds = shard(&json!({S1: {"lab": "9"}}));
        assert!(deletes_nothing_held(&open, &holds, &no, &plan).is_err());
        assert!(deletes_nothing_held(&open, &empty, &answers(true), &plan).is_err());
    }

    /// Answers where the tip deploys each Sysdig rule of `lab` as `deploys`
    /// says, by id and kind, production deploys to `lab`, and nobody else
    /// holds a rule. Change 3 is closed, as in [`answers`].
    fn tip(deploys: &[(&str, bool, bool)]) -> Answers {
        // An answer hangs on the question's place in the list: one of the
        // lengths keeps these questions apart.
        (6..=14)
            .flat_map(|len| (0..1_u32 << len).map(move |mask| (len, mask)))
            .map(|(len, mask)| {
                let mut answers = answers(true);
                answers.facts.answers = (0..len).map(|bit| Some(mask >> bit & 1 == 1)).collect();
                answers
            })
            .find(|answers| {
                answers.release("sysdig", "lab") == Some(true)
                    && deploys.iter().all(|(id, tuning, deploys)| {
                        let name = &format!("Rule {id}");
                        let copy = TipCopy::SysdigRule {
                            name,
                            tuning: *tuning,
                        };
                        answers.elsewhere("sysdig", "lab", id) == Some(false)
                            && answers.deploys("sysdig", "lab", copy) == Some(*deploys)
                    })
            })
            .expect("one of the masks answers so")
    }

    /// #4779: a displaced rule the tip deploys waits for production (#4702),
    /// as does one the record lists too or that replaces the shard's.
    #[test]
    fn a_rule_that_waits_for_production_is_not_missed() {
        let rule = |id: &str, more: &Value| {
            let mut rule = json!({"id": id, "name": format!("Rule {id}"), "policies": []});
            for (key, value) in more.as_object().into_iter().flatten() {
                rule[key] = value.clone();
            }
            rule
        };
        let (none, tuning) = (json!({}), json!({"tuning": true}));
        let lab = |rules: &[Value]| json!({"sysdig": {"lab": rules}});
        let bound = |rule: Value| json!({"sysdig": {"lab": rule}});
        let empty = shard(&none);
        let judged = |record: &DeploymentRecord, shard: &Shard, answers: &Answers, plan: &Plan| {
            spares(record, shard, answers, plan)
                .and_then(|()| complete(record, shard, answers, plan))
        };

        // The tip deploys 42, which only the list names.
        let displaced = record(&none, 3, &json!({"displaced": lab(&[rule("42", &none)])}));
        let (back, gone) = (tip(&[("42", false, true)]), tip(&[("42", false, false)]));
        let waits = back.plan(&displaced, &empty).0.expect("plans");
        let deletes = gone.plan(&displaced, &empty).0.expect("plans");
        assert_eq!((waits.retirements.len(), deletes.retirements.len()), (0, 1));
        assert_eq!(judged(&displaced, &empty, &back, &waits), Ok(()));
        assert_eq!(judged(&displaced, &empty, &gone, &deletes), Ok(()));
        assert!(judged(&displaced, &empty, &back, &deletes).is_err());
        assert!(judged(&displaced, &empty, &gone, &waits).is_err());

        // 41 replaces 42, which waits.
        let chain = json!({"replaces": "42", "replaces_name": "Rule 42"});
        let chain = json!({"displaced": lab(&[rule("41", &chain), rule("42", &none)])});
        let chain = record(&none, 3, &chain);
        let both = tip(&[("41", false, false), ("42", false, true)]);
        let plan = both.plan(&chain, &empty).0.expect("plans");
        assert_eq!(plan.retirements.len(), 1);
        assert_eq!(judged(&chain, &empty, &both, &plan), Ok(()));

        // In both lists, as two kinds: the displaced entry's counts.
        let kinds = json!({"displaced": lab(&[rule("42", &none)]),
                           "duplicates": lab(&[rule("42", &tuning)])});
        let kinds = record(&none, 3, &kinds);
        let other = tip(&[("42", false, false), ("42", true, true)]);
        let plan = other.plan(&kinds, &empty).0.expect("plans");
        assert_eq!(plan.retirements.len(), 1);
        assert_eq!(judged(&kinds, &empty, &other, &plan), Ok(()));

        // The binding, listed already, and one that replaces the shard's rule
        // under another name: both are listed, neither is retired.
        let twice = json!({"duplicates": lab(&[rule("42", &none)])});
        let twice = record(&bound(rule("42", &none)), 3, &twice);
        let over = json!({"replaces": "41", "replaces_name": "Rule 41"});
        let over = record(&bound(rule("42", &over)), 3, &none);
        let shards = shard(&bound(rule("41", &none)));
        for (record, shard) in [(&twice, &shards), (&over, &shards)] {
            let plan = back.plan(record, shard).0.expect("plans");
            assert_eq!(plan.retirements, []);
            assert!(lists(
                &plan.record,
                List::Duplicates,
                ("sysdig", "lab", "42")
            ));
            assert_eq!(judged(record, shard, &back, &plan), Ok(()));
        }
        // The shard's own rule created again is no rule the tip deploys.
        let again = json!({"name": "Rule 41", "replaces": "41", "replaces_name": "Rule 41"});
        let again = record(&bound(rule("42", &again)), 3, &none);
        let named = tip(&[("41", false, true), ("42", false, true)]);
        let plan = named.plan(&again, &shards).0.expect("plans");
        assert_eq!(plan.retirements.len(), 1);
        assert_eq!(judged(&again, &shards, &named, &plan), Ok(()));
    }
}
