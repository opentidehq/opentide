//! A tenant's name-keyed inflight records: a Sysdig tenant's Falco macros and
//! lists and a Splunk tenant's search macros (deployment-state, "Name-keyed
//! inflight records"), through the same fold, replay and retire.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::path::Path;

use opentide_workspace::MemoryFs;
use opentide_workspace::state::fold::{ChangeStates, Merged};
use opentide_workspace::state::fold_named::{
    FoldedEntry, FoldedMacros, NamedOutcome, fold_falco, fold_macros, with_displaced,
};
use opentide_workspace::state::inflight::{Change, FalcoId, FalcoRecord, MacroKey, MacrosRecord};
use opentide_workspace::state::replay::{replay_falco, replay_macros};
use opentide_workspace::state::retire::{Action, Left, Outcome};
use opentide_workspace::state::retire_named::{
    NamedFacts, NamedHeld, NamedPlan, NamedRetirement, plan_falco, plan_macros, settle_falco,
    settle_macros,
};
use opentide_workspace::state::shard::StateError;
use opentide_workspace::sysdig_falco::{Key, State, load_state, save_state, state_path};

use super::deployment::replayed_once;
use super::{
    Marked, ROOT, TENANT, Taken, Verdict, ensure, hold, keeps, leaves, load, merged_closed,
    merges_changes, no_id_lost, outcomes, read_falco, read_macros, reported, slot_merges, taken,
};
use crate::generate::Draw;
use crate::generate::inflight::{self, FALCO_KEYS, Facts, MACRO_KEYS, Side, state_text, worn};

/// What the forge, the tenant and the tip say of a record.
struct Answers {
    facts: Facts,
    states: ChangeStates,
}

impl Answers {
    fn of(facts: Facts) -> Self {
        let states = ChangeStates::parse(&facts.text).unwrap_or_default();
        Self { facts, states }
    }

    /// What the retire does with a list: a `PREVIEW`-only tenant prunes an
    /// entry the tip holds no more.
    fn takes(&self, key: &impl Debug, list: &[Change]) -> Taken {
        taken(list, &|change| self.closed(change), || {
            self.release() == Some(false) && self.holds(key) == Some(false)
        })
    }

    fn ask(&self, change: &Change) -> Merged {
        self.states.ask(change)
    }

    fn closed(&self, change: &Change) -> bool {
        self.ask(change) == Merged::Closed
    }

    fn release(&self) -> Option<bool> {
        self.facts.answer("release")
    }

    fn holds(&self, key: &impl Debug) -> Option<bool> {
        self.facts.answer(&format!("holds|{key:?}"))
    }

    /// Runs `plan` over the facts, a state file that names a key as `named`
    /// says and binds an id as `bound` says: the plan, and whether a fact it
    /// asked for could not be read.
    fn plan<K: Debug, P>(
        &self,
        named: &dyn Fn(&K, Option<&str>) -> bool,
        bound: &dyn Fn(&str) -> bool,
        plan: impl FnOnce(&NamedFacts<'_, K>) -> P,
    ) -> (P, bool) {
        let unread = Cell::new(false);
        let answer = |fact: Option<bool>| {
            fact.ok_or_else(|| {
                unread.set(true);
                "it could not be read".to_owned()
            })
        };
        let plan = plan(&NamedFacts {
            closed: &|change| self.closed(change),
            release_tenant: &|| answer(self.release()),
            tip_holds: &|key| answer(self.holds(key)),
            production_takes: &|_| Ok(false),
            owned_elsewhere: &|key, id| Ok(named(key, id)),
            id_bound: &|id| Ok(bound(id)),
        });
        (plan, unread.get())
    }
}

/// A base side and two others made from it.
fn sides(draw: &mut Draw<'_, '_>, places: usize) -> [Side; 3] {
    let base = inflight::side(draw, places);
    let ours = inflight::related(draw, &base, places);
    let tip = inflight::related(draw, &base, places);
    [base, ours, tip]
}

/// An entry's changes before a fold, and after it when it is still held.
type Lists = (Vec<Change>, Option<Vec<Change>>);

/// What the state file has under an entry's key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InState {
    Nothing,
    /// The entry itself: its id, or for a macro its key.
    Same,
    /// Another id.
    Other,
}

/// Each entry's outcome is the one its answers call for ("Name-keyed state in
/// pull requests"): the fold takes what a merged change holds on a tenant that
/// takes `RELEASE`, and puts another id aside only with the forge's word. An
/// entry stays in the record exactly when its outcome says so, with the
/// changes it should list, and no entry of the record (`keys`) is left out.
fn by_the_rules<K: Debug + PartialEq>(
    (keys, folded): (&[&K], &[FoldedEntry<K>]),
    answers: &Answers,
    in_state: &dyn Fn(&K) -> InState,
    lists: &dyn Fn(&K) -> Lists,
) -> Verdict {
    let release = answers.release() == Some(true);
    let told = |key: &&K| folded.iter().any(|entry| entry.key == **key);
    ensure(keys.len() == folded.len() && keys.iter().all(told), || {
        format!("the fold answers for {folded:?}, not {keys:?}")
    })?;
    for entry in folded {
        let (before, after) = lists(&entry.key);
        let wrong = |what: &str| format!("{what}: {entry:?}\n was {before:?}\n now {after:?}");
        // These changes have no version: an unasked one keeps its mark.
        let marked = Marked::of(&before, &|change| answers.ask(change), None);
        let expected = match in_state(&entry.key) {
            _ if marked.abandoned() => "Abandoned",
            _ if !marked.folds(release) => "Kept",
            InState::Nothing => "Moved",
            InState::Same => "Confirmed",
            InState::Other if marked.confirmed => "Displaced",
            InState::Other => "Kept",
        };
        let outcome = format!("{:?}", entry.outcome);
        ensure(outcome.split('(').next() == Some(expected), || {
            wrong(&format!("not {expected}"))
        })?;
        let stays = matches!(entry.outcome, NamedOutcome::Kept | NamedOutcome::Abandoned);
        ensure(stays == after.is_some(), || {
            wrong("the record keeps a folded entry, or loses a kept one")
        })?;
        if let Some(after) = &after {
            marked
                .relisted(release, after, &entry.closed)
                .map_err(|what| wrong(&what))?;
        }
    }
    Ok(())
}

/// A plan never deletes what the state file names, or a definition the tip
/// holds on a tenant that takes `RELEASE`; `bound` says whether the state file
/// or the record binds a listed id.
fn spares<K: Debug>(
    retirements: &[NamedRetirement<K>],
    answers: &Answers,
    named: &dyn Fn(&K, Option<&str>) -> bool,
    bound: &dyn Fn(&str) -> bool,
) -> Verdict {
    for retirement in retirements {
        let wrong = |what: &str| format!("{what}: {retirement:?}");
        let id = retirement.id.as_deref();
        let owned = if retirement.held == NamedHeld::Entry {
            named(&retirement.key, id)
        } else {
            id.is_none_or(bound)
        };
        let production = retirement.held == NamedHeld::Entry
            && answers.release() == Some(true)
            && answers.holds(&retirement.key) == Some(true);
        ensure(
            (retirement.action == Action::Delete) != (owned || production),
            || wrong("deletes what is bound or deployed, or leaves what nobody holds"),
        )?;
        ensure(
            retirement.held == NamedHeld::Entry || retirement.closed.is_empty(),
            || wrong("a listed id has no change"),
        )?;
    }
    Ok(())
}

/// A plan retires each entry no open and no merged change holds (or that a
/// `PREVIEW`-only tenant prunes) and each listed id, and nothing else; every
/// other entry keeps its other changes. `entries` are the record's, each with
/// its changes in the plan's; `ids` counts the listed ids.
fn complete<'c, K: Debug + PartialEq + Clone + 'c>(
    entries: impl Iterator<Item = (&'c K, &'c [Change], &'c [Change])>,
    ids: usize,
    (retirements, merged): (&[NamedRetirement<K>], &[(K, Change)]),
    answers: &Answers,
) -> Verdict {
    let mut expected = 0;
    let mut reported = Vec::new();
    for (key, list, left) in entries {
        let found = retirements
            .iter()
            .find(|found| found.held == NamedHeld::Entry && found.key == *key);
        let taken = answers.takes(key, list);
        let right = match &taken {
            Taken::Stays(kept) => found.is_none() && left == kept,
            Taken::Retires(gone) => {
                expected += 1;
                found.is_some_and(|found| found.closed == *gone) && left == gone
            }
        };
        ensure(right, || {
            format!("{key:?} is not {taken:?}: {found:?}, its changes {left:?}")
        })?;
        reported.extend(
            merged_closed(list, &|change| answers.closed(change))
                .into_iter()
                .map(|change| (key.clone(), change)),
        );
    }
    ensure(retirements.len() == expected + ids, || {
        format!("not {expected} entries and {ids} ids: {retirements:?}")
    })?;
    ensure(merged == reported, || {
        format!("reports {merged:?} merged and closed, not {reported:?}")
    })
}

/// A failed retirement is kept, any other forgotten: `holds` says whether the
/// settled record still has what a retirement named.
fn settles<K: Debug>(
    retirements: &[NamedRetirement<K>],
    outcomes: &[Outcome],
    holds: &dyn Fn(&NamedRetirement<K>) -> bool,
) -> Verdict {
    for (index, retirement) in retirements.iter().enumerate() {
        // An entry the `RELEASE`-tenant guard leaves is handed to production
        // and stays in the record, whatever its outcome (deployment-state
        // 1.40).
        let kept = handed(retirement) || keeps(outcomes.get(index));
        ensure(holds(retirement) == kept, || {
            format!(
                "settled wrongly with {:?}: {retirement:?}",
                outcomes.get(index)
            )
        })?;
    }
    Ok(())
}

/// Whether *retirement* hands its entry to production: left by the
/// `RELEASE`-tenant guard, it stays in the record for production to bind
/// (deployment-state 1.40; sysdig-falco 1.4, splunk-macros 1.3).
fn handed<K>(retirement: &NamedRetirement<K>) -> bool {
    retirement.held == NamedHeld::Entry && retirement.action == Action::Leave(Left::Production)
}

/// A plan fails when, and only when, a fact it asked for could not be read.
fn unread<P: Debug>(plan: &Result<P, String>, unread: bool) -> Verdict {
    ensure(plan.is_err() == unread, || {
        format!("a plan fails when, and only when, a fact cannot be read: {plan:?}")
    })
}

// ---- Falco ----

pub(super) fn falco(draw: &mut Draw<'_, '_>) {
    let sides = sides(draw, FALCO_KEYS.len());
    let held = inflight::related(draw, &sides[0], FALCO_KEYS.len());
    let answers = Answers::of(inflight::facts(draw));
    let fs = MemoryFs::new();
    if let Some(value) = inflight::falco_state_json(&held, TENANT) {
        fs.write(state_path(Path::new(ROOT), TENANT), state_text(&value));
    }
    let state = load_state(&fs, Path::new(ROOT), TENANT);
    hold(
        "inflight_reader",
        state.as_ref().map(|_| ()).map_err(ToString::to_string),
    );
    let Ok(state) = state else {
        return;
    };
    let [base, ours, tip] = sides.map(|side| {
        let file = worn(draw, &inflight::falco_json(&side, TENANT)?);
        load(read_falco, &file)
    });
    if let Some(record) = &ours {
        falco_fold(record, &state, &answers);
        falco_retire(draw, record, &state, &answers);
    }
    if let (Some(base), Some(ours), Some(tip)) = (base, ours, tip) {
        falco_replay(&base, &ours, &tip);
    }
}

/// Every id a Falco record holds.
fn falco_ids(record: &FalcoRecord) -> BTreeSet<String> {
    let lists = record.displaced.iter().chain(&record.duplicates);
    record
        .entries
        .iter()
        .map(|entry| entry.id.clone())
        .chain(lists.map(|held| held.id.clone()))
        .collect()
}

fn state_ids(state: &State) -> BTreeSet<String> {
    state.entries.iter().map(|entry| entry.id.clone()).collect()
}

fn falco_fold(record: &FalcoRecord, state: &State, answers: &Answers) {
    let release = answers.release() == Some(true);
    let fold = |record: &mut FalcoRecord, state: &mut State| {
        fold_falco(record, state, &|change| answers.ask(change), release)
    };
    let (mut next, mut next_state) = (record.clone(), state.clone());
    let folded = match fold(&mut next, &mut next_state) {
        Ok(folded) => folded,
        Err(error) => {
            return hold(
                "inflight_falco_fold",
                Err(format!("a record that reads: {error}")),
            );
        }
    };
    let (before, after) = ((record, state), (&next, &next_state));
    let keys: Vec<&Key> = record.entries.iter().map(|entry| &entry.key).collect();
    let in_state = |key: &Key| match (state.get(key), record.get(key)) {
        (Some(held), Some(entry)) if held.id == entry.id => InState::Same,
        (Some(_), _) => InState::Other,
        (None, _) => InState::Nothing,
    };
    hold("inflight_falco_ids", falco_keeps(before, after));
    hold(
        "inflight_falco_rules",
        by_the_rules((&keys, &folded), answers, &in_state, &|key| {
            let list = |record: &FalcoRecord| record.get(key).map(|entry| entry.changes.clone());
            (list(record).unwrap_or_default(), list(&next))
        }),
    );
    hold("inflight_falco_rules", falco_bound(record, after, &folded));
    hold("inflight_falco_form", leaves(read_falco, &next));
    let mut twice = (next.clone(), next_state.clone());
    let again = fold(&mut twice.0, &mut twice.1);
    hold(
        "inflight_falco_twice",
        folded_once((&next, &next_state), (&twice.0, &twice.1), again),
    );
    hold(
        "inflight_falco_interrupted",
        falco_saves(before, after, &folded, &|record, state| {
            fold(record, state).map(|_| ())
        }),
    );
    let mut other = State::empty("prod");
    let mut same = record.clone();
    let refused = fold(&mut same, &mut other).is_err();
    hold(
        "inflight_falco_refused",
        ensure(
            refused && same == *record && other == State::empty("prod"),
            || "another tenant's state file is folded into, or changed".to_owned(),
        ),
    );
}

/// No id is forgotten: what the record or the state file held is in one of
/// them after the fold.
fn falco_keeps(before: (&FalcoRecord, &State), after: (&FalcoRecord, &State)) -> Verdict {
    let all = |(record, state): (&FalcoRecord, &State)| {
        let mut ids = falco_ids(record);
        ids.extend(state_ids(state));
        ids
    };
    let (had, left) = (all(before), all(after));
    ensure(had.is_subset(&left), || {
        format!("the fold loses an id: had {had:?}, left {left:?}")
    })
}

/// A folded entry is bound in the state file as the record bound it, and
/// nothing the state file binds is listed for the cleanup.
fn falco_bound(
    before: &FalcoRecord,
    after: (&FalcoRecord, &State),
    folded: &[FoldedEntry<Key>],
) -> Verdict {
    for entry in folded {
        if matches!(entry.outcome, NamedOutcome::Kept | NamedOutcome::Abandoned) {
            continue;
        }
        let own = before.get(&entry.key).map(|held| held.id.as_str());
        let bound = after.1.get(&entry.key).map(|held| held.id.as_str());
        ensure(own == bound, || {
            format!("{entry:?}: the state file binds {bound:?}, the record bound {own:?}")
        })?;
    }
    let bound = state_ids(after.1);
    let mut lists = after.0.displaced.iter().chain(&after.0.duplicates);
    ensure(lists.all(|held| !bound.contains(&held.id)), || {
        format!(
            "the cleanup would delete what the state file binds: {:?}",
            after.0
        )
    })
}

fn folded_once<R: PartialEq + Debug, F: Debug>(
    once: R,
    twice: R,
    folded: Result<F, StateError>,
) -> Verdict {
    let folded = folded.map_err(|error| format!("a folded record is refused: {error}"))?;
    ensure(once == twice, || {
        format!("folding again changes something: {folded:?}\n once {once:?}\ntwice {twice:?}")
    })
}

/// [`super::deployment`]'s check of a fold's saves, for a Falco record: the
/// staged record, the state file, the folded record.
fn falco_saves(
    before: (&FalcoRecord, &State),
    after: (&FalcoRecord, &State),
    folded: &[FoldedEntry<Key>],
    again: &dyn Fn(&mut FalcoRecord, &mut State) -> Result<(), StateError>,
) -> Verdict {
    let root = Path::new(ROOT);
    let staged = with_displaced(before.0, folded).map_err(|error| error.to_string())?;
    let displaces = folded
        .iter()
        .any(|entry| matches!(entry.outcome, NamedOutcome::Displaced(_)));
    ensure(staged.is_some() == displaces, || {
        format!("a staged record without a displaced id, or none with one: {folded:?}")
    })?;
    let fs = MemoryFs::new();
    let failed = |error: std::io::Error| error.to_string();
    before.0.clone().save(&fs).map_err(failed)?;
    save_state(&fs, root, before.1).map_err(failed)?;
    for step in 0..3 {
        match step {
            0 => {
                if let Some(staged) = &staged {
                    staged.clone().save(&fs).map_err(failed)?;
                }
            }
            1 => save_state(&fs, root, after.1).map_err(failed)?,
            _ => after.0.clone().save(&fs).map_err(failed)?,
        }
        let refused = |error: StateError| format!("stopped after {step}, refused: {error}");
        let mut record = FalcoRecord::load(&fs, root, TENANT).map_err(refused)?;
        let mut state = load_state(&fs, root, TENANT).map_err(refused)?;
        falco_keeps(before, (&record, &state))
            .map_err(|lost| format!("stopped after {step}, {lost}"))?;
        again(&mut record, &mut state).map_err(refused)?;
        ensure(
            record.render().ok() == after.0.render().ok() && state == *after.1,
            || {
                format!(
                    "stopped after {step}, the next fold ends elsewhere:\n{record:?}\n{state:?}\n\
                     not\n{after:?}"
                )
            },
        )?;
    }
    Ok(())
}

fn falco_replay(base: &FalcoRecord, ours: &FalcoRecord, tip: &FalcoRecord) {
    let run = |base: &FalcoRecord, tip: &FalcoRecord| {
        let mut after = tip.clone();
        replay_falco(base, ours, &mut after, "falco/lab.json").map(|conflicts| (after, conflicts))
    };
    let (after, conflicts) = match run(base, tip) {
        Ok(replayed) => replayed,
        Err(error) => {
            // Two entries of one id cannot be told apart: it is refused, and
            // the caller writes nothing. The generator draws one now and then,
            // so that the refusal runs.
            let refused =
                shares_an_id(&[base, ours, tip]) && error.code == "deployment_state_shape";
            return hold(
                "inflight_replay",
                ensure(refused, || format!("records that read: {error}")),
            );
        }
    };
    hold("inflight_replay_form", leaves(read_falco, &after));
    let records = [base, ours, tip];
    if shares_an_id(&records) {
        return;
    }
    // An id in both lists, which opentide does not mean to write either, has
    // had its result read back: what follows is of records that list it once.
    let once = records.map(listed_once);
    if records != once.each_ref() {
        return falco_replay(&once[0], &once[1], &once[2]);
    }
    let ids = [base, ours, tip, &after].map(falco_ids);
    hold("inflight_replay_ids", no_id_lost(ids.each_ref()));
    hold(
        "inflight_replay_rules",
        falco_by_the_replay([base, ours, tip, &after], &conflicts),
    );
    hold(
        "inflight_replay_twice",
        replayed_once(&after, run(base, &after)),
    );
    let mut unchanged = unlisted(tip);
    for (key, value) in &ours.extra {
        unchanged
            .extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    hold(
        "inflight_replay_unchanged",
        replayed_once(&unchanged, run(ours, tip)),
    );
}

/// [`super::deployment`]'s check of a replay, for a Falco record: whose id
/// each key has after it, the changes of a key both sides bind alike, the
/// conflicts, and no id a run took out of a list back in it.
fn falco_by_the_replay(
    [base, ours, tip, after]: [&FalcoRecord; 4],
    conflicts: &[String],
) -> Verdict {
    let wrong =
        |what: &str| format!("{what}:\n{base:?}\n{ours:?}\n{tip:?}\n{after:?}\n{conflicts:?}");
    let lists = |list: &[FalcoId], key: &Key, id: &str| {
        list.iter().any(|held| held.key == *key && held.id == id)
    };
    let retired = |key: &Key, id: &str| {
        let holds = |record: &FalcoRecord| {
            lists(&record.displaced, key, id)
                || lists(&record.duplicates, key, id)
                || record.get(key).is_some_and(|entry| entry.id == id)
        };
        holds(base) && !holds(ours)
    };
    let keys: BTreeSet<&Key> = [base, ours, tip, after]
        .iter()
        .flat_map(|record| record.entries.iter().map(|entry| &entry.key))
        .collect();
    let mut expected = Vec::new();
    for key in keys {
        let sides = [base, ours, tip, after].map(|record| record.get(key));
        let [was, run, held, now] = sides.map(|entry| entry.map(|entry| entry.id.as_str()));
        let rebound = run.is_some() && run != was;
        let right = if rebound || held.is_none() {
            now == run || (!rebound && now.is_none())
        } else {
            now == held || now.is_none()
        };
        ensure(right, || wrong(&format!("{key:?} has another id")))?;
        if let (true, Some(run), Some(held)) = (rebound, run, held)
            && held != run
            && Some(held) != was
            && !retired(key, held)
        {
            expected.push(vec![
                key.name.clone(),
                format!("kept \"{run}\""),
                format!("had \"{held}\""),
            ]);
        }
        let changes = sides.map(|entry| entry.map_or(&[][..], |entry| &entry.changes));
        slot_merges([was, run, held], changes).map_err(|what| wrong(&what))?;
        if let (Some(ours), Some(tip), Some(after)) = (sides[1], sides[2], sides[3])
            && run == held
            && (was.is_none() || was == run)
        {
            // The run's version, when it set one.
            let set = sides[0].is_none_or(|base| base.version != ours.version);
            let version = if set { ours } else { tip }.version;
            ensure(after.version == version, || wrong("has another version"))?;
        }
    }
    for (was, now) in [
        (&base.displaced, &after.displaced),
        (&base.duplicates, &after.duplicates),
    ] {
        for held in was.iter().filter(|held| retired(&held.key, &held.id)) {
            ensure(!now.contains(held), || {
                wrong(&format!("{held:?} is listed again"))
            })?;
        }
    }
    reported(conflicts, &expected)
}

/// Whether two keys of `records` have one id, which Sysdig gives to one
/// definition.
fn shares_an_id(records: &[&FalcoRecord]) -> bool {
    let mut keys: BTreeMap<&str, &Key> = BTreeMap::new();
    records.iter().any(|record| {
        let lists = record.displaced.iter().chain(&record.duplicates);
        record
            .entries
            .iter()
            .map(|entry| (entry.id.as_str(), &entry.key))
            .chain(lists.map(|held| (held.id.as_str(), &held.key)))
            .any(|(id, key)| *keys.entry(id).or_insert(key) != key)
    })
}

/// `record` with an id both lists name under `displaced` alone, where the
/// spec keeps it.
fn listed_once(record: &FalcoRecord) -> FalcoRecord {
    let mut out = record.clone();
    out.duplicates
        .retain(|held| !record.displaced.contains(held));
    out
}

/// `record` without the listed ids one of its entries binds, which a replay
/// takes out.
fn unlisted(record: &FalcoRecord) -> FalcoRecord {
    let mut out = record.clone();
    let bound = |held: &FalcoId| record.entries.iter().any(|entry| entry.id == held.id);
    out.displaced.retain(|held| !bound(held));
    out.duplicates.retain(|held| !bound(held));
    out
}

fn falco_retire(draw: &mut Draw<'_, '_>, record: &FalcoRecord, state: &State, answers: &Answers) {
    let bound = state_ids(state);
    let named = |key: &Key, id: Option<&str>| {
        state.get(key).is_some() || id.is_some_and(|id| bound.contains(id))
    };
    let id_bound = |id: &str| bound.contains(id);
    let plan =
        |record: &FalcoRecord| answers.plan(&named, &id_bound, |facts| plan_falco(record, facts));
    let (planned, failed) = plan(record);
    hold("inflight_falco_unread", unread(&planned, failed));
    let Ok(planned) = planned else {
        return;
    };
    let own: BTreeSet<&str> = record
        .entries
        .iter()
        .map(|entry| entry.id.as_str())
        .collect();
    hold(
        "inflight_falco_owned",
        spares(&planned.retirements, answers, &named, &|id| {
            bound.contains(id) || own.contains(id)
        }),
    );
    hold(
        "inflight_falco_retires",
        complete(
            record.entries.iter().map(|entry| {
                let left = planned.record.get(&entry.key);
                let left = left.map_or(&[][..], |entry| &entry.changes);
                (&entry.key, entry.changes.as_slice(), left)
            }),
            record.displaced.len() + record.duplicates.len(),
            (&planned.retirements, &planned.merged),
            answers,
        ),
    );
    hold("inflight_falco_order", appends_first(&planned.retirements));
    let drawn = outcomes(draw, planned.retirements.len());
    let settled = settle_falco(planned.clone(), &drawn);
    hold("inflight_falco_form", leaves(read_falco, &settled));
    hold(
        "inflight_falco_settled",
        settles(&planned.retirements, &drawn, &|retirement| {
            falco_holds(&settled, retirement)
        }),
    );
    let all = vec![Outcome::Deleted; planned.retirements.len()];
    let done = plan(&settle_falco(planned, &all)).0;
    hold("inflight_falco_done", nothing_left(done));
}

/// Whether `record` still has what `retirement` named, where it named it.
fn falco_holds(record: &FalcoRecord, retirement: &NamedRetirement<Key>) -> bool {
    let id = FalcoId::new(
        retirement.key.clone(),
        retirement.id.clone().unwrap_or_default(),
    );
    match retirement.held {
        NamedHeld::Entry => record.get(&id.key).is_some(),
        NamedHeld::Displaced => record.displaced.contains(&id),
        NamedHeld::Duplicate => record.duplicates.contains(&id),
    }
}

/// An append is deleted before the base it extends, which Sysdig refuses to
/// delete while one remains.
fn appends_first(retirements: &[NamedRetirement<Key>]) -> Verdict {
    ensure(
        retirements.is_sorted_by_key(|retirement| !retirement.key.append),
        || format!("a base is deleted before an append: {retirements:?}"),
    )
}

/// Once everything is retired, a second run retires nothing again but the
/// entries handed to production, which stay until production writes them
/// into the state file.
fn nothing_left<R, K: Debug>(plan: Result<NamedPlan<R, K>, String>) -> Verdict {
    let plan = plan.map_err(|error| format!("a retired record: {error}"))?;
    ensure(plan.retirements.iter().all(handed), || {
        format!("a retired record retires again: {:?}", plan.retirements)
    })
}

// ---- Splunk macros ----

pub(super) fn macros(draw: &mut Draw<'_, '_>) {
    let sides = sides(draw, MACRO_KEYS.len());
    let answers = Answers::of(inflight::facts(draw));
    let in_state = draw.below(1 << MACRO_KEYS.len());
    let held = |key: &MacroKey| {
        MACRO_KEYS
            .iter()
            .position(|(app, name, arity)| {
                (*app, *name, *arity) == (&key.app, &key.name, key.arity)
            })
            .is_some_and(|at| in_state >> at & 1 == 1)
    };
    let [base, ours, tip] = sides.map(|side| {
        let file = worn(draw, &inflight::macros_json(&side, TENANT)?);
        load(read_macros, &file)
    });
    if let Some(record) = &ours {
        macros_fold(record, &held, &answers);
        macros_retire(draw, record, &held, &answers);
    }
    if let (Some(base), Some(ours), Some(tip)) = (base, ours, tip) {
        macros_replay(&base, &ours, &tip);
    }
}

fn macros_fold(record: &MacrosRecord, held: &dyn Fn(&MacroKey) -> bool, answers: &Answers) {
    let release = answers.release() == Some(true);
    let mut next = record.clone();
    let folded = match fold_macros(&mut next, held, &|change| answers.ask(change), release) {
        Ok(folded) => folded,
        Err(error) => {
            return hold(
                "inflight_macros_fold",
                Err(format!("a record that reads: {error}")),
            );
        }
    };
    let keys: Vec<&MacroKey> = record.entries.iter().map(|entry| &entry.key).collect();
    let in_state = |key: &MacroKey| {
        if held(key) {
            InState::Same
        } else {
            InState::Nothing
        }
    };
    hold(
        "inflight_macros_rules",
        by_the_rules((&keys, &folded.entries), answers, &in_state, &|key| {
            let list = |record: &MacrosRecord| record.get(key).map(|entry| entry.changes.clone());
            (list(record).unwrap_or_default(), list(&next))
        }),
    );
    hold(
        "inflight_macros_written",
        macros_written(record, held, &folded),
    );
    hold("inflight_macros_form", leaves(read_macros, &next));
    let now_held = |key: &MacroKey| held(key) || folded.write.iter().any(|entry| entry.key == *key);
    let mut twice = next.clone();
    let again = fold_macros(
        &mut twice,
        &now_held,
        &|change| answers.ask(change),
        release,
    );
    hold("inflight_macros_twice", folded_once(&next, &twice, again));
}

/// What the fold gives the caller to write is each moved entry, without its
/// changes, and no key the state file holds.
fn macros_written(
    record: &MacrosRecord,
    held: &dyn Fn(&MacroKey) -> bool,
    folded: &FoldedMacros,
) -> Verdict {
    let moved: Vec<&MacroKey> = folded
        .entries
        .iter()
        .filter(|entry| entry.outcome == NamedOutcome::Moved)
        .map(|entry| &entry.key)
        .collect();
    let written: Vec<&MacroKey> = folded.write.iter().map(|entry| &entry.key).collect();
    ensure(moved == written, || {
        format!("moved {moved:?}, wrote {written:?}")
    })?;
    for entry in &folded.write {
        let own = record.get(&entry.key).is_some_and(|own| {
            entry.changes.is_empty()
                && (&own.owner, own.sharing, &own.updated)
                    == (&entry.owner, entry.sharing, &entry.updated)
        });
        ensure(own && !held(&entry.key), || {
            format!("writes over the state file, or another entry: {entry:?}")
        })?;
    }
    Ok(())
}

fn macros_replay(base: &MacrosRecord, ours: &MacrosRecord, tip: &MacrosRecord) {
    let run = |base: &MacrosRecord, tip: &MacrosRecord| {
        let mut after = tip.clone();
        replay_macros(base, ours, &mut after, "macros/lab.json").map(|conflicts| (after, conflicts))
    };
    let (after, conflicts) = match run(base, tip) {
        Ok(replayed) => replayed,
        Err(error) => {
            return hold(
                "inflight_replay",
                Err(format!("records that read: {error}")),
            );
        }
    };
    hold("inflight_replay_form", leaves(read_macros, &after));
    hold(
        "inflight_replay_rules",
        macros_by_the_replay([base, ours, tip, &after], &conflicts),
    );
    hold(
        "inflight_replay_twice",
        replayed_once(&after, run(base, &after)),
    );
    let mut unchanged = tip.clone();
    for (key, value) in &ours.extra {
        unchanged
            .extra
            .entry(key.clone())
            .or_insert_with(|| value.clone());
    }
    hold(
        "inflight_replay_unchanged",
        replayed_once(&unchanged, run(ours, tip)),
    );
}

/// A macro has no id, so each key's changes merge whoever wrote them, and the
/// entry goes exactly when none is left: a conflict when both sides still
/// held it, since it can be set aside nowhere.
fn macros_by_the_replay(
    [base, ours, tip, after]: [&MacrosRecord; 4],
    conflicts: &[String],
) -> Verdict {
    let keys: BTreeSet<&MacroKey> = [base, ours, tip, after]
        .iter()
        .flat_map(|record| record.entries.iter().map(|entry| &entry.key))
        .collect();
    let mut expected = Vec::new();
    for key in keys {
        let sides = [base, ours, tip, after].map(|record| record.get(key));
        let changes = sides.map(|entry| entry.map_or(&[][..], |entry| &entry.changes));
        merges_changes(changes).map_err(|what| format!("{key:?}: {what}"))?;
        if sides[1].is_some() && sides[2].is_some() && sides[3].is_none() {
            expected.push(vec![format!("{}/{}({})", key.app, key.name, key.arity)]);
        }
    }
    reported(conflicts, &expected)
}

fn macros_retire(
    draw: &mut Draw<'_, '_>,
    record: &MacrosRecord,
    held: &dyn Fn(&MacroKey) -> bool,
    answers: &Answers,
) {
    let named = |key: &MacroKey, _: Option<&str>| held(key);
    let plan = |record: &MacrosRecord| {
        answers.plan(&named, &|_| false, |facts| plan_macros(record, facts))
    };
    let (planned, failed) = plan(record);
    hold("inflight_macros_unread", unread(&planned, failed));
    let Ok(planned) = planned else {
        return;
    };
    hold(
        "inflight_macros_owned",
        spares(&planned.retirements, answers, &named, &|_| false),
    );
    hold(
        "inflight_macros_retires",
        complete(
            record.entries.iter().map(|entry| {
                let left = planned.record.get(&entry.key);
                let left = left.map_or(&[][..], |entry| &entry.changes);
                (&entry.key, entry.changes.as_slice(), left)
            }),
            0,
            (&planned.retirements, &planned.merged),
            answers,
        ),
    );
    let drawn = outcomes(draw, planned.retirements.len());
    let settled = settle_macros(planned.clone(), &drawn);
    hold("inflight_macros_form", leaves(read_macros, &settled));
    hold(
        "inflight_macros_settled",
        settles(&planned.retirements, &drawn, &|retirement| {
            settled.get(&retirement.key).is_some()
        }),
    );
    let all = vec![Outcome::Deleted; planned.retirements.len()];
    let done = plan(&settle_macros(planned, &all)).0;
    hold("inflight_macros_done", nothing_left(done));
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_workspace::state::retire::Left;
    use opentide_workspace::sysdig_falco::{Kind, StateEntry};
    use serde_json::{Value, json};

    fn key(name: &str, append: bool) -> Key {
        Key {
            kind: Kind::Macro,
            name: name.to_owned(),
            append,
        }
    }

    fn changes(number: u64) -> Value {
        json!([{"platform": "github", "number": number, "url": "u",
                "recorded_at": "2026-12-20T10:00:00Z"}])
    }

    /// A record of macro `m`, bound to `id` by change `number`, with `displaced`
    /// ids of the same key.
    fn record(id: &str, number: u64, displaced: &[&str]) -> FalcoRecord {
        let of = |id: &str| json!({"kind": "macro", "name": "m", "append": false, "id": id});
        let mut entry = of(id);
        entry["changes"] = changes(number);
        let mut value = json!({"schema": "sysdig.falco.inflight::1.0", "tenant": TENANT,
            "entries": [entry]});
        if !displaced.is_empty() {
            value["displaced"] = displaced.iter().map(|id| of(id)).collect();
        }
        read_falco(&value.to_string()).expect("reads")
    }

    fn state(id: &str) -> State {
        let mut state = State::empty(TENANT);
        state.put(StateEntry::new(&key("m", false), id, None));
        state
    }

    /// Change 1 is merged, 2 open and 3 closed; every question has the answer
    /// `all`.
    fn answers(all: bool) -> Answers {
        Answers::of(Facts {
            states: Vec::new(),
            text: r#"{"github": {"1": "merged", "2": "open", "3": "closed"}}"#.to_owned(),
            answers: vec![Some(all)],
            tip_version: None,
        })
    }

    /// What is drawn reaches every outcome of the Falco fold, and every kind
    /// of entry its retire deletes or leaves.
    #[test]
    fn every_outcome_is_reached() {
        let (mut fates, mut left) = (BTreeSet::new(), BTreeSet::new());
        for seed in 0..1_500 {
            let bytes = crate::generate::workspace::spread(seed);
            let mut input = arbitrary::Unstructured::new(&bytes);
            let mut draw = Draw::new(&mut input);
            let [side, held, _] = sides(&mut draw, FALCO_KEYS.len());
            let answers = Answers::of(inflight::facts(&mut draw));
            let Some(value) = inflight::falco_json(&side, TENANT) else {
                continue;
            };
            let mut record = read_falco(&value.to_string()).expect("reads");
            let mut state = State::empty(TENANT);
            for entry in inflight::falco_json(&held, TENANT)
                .and_then(|value| read_falco(&value.to_string()).ok())
                .map(|record| record.entries)
                .unwrap_or_default()
            {
                state.put(StateEntry::new(&entry.key, &entry.id, entry.version));
            }
            let bound = state_ids(&state);
            let plan = answers.plan(
                &|key: &Key, _| state.get(key).is_some(),
                &|id| bound.contains(id),
                |facts| plan_falco(&record, facts),
            );
            for retirement in plan.0.map(|plan| plan.retirements).unwrap_or_default() {
                left.insert(format!("{:?} {:?}", retirement.held, retirement.action));
            }
            let release = answers.release() == Some(true);
            let folded = fold_falco(&mut record, &mut state, &|c| answers.ask(c), release);
            fates.extend(folded.expect("folds").iter().map(|entry| {
                let text = format!("{:?}", entry.outcome);
                text.split('(').next().unwrap_or_default().to_owned()
            }));
        }
        let of = |set: &BTreeSet<String>| set.iter().cloned().collect::<Vec<_>>().join(", ");
        assert_eq!(of(&fates), "Abandoned, Confirmed, Displaced, Kept, Moved");
        assert_eq!(
            of(&left),
            "Displaced Delete, Displaced Leave(OwnedElsewhere), Duplicate Delete, \
             Duplicate Leave(OwnedElsewhere), Entry Delete, Entry Leave(OwnedElsewhere), \
             Entry Leave(Production)"
        );
    }

    #[test]
    fn a_falco_fold_that_loses_something_is_seen() {
        let (record, held, answers) = (record("41", 1, &[]), state("7"), answers(true));
        let fold = |record: &mut FalcoRecord, state: &mut State| {
            fold_falco(record, state, &|change| answers.ask(change), true)
        };
        let (mut next, mut bound) = (record.clone(), held.clone());
        let folded = fold(&mut next, &mut bound).expect("folds");
        let (before, after) = ((&record, &held), (&next, &bound));
        assert_eq!(falco_keeps(before, after), Ok(()));
        assert!(falco_keeps(before, (&next, &held)).is_err());
        assert_eq!(falco_bound(&record, after, &folded), Ok(()));
        assert!(falco_bound(&record, (&next, &held), &folded).is_err());
        let mut listed = next.clone();
        listed.duplicates = vec![FalcoId::new(key("m", false), "41")];
        assert!(falco_bound(&record, (&listed, &bound), &folded).is_err());

        let again = |record: &mut FalcoRecord, state: &mut State| fold(record, state).map(|_| ());
        assert_eq!(falco_saves(before, after, &folded, &again), Ok(()));
        assert!(falco_saves(before, after, &folded, &|_, _| Ok(())).is_err());
        let mut silent = folded.clone();
        silent[0].outcome = NamedOutcome::Moved;
        assert!(falco_saves(before, after, &silent, &again).is_err());
        assert_eq!(folded_once(after, after, Ok(())), Ok(()));
        assert!(folded_once(after, before, Ok(())).is_err());
        assert!(folded_once(after, after, Err::<(), _>(StateError::new("x", "y"))).is_err());
    }

    #[test]
    fn only_an_id_an_entry_binds_is_unlisted() {
        let mut both = record("41", 1, &["7"]);
        both.duplicates = vec![FalcoId::new(key("n", false), "41")];
        assert_eq!(unlisted(&both), record("41", 1, &["7"]));
        both.displaced = vec![FalcoId::new(key("n", false), "41")];
        assert_eq!(unlisted(&both), record("41", 1, &[]));

        let mut twice = record("41", 1, &["7"]);
        twice.duplicates = twice.displaced.clone();
        assert_eq!(listed_once(&twice), record("41", 1, &["7"]));
    }

    #[test]
    fn an_id_under_two_keys_is_seen() {
        let one = record("41", 1, &["7"]);
        assert!(!shares_an_id(&[&one, &record("42", 1, &[])]));
        let mut other = one.clone();
        other.duplicates = vec![FalcoId::new(key("n", false), "41")];
        assert!(shares_an_id(&[&other]));
        other.entries.clear();
        assert!(!shares_an_id(&[&other]));
        assert!(shares_an_id(&[&one, &other]));
    }

    #[test]
    fn an_outcome_its_answers_do_not_allow_is_seen() {
        let list = |number| record("41", number, &[]).entries[0].changes.clone();
        let entry = |outcome| {
            [FoldedEntry {
                key: 'k',
                outcome,
                closed: Vec::new(),
            }]
        };
        let judged = |outcome, release, state: InState, before: u64, after: Option<u64>| {
            by_the_rules(
                (&[&'k'], &entry(outcome)),
                &answers(release),
                &|_| state,
                &|_| {
                    let merged = |number| {
                        let mut list = list(number);
                        list[0].merged = number == 1;
                        list
                    };
                    (list(before), after.map(merged))
                },
            )
        };
        let displaced = || NamedOutcome::Displaced("7".into());
        use InState::{Nothing, Other, Same};
        assert_eq!(judged(NamedOutcome::Moved, true, Nothing, 1, None), Ok(()));
        assert_eq!(judged(NamedOutcome::Confirmed, true, Same, 1, None), Ok(()));
        assert_eq!(judged(displaced(), true, Other, 1, None), Ok(()));
        assert!(judged(NamedOutcome::Confirmed, true, Nothing, 1, None).is_err());
        // An entry the fold does not answer for, or answers for unasked.
        let told = |keys: &[&char]| {
            by_the_rules(
                (keys, &entry(NamedOutcome::Moved)),
                &answers(true),
                &|_| Nothing,
                &|_| {
                    let mut list = list(1);
                    list[0].merged = true;
                    (list, None)
                },
            )
        };
        assert_eq!(told(&[&'k']), Ok(()));
        assert!(told(&[&'k', &'j']).is_err());
        assert!(told(&[&'j']).is_err());
        assert!(told(&[]).is_err());
        assert!(judged(NamedOutcome::Moved, true, Same, 1, None).is_err());
        assert!(judged(NamedOutcome::Moved, true, Other, 1, None).is_err());
        assert!(judged(NamedOutcome::Kept, true, Nothing, 1, Some(1)).is_err());
        assert!(judged(NamedOutcome::Moved, false, Nothing, 1, None).is_err());
        assert!(judged(NamedOutcome::Moved, true, Nothing, 1, Some(1)).is_err());
        assert!(judged(NamedOutcome::Moved, true, Nothing, 3, None).is_err());
        // An open pull request's entry is not folded.
        assert!(judged(NamedOutcome::Moved, true, Nothing, 2, None).is_err());
        assert!(judged(NamedOutcome::Confirmed, true, Same, 2, None).is_err());
        assert!(judged(displaced(), true, Other, 2, None).is_err());
        assert_eq!(judged(NamedOutcome::Kept, false, Same, 2, Some(2)), Ok(()));
        assert!(judged(NamedOutcome::Kept, false, Same, 2, None).is_err());
        assert!(judged(NamedOutcome::Kept, false, Same, 2, Some(1)).is_err());
        let abandoned = || NamedOutcome::Abandoned;
        assert_eq!(judged(abandoned(), false, Same, 3, Some(3)), Ok(()));
        assert!(judged(abandoned(), false, Same, 2, Some(2)).is_err());
        // Merged by an earlier fold, the forge not asked: another id stays.
        let stored = |outcome, after: Option<Vec<Change>>| {
            let mut before = list(9);
            before[0].merged = true;
            by_the_rules(
                (&[&'k'], &entry(outcome)),
                &answers(true),
                &|_| Other,
                &|_| (before.clone(), after.clone()),
            )
        };
        let mut kept = list(9);
        kept[0].merged = true;
        assert_eq!(stored(NamedOutcome::Kept, Some(kept)), Ok(()));
        assert!(stored(displaced(), None).is_err());
    }

    /// What [`complete`] says of a Falco plan of `record`.
    fn judged_complete(record: &FalcoRecord, plan: &NamedPlan<FalcoRecord, Key>) -> Verdict {
        complete(
            record.entries.iter().map(|entry| {
                let left = plan.record.get(&entry.key);
                let left = left.map_or(&[][..], |entry| &entry.changes);
                (&entry.key, entry.changes.as_slice(), left)
            }),
            record.displaced.len() + record.duplicates.len(),
            (&plan.retirements, &plan.merged),
            &answers(false),
        )
    }

    #[test]
    fn a_named_plan_that_retires_too_much_or_too_little_is_seen() {
        let closed = record("41", 3, &["7"]);
        let plan = planned(false, &closed);
        assert_eq!(judged_complete(&closed, &plan), Ok(()));
        let mut none = plan.clone();
        none.retirements.clear();
        assert!(judged_complete(&closed, &none).is_err());
        let mut fewer = plan.clone();
        fewer.retirements.pop();
        assert!(judged_complete(&closed, &fewer).is_err());
        let mut lost = plan.clone();
        lost.record.entries[0].changes.clear();
        assert!(judged_complete(&closed, &lost).is_err());
        // An open change holds it.
        let open = record("41", 2, &["7"]);
        let kept = planned(false, &open);
        assert_eq!(judged_complete(&open, &kept), Ok(()));
        let mut deletes = kept.clone();
        deletes.retirements.push(plan.retirements[0].clone());
        assert!(judged_complete(&open, &deletes).is_err());
        // Marked merged, and reported closed: kept, and said.
        let mut merged = record("41", 3, &[]);
        merged.entries[0].changes[0].merged = true;
        let plan = planned(false, &merged);
        assert_eq!(judged_complete(&merged, &plan), Ok(()));
        let mut silent = plan;
        silent.merged.clear();
        assert!(judged_complete(&merged, &silent).is_err());
    }

    #[test]
    fn a_named_replay_that_breaks_a_rule_is_seen() {
        let none = FalcoRecord {
            entries: Vec::new(),
            ..record("41", 1, &[])
        };
        let (ours, tip) = (record("41", 1, &[]), record("42", 2, &[]));
        let mut after = tip.clone();
        let conflicts = replay_falco(&none, &ours, &mut after, "p").expect("replays");
        let judged = |base: &FalcoRecord, after: &FalcoRecord, conflicts: &[String]| {
            falco_by_the_replay([base, &ours, &tip, after], conflicts)
        };
        assert_eq!(judged(&none, &after, &conflicts), Ok(()));
        assert!(judged(&none, &after, &[]).is_err());
        assert!(judged(&none, &tip, &conflicts).is_err());
        // An id the run retired is listed again.
        let listed = record("41", 1, &["7"]);
        let back = |after: &FalcoRecord| falco_by_the_replay([&listed, &ours, &listed, after], &[]);
        assert_eq!(back(&ours), Ok(()));
        assert!(back(&listed).is_err());

        let macros = |changed: &[u64]| {
            let entries: Vec<Value> = changed
                .iter()
                .map(|number| {
                    json!({"app": "search", "name": "m", "arity": 0, "owner": "nobody",
                           "sharing": "app", "changes": changes(*number)})
                })
                .collect();
            let value = json!({"schema": "splunk.macros.inflight::1.0", "tenant": TENANT,
                "entries": entries});
            MacrosRecord {
                entries: value["entries"]
                    .as_array()
                    .filter(|entries| !entries.is_empty())
                    .map(|_| read_macros(&value.to_string()).expect("reads").entries)
                    .unwrap_or_default(),
                ..read_macros(
                    &json!({"schema": "splunk.macros.inflight::1.0", "tenant": TENANT,
                    "entries": [{"app": "a", "name": "m", "arity": 0, "owner": "nobody",
                                 "sharing": "app", "changes": changes(1)}]})
                    .to_string(),
                )
                .expect("reads")
            }
        };
        let (none, tip) = (macros(&[]), macros(&[2]));
        let judged = |after: &MacrosRecord, conflicts: &[String]| {
            macros_by_the_replay([&none, &none, &tip, after], conflicts)
        };
        assert_eq!(judged(&tip, &[]), Ok(()));
        assert!(judged(&none, &[]).is_err());
        // Both sides emptied it: the conflict is said.
        let (base, ours) = (macros(&[1]), macros(&[2]));
        let line = "deployment_state_conflict p search/m(0): no change".to_owned();
        let emptied =
            |conflicts: &[String]| macros_by_the_replay([&base, &ours, &base, &ours], conflicts);
        assert_eq!(emptied(&[]), Ok(()));
        assert!(emptied(&[line]).is_err());
    }

    fn planned(all: bool, record: &FalcoRecord) -> NamedPlan<FalcoRecord, Key> {
        answers(all)
            .plan(&|_, _| false, &|_| false, |facts| plan_falco(record, facts))
            .0
            .expect("plans")
    }

    #[test]
    fn a_named_plan_that_deletes_what_is_held_is_seen() {
        let record = record("41", 3, &["7"]);
        let plan = planned(false, &record);
        assert_eq!(plan.retirements.len(), 2);
        let no = |_: &str| false;
        let judged = |retirements: &[NamedRetirement<Key>], all, named: bool, bound: bool| {
            spares(retirements, &answers(all), &|_, _| named, &|_| bound)
        };
        assert_eq!(judged(&plan.retirements, false, false, false), Ok(()));
        assert!(judged(&plan.retirements, false, true, false).is_err());
        assert!(judged(&plan.retirements, false, false, true).is_err());
        assert!(judged(&plan.retirements, true, false, false).is_err());
        let mut left = plan.retirements.clone();
        left[0].action = Action::Leave(Left::OwnedElsewhere);
        assert!(spares(&left, &answers(false), &|_, _| false, &no).is_err());
        let mut listed = plan.retirements.clone();
        listed[1].closed = record.entries[0].changes.clone();
        assert!(judged(&listed, false, false, false).is_err());

        for (outcomes, kept) in [([Outcome::Deleted; 2], false), ([Outcome::Failed; 2], true)] {
            let settled = settle_falco(plan.clone(), &outcomes);
            let holds = |retirement: &NamedRetirement<Key>| falco_holds(&settled, retirement);
            assert_eq!(settles(&plan.retirements, &outcomes, &holds), Ok(()));
            assert!(settles(&plan.retirements, &outcomes, &|_| !kept).is_err());
        }
        assert!(nothing_left(Ok(plan.clone())).is_err());
        assert!(nothing_left::<(), Key>(Err("no".into())).is_err());
        // An entry handed to production stays whatever its outcome, and is
        // the only thing a second run may plan again.
        let mut handed = plan.clone();
        handed.retirements.truncate(1);
        handed.retirements[0].action = Action::Leave(Left::Production);
        for outcome in [Outcome::Left, Outcome::Deleted, Outcome::Failed] {
            assert_eq!(settles(&handed.retirements, &[outcome], &|_| true), Ok(()));
            assert!(settles(&handed.retirements, &[outcome], &|_| false).is_err());
        }
        assert_eq!(nothing_left(Ok(handed.clone())), Ok(()));
        handed.retirements[0].held = NamedHeld::Displaced;
        assert!(nothing_left(Ok(handed)).is_err());
        let done = settle_falco(plan.clone(), &[Outcome::Deleted; 2]);
        assert_eq!(nothing_left(Ok(planned(false, &done))), Ok(()));
        assert_eq!(unread(&Ok::<_, String>(1), false), Ok(()));
        assert!(unread(&Ok::<_, String>(1), true).is_err());
        assert!(unread(&Err::<u8, _>("no".into()), false).is_err());

        let mut order = plan.retirements;
        assert_eq!(appends_first(&order), Ok(()));
        order[1].key = key("m", true);
        assert!(appends_first(&order).is_err());
    }

    #[test]
    fn a_macro_written_over_the_state_file_is_seen() {
        let value = json!({"schema": "splunk.macros.inflight::1.0", "tenant": TENANT, "entries": [
            {"app": "search", "name": "m", "arity": 0, "owner": "nobody", "sharing": "app",
             "changes": changes(1)}]});
        let record = read_macros(&value.to_string()).expect("reads");
        let mut next = record.clone();
        let folded = fold_macros(&mut next, &|_| false, &|_| Merged::MergedIntoDefault, true)
            .expect("folds");
        assert_eq!(macros_written(&record, &|_| false, &folded), Ok(()));
        assert!(macros_written(&record, &|_| true, &folded).is_err());
        let edited = |edit: &dyn Fn(&mut FoldedMacros)| {
            let mut folded = folded.clone();
            edit(&mut folded);
            macros_written(&record, &|_| false, &folded)
        };
        assert!(edited(&|folded| folded.write.clear()).is_err());
        assert!(edited(&|folded| folded.write[0].updated = Some("now".into())).is_err());
        assert!(edited(&|f| f.write[0].changes = record.entries[0].changes.clone()).is_err());
    }
}
