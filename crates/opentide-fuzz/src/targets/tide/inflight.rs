//! `inflight` (the nightly's reach of 2026-12-23, #4502): the inflight id
//! records of pull-request staging (`.opentide/inflight/`), and what moves
//! ids out of them: the fold, the replay, the retire and a run's writes
//! (opentidehq/specifications, `specs/deployment-state.md`).
//!
//! The input is `<mode byte><rest>`; the mode (the byte modulo 8) says what
//! the rest is:
//!
//! | mode | the rest | what runs |
//! |------|----------|-----------|
//! | 0 | the text of a record or a states file | the four readers (`raw`) |
//! | 1 | a rule's record, shard and facts | the fold and its saves (`deployment::fold`) |
//! | 2 | the same | the retire's plan and settling (`deployment::retire`) |
//! | 3 | a rule's record as three runs hold it | the replay (`deployment::replay`) |
//! | 4 | a tenant's Falco record, its state file, two more runs and facts | all three (`named::falco`) |
//! | 5 | a tenant's macros record, two more runs and facts | all three (`named::macros`) |
//! | 6 | a record, a shard and up to six writes | the writers (`writes`) |
//! | 7 | facts | the states file (`states`) |
//!
//! `generate::inflight` draws the files of modes 1 to 7: most as the writer
//! writes them, some with one constraint broken, some with one value changed.
//!
//! What each checks is in its module, one function an oracle, which answers
//! `Err` with what is wrong: the tests hand each a wrong answer.

mod deployment;
mod named;
mod states;
mod writes;

use std::collections::BTreeSet;
use std::fmt::Debug;
use std::path::{Path, PathBuf};

use arbitrary::Unstructured;
use opentide_workspace::MemoryFs;
use opentide_workspace::state::fold::Merged;
use opentide_workspace::state::inflight::{
    Change, DeploymentRecord, FalcoRecord, Forge, MacrosRecord, falco_record_dir,
    macros_record_dir, record_dir,
};
use opentide_workspace::state::retire::Outcome;
use opentide_workspace::state::shard::StateError;
use serde_json::Value;

use crate::generate::Draw;
use crate::generate::inflight::{File, UUID, Wear};
use crate::input::text;
use crate::known;

/// What an oracle says: `Err` with what is wrong.
type Verdict = Result<(), String>;

/// The workspace folder in memory.
const ROOT: &str = "/w";

/// The tenant whose name-keyed records are read.
const TENANT: &str = "lab";

/// The target: see the module.
pub fn run(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    mode(u).map(|_| ())
}

/// Runs the mode the first byte names and returns its name (what the tests
/// tell the modes apart by).
fn mode(u: &mut Unstructured<'_>) -> arbitrary::Result<&'static str> {
    let mode = u.arbitrary::<u8>()? % 8;
    if mode == 0 {
        raw(text(u));
        return Ok("raw");
    }
    let draw = &mut Draw::new(u);
    Ok(match mode {
        1 => {
            deployment::fold(draw);
            "fold"
        }
        2 => {
            deployment::retire(draw);
            "retire"
        }
        3 => {
            deployment::replay(draw);
            "replay"
        }
        4 => {
            named::falco(draw);
            "falco"
        }
        5 => {
            named::macros(draw);
            "macros"
        }
        6 => {
            writes::run(draw);
            "writes"
        }
        _ => {
            states::run(draw);
            "states"
        }
    })
}

/// Fails the input with `code` when `verdict` is an error.
fn hold(code: &str, verdict: Verdict) {
    if let Err(message) = verdict {
        known::fail(code, &message);
    }
}

/// `Err` with `message` unless `held`.
fn ensure(held: bool, message: impl FnOnce() -> String) -> Verdict {
    if held { Ok(()) } else { Err(message()) }
}

/// The rule's record file.
fn record_path() -> PathBuf {
    record_dir(Path::new(ROOT)).join(format!("{UUID}.json"))
}

/// The record `text` is, read as the rule's.
fn read_deployment(text: &str) -> Result<DeploymentRecord, StateError> {
    let fs = MemoryFs::new();
    let path = record_path();
    fs.write(&path, text);
    DeploymentRecord::from_file(&fs, &path, Some(UUID))
}

/// The tenant's Falco record `text` is.
fn read_falco(text: &str) -> Result<FalcoRecord, StateError> {
    let path = falco_record_dir(Path::new(ROOT)).join(format!("{TENANT}.json"));
    FalcoRecord::from_file(&path, text)
}

/// The tenant's macros record `text` is.
fn read_macros(text: &str) -> Result<MacrosRecord, StateError> {
    let path = macros_record_dir(Path::new(ROOT)).join(format!("{TENANT}.json"));
    MacrosRecord::from_file(&path, text)
}

/// `text` through every reader: what one reads, it writes back.
fn raw(text: &str) {
    hold("inflight_reader", written_back(read_deployment, text));
    hold("inflight_reader", written_back(read_falco, text));
    hold("inflight_reader", written_back(read_macros, text));
    hold("inflight_states", states::as_json_reads(text));
}

/// A record kind, as [`written_back`] reads and writes it.
trait Record: Clone + Debug + PartialEq + Sized {
    fn render(&self) -> std::io::Result<String>;
    fn validate(&self) -> Result<(), StateError>;
    fn is_empty(&self) -> bool;
}

macro_rules! record {
    ($($name:ty),*) => {
        $(impl Record for $name {
            fn render(&self) -> std::io::Result<String> {
                self.render()
            }
            fn validate(&self) -> Result<(), StateError> {
                self.validate()
            }
            fn is_empty(&self) -> bool {
                self.is_empty()
            }
        })*
    };
}
record!(DeploymentRecord, FalcoRecord, MacrosRecord);

/// What `read` makes of `text` validates, holds something, and renders to a
/// text that reads as itself (deployment-state, "Inflight id record": the
/// writer's form is the reader's). A refusal has a state code.
fn written_back<R: Record>(read: fn(&str) -> Result<R, StateError>, text: &str) -> Verdict {
    let record = match read(text) {
        Ok(record) => record,
        Err(error) => {
            return ensure(error.code.starts_with("deployment_state_"), || {
                format!("a refusal with the code {:?}", error.code)
            });
        }
    };
    ensure(!record.is_empty(), || "a record that holds nothing".into())?;
    renders(read, &record)
}

/// `record` renders, and the text reads back as `record`.
fn renders<R: Record>(read: fn(&str) -> Result<R, StateError>, record: &R) -> Verdict {
    record
        .validate()
        .map_err(|error| format!("does not validate: {error}\n{record:?}"))?;
    let text = record
        .render()
        .map_err(|error| format!("does not render: {error}\n{record:?}"))?;
    let back = read(&text).map_err(|error| format!("is refused: {error}\n{text}"))?;
    ensure(back == *record, || {
        format!("reads back as another record:\n was {record:?}\nback {back:?}")
    })
}

/// What the fold, the replay or the retire left of a record: an empty one is
/// deleted, any other reads back from what it renders to. `exists` is the
/// file's, which no step here touches.
fn leaves<R: Record>(read: fn(&str) -> Result<R, StateError>, record: &R) -> Verdict {
    if record.is_empty() {
        return ensure(record.render().is_err(), || {
            "an empty record renders".into()
        });
    }
    renders(read, record)
}

/// The record a drawn `file` is: read as it was written, or refused when it is
/// broken; `None` when it does not read.
fn load<R: Record>(read: fn(&str) -> Result<R, StateError>, file: &File) -> Option<R> {
    hold("inflight_reader", written_back(read, &file.text));
    let record = read(&file.text);
    hold("inflight_reader", as_worn(file, record.as_ref()));
    record.ok()
}

/// A clean `file` reads and is written back byte for byte; a broken one is
/// refused.
fn as_worn<R: Record>(file: &File, read: Result<&R, &StateError>) -> Verdict {
    match (file.wear, read) {
        (Wear::Clean, Ok(record)) => {
            let text = record.render().unwrap_or_default();
            ensure(text == file.text, || {
                format!("is rewritten:\n was {}\n now {text}", file.text)
            })
        }
        (Wear::Clean, Err(error)) => Err(format!("a clean file is refused: {error}")),
        (Wear::Broken, Ok(_)) => Err(format!("a broken file reads:\n{}", file.text)),
        _ => Ok(()),
    }
}

/// The id of a listed binding: a bare id, or a Sysdig object's.
fn id_of(binding: &Value) -> &str {
    binding
        .as_str()
        .or_else(|| binding["id"].as_str())
        .unwrap_or_default()
}

/// The rule a Sysdig binding replaces.
fn replaces_of(binding: &Value) -> Option<&str> {
    binding["replaces"].as_str()
}

/// The outcome of each planned retirement, drawn.
fn outcomes(draw: &mut Draw<'_, '_>, count: usize) -> Vec<Outcome> {
    const ALL: [Outcome; 4] = [
        Outcome::Deleted,
        Outcome::Left,
        Outcome::Failed,
        Outcome::Unavailable,
    ];
    // One short, now and then: a missing outcome counts as a failure.
    let count = if draw.chance(1, 8) {
        count.saturating_sub(1)
    } else {
        count
    };
    (0..count).map(|_| draw.pick(&ALL)).collect()
}

/// Whether an entry with this outcome is kept for a later run.
fn keeps(outcome: Option<&Outcome>) -> bool {
    !matches!(outcome, Some(Outcome::Deleted | Outcome::Left))
}

/// A change's identity in a list.
fn key(change: &Change) -> (Forge, u64) {
    (change.forge, change.number)
}

/// A binding's list after the forge's answers (deployment-state, "On merge
/// (fold)", step 1), as the spec says it.
struct Marked {
    /// The changes that did not close, each merged or not.
    list: Vec<Change>,
    /// The ones that did.
    closed: Vec<Change>,
    /// Whether the forge itself says one merged.
    confirmed: bool,
}

impl Marked {
    /// `tip_version` is the rule's on the default branch: what decides for a
    /// change the forge was not asked about.
    fn of(list: &[Change], ask: &dyn Fn(&Change) -> Merged, tip_version: Option<u64>) -> Self {
        let (closed, held): (Vec<_>, Vec<_>) = list
            .iter()
            .cloned()
            .partition(|change| ask(change) == Merged::Closed);
        let confirmed = held
            .iter()
            .any(|change| ask(change) == Merged::MergedIntoDefault);
        let list = held
            .into_iter()
            .map(|change| Change {
                merged: match ask(&change) {
                    Merged::MergedIntoDefault => true,
                    Merged::Unknown => {
                        let reached = tip_version.zip(change.version);
                        change.merged || reached.is_some_and(|(tip, version)| tip >= version)
                    }
                    Merged::Open | Merged::Closed => false,
                },
                ..change
            })
            .collect();
        Self {
            list,
            closed,
            confirmed,
        }
    }

    /// Every change that held the binding closed.
    fn abandoned(&self) -> bool {
        self.list.is_empty()
    }

    /// Whether the fold takes the binding: a merged change holds it, on a
    /// tenant that takes `RELEASE`.
    fn folds(&self, release: bool) -> bool {
        release && self.list.iter().any(|change| change.merged)
    }

    /// What a binding the fold keeps lists after it: every change that did not
    /// close, but on a `PREVIEW`-only tenant of the merged ones the newest
    /// alone, which says the binding is live. An abandoned one keeps them all,
    /// unmerged.
    fn relisted(&self, release: bool, after: &[Change], closed: &[(Forge, u64)]) -> Verdict {
        let wrong = |what: &str| format!("{what}: {after:?}, closed {closed:?}");
        if self.abandoned() {
            let all = self.closed.iter().map(|change| Change {
                merged: false,
                ..change.clone()
            });
            return ensure(after.iter().cloned().eq(all) && closed.is_empty(), || {
                wrong("an abandoned binding's changes")
            });
        }
        ensure(
            self.closed.iter().map(key).eq(closed.iter().copied()),
            || wrong("other changes closed"),
        )?;
        if release {
            return ensure(after == self.list, || wrong("not the changes left"));
        }
        let split = |list: &[Change]| -> (Vec<Change>, Vec<Change>) {
            list.iter().cloned().partition(|change| change.merged)
        };
        let ((merged, open), (kept, left)) = (split(&self.list), split(after));
        ensure(left == open, || wrong("an open change is gone, or not"))?;
        ensure(kept.len() == merged.len().min(1), || {
            wrong("not one merged change")
        })?;
        // Two times in the one form that compares as text.
        let earlier = |a: &str, b: &str| {
            let plain = |at: &str| at.len() == 20 && at.ends_with('Z');
            plain(a) && plain(b) && a < b
        };
        let newest = kept.iter().all(|kept| {
            merged.contains(kept)
                && merged.iter().all(|other| {
                    kept.version > other.version
                        || (kept.version == other.version
                            && !earlier(&kept.recorded_at, &other.recorded_at))
                })
        });
        ensure(newest, || wrong("not the newest merged change"))
    }
}

/// What the retire does with a list ("Closed without merging").
#[derive(Debug, PartialEq)]
enum Taken {
    /// Another change holds the binding: these, the closed ones taken out.
    Stays(Vec<Change>),
    /// None does, or only merged ones a `PREVIEW`-only tenant `prunes`.
    Retires(Vec<Change>),
}

/// `closed` is what the forge says of a change; one the record marks merged
/// is never taken as closed.
fn taken(
    list: &[Change],
    closed: &dyn Fn(&Change) -> bool,
    prunes: impl FnOnce() -> bool,
) -> Taken {
    let (gone, kept): (Vec<_>, Vec<_>) = list
        .iter()
        .cloned()
        .partition(|change| !change.merged && closed(change));
    if kept.is_empty() {
        Taken::Retires(gone)
    } else if kept.iter().all(|change| change.merged) && prunes() {
        Taken::Retires(list.to_vec())
    } else {
        Taken::Stays(kept)
    }
}

/// The changes of `list` that closed and the record marks merged: a plan
/// keeps and reports them.
fn merged_closed(list: &[Change], closed: &dyn Fn(&Change) -> bool) -> Vec<Change> {
    list.iter()
        .filter(|change| change.merged && closed(change))
        .cloned()
        .collect()
}

/// `now` is what a replay leaves of one binding's lists ("Concurrency"): what
/// either run added since `base` is there, what either removed is not (a
/// retire or a fold took it), and a change both hold is the newer, merged if
/// either has it merged.
fn merges_changes([base, ours, tip, now]: [&[Change]; 4]) -> Verdict {
    let find = |list: &[Change], at| list.iter().find(|change| key(change) == at).cloned();
    let all: BTreeSet<_> = [base, ours, tip, now]
        .iter()
        .flat_map(|list| list.iter().map(key))
        .collect();
    for at in all {
        let [was, run, held, left] = [base, ours, tip, now].map(|list| find(list, at));
        let right = match (&run, &held) {
            (Some(run), Some(held)) if was.as_ref() == Some(run) => left.as_ref() == Some(held),
            (Some(run), Some(held)) => left.as_ref().is_some_and(|left| {
                left.version == run.version.max(held.version)
                    && left.merged == (run.merged || held.merged)
                    && [run, held]
                        .iter()
                        .any(|side| side.recorded_at == left.recorded_at)
            }),
            _ if was.is_some() => left.is_none(),
            _ => left == run.or(held),
        };
        ensure(right, || {
            format!("{at:?} is {left:?}:\nbase {base:?}\nours {ours:?}\n tip {tip:?}")
        })?;
    }
    Ok(())
}

/// The changes of one binding after a replay, whoever bound it. A run that bound
/// another rule (`run`) takes the binding with the merged list, or with its own
/// changes when none is left ("Two different ids"); one the default branch
/// bound to another rule since (`held`), which the run did not, keeps the
/// changes renewed there, though the run removed them. A binding stays exactly
/// while its list holds a change, so a list this accepts is also whether the
/// binding is there ("A fold racing a staging add").
fn slot_merges(
    [was, run, held]: [Option<&str>; 3],
    [base, ours, tip, now]: [&[Change]; 4],
) -> Verdict {
    let rebound = run.is_some() && run != was;
    let find = |list: &[Change], at| list.iter().find(|change| key(change) == at).cloned();
    if !rebound && held.is_some() && held != was {
        // The renewed ones, which `merges_changes` would have go.
        let renewed = |change: &&Change| {
            let was = find(base, key(change));
            was.is_some_and(|was| was != **change) && find(ours, key(change)).is_none()
        };
        for change in tip.iter().filter(renewed) {
            ensure(now.contains(change), || {
                format!("{change:?}, renewed on the default branch's rule, is gone: {now:?}")
            })?;
        }
        let rest = |list: &[Change]| -> Vec<Change> {
            let gone = tip.iter().filter(renewed).map(key).collect::<Vec<_>>();
            list.iter()
                .filter(|change| !gone.contains(&key(change)))
                .cloned()
                .collect()
        };
        let lists = [base, ours, tip, now].map(rest);
        return merges_changes(lists.each_ref().map(Vec::as_slice));
    }
    if rebound && merges_changes([base, ours, tip, &[]]).is_ok() {
        return ensure(now == ours, || {
            format!("the run's new rule has {now:?}, not {ours:?}")
        });
    }
    merges_changes([base, ours, tip, now])
}

/// A replay reports each conflict once: `expected` is, for each, what its line
/// names.
fn reported(conflicts: &[String], expected: &[Vec<String>]) -> Verdict {
    let named = expected.iter().all(|parts| {
        conflicts
            .iter()
            .any(|line| parts.iter().all(|part| line.contains(part.as_str())))
    });
    let form = |line: &String| line.starts_with("deployment_state_conflict ");
    ensure(
        named && conflicts.len() == expected.len() && conflicts.iter().all(form),
        || format!("reports {conflicts:?}, not {expected:?}"),
    )
}

/// A replay's ids: what `ours` or `tip` holds is held after it, but for an id
/// `base` held that one of them dropped (a retire deleted it, or the fold
/// moved it into the state).
fn no_id_lost<T: Ord + Debug>([base, ours, tip, after]: [&BTreeSet<T>; 4]) -> Verdict {
    for id in ours.union(tip) {
        let dropped = base.contains(id) && !(ours.contains(id) && tip.contains(id));
        ensure(dropped || after.contains(id), || {
            format!("{id:?} is lost: base {base:?}, ours {ours:?}, tip {tip:?}, after {after:?}")
        })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::generate::workspace::spread;
    use std::collections::BTreeMap;

    /// Every mode runs, each on many inputs.
    #[test]
    fn every_mode_runs() {
        let mut ran: BTreeMap<&str, usize> = BTreeMap::new();
        for seed in 0..800 {
            let mut bytes = spread(seed);
            bytes[0] = u8::try_from(seed % 256).unwrap_or(0);
            let name = mode(&mut Unstructured::new(&bytes)).expect("runs");
            *ran.entry(name).or_default() += 1;
        }
        assert_eq!(ran.len(), 8);
        assert!(ran.values().all(|count| *count > 90), "{ran:?}");
        assert_eq!(mode(&mut Unstructured::new(&[])), Ok("raw"));
    }

    fn record(ids: &str) -> String {
        format!(
            r#"{{"schema": "inflight.deployment::1.0", "object_uuid": "{UUID}", "platforms": {{}},
                "changes": {{}}, "duplicates": {{"sentinel_one": {{"lab": [{ids}]}}}}}}"#
        )
    }

    /// The reader's oracle passes what reads and what is refused, and fails a
    /// reader that gives back another record or a refusal with no state code.
    #[test]
    fn a_reader_that_loses_something_is_seen() {
        assert_eq!(written_back(read_deployment, &record("\"7\"")), Ok(()));
        assert_eq!(written_back(read_deployment, "{"), Ok(()));
        let forgets = |text: &str| {
            let mut record = read_deployment(text)?;
            record.duplicates["sentinel_one"]["lab"].truncate(1);
            record.exists = record.duplicates["sentinel_one"]["lab"].len() != 1;
            Ok(record)
        };
        assert_eq!(written_back(forgets, &record("\"7\"")), Ok(()));
        let one = read_deployment(&record("\"7\"")).expect("reads");
        assert!(
            renders(
                |_| Ok(read_deployment(&record("\"8\"")).expect("reads")),
                &one
            )
            .is_err()
        );
        assert!(renders(|_| Err(StateError::new("x", "y")), &one).is_err());
        assert!(written_back::<DeploymentRecord>(|_| Err(StateError::new("x", "y")), "").is_err());
        let empties = |text: &str| {
            let mut record = read_deployment(text)?;
            record.duplicates.clear();
            Ok(record)
        };
        assert!(written_back(empties, &record("\"7\"")).is_err());
        assert_eq!(
            leaves(read_deployment, &empties(&record("\"7\"")).expect("reads")),
            Ok(())
        );
        let mut invalid = one.clone();
        invalid.duplicates["sentinel_one"]["lab"].push("7".into());
        assert!(renders(read_deployment, &invalid).is_err());
    }

    #[test]
    fn a_file_read_otherwise_than_it_was_written_is_seen() {
        let read = read_deployment(&record("\"7\"")).expect("reads");
        let text = read.render().expect("renders");
        let file = |text: &str, wear| File {
            text: text.to_owned(),
            wear,
        };
        let error = StateError::new("x", "y");
        assert_eq!(as_worn(&file(&text, Wear::Clean), Ok(&read)), Ok(()));
        assert!(as_worn(&file("{}", Wear::Clean), Ok(&read)).is_err());
        assert!(as_worn::<DeploymentRecord>(&file(&text, Wear::Clean), Err(&error)).is_err());
        assert!(as_worn(&file(&text, Wear::Broken), Ok(&read)).is_err());
        assert_eq!(
            as_worn::<DeploymentRecord>(&file(&text, Wear::Broken), Err(&error)),
            Ok(())
        );
        assert_eq!(as_worn(&file("{}", Wear::Altered), Ok(&read)), Ok(()));
    }

    #[test]
    fn an_id_a_replay_loses_is_seen() {
        let set = |ids: &[u8]| ids.iter().copied().collect::<BTreeSet<u8>>();
        let (none, one) = (set(&[]), set(&[1]));
        // Dropped by one side: base held it.
        assert_eq!(no_id_lost([&one, &one, &none, &none]), Ok(()));
        assert_eq!(no_id_lost([&one, &none, &one, &none]), Ok(()));
        // Held by both, or new on one: it stays.
        assert!(no_id_lost([&one, &one, &one, &none]).is_err());
        assert!(no_id_lost([&none, &one, &none, &none]).is_err());
        assert!(no_id_lost([&none, &none, &one, &none]).is_err());
        assert_eq!(no_id_lost([&none, &none, &one, &one]), Ok(()));
    }

    fn change(number: u64, version: u64, merged: bool) -> Change {
        Change {
            forge: Forge::GitHub,
            number,
            url: "u".into(),
            version: Some(version),
            recorded_at: "2026-12-20T10:00:00Z".into(),
            merged,
        }
    }

    /// 1 is merged, 2 open, 3 closed, and the forge was not asked of others.
    fn ask(change: &Change) -> Merged {
        match change.number {
            1 => Merged::MergedIntoDefault,
            2 => Merged::Open,
            3 => Merged::Closed,
            _ => Merged::Unknown,
        }
    }

    #[test]
    fn a_kept_list_that_is_wrong_is_seen() {
        let of = |numbers: &[u64]| -> Vec<Change> {
            numbers.iter().map(|n| change(*n, *n, false)).collect()
        };
        let marked = Marked::of(&of(&[1, 2, 3, 4, 5]), &ask, Some(4));
        assert!(marked.confirmed && marked.folds(true) && !marked.folds(false));
        let merged: Vec<bool> = marked.list.iter().map(|change| change.merged).collect();
        assert_eq!(merged, [true, false, true, false]);
        let gone = [(Forge::GitHub, 3)];
        let all = marked.list.clone();
        assert_eq!(marked.relisted(true, &all, &gone), Ok(()));
        assert!(marked.relisted(true, &all, &[]).is_err());
        assert!(marked.relisted(true, &all[1..], &gone).is_err());
        // A PREVIEW-only tenant keeps the newest merged change, 4.
        assert_eq!(marked.relisted(false, &all[1..], &gone), Ok(()));
        assert!(marked.relisted(false, &all, &gone).is_err());
        assert!(marked.relisted(false, &all[2..], &gone).is_err());
        let older = [all[0].clone(), all[1].clone(), all[3].clone()];
        assert!(marked.relisted(false, &older, &gone).is_err());
        let none = [all[1].clone(), all[3].clone()];
        assert!(marked.relisted(false, &none, &gone).is_err());
        // Of one version, the later.
        let mut later = change(1, 1, true);
        later.recorded_at = "2026-12-22T09:30:00Z".into();
        let tie = Marked::of(&[later.clone(), change(9, 1, true)], &ask, None);
        assert_eq!(tie.relisted(false, &[later], &[]), Ok(()));
        assert!(tie.relisted(false, &[change(9, 1, true)], &[]).is_err());

        let closed = Marked::of(&[change(3, 1, true)], &ask, None);
        assert!(closed.abandoned() && !closed.confirmed);
        assert!(closed.relisted(true, &[], &[]).is_err());
        assert_eq!(closed.relisted(true, &[change(3, 1, false)], &[]), Ok(()));
        assert!(closed.relisted(true, &[change(3, 1, true)], &[]).is_err());
        assert!(
            closed
                .relisted(true, &[change(3, 1, false)], &gone)
                .is_err()
        );
    }

    #[test]
    fn a_list_is_taken_when_no_change_holds_it() {
        let closed = |change: &Change| ask(change) == Merged::Closed;
        let (open, merged, shut) = (change(2, 1, false), change(3, 1, true), change(3, 1, false));
        let of = |list: &[&Change], prunes| {
            let list: Vec<Change> = list.iter().map(|change| (*change).clone()).collect();
            taken(&list, &closed, || prunes)
        };
        assert_eq!(of(&[&shut], false), Taken::Retires(vec![shut.clone()]));
        assert_eq!(of(&[&open, &shut], true), Taken::Stays(vec![open]));
        assert_eq!(of(&[&merged], false), Taken::Stays(vec![merged.clone()]));
        assert_eq!(of(&[&merged], true), Taken::Retires(vec![merged.clone()]));
        assert_eq!(merged_closed(&[shut, merged.clone()], &closed), [merged]);
    }

    #[test]
    fn a_change_that_comes_back_or_goes_is_seen() {
        let of = |numbers: &[u64]| -> Vec<Change> {
            numbers.iter().map(|n| change(*n, 1, false)).collect()
        };
        let judged = |ours: &[u64], tip: &[u64], now: &[u64]| {
            merges_changes([&of(&[1, 2]), &of(ours), &of(tip), &of(now)])
        };
        assert_eq!(judged(&[1, 2, 3], &[2, 4], &[2, 3, 4]), Ok(()));
        // The change the tip removed, or the run removed, is back.
        assert!(judged(&[1, 2], &[2], &[1, 2]).is_err());
        assert!(judged(&[2], &[1, 2], &[1, 2]).is_err());
        // An added one is gone.
        assert!(judged(&[1, 2, 3], &[1, 2], &[1, 2]).is_err());
        assert!(judged(&[1, 2], &[1, 2, 4], &[1, 2]).is_err());
        // On both sides: the newer, merged if either is.
        let both = |now: Change| {
            let (run, held) = ([change(1, 3, false)], [change(1, 2, true)]);
            merges_changes([&[], &run, &held, &[now]])
        };
        assert_eq!(both(change(1, 3, true)), Ok(()));
        assert!(both(change(1, 2, true)).is_err());
        assert!(both(change(1, 3, false)).is_err());
        // The run did not touch it: the tip's.
        let (old, new) = ([change(1, 1, false)], [change(1, 2, false)]);
        assert_eq!(merges_changes([&old, &old, &new, &new]), Ok(()));
        assert!(merges_changes([&old, &old, &new, &old]).is_err());
    }

    #[test]
    fn a_binding_that_goes_or_loses_a_change_is_seen() {
        let of = |numbers: &[u64]| -> Vec<Change> {
            numbers.iter().map(|n| change(*n, 1, false)).collect()
        };
        let judged = |ids, [base, ours, tip, now]: [&[u64]; 4]| {
            slot_merges(ids, [&of(base), &of(ours), &of(tip), &of(now)])
        };
        // The fold took the binding while the run added a change.
        let fold = [Some("5a"), Some("5a"), None];
        assert_eq!(judged(fold, [&[1], &[1, 2], &[], &[2]]), Ok(()));
        assert!(judged(fold, [&[1], &[1, 2], &[], &[]]).is_err());
        // The run retired its binding; the default branch has a live one.
        let retired = [Some("42"), None, Some("7")];
        assert_eq!(judged(retired, [&[1], &[], &[2], &[2]]), Ok(()));
        assert!(judged(retired, [&[1], &[], &[2], &[]]).is_err());
        // A true conflict keeps both runs' changes.
        let conflict = [None, Some("41"), Some("42")];
        assert_eq!(judged(conflict, [&[], &[1], &[2], &[1, 2]]), Ok(()));
        assert!(judged(conflict, [&[], &[1], &[2], &[1]]).is_err());
        // The list is emptied: the new rule keeps the run's.
        let emptied = [Some("41"), Some("42"), None];
        assert_eq!(judged(emptied, [&[1], &[1], &[], &[1]]), Ok(()));
        assert!(judged(emptied, [&[1], &[1], &[], &[]]).is_err());
        assert!(judged(emptied, [&[1], &[1], &[], &[2]]).is_err());
        // Renewed on the default branch's new rule, removed by the run.
        let (old, new) = ([change(1, 1, false)], [change(1, 2, false)]);
        let renewed = |now: &[Change]| slot_merges(retired, [&old, &[], &new, now]);
        assert_eq!(renewed(&new), Ok(()));
        assert!(renewed(&[]).is_err());
        assert!(renewed(&old).is_err());
    }

    #[test]
    fn a_conflict_not_reported_is_seen() {
        let line = "deployment_state_conflict p s/lab: kept \"41\", had \"42\"".to_owned();
        let expected = [vec!["s/lab".to_owned(), "kept \"41\"".to_owned()]];
        assert_eq!(reported(std::slice::from_ref(&line), &expected), Ok(()));
        assert!(reported(&[], &expected).is_err());
        assert!(reported(std::slice::from_ref(&line), &[]).is_err());
        assert!(reported(&["s/lab: kept \"41\"".to_owned()], &expected).is_err());
        assert!(reported(&[line], &[vec!["kept \"42\"".to_owned()]]).is_err());
    }
}
