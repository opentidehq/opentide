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
//! | 0 | the text of a record or a states file | the four readers ([`raw`]) |
//! | 1 | a rule's record, shard and facts | the fold and its saves ([`deployment::fold`]) |
//! | 2 | the same | the retire's plan and settling ([`deployment::retire`]) |
//! | 3 | a rule's record as three runs hold it | the replay ([`deployment::replay`]) |
//! | 4 | a tenant's Falco record, its state file, two more runs and facts | all three ([`named::falco`]) |
//! | 5 | a tenant's macros record, two more runs and facts | all three ([`named::macros`]) |
//! | 6 | a record, a shard and up to six writes | the writers ([`writes`]) |
//! | 7 | facts | the states file ([`states`]) |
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

use std::fmt::Debug;
use std::path::{Path, PathBuf};

use arbitrary::Unstructured;
use opentide_workspace::MemoryFs;
use opentide_workspace::state::fold::Merged;
use opentide_workspace::state::inflight::{
    Change, DeploymentRecord, FalcoRecord, MacrosRecord, falco_record_dir, macros_record_dir,
    record_dir,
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

/// Whether every change of `before` the forge says is open is in `after`: no
/// step forgets who holds a binding it keeps.
fn open_kept(before: &[Change], after: &[Change], ask: &dyn Fn(&Change) -> Merged) -> bool {
    before
        .iter()
        .filter(|change| ask(change) == Merged::Open)
        .all(|change| {
            after
                .iter()
                .any(|held| (held.forge, held.number) == (change.forge, change.number))
        })
}

/// A replay's ids: what `ours` or `tip` holds is held after it, but for an id
/// `base` held that one of them dropped (a retire deleted it, or the fold
/// moved it into the state).
fn no_id_lost<T: Ord + Debug>(
    [base, ours, tip, after]: [&std::collections::BTreeSet<T>; 4],
) -> Verdict {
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
    use std::collections::{BTreeMap, BTreeSet};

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

    #[test]
    fn an_open_change_that_goes_is_seen() {
        let one = Change {
            forge: opentide_workspace::state::inflight::Forge::GitHub,
            number: 1,
            url: "u".into(),
            version: Some(1),
            recorded_at: "t".into(),
            merged: false,
        };
        let list = [one];
        assert!(!open_kept(&list, &[], &|_| Merged::Open));
        assert!(open_kept(&list, &[], &|_| Merged::Closed));
        assert!(open_kept(&list, &list, &|_| Merged::Open));
    }
}
