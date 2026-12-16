//! Known answers: saved inputs whose answer the replay holds, not only its shape.
//!
//! A target's checks hold what is true of every input (a range in the text, a
//! token on a character, a finding of the flaw a generator drew). A mutant that
//! changes one check's verdict on one construct (a finding's message, a token's
//! role, a label completion offers) keeps every such shape, and only a known
//! answer tells it from the code. A **known seed** is a saved input of a
//! language target in `seeds/<target>/known/<name>`, replayed like every seed,
//! with a sibling `<name>.expected.json`:
//!
//! ```json
//! {
//!   "at": [14],
//!   "complete": [],
//!   "answer": { "setting": …, "text": …, "diagnostics": […], "tokens": […], "at": […], "complete": […] }
//! }
//! ```
//!
//! `at` and `complete` are written by hand: the byte offsets of the query where
//! hover and signature help, and completion, are asked (completion apart: a
//! list of every function is long). `answer` is what the engine answers under
//! the setting the seed draws (`targets::lang::answer`), and the replay
//! (`<target>_saved`) fails when it differs, naming the first place it does.
//! [`UPDATE_VARIABLE`] set rewrites the answers instead (keeping the offsets),
//! for a change that means to change them, which its review reads in the diff;
//! under `CI` it is refused.

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::saved;
use crate::targets::lang::answer::{Answer, Offsets};

/// The variable that rewrites the expected answers instead of checking them.
pub const UPDATE_VARIABLE: &str = "OPENTIDE_FUZZ_UPDATE_ANSWERS";

/// What ends the name of an expected answer, beside its seed.
pub const SUFFIX: &str = ".expected.json";

/// Whether `path` is an expected answer, which is no input.
#[must_use]
pub fn is_expected(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|name| name.to_string_lossy().ends_with(SUFFIX))
}

/// The folder of `target`'s known seeds: `seeds/<target>/known/`.
#[must_use]
pub fn folder(target: &str) -> PathBuf {
    saved::crate_dir().join("seeds").join(target).join("known")
}

/// What the replay does with an expected answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Fails when the answer differs.
    Check,
    /// Writes the answer the code gives.
    Update,
}

/// The mode the values of [`UPDATE_VARIABLE`] (`update`) and `CI` (`ci`) ask
/// for: an update when the first is set to anything but `0`.
///
/// # Errors
/// An update under `CI`: a gate that rewrote its own expectations would pass
/// every change.
pub fn mode(update: Option<&str>, ci: Option<&str>) -> Result<Mode, String> {
    let asked = update.is_some_and(|value| !value.is_empty() && value != "0");
    if !asked {
        return Ok(Mode::Check);
    }
    if ci.is_some_and(|value| !value.is_empty()) {
        return Err(format!(
            "{UPDATE_VARIABLE} is set under CI: the expected answers are rewritten by hand and \
             reviewed, never by the gate that checks them"
        ));
    }
    Ok(Mode::Update)
}

/// [`mode`] for the process's environment.
///
/// # Panics
/// When it asks for an update under `CI`.
#[must_use]
pub fn mode_from_environment() -> Mode {
    let update = std::env::var(UPDATE_VARIABLE).ok();
    let ci = std::env::var("CI").ok();
    mode(update.as_deref(), ci.as_deref()).unwrap_or_else(|error| panic!("{error}"))
}

/// An expected answer's file: read with the answer as JSON, written with the
/// answer as the engine gave it (its fields in their order, not sorted).
#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Expected<T> {
    /// The offsets hover and signature help are asked at, written by hand.
    #[serde(default)]
    at: Vec<usize>,
    /// The offsets completion is asked at, written by hand.
    #[serde(default)]
    complete: Vec<usize>,
    /// The answer.
    #[serde(default)]
    answer: T,
}

/// The answer `target` gives for the saved input `bytes`, with the positional
/// requests at `at`; `None` for a target that gives none (only the language
/// targets do).
#[must_use]
pub fn answer(target: &str, bytes: &[u8], offsets: Offsets<'_>) -> Option<Answer> {
    let reading = crate::targets::lang::reading(target, bytes)?;
    // As `Target::call` holds it: a target that changes the process's catalogs
    // runs alone.
    let _held = crate::global::hold(target);
    crate::targets::lang::answer::of(&reading, offsets)
}

/// `answer` as an expected file holds it, the offsets and a line end with it.
fn file_text(offsets: Offsets<'_>, answer: &Answer) -> String {
    let text = serde_json::to_string_pretty(&Expected {
        at: offsets.at.to_vec(),
        complete: offsets.complete.to_vec(),
        answer,
    })
    .unwrap_or_else(|error| panic!("an answer is JSON: {error}"));
    format!("{text}\n")
}

/// Where `got` first differs from `want`, as a path below `at` (`.key`, `[i]`),
/// with both values; `None` when they are equal.
#[must_use]
pub fn first_difference(at: &str, want: &Value, got: &Value) -> Option<String> {
    match (want, got) {
        (Value::Object(want), Value::Object(got)) => {
            let mut keys: Vec<&String> = want.keys().chain(got.keys()).collect();
            keys.sort();
            keys.dedup();
            keys.into_iter().find_map(|key| {
                let path = format!("{at}.{key}");
                match (want.get(key), got.get(key)) {
                    (Some(w), Some(g)) => first_difference(&path, w, g),
                    (Some(w), None) => Some(format!("{path}: expected {w}, got nothing")),
                    (None, Some(g)) => Some(format!("{path}: expected nothing, got {g}")),
                    (None, None) => None,
                }
            })
        }
        (Value::Array(want), Value::Array(got)) => {
            let common = want.len().min(got.len());
            want.iter()
                .zip(got)
                .enumerate()
                .find_map(|(i, (w, g))| first_difference(&format!("{at}[{i}]"), w, g))
                .or_else(|| match (want.get(common), got.get(common)) {
                    (Some(w), _) => Some(format!(
                        "{at}[{common}]: expected {w}, got nothing ({} items, not {})",
                        got.len(),
                        want.len()
                    )),
                    (None, Some(g)) => Some(format!(
                        "{at}[{common}]: expected nothing, got {g} ({} items, not {})",
                        got.len(),
                        want.len()
                    )),
                    (None, None) => None,
                })
        }
        _ if want == got => None,
        _ => Some(format!("{at}: expected {want}, got {got}")),
    }
}

/// The known seeds of `dir` and the expected answers beside them, each sorted:
/// the hidden files left out.
fn listed(dir: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut seeds = Vec::new();
    let mut expected = Vec::new();
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        let hidden = path
            .file_name()
            .is_none_or(|name| name.to_string_lossy().starts_with('.'));
        if hidden || path.is_dir() {
            continue;
        }
        if is_expected(&path) {
            expected.push(path);
        } else {
            seeds.push(path);
        }
    }
    seeds.sort();
    expected.sort();
    (seeds, expected)
}

/// The expected answer of the seed at `seed`.
fn expected_of(seed: &Path) -> PathBuf {
    let mut name = seed.file_name().unwrap_or_default().to_os_string();
    name.push(SUFFIX);
    seed.with_file_name(name)
}

/// Holds each known seed of `target` in `dir` to its expected answer (or, in
/// [`Mode::Update`], writes the answer it gives); the failures, each naming its
/// file. A folder that does not exist holds none.
///
/// # Panics
/// When a seed cannot be read, or an answer cannot be written.
#[must_use]
pub fn check(target: &str, dir: &Path, mode: Mode) -> Vec<String> {
    let (seeds, expected) = listed(dir);
    let mut failures = Vec::new();
    for orphan in expected
        .iter()
        .filter(|path| !seeds.iter().any(|seed| expected_of(seed) == **path))
    {
        failures.push(format!(
            "{}: an expected answer with no seed beside it: remove it, or add its seed",
            orphan.display()
        ));
    }
    let update = format!(
        "{UPDATE_VARIABLE}=1 cargo nextest run -p opentide-fuzz --test replay {target}_saved"
    );
    for seed in &seeds {
        let bytes =
            std::fs::read(seed).unwrap_or_else(|error| panic!("{}: {error}", seed.display()));
        let path = expected_of(seed);
        let read = match std::fs::read_to_string(&path) {
            Ok(text) => match serde_json::from_str::<Expected<Value>>(&text) {
                Ok(file) => Some(file),
                Err(error) => {
                    failures.push(format!("{}: {error}", path.display()));
                    continue;
                }
            },
            Err(_) => None,
        };
        let present = read.is_some();
        let file = read.unwrap_or_default();
        let offsets = Offsets {
            at: &file.at,
            complete: &file.complete,
        };
        let Some(got) = answer(target, &bytes, offsets) else {
            failures.push(format!(
                "{}: the {target} target gives no known answer (only the language targets do)",
                seed.display()
            ));
            continue;
        };
        let Ok(value) = serde_json::to_value(&got) else {
            failures.push(format!("{}: an answer that is no JSON", seed.display()));
            continue;
        };
        if present && file.answer == value {
            continue;
        }
        match mode {
            Mode::Update => {
                std::fs::write(&path, file_text(offsets, &got))
                    .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
                eprintln!("{target}: wrote {}", path.display());
            }
            Mode::Check if !present => failures.push(format!(
                "{}: no expected answer beside it ({}): write one with `{update}`, then read it",
                seed.display(),
                path.display()
            )),
            Mode::Check => failures.push(format!(
                "{}: the answer is not the one {} expects: {}. If the change means it, \
                 `{update}` writes the new one, for the review to read",
                seed.display(),
                path.display(),
                first_difference("answer", &file.answer, &value)
                    .unwrap_or_else(|| "they differ".to_owned()),
            )),
        }
    }
    failures
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn an_update_is_asked_by_the_variable_and_refused_under_ci() {
        assert_eq!(mode(None, None), Ok(Mode::Check));
        assert_eq!(mode(Some(""), None), Ok(Mode::Check));
        assert_eq!(mode(Some("0"), None), Ok(Mode::Check));
        assert_eq!(mode(Some("1"), None), Ok(Mode::Update));
        assert_eq!(mode(Some("yes"), Some("")), Ok(Mode::Update));
        // Under CI, an update is refused and a check goes on.
        let refused = mode(Some("1"), Some("true")).expect_err("refused under CI");
        assert!(refused.contains(UPDATE_VARIABLE), "{refused}");
        assert_eq!(mode(None, Some("true")), Ok(Mode::Check));
        assert_eq!(mode(Some("0"), Some("true")), Ok(Mode::Check));
    }

    #[test]
    fn an_expected_answer_is_named_for_its_seed() {
        assert!(is_expected(Path::new("/s/known/a.expected.json")));
        assert!(!is_expected(Path::new("/s/known/a.json")));
        assert!(!is_expected(Path::new("/s/known/a")));
        assert_eq!(
            expected_of(Path::new("/s/known/cidr")),
            Path::new("/s/known/cidr.expected.json")
        );
        assert!(folder("cql").ends_with("seeds/cql/known"));
    }

    #[test]
    fn the_first_difference_is_named_by_its_path() {
        let want = json!({"a": [1, {"b": "x"}], "c": 2});
        assert_eq!(first_difference("answer", &want, &want), None);
        assert_eq!(
            first_difference("answer", &want, &json!({"a": [1, {"b": "y"}], "c": 2})).as_deref(),
            Some(r#"answer.a[1].b: expected "x", got "y""#)
        );
        // The first key in order, not the last.
        assert_eq!(
            first_difference("answer", &want, &json!({"a": [2, {"b": "y"}], "c": 3})).as_deref(),
            Some("answer.a[0]: expected 1, got 2")
        );
        assert_eq!(
            first_difference("answer", &want, &json!({"a": [1], "c": 2})).as_deref(),
            Some(r#"answer.a[1]: expected {"b":"x"}, got nothing (1 items, not 2)"#)
        );
        assert_eq!(
            first_difference("answer", &json!([1]), &json!([1, 5, 6])).as_deref(),
            Some("answer[1]: expected nothing, got 5 (3 items, not 1)")
        );
        assert_eq!(
            first_difference("answer", &json!({"a": 1}), &json!({})).as_deref(),
            Some("answer.a: expected 1, got nothing")
        );
        assert_eq!(
            first_difference("answer", &json!({}), &json!({"z": 1})).as_deref(),
            Some("answer.z: expected nothing, got 1")
        );
        assert_eq!(
            first_difference("answer", &json!(1), &json!("1")).as_deref(),
            Some(r#"answer: expected 1, got "1""#)
        );
        assert_eq!(first_difference("x", &json!([]), &json!([])), None);
    }

    /// A folder of known seeds, for one test.
    fn folder_with(files: &[(&str, &str)]) -> tempfile::TempDir {
        let dir = tempfile::tempdir().expect("a scratch folder");
        for (name, text) in files {
            std::fs::write(dir.path().join(name), text).expect("a scratch file");
        }
        dir
    }

    const SEED: &str = "\0\0\0\0T | take 5";

    /// The answer a check of `seed` expects, at `at`.
    fn written(seed: &str, at: &[usize], complete: &[usize]) -> String {
        let offsets = Offsets { at, complete };
        file_text(
            offsets,
            &answer("kql", seed.as_bytes(), offsets).expect("kql answers"),
        )
    }

    #[test]
    fn a_seed_whose_answer_is_the_expected_one_passes() {
        let dir = folder_with(&[
            ("take", SEED),
            ("take.expected.json", &written(SEED, &[4], &[9])),
        ]);
        assert_eq!(check("kql", dir.path(), Mode::Check), Vec::<String>::new());
        assert_eq!(check("kql", dir.path(), Mode::Update), Vec::<String>::new());
        // A folder that is not there holds nothing.
        assert!(check("kql", &dir.path().join("none"), Mode::Check).is_empty());
    }

    #[test]
    fn a_changed_answer_fails_naming_the_first_difference() {
        let other = "\0\0\0\0T | take 6";
        // The answer of another text, under this seed's name.
        let dir = folder_with(&[
            ("take", SEED),
            ("take.expected.json", &written(other, &[], &[])),
        ]);
        let failures = check("kql", dir.path(), Mode::Check);
        assert_eq!(failures.len(), 1, "{failures:?}");
        assert!(
            failures[0].contains(r#"answer.text: expected "T | take 6", got "T | take 5""#),
            "{failures:?}"
        );
        assert!(failures[0].contains("take.expected.json"), "{failures:?}");
        assert!(failures[0].contains(UPDATE_VARIABLE), "{failures:?}");
        assert!(failures[0].contains("kql_saved"), "{failures:?}");
    }

    #[test]
    fn an_update_writes_the_answer_and_keeps_the_offsets() {
        let stale = "{\n  \"at\": [9],\n  \"complete\": [4]\n}\n";
        let dir = folder_with(&[("take", SEED), ("take.expected.json", stale)]);
        assert_eq!(check("kql", dir.path(), Mode::Check).len(), 1);
        assert_eq!(check("kql", dir.path(), Mode::Update), Vec::<String>::new());
        let text = std::fs::read_to_string(dir.path().join("take.expected.json")).expect("read");
        assert_eq!(text, written(SEED, &[9], &[4]));
        // The answer's fields in their order, the setting and the text first.
        assert!(
            text.starts_with(
                "{\n  \"at\": [\n    9\n  ],\n  \"complete\": [\n    4\n  ],\n  \"answer\": {\n    \"setting\": {"
            ),
            "{text}"
        );
        assert!(
            text.contains("\"text\": \"T | take 5\",\n    \"diagnostics\""),
            "{text}"
        );
        assert_eq!(check("kql", dir.path(), Mode::Check), Vec::<String>::new());
        // A seed with no expected answer gets one, with no offsets.
        std::fs::write(dir.path().join("where"), "\0\0\0\0T | where x").expect("write");
        let failures = check("kql", dir.path(), Mode::Check);
        assert_eq!(failures.len(), 1, "{failures:?}");
        assert!(failures[0].contains("no expected answer"), "{failures:?}");
        assert_eq!(check("kql", dir.path(), Mode::Update), Vec::<String>::new());
        let text = std::fs::read_to_string(dir.path().join("where.expected.json")).expect("read");
        assert_eq!(text, written("\0\0\0\0T | where x", &[], &[]));
    }

    #[test]
    fn an_expected_answer_with_no_seed_or_that_does_not_read_fails_in_both_modes() {
        let dir = folder_with(&[
            ("gone.expected.json", "{}"),
            ("bad", SEED),
            ("bad.expected.json", "{\"at\": \"x\"}"),
            ("odd", SEED),
            ("odd.expected.json", "{\"offsets\": []}"),
            (".hidden", "not a seed"),
        ]);
        for mode in [Mode::Check, Mode::Update] {
            let failures = check("kql", dir.path(), mode);
            assert_eq!(failures.len(), 3, "{mode:?}: {failures:?}");
            assert!(failures[0].contains("gone.expected.json"), "{failures:?}");
            assert!(failures[0].contains("no seed beside it"), "{failures:?}");
            assert!(failures[1].contains("bad.expected.json"), "{failures:?}");
            assert!(failures[2].contains("unknown field"), "{failures:?}");
        }
        // Nothing was written over them.
        let text = std::fs::read_to_string(dir.path().join("bad.expected.json")).expect("read");
        assert_eq!(text, "{\"at\": \"x\"}");
    }

    #[test]
    fn a_target_that_is_no_language_has_no_known_answer() {
        assert!(answer("tide", b"name: x", Offsets::default()).is_none());
        let dir = folder_with(&[("x", "name: x")]);
        for mode in [Mode::Check, Mode::Update] {
            let failures = check("tide", dir.path(), mode);
            assert_eq!(failures.len(), 1, "{failures:?}");
            assert!(
                failures[0].contains("gives no known answer"),
                "{failures:?}"
            );
        }
        assert!(!dir.path().join("x.expected.json").exists());
    }
}
