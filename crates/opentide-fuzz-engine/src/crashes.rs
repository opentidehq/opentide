//! The crashes a run keeps: one input per signature (#2762).
//!
//! A worker saves an input to its own `crashes/` and ends. [`collect`] moves what is there
//! into the run's `<out>/crashes/` and empties the worker's folder, so that LibAFL never saves
//! a second copy under a new name (`<name>-2`): an input the restarted worker finds again is a
//! file it saves once more, and `collect` sees the name is kept already. Beside each input is
//! its `<name>.json` ([`Failure`]); inputs with one signature are one crash, and the
//! smallest is the one kept.

use crate::guard::{self, Failure, Kind};
use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The inputs of `dir` (files, without the sidecars and the hidden files LibAFL keeps).
///
/// # Errors
/// When `dir` exists and cannot be read.
pub fn inputs(dir: &Path) -> Result<Vec<PathBuf>> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir).with_context(|| dir.display().to_string())? {
        let path = entry?.path();
        let name = path
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or_default()
            .to_string();
        if !path.is_file() || name.starts_with('.') || is_sidecar(&path) {
            continue;
        }
        files.push(path);
    }
    files.sort();
    Ok(files)
}

/// Whether `path` is an input's signature: `<name>.json` with `<name>` next to it, or one that
/// names `<name>` as its input. The second has lost its input: the disk refused it.
#[must_use]
pub fn is_sidecar(path: &Path) -> bool {
    path.extension()
        .is_some_and(|extension| extension == "json")
        && (path.with_extension("").is_file()
            || guard::read(path).is_some_and(|failure| {
                path.file_stem()
                    .is_some_and(|stem| stem == failure.input.as_str())
            }))
}

/// What [`collect`] did.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Collected {
    /// Inputs seen in the worker's folder.
    pub seen: usize,
    /// Signatures kept that were not there before.
    pub new_signatures: Vec<String>,
}

/// The signature of the input at `path` when the worker saved no sidecar (a stack overflow, a
/// signal): `probe` runs it again.
fn signature_of(
    path: &Path,
    bytes: &[u8],
    target: &str,
    probe: &dyn Fn(&Path) -> Option<Failure>,
) -> Failure {
    let name = guard::name_of(bytes);
    let beside = path.with_file_name(format!("{name}.json"));
    guard::read(&beside)
        .or_else(|| guard::sidecar_of(path).and_then(|sidecar| guard::read(&sidecar)))
        .or_else(|| probe(path))
        .unwrap_or_else(|| {
            Failure::new(
                Kind::Crash,
                "the process ended with no signature",
                None,
                None,
                target,
                bytes,
            )
        })
}

/// The kept signatures of `dir`: signature key to (input path, size).
fn kept(dir: &Path) -> Result<BTreeMap<String, (PathBuf, usize)>> {
    let mut map = BTreeMap::new();
    for input in inputs(dir)? {
        if let Some(signature) = guard::sidecar_of(&input).and_then(|path| guard::read(&path)) {
            let size = usize::try_from(std::fs::metadata(&input)?.len()).unwrap_or(usize::MAX);
            map.insert(signature.signature, (input, size));
        }
    }
    Ok(map)
}

/// Moves the worker's crashes in `from` into `to`, one per signature (the smallest), and
/// empties `from`.
///
/// # Errors
/// When a folder cannot be read or written.
pub fn collect(
    from: &Path,
    to: &Path,
    target: &str,
    probe: &dyn Fn(&Path) -> Option<Failure>,
) -> Result<Collected> {
    let found = inputs(from)?;
    let mut outcome = Collected {
        seen: found.len(),
        ..Collected::default()
    };
    if found.is_empty() {
        empty(from);
        return Ok(outcome);
    }
    std::fs::create_dir_all(to).with_context(|| to.display().to_string())?;
    let mut have = kept(to)?;
    for path in found {
        let bytes = std::fs::read(&path).with_context(|| path.display().to_string())?;
        let signature = signature_of(&path, &bytes, target, probe);
        let replaces = match have.get(&signature.signature) {
            Some((_, size)) => bytes.len() < *size,
            None => true,
        };
        if !replaces {
            continue;
        }
        if let Some((old, _)) = have.get(&signature.signature) {
            let _ = std::fs::remove_file(old);
            let _ = std::fs::remove_file(old.with_extension("json"));
        } else {
            outcome.new_signatures.push(signature.signature.clone());
        }
        let name = signature.input.clone();
        let kept_path = to.join(&name);
        std::fs::write(&kept_path, &bytes).with_context(|| kept_path.display().to_string())?;
        std::fs::write(
            to.join(format!("{name}.json")),
            serde_json::to_string(&signature)?,
        )?;
        have.insert(signature.signature, (kept_path, bytes.len()));
    }
    empty(from);
    Ok(outcome)
}

/// Removes the files of `dir`, if there is one.
fn empty(dir: &Path) {
    for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if entry.path().is_file() {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn save(dir: &Path, bytes: &[u8], signature: Option<&str>) -> PathBuf {
        std::fs::create_dir_all(dir).expect("make the folder");
        let name = guard::name_of(bytes);
        let path = dir.join(&name);
        std::fs::write(&path, bytes).expect("write the input");
        if let Some(key) = signature {
            let mut sidecar = Failure::new(Kind::Panic, "boom", Some(key), None, "t", bytes);
            sidecar.signature = key.to_string();
            std::fs::write(
                dir.join(format!("{name}.json")),
                serde_json::to_string(&sidecar).expect("serialises"),
            )
            .expect("write the sidecar");
        }
        path
    }

    fn never(_: &Path) -> Option<Failure> {
        None
    }

    /// #4347: the signature of a run past the memory cap was half written when the process was
    /// killed, and the empty file it left was kept as a second crash.
    #[test]
    fn what_a_killed_worker_left_of_a_signature_is_no_crash() {
        let out = tempfile::tempdir().expect("a temporary directory");
        let (from, to) = (out.path().join("worker"), out.path().join("kept"));
        let lone = save(&from, b"lost", Some("s"));
        std::fs::remove_file(&lone).expect("the input that was never saved");
        std::fs::write(guard::partial_of(&from.join("abc.json")), b"").expect("a cut-off write");
        assert_eq!(inputs(&from).expect("reads"), Vec::<PathBuf>::new());
        let outcome = collect(&from, &to, "t", &never).expect("collects");
        assert_eq!(outcome, Collected::default());
        let left = std::fs::read_dir(&from).expect("the folder").count();
        assert_eq!(left, 0, "the worker's folder is emptied of them");
        // A crash saved whole is still kept.
        save(&from, b"whole", Some("s"));
        let outcome = collect(&from, &to, "t", &never).expect("collects");
        assert_eq!(outcome.seen, 1);
        assert_eq!(inputs(&to).expect("reads").len(), 1);
    }

    #[test]
    fn inputs_leave_out_sidecars_and_hidden_files() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let a = save(dir.path(), b"aaa", Some("s"));
        std::fs::write(dir.path().join(".hidden"), b"x").expect("write");
        std::fs::write(dir.path().join("notes.json"), b"{}").expect("a json input of its own");
        std::fs::create_dir(dir.path().join("sub")).expect("a folder");
        let mut names: Vec<_> = inputs(dir.path())
            .expect("reads")
            .iter()
            .filter_map(|p| p.file_name()?.to_str().map(str::to_string))
            .collect();
        names.sort();
        let mut want = vec![
            "notes.json".to_string(),
            a.file_name().expect("name").to_string_lossy().into_owned(),
        ];
        want.sort();
        assert_eq!(names, want);
        assert!(
            inputs(&dir.path().join("absent"))
                .expect("absent is empty")
                .is_empty()
        );
    }

    #[test]
    fn one_input_is_kept_for_a_signature_and_it_is_the_smallest() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (from, to) = (dir.path().join("from"), dir.path().join("to"));
        save(&from, b"a long input that panics", Some("sig-1"));
        save(&from, b"short", Some("sig-1"));
        save(&from, b"another bug", Some("sig-2"));
        let first = collect(&from, &to, "t", &never).expect("collects");
        assert_eq!(first.seen, 3);
        assert_eq!(first.new_signatures.len(), 2);
        assert_eq!(inputs(&to).expect("reads").len(), 2, "one per signature");
        assert!(to.join(guard::name_of(b"short")).is_file());
        assert!(
            !to.join(guard::name_of(b"a long input that panics"))
                .exists()
        );
        assert!(
            inputs(&from).expect("reads").is_empty(),
            "the worker's folder is emptied"
        );

        // The same input found again, and a bigger one with a kept signature, add nothing.
        save(&from, b"short", Some("sig-1"));
        save(&from, b"a bigger input than the kept one", Some("sig-1"));
        let again = collect(&from, &to, "t", &never).expect("collects");
        assert!(again.new_signatures.is_empty());
        assert_eq!(inputs(&to).expect("reads").len(), 2);

        // A smaller one replaces it, with its sidecar.
        save(&from, b"s", Some("sig-1"));
        collect(&from, &to, "t", &never).expect("collects");
        assert!(to.join(guard::name_of(b"s")).is_file());
        assert!(to.join(format!("{}.json", guard::name_of(b"s"))).is_file());
        assert!(!to.join(guard::name_of(b"short")).exists());
        assert!(
            !to.join(format!("{}.json", guard::name_of(b"short")))
                .exists()
        );
        assert_eq!(inputs(&to).expect("reads").len(), 2);
    }

    #[test]
    fn an_input_with_no_sidecar_is_probed_and_then_has_one() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (from, to) = (dir.path().join("from"), dir.path().join("to"));
        let input = save(&from, b"overflow", None);
        let probe = |path: &Path| {
            let bytes = std::fs::read(path).ok()?;
            Some(Failure::new(
                Kind::Crash,
                "stack overflow",
                None,
                None,
                "t",
                &bytes,
            ))
        };
        let outcome = collect(&from, &to, "t", &probe).expect("collects");
        assert_eq!(outcome.new_signatures, ["crash: stack overflow"]);
        let kept = to.join(input.file_name().expect("name"));
        assert!(guard::sidecar_of(&kept).is_some());
        // A probe that finds nothing still keeps the input, under a signature of its own.
        let other = save(&from, b"vanishes", None);
        let outcome = collect(&from, &to, "t", &never).expect("collects");
        assert_eq!(
            outcome.new_signatures,
            ["crash: the process ended with no signature"]
        );
        assert!(!other.exists());
    }

    #[test]
    fn an_input_as_big_as_the_kept_one_does_not_replace_it() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (first, second, kept) = (
            dir.path().join("first"),
            dir.path().join("second"),
            dir.path().join("kept"),
        );
        save(&first, b"aaaa", Some("sig"));
        let one = collect(&first, &kept, "t", &never).expect("the first collect");
        assert_eq!(one.new_signatures, ["sig"]);
        save(&second, b"bbbb", Some("sig"));
        let two = collect(&second, &kept, "t", &never).expect("the second collect");
        assert!(two.new_signatures.is_empty());
        let names: Vec<_> = inputs(&kept).expect("the kept inputs");
        assert_eq!(names, [kept.join(guard::name_of(b"aaaa"))]);
        // A smaller one does replace it.
        save(&second, b"cc", Some("sig"));
        collect(&second, &kept, "t", &never).expect("the third collect");
        assert_eq!(
            inputs(&kept).expect("the kept inputs"),
            [kept.join(guard::name_of(b"cc"))]
        );
    }
}
