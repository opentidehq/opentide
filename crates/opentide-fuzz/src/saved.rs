//! The inputs kept for a target, and `known.toml`.
//!
//! A target's saved inputs are every file of
//!
//! - `crates/testdata/corpus/<target>/`, each without its first line (a
//!   metadata tag, `prod:…` after a comment marker, which in SPL opens a
//!   comment that never closes), and
//!   `crates/testdata/conformance/external/<target>/`: the language corpora,
//!   read where they are;
//! - `seeds/<target>/`, written by hand;
//! - `regressions/<target>/`, one for each bug the fuzzer found;
//! - `$OPENTIDE_FUZZ_CORPUS/<target>/` when that variable is set: a corpus
//!   the nightly (or a local run) grew, which git never holds. A folder a run
//!   of `cargo xtask fuzz run` wrote (`<target>/corpus`, `<target>/crashes`, ...)
//!   is read through its `corpus/` only: its crashes fail by design.
//!
//! An input `known.toml` lists is left out: it is expected to fail
//! ([`Known`]).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use serde::Deserialize;

use crate::targets::lower;

/// The variable that names a directory of corpora, one folder a target.
pub const CORPUS_VARIABLE: &str = "OPENTIDE_FUZZ_CORPUS";

/// The variable that limits a run to one target.
pub const TARGET_VARIABLE: &str = "OPENTIDE_FUZZ_TARGET";

/// This crate's folder.
pub fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The repository's `crates/testdata`.
fn testdata() -> PathBuf {
    crate_dir().join("../testdata")
}

/// One saved input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Input {
    /// The file it came from, which a failure names.
    pub path: PathBuf,
    /// What the target reads: the file's bytes, less a corpus seed's first
    /// line.
    pub bytes: Vec<u8>,
}

/// A directory of saved inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Directory {
    /// Where it is.
    pub path: PathBuf,
    /// Whether each file's first line is a metadata tag and not input
    /// (`crates/testdata/corpus/`).
    pub tagged: bool,
    /// Whether the files are text a Windows checkout may have converted to
    /// CRLF: read with `\n` line ends, as `parser_baseline.rs` reads them.
    pub text: bool,
    /// What is put in front of each file when it is read: the files shared
    /// with others (`crates/testdata`) are text, and a target that reads a
    /// setting or a language first needs it there.
    pub prefix: Vec<u8>,
}

/// The directories that can hold `target`'s inputs, whether they exist or
/// not, in the order they are read. `corpus` is `$OPENTIDE_FUZZ_CORPUS`.
pub fn directories(target: &str, corpus: Option<&Path>) -> Vec<Directory> {
    let testdata = testdata();
    let own = crate_dir();
    let shared = |path: &str, tagged: bool, prefix: &[u8]| Directory {
        path: testdata.join(path),
        tagged,
        text: true,
        prefix: prefix.to_vec(),
    };
    let kept = |path: PathBuf| Directory {
        path,
        tagged: false,
        text: false,
        prefix: Vec::new(),
    };
    // `lower` reads the corpora of every language, each behind its own.
    let mut directories: Vec<Directory> = if target == lower::NAME {
        lower::corpora()
            .into_iter()
            .filter_map(|(language, path, tagged)| {
                Some(shared(&path, tagged, &lower::prefix(language)?))
            })
            .collect()
    } else {
        let prefix = crate::targets::lang::corpus_prefix(target);
        vec![
            shared(&format!("corpus/{target}"), true, prefix),
            shared(&format!("conformance/external/{target}"), false, prefix),
        ]
    };
    directories.push(kept(own.join("seeds").join(target)));
    directories.push(kept(own.join("regressions").join(target)));
    if let Some(corpus) = corpus {
        let root = corpus.join(target);
        let grown = root.join("corpus");
        directories.push(kept(if grown.is_dir() { grown } else { root }));
    }
    directories
}

/// `bytes` without its first line (the line break included); nothing when it
/// has no line break. The metadata tag of a `corpus/` seed is that line.
pub fn without_first_line(bytes: &[u8]) -> &[u8] {
    match bytes.iter().position(|b| *b == b'\n') {
        Some(end) => bytes.get(end + 1..).unwrap_or_default(),
        None => &[],
    }
}

/// `bytes` with each `\r\n` a `\n`.
pub fn with_lf_line_ends(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut at = 0;
    while let Some(&byte) = bytes.get(at) {
        if byte == b'\r' && bytes.get(at + 1) == Some(&b'\n') {
            at += 1;
            continue;
        }
        out.push(byte);
        at += 1;
    }
    out
}

/// Every file below `dir`, in path order; none when `dir` does not exist.
/// A hidden file is not an input: `.gitattributes`, and the lock files LibAFL keeps beside a
/// corpus. Nor is a known seed's expected answer (`*.expected.json`, [`crate::expected`]).
pub fn files(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(folder) = pending.pop() {
        let Ok(entries) = std::fs::read_dir(&folder) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else if path
                .file_name()
                .is_some_and(|name| !name.to_string_lossy().starts_with('.'))
                && !crate::expected::is_expected(&path)
            {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// Every saved input of `target`, `known` ones left out, in a fixed order.
///
/// # Panics
/// On a file that cannot be read: a saved input that is not there is a
/// failure, not an input fewer.
pub fn inputs(target: &str, corpus: Option<&Path>, known: &[Known]) -> Vec<Input> {
    let skipped: BTreeSet<PathBuf> = known
        .iter()
        .filter(|entry| entry.target == target)
        .map(Known::path)
        .collect();
    let mut inputs = Vec::new();
    for directory in directories(target, corpus) {
        for path in files(&directory.path) {
            if skipped.contains(&path) {
                continue;
            }
            let bytes =
                std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            let bytes = if directory.text {
                with_lf_line_ends(&bytes)
            } else {
                bytes
            };
            let bytes = if directory.tagged {
                without_first_line(&bytes).to_vec()
            } else {
                bytes
            };
            let bytes = [&directory.prefix[..], &bytes].concat();
            inputs.push(Input { path, bytes });
        }
    }
    inputs
}

/// `$OPENTIDE_FUZZ_CORPUS`, when set and not empty.
///
/// # Panics
/// When it names a folder that does not exist: a typo must not replay nothing
/// and pass.
pub fn corpus_from_environment() -> Option<PathBuf> {
    let dir = std::env::var_os(CORPUS_VARIABLE)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)?;
    assert!(
        dir.is_dir(),
        "{CORPUS_VARIABLE}={} is not a folder",
        dir.display()
    );
    Some(dir)
}

/// Whether `name`'s replay runs: always, unless `$OPENTIDE_FUZZ_TARGET` names
/// another target.
pub fn selected(name: &str, limit: Option<&str>) -> bool {
    limit.is_none_or(|limit| limit.is_empty() || limit == name)
}

/// [`selected`] for the process's environment.
///
/// # Panics
/// When `$OPENTIDE_FUZZ_TARGET` names no target: a typo must not run nothing
/// and pass.
pub fn selected_by_environment(name: &str) -> bool {
    let limit = std::env::var(TARGET_VARIABLE).ok();
    if let Some(limit) = limit.as_deref().filter(|limit| !limit.is_empty()) {
        assert!(
            crate::find(limit).is_some(),
            "{TARGET_VARIABLE}={limit} names no target"
        );
    }
    selected(name, limit.as_deref())
}

#[cfg(test)]
thread_local! {
    /// The text [`known`] reads on this thread, for a test.
    static TEST_KNOWN: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// One input a target fails on and nobody has fixed: a row of `known.toml`.
///
/// The replay expects it to fail, and fails when it starts to pass. The fix
/// moves the input to `regressions/<target>/`, removes the row and adds a
/// unit test that names the fault.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Known {
    /// The target that fails.
    pub target: String,
    /// The input, as a path from this crate's folder
    /// (`known/kql/crash-3f2a`), or absolute.
    pub input: PathBuf,
    /// The issue that tracks the bug.
    pub issue: u64,
}

impl Known {
    /// The input's path.
    pub fn path(&self) -> PathBuf {
        crate_dir().join(&self.input)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct KnownFile {
    #[serde(default)]
    known: Vec<Known>,
    /// The `[[class]]` rows: `known::parse_classes` reads them.
    #[serde(default)]
    #[expect(dead_code, reason = "read by known::parse_classes")]
    class: Vec<serde::de::IgnoredAny>,
}

/// Reads the rows of a `known.toml`.
///
/// # Errors
/// The parse error, with the file's text in it.
pub fn parse_known(text: &str) -> Result<Vec<Known>, toml::de::Error> {
    toml::from_str::<KnownFile>(text).map(|file| file.known)
}

/// The rows of this crate's `known.toml`.
///
/// # Panics
/// When the file is missing or does not parse.
pub fn known() -> Vec<Known> {
    let path = crate_dir().join("known.toml");
    // A unit test gives its thread a file of its own: the real one may have no rows.
    #[cfg(test)]
    if let Some(text) = TEST_KNOWN.with_borrow(Clone::clone) {
        return parse_known(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    }
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
    parse_known(&text).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_line_goes_with_its_line_break() {
        assert_eq!(
            without_first_line(b"``` prod:x\nquery\nmore"),
            b"query\nmore"
        );
        assert_eq!(without_first_line(b"// prod:x\r\nquery"), b"query");
        assert_eq!(without_first_line(b"no line break"), b"");
        assert_eq!(without_first_line(b""), b"");
        assert_eq!(without_first_line(b"tag\n"), b"");
    }

    #[test]
    fn crlf_line_ends_become_lf() {
        assert_eq!(with_lf_line_ends(b"a\r\nb\r\n"), b"a\nb\n");
        assert_eq!(with_lf_line_ends(b"a\rb\r"), b"a\rb\r");
        assert_eq!(with_lf_line_ends(b""), b"");
    }

    #[test]
    fn a_target_is_limited_by_the_variable_only_when_it_names_another() {
        assert!(selected("kql", None));
        assert!(selected("kql", Some("")));
        assert!(selected("kql", Some("kql")));
        assert!(!selected("kql", Some("spl")));
    }

    #[test]
    fn known_rows_read_and_unknown_keys_are_refused() {
        assert_eq!(parse_known("").unwrap(), []);
        let rows = parse_known("[[known]]\ntarget = \"kql\"\ninput = \"known/kql/a\"\nissue = 7\n")
            .unwrap();
        assert_eq!(
            rows,
            [Known {
                target: "kql".into(),
                input: "known/kql/a".into(),
                issue: 7,
            }]
        );
        assert_eq!(rows[0].path(), crate_dir().join("known/kql/a"));
        assert!(
            parse_known("[[known]]\ntarget = \"kql\"\ninput = \"a\"\nissue = 1\nwhy = 2\n")
                .is_err()
        );
        assert!(parse_known("[[known]]\ntarget = \"kql\"\n").is_err());
        assert!(parse_known("known = 3\n").is_err());
    }

    #[test]
    fn the_directories_are_the_corpora_the_seeds_and_the_regressions() {
        let plain = directories("spl", None);
        let tagged: Vec<bool> = plain.iter().map(|d| d.tagged).collect();
        assert_eq!(tagged, [true, false, false, false]);
        let text: Vec<bool> = plain.iter().map(|d| d.text).collect();
        assert_eq!(text, [true, true, false, false]);
        assert!(plain[0].path.ends_with("testdata/corpus/spl"));
        assert!(plain[1].path.ends_with("testdata/conformance/external/spl"));
        assert!(plain[2].path.ends_with("seeds/spl"));
        assert!(plain[3].path.ends_with("regressions/spl"));
        let grown = directories("spl", Some(Path::new("/grown")));
        assert_eq!(grown.len(), 5);
        assert_eq!(grown[4].path, Path::new("/grown/spl"));
        assert!(!grown[4].tagged);
    }

    #[test]
    fn a_runs_folder_is_read_through_its_corpus_and_a_hidden_file_or_an_answer_is_no_input() {
        let dir = tempfile::tempdir().unwrap();
        let run = dir.path().join("kql");
        std::fs::create_dir_all(run.join("corpus")).unwrap();
        std::fs::create_dir_all(run.join("crashes")).unwrap();
        std::fs::write(run.join("corpus/entry"), "T | take 1").unwrap();
        std::fs::write(run.join("corpus/.entry"), "1").unwrap();
        std::fs::write(run.join("corpus/entry.expected.json"), "{}").unwrap();
        std::fs::write(run.join("crashes/boom"), "T | boom").unwrap();
        let grown = directories("kql", Some(dir.path()));
        assert_eq!(grown[4].path, run.join("corpus"));
        let names: Vec<_> = inputs("kql", Some(dir.path()), &[])
            .into_iter()
            .filter(|input| input.path.starts_with(dir.path()))
            .map(|input| input.path.file_name().unwrap().to_owned())
            .collect();
        assert_eq!(names, ["entry"]);
    }

    #[test]
    fn a_known_input_is_left_out_of_the_saved_ones() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::create_dir(dir.path().join("kql")).unwrap();
        std::fs::write(dir.path().join("kql/kept"), "T | take 1").unwrap();
        std::fs::write(dir.path().join("kql/known"), "T | take 2").unwrap();
        std::fs::write(dir.path().join("kql/.gitattributes"), "* -text").unwrap();
        let known = vec![Known {
            target: "kql".into(),
            input: dir.path().join("kql/known"),
            issue: 1,
        }];
        let with = inputs("kql", Some(dir.path()), &[]);
        let without = inputs("kql", Some(dir.path()), &known);
        let grown = |inputs: &[Input]| {
            inputs
                .iter()
                .filter(|input| input.path.starts_with(dir.path()))
                .map(|input| input.bytes.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            grown(&with),
            [b"T | take 1".to_vec(), b"T | take 2".to_vec()]
        );
        assert_eq!(grown(&without), [b"T | take 1".to_vec()]);
        // A row of another target leaves nothing out.
        let other = vec![Known {
            target: "spl".into(),
            ..known[0].clone()
        }];
        assert_eq!(inputs("kql", Some(dir.path()), &other), with);
    }

    #[test]
    fn a_missing_directory_holds_nothing() {
        assert!(files(Path::new("/no/such/directory")).is_empty());
    }

    #[test]
    fn crate_dir_is_this_crates_folder() {
        let dir = crate_dir();
        assert!(dir.join("Cargo.toml").is_file(), "{}", dir.display());
        assert!(dir.join("known.toml").is_file());
        assert!(dir.ends_with("opentide-fuzz"), "{}", dir.display());
    }

    /// What the probe prints for the variable the child process is given.
    const PROBE: &str = "OPENTIDE_FUZZ_SAVED_PROBE";

    /// Not a test of its own: the child process of [`in_a_child`] runs it, with the environment
    /// the test under study asks for (a test cannot set a variable in its own process), and
    /// prints what the function under study made of it. Run alone it does nothing.
    #[test]
    fn environment_probe() {
        let Some(what) = std::env::var_os(PROBE) else {
            return;
        };
        match what.to_str() {
            Some("corpus") => println!("PROBE: {:?}", corpus_from_environment()),
            Some(name) => println!("PROBE: {}", selected_by_environment(name)),
            None => unreachable!("the probe is named in text"),
        }
    }

    /// What `environment_probe` prints (or `Err` with its output when it fails), for `probe`
    /// and the extra variables.
    fn in_a_child(probe: &str, vars: &[(&str, &str)]) -> Result<String, String> {
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args(["--exact", "saved::tests::environment_probe", "--nocapture"])
            .env_remove(CORPUS_VARIABLE)
            .env_remove(TARGET_VARIABLE)
            .env(PROBE, probe);
        for (name, value) in vars {
            command.env(name, value);
        }
        let output = command.output().unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if !output.status.success() {
            return Err(text);
        }
        text.lines()
            .find_map(|line| line.strip_prefix("PROBE: "))
            .map(str::to_owned)
            .ok_or(text)
    }

    #[test]
    fn the_corpus_is_the_folder_the_variable_names() {
        let dir = tempfile::tempdir().unwrap();
        let named = dir.path().to_str().unwrap();
        assert_eq!(in_a_child("corpus", &[]).unwrap(), "None");
        // An empty value is no value.
        assert_eq!(
            in_a_child("corpus", &[(CORPUS_VARIABLE, "")]).unwrap(),
            "None"
        );
        assert_eq!(
            in_a_child("corpus", &[(CORPUS_VARIABLE, named)]).unwrap(),
            format!("Some({:?})", dir.path())
        );
        let missing = dir.path().join("no-such-folder");
        let error = in_a_child("corpus", &[(CORPUS_VARIABLE, missing.to_str().unwrap())])
            .expect_err("a typo must not replay nothing and pass");
        assert!(error.contains("is not a folder"), "{error}");
    }

    #[test]
    fn the_variable_limits_a_replay_to_the_target_it_names() {
        assert_eq!(in_a_child("kql", &[]).unwrap(), "true");
        assert_eq!(in_a_child("spl", &[(TARGET_VARIABLE, "")]).unwrap(), "true");
        assert_eq!(
            in_a_child("kql", &[(TARGET_VARIABLE, "kql")]).unwrap(),
            "true"
        );
        assert_eq!(
            in_a_child("spl", &[(TARGET_VARIABLE, "kql")]).unwrap(),
            "false"
        );
        let error = in_a_child("kql", &[(TARGET_VARIABLE, "no-such-target")])
            .expect_err("a typo must not run nothing and pass");
        assert!(error.contains("names no target"), "{error}");
    }

    #[test]
    fn the_rows_of_known_toml_are_read_through_known() {
        TEST_KNOWN.with_borrow_mut(|slot| {
            *slot = Some(
                "[[known]]\ntarget = \"kql\"\ninput = \"known/kql/a\"\nissue = 7\n".to_owned(),
            );
        });
        let rows = known();
        TEST_KNOWN.with_borrow_mut(|slot| *slot = None);
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0].target, "kql");
        assert_eq!(rows[0].issue, 7);
        // Without a file of its own the thread reads the crate's: no rows today.
        assert_eq!(
            known(),
            parse_known(&std::fs::read_to_string(crate_dir().join("known.toml")).unwrap()).unwrap()
        );
    }
}
