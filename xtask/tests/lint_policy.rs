//! The workspace's lint policy (root `Cargo.toml`, `[workspace.lints]`) holds
//! for every member.
//!
//! `unsafe_code = "forbid"` cannot be relaxed inside a crate, so a crate that
//! needs `unsafe` cannot inherit the table: it copies it with
//! `unsafe_code = "deny"` and allows `unsafe` at each site with a reason.
//! These tests keep that list of crates explicit, and each copy equal to the
//! table in everything else, so that leaving `forbid` never also drops a lint.
//!
//! `opentide-spec` is on the list without writing `unsafe`: Verus's
//! `assume_specification` is an `unsafe fn` in a proof run, and its one module
//! allows the lint for that run alone (ADR 0021; `cargo xtask verify-scope`
//! holds every `allow` to it).

use std::collections::BTreeSet;
use std::error::Error;
use std::path::{Path, PathBuf};
use toml::{Table, Value};
use xtask_verus::unsafe_gate;

#[path = "../../crates/testdata/gate.rs"]
mod gate;

/// The members that copy the lint table with `unsafe_code = "deny"`, and why. Keep it minimal:
/// FFI, the symbols a binding must export, and the one module of Verus specifications.
const UNSAFE_CRATES: &[(&str, &str)] = &[
    (
        "bindings/node",
        "napi-derive's registration: each #[napi] item expands to a `ctor` static \
         constructor carrying #[allow(unsafe_code)], which forbid refuses; no unsafe of its own",
    ),
    (
        "crates/opentide-fuzz-engine",
        "the SanitizerCoverage hooks (ADR 0020): `#[unsafe(no_mangle)]` symbols that LLVM's \
         instrumentation calls, and the raw counter and comparison tables they are handed",
    ),
    (
        "crates/opentide-spec",
        "Verus's `assume_specification` (ADR 0021): a proof run expands each to an `unsafe fn`, \
         which only `std_specs.rs` allows, under `cfg(verus_keep_ghost)`; no unsafe of its own",
    ),
];

type TestResult = Result<(), Box<dyn Error>>;

fn read_manifest(relative: &str) -> Result<Table, Box<dyn Error>> {
    let path = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/..")).join(relative);
    let text =
        std::fs::read_to_string(&path).map_err(|err| format!("{}: {err}", path.display()))?;
    Ok(text.parse::<Table>()?)
}

fn workspace() -> Result<Table, Box<dyn Error>> {
    match read_manifest("Cargo.toml")?.remove("workspace") {
        Some(Value::Table(workspace)) => Ok(workspace),
        _ => Err("the root Cargo.toml has no [workspace]".into()),
    }
}

fn members(workspace: &Table) -> Vec<String> {
    workspace
        .get("members")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .map(str::to_string)
        .collect()
}

/// The workspace's lint table with `unsafe_code` set to `level`.
fn workspace_lints_with_unsafe(workspace: &Table, level: &str) -> Result<Table, Box<dyn Error>> {
    let mut lints = workspace
        .get("lints")
        .and_then(Value::as_table)
        .cloned()
        .ok_or("the root Cargo.toml has no [workspace.lints]")?;
    let rust = lints
        .get_mut("rust")
        .and_then(Value::as_table_mut)
        .ok_or("[workspace.lints] has no rust table")?;
    rust.insert("unsafe_code".into(), Value::String(level.into()));
    Ok(lints)
}

#[test]
fn the_workspace_forbids_unsafe_code() -> TestResult {
    let workspace = workspace()?;
    let rust = workspace
        .get("lints")
        .and_then(|lints| lints.get("rust"))
        .ok_or("no [workspace.lints.rust]")?;
    assert_eq!(
        rust.get("unsafe_code"),
        Some(&Value::String("forbid".into()))
    );
    Ok(())
}

#[test]
fn every_unsafe_block_is_documented_and_does_one_thing() -> TestResult {
    // The policy docs/internal/unsafe.md states: a `// SAFETY:` comment on
    // each block, one unsafe operation per block.
    let workspace = workspace()?;
    let clippy = workspace
        .get("lints")
        .and_then(|lints| lints.get("clippy"))
        .ok_or("no [workspace.lints.clippy]")?;
    for lint in [
        "undocumented_unsafe_blocks",
        "multiple_unsafe_ops_per_block",
    ] {
        assert_eq!(
            clippy.get(lint),
            Some(&Value::String("deny".into())),
            "clippy::{lint} must be denied"
        );
    }
    Ok(())
}

#[test]
fn every_member_inherits_the_workspace_lints_unless_it_needs_unsafe() -> TestResult {
    let workspace = workspace()?;
    let members = members(&workspace);
    assert!(members.len() > 10, "{members:?}");
    for member in &members {
        let manifest = read_manifest(&format!("{member}/Cargo.toml"))?;
        let lints = manifest.get("lints");
        if UNSAFE_CRATES.iter().any(|(name, _)| name == member) {
            assert!(
                lints.and_then(|lints| lints.get("workspace")).is_none(),
                "{member} needs unsafe: it copies the lints instead of inheriting forbid"
            );
        } else {
            let mut inherit = Table::new();
            inherit.insert("workspace".into(), Value::Boolean(true));
            assert_eq!(
                lints,
                Some(&Value::Table(inherit)),
                "{member}: `[lints] workspace = true`, and nothing else. A crate that needs \
                 unsafe joins UNSAFE_CRATES here, with its reason"
            );
        }
    }
    Ok(())
}

#[test]
fn each_unsafe_crate_copies_the_workspace_lints_with_unsafe_denied() -> TestResult {
    let workspace = workspace()?;
    let expected = workspace_lints_with_unsafe(&workspace, "deny")?;
    let members = members(&workspace);
    for (member, why) in UNSAFE_CRATES {
        assert!(
            members.iter().any(|m| m == member),
            "{member} is not a member"
        );
        let manifest = read_manifest(&format!("{member}/Cargo.toml"))?;
        assert_eq!(
            manifest.get("lints"),
            Some(&Value::Table(expected.clone())),
            "{member} ({why}): its [lints] must be the workspace's with unsafe_code = \"deny\""
        );
    }
    Ok(())
}

/// `verify-scope`'s gate lets the packages it names write `unsafe`; these are the crates here
/// that copy the table for it, but the specifications' own (which writes none).
#[test]
fn the_unsafe_gate_names_the_crates_that_write_unsafe() -> TestResult {
    let mut copies = BTreeSet::new();
    for (member, _) in UNSAFE_CRATES {
        let manifest = read_manifest(&format!("{member}/Cargo.toml"))?;
        let name = manifest
            .get("package")
            .and_then(|package| package.get("name"))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{member} has no package name"))?
            .to_owned();
        copies.insert(name);
    }
    assert!(
        copies.remove(unsafe_gate::SPECS_PACKAGE),
        "{} copies the table (ADR 0021) and is in UNSAFE_CRATES",
        unsafe_gate::SPECS_PACKAGE
    );
    let writers: BTreeSet<String> = unsafe_gate::UNSAFE_PACKAGES
        .iter()
        .map(|name| (*name).to_owned())
        .collect();
    assert_eq!(
        copies, writers,
        "UNSAFE_CRATES (here) and UNSAFE_PACKAGES (xtask/verus/src/unsafe_gate.rs) disagree"
    );
    Ok(())
}

/// The words a `too_many_lines` suppression's reason uses to defer the split
/// ("split when next touched", "split when next reread", ...), matched without
/// regard to case: the workspace's long functions were kept whole with such a
/// reason when the lint was enforced, and it says nothing about the function
/// (#1959).
const DEFERRED: &str = "split when next";

/// Every `.rs` file under `dir`, but in build outputs and hidden directories.
fn rust_files(dir: &std::path::Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            if !name.starts_with('.') && name != "target" && name != "node_modules" {
                rust_files(&path, out)?;
            }
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// `path function` for each suppression whose reason defers the split.
fn deferred_sites(root: &std::path::Path) -> Result<Vec<String>, Box<dyn Error>> {
    let mut files = Vec::new();
    for top in ["bindings", "crates", "xtask"] {
        rust_files(&root.join(top), &mut files)?;
    }
    let mut sites = Vec::new();
    for file in files {
        let relative = file
            .strip_prefix(root)?
            .to_string_lossy()
            .replace('\\', "/");
        if relative == "xtask/tests/lint_policy.rs" {
            continue;
        }
        sites.extend(deferred_in(&relative, &std::fs::read_to_string(&file)?)?);
    }
    sites.sort();
    Ok(sites)
}

/// `path function` for each deferred reason in one file's `text`. The function
/// is the first `fn` after the reason, outside comments; for an inner
/// attribute (`#![expect(...)]`) that is the first `fn` of the module, a key
/// that is as stable as an outer attribute's. A string broken with a `\`
/// continuation is joined first, so the reason is matched whole.
fn deferred_in(relative: &str, text: &str) -> Result<Vec<String>, Box<dyn Error>> {
    let function = regex::Regex::new(r"\bfn\s+([A-Za-z_][A-Za-z0-9_]*)")?;
    let continuation = regex::Regex::new(r"\\\r?\n[ \t]*")?;
    let deferred = regex::Regex::new(&format!("(?i){}", regex::escape(DEFERRED)))?;
    let joined = continuation.replace_all(text, "");
    let lines: Vec<&str> = joined.lines().collect();
    let mut sites = Vec::new();
    for (at, line) in lines.iter().enumerate() {
        if !deferred.is_match(line) {
            continue;
        }
        let name = lines[at..]
            .iter()
            .filter(|line| !line.trim_start().starts_with("//"))
            .find_map(|line| function.captures(line))
            .map_or("?", |found| found.get(1).map_or("?", |m| m.as_str()));
        sites.push(format!("{relative} {name}"));
    }
    Ok(sites)
}

#[test]
fn every_wording_of_the_deferral_is_found() -> TestResult {
    let planted = [
        (
            "#[expect(clippy::too_many_lines, reason = \"kept whole; split when next reread\")]\n\
             pub fn reread() {}\n",
            "reread",
        ),
        (
            "#[allow(clippy::too_many_lines, reason = \"Split When Next touched\")]\nfn upper() {}\n",
            "upper",
        ),
        (
            "#[expect(\n    clippy::too_many_lines,\n    reason = \"kept whole; split when next \\\n        touched\"\n)]\nfn continued() {}\n",
            "continued",
        ),
    ];
    for (text, name) in planted {
        assert_eq!(
            deferred_in("crates/x/src/lib.rs", text)?,
            vec![format!("crates/x/src/lib.rs {name}")],
            "{text}"
        );
    }
    assert!(
        deferred_in(
            "crates/x/src/lib.rs",
            "#[expect(clippy::too_many_lines, reason = \"one table\")]\nfn table() {}\n"
        )?
        .is_empty()
    );
    Ok(())
}

#[test]
fn no_too_many_lines_suppression_defers_its_split() -> TestResult {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    let found = deferred_sites(&root)?;
    assert!(
        found.is_empty(),
        "a `too_many_lines` suppression whose reason says \"{DEFERRED}\": split the \
         function, or give the reason it is long (#1959):\n{}",
        found.join("\n")
    );
    Ok(())
}

/// A test never passes while checking nothing: it reports a missing input
/// through `crates/testdata/gate.rs`, and walks a corpus through
/// `crates/testdata/corpus_files.rs`, which panics on an empty one. An unset variable
/// is `tests/test_ci/test_rust_env_skips.py`'s.
#[test]
fn no_rust_test_returns_early_on_its_own() -> TestResult {
    let root = repo();
    let mut bad = Vec::new();
    for path in rust_tests(&root)? {
        let text = std::fs::read_to_string(&path)?;
        for found in silent_returns(&text) {
            bad.push(format!("{}:{found}", path.strip_prefix(&root)?.display()));
        }
    }
    assert!(
        bad.is_empty(),
        "return early without `gate`:\n{}",
        bad.join("\n")
    );
    Ok(())
}

/// The lines of *text* that leave a test (or its corpus walk) without saying so
/// through the gate.
fn silent_returns(text: &str) -> Vec<String> {
    let lines: Vec<&str> = text.lines().map(str::trim).collect();
    let mut bad = Vec::new();
    for (at, line) in lines.iter().enumerate() {
        let next = lines.get(at + 1).copied().unwrap_or("");
        let after = lines.get(at + 2).copied().unwrap_or("");
        let opens = line.starts_with("let ") && line.ends_with("else {");
        let absent =
            opens && line.contains("read_dir") && (next == "return;" || after == "return;");
        let says = (line.starts_with("println!(") || line.starts_with("eprintln!("))
            && line.contains("skipped:")
            && next == "return;";
        if absent || says {
            bad.push(format!("{}: {line}", at + 1));
        }
    }
    bad
}

#[test]
fn the_silent_return_check_finds_both_shapes() {
    let walk = "let Ok(entries) = std::fs::read_dir(dir) else {\n    return;\n};\n";
    let says = "eprintln!(\"skipped: no strace\");\nreturn;\n";
    for planted in [walk, says] {
        assert_eq!(silent_returns(planted).len(), 1, "{planted}");
    }
    assert!(silent_returns("if !skip::run(have, &[], \"x\") {\n    return;\n}\n").is_empty());
}

/// Every `.rs` under a `tests/` folder of a crate or binding, and the one
/// source file whose own tests use the gate.
fn rust_tests(root: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut pending = vec![
        root.join("crates"),
        root.join("bindings"),
        root.join("xtask/tests"),
    ];
    let mut found = vec![root.join("crates/opentide-cli/src/commands/deploy_promote.rs")];
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "rs")
                && path
                    .strip_prefix(root)?
                    .components()
                    .any(|c| c.as_os_str() == "tests")
            {
                found.push(path);
            }
        }
    }
    assert!(found.len() > 200, "{} test files", found.len());
    Ok(found)
}

fn repo() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

/// A job the gate names exists: a renamed job would turn a failure into a skip.
#[test]
fn every_job_the_gate_names_exists() -> TestResult {
    let root = repo();
    let mut jobs = BTreeSet::new();
    for entry in std::fs::read_dir(root.join(".github/workflows"))? {
        let path = entry?.path();
        let file = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_owned();
        for line in std::fs::read_to_string(&path)?.lines() {
            if let Some(job) = line.strip_prefix("  ").and_then(|l| l.strip_suffix(':')) {
                jobs.insert(format!("{file}:{job}"));
            }
        }
    }
    let mut named = 0;
    for path in rust_tests(&root)? {
        let text = std::fs::read_to_string(&path)?;
        for job in text.split('"') {
            let workflow = job.split_once(".yml:").map(|(name, _)| name);
            if workflow.is_some_and(|w| {
                !w.is_empty() && w.bytes().all(|b| b.is_ascii_lowercase() || b == b'-')
            }) {
                named += 1;
                assert!(jobs.contains(job), "{}: no job {job}", path.display());
            }
        }
    }
    assert!(named > 0, "no test names a job");
    Ok(())
}

#[test]
fn the_gate_runs_fails_in_its_job_and_skips_elsewhere() {
    let jobs = &["ci.yml:rust-tests"];
    assert_eq!(
        gate::verdict(true, Some("rust-tests"), jobs),
        gate::Verdict::Run
    );
    assert_eq!(
        gate::verdict(false, Some("rust-tests"), jobs),
        gate::Verdict::Fail
    );
    assert_eq!(
        gate::verdict(false, Some("python"), jobs),
        gate::Verdict::Skip
    );
    assert_eq!(gate::verdict(false, None, jobs), gate::Verdict::Skip);
    assert_eq!(
        gate::verdict(false, Some("rust-tests"), &[]),
        gate::Verdict::Skip
    );
}

/// Every recorded cassette is replayed by some test: its `<platform>/<name>` is
/// written in a test or in the snapshot cases, or a test reads its platform's
/// folder and names it.
#[test]
fn every_cassette_is_read_by_a_test() -> TestResult {
    let root = repo();
    let mut sources = vec![std::fs::read_to_string(
        root.join("tests/golden/cases.toml"),
    )?];
    for path in rust_tests(&root)? {
        sources.push(std::fs::read_to_string(path)?);
    }
    for dir in ["tests", "tests/test_sdk", "tests/test_docs"] {
        for entry in std::fs::read_dir(root.join(dir))? {
            let path = entry?.path();
            if path.extension().is_some_and(|e| e == "py") {
                sources.push(std::fs::read_to_string(path)?);
            }
        }
    }
    let mut unread = Vec::new();
    let mut seen = 0;
    for folder in std::fs::read_dir(root.join("tests/cassettes"))? {
        let folder = folder?.path();
        if !folder.is_dir() {
            continue;
        }
        let name = folder
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_owned();
        for file in std::fs::read_dir(&folder)? {
            let file = file?.path();
            if file.extension().is_none_or(|e| e != "json") {
                continue;
            }
            seen += 1;
            let stem = file
                .file_stem()
                .and_then(|n| n.to_str())
                .unwrap_or_default();
            let scenario = format!("{name}/{stem}");
            let read = sources.iter().any(|text| {
                text.contains(&format!("\"{scenario}\""))
                    || text.contains(&format!("cassettes/{scenario}.json"))
                    || (text.contains(&format!("cassettes/{name}"))
                        && text.contains(&format!("\"{stem}\"")))
            });
            if !read {
                unread.push(scenario);
            }
        }
    }
    assert!(seen > 50, "{seen} cassettes");
    unread.sort();
    assert!(
        unread.is_empty(),
        "cassettes no test replays (add a test, or delete them): {unread:?}"
    );
    Ok(())
}
