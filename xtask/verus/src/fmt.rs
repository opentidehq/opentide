//! `cargo xtask verusfmt`: the formatter of what stays in `verus!` (#4122,
//! `.agents/skills/verus/SKILL.md`).
//!
//! `#[verus_spec]` moved the exec code out of `verus!` (#4116); what is left
//! there (spec and proof functions, lemmas, type invariants, the
//! `external_type_specification`s) is Verus syntax that rustfmt skips and
//! [verusfmt](https://github.com/verus-lang/verusfmt) formats. The tool is
//! pinned like Verus, in `xtask/verus.toml`'s `[verusfmt]` (version and the
//! SHA-256 of its release, installed by `scripts/verusfmt-install.sh`).
//!
//! The command runs it with `--verus-only`: the code outside the macro stays
//! `cargo fmt`'s (verusfmt would run rustfmt on it as edition 2021, which
//! rejects the let chains of this workspace). Only the files holding a
//! `verus!` block are given to it. CI holds `[verusfmt] files` to the
//! formatter; a file joins the list when it is migrated, and the list's own
//! check ([`check_list`]) keeps it sorted, every file there and holding a
//! block. Any other file is formatted only when named (`FILES`) or with
//! `--all`.

use crate::pin::{Pin, Verusfmt};
use anyhow::{Context, Result, bail};
use clap::Args;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask verusfmt`'s arguments.
#[derive(Debug, Args)]
pub struct FmtArgs {
    /// Only check: list what verusfmt would change and fail, write nothing
    #[arg(long)]
    pub check: bool,
    /// Every file of the workspace that holds a `verus!` block, not only
    /// xtask/verus.toml's `[verusfmt] files`
    #[arg(long, conflicts_with = "files")]
    pub all: bool,
    /// These files only (from the repository root or absolute); one without
    /// a `verus!` block is skipped. By default, `[verusfmt] files`
    #[arg(value_name = "FILES")]
    pub files: Vec<PathBuf>,
}

/// Whether `text` holds a `verus!` block in code (a comment that names the
/// macro does not count).
#[must_use]
pub fn holds_verus_block(text: &str) -> bool {
    text.lines().any(|line| {
        let code = match line.split_once("//") {
            Some((code, _)) if !code.contains('"') => code,
            _ => line,
        };
        code.contains("verus!")
    })
}

/// What is wrong with `[verusfmt] files` of the workspace at `root`: not
/// sorted, listed twice, missing, or holding no `verus!` block (the file
/// belongs off the list).
#[must_use]
pub fn check_list(root: &Path, verusfmt: &Verusfmt) -> Vec<String> {
    let mut problems = Vec::new();
    for pair in verusfmt.files.windows(2) {
        match pair[0].cmp(&pair[1]) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => {
                problems.push(format!("{}: listed twice in [verusfmt] files", pair[0]));
            }
            std::cmp::Ordering::Greater => problems.push(format!(
                "{}: [verusfmt] files is not sorted ({} comes first)",
                pair[1], pair[0]
            )),
        }
    }
    for file in &verusfmt.files {
        match std::fs::read_to_string(root.join(file)) {
            Ok(text) if holds_verus_block(&text) => {}
            Ok(_) => problems.push(format!(
                "{file}: in [verusfmt] files but holds no `verus!` block: remove it from the list"
            )),
            Err(error) => problems.push(format!(
                "{file}: in [verusfmt] files but unreadable: {error}"
            )),
        }
    }
    problems
}

/// The files to format: the ones named, `--all`'s, or the list's, each from
/// the root, `/`-separated. The second is the files named that hold no
/// `verus!` block.
fn select(root: &Path, args: &FmtArgs, verusfmt: &Verusfmt) -> Result<(Vec<String>, Vec<String>)> {
    let candidates: Vec<String> = if !args.files.is_empty() {
        args.files
            .iter()
            .map(|file| {
                let relative = file.strip_prefix(root).unwrap_or(file);
                relative.to_string_lossy().replace('\\', "/")
            })
            .collect()
    } else if args.all {
        tracked_rust_files(root)?
    } else {
        verusfmt.files.clone()
    };
    let named = !args.files.is_empty();
    let mut files = Vec::new();
    let mut skipped = Vec::new();
    for file in candidates {
        let text =
            std::fs::read_to_string(root.join(&file)).with_context(|| format!("read {file}"))?;
        if holds_verus_block(&text) {
            files.push(file);
        } else if named {
            skipped.push(file);
        }
    }
    Ok((files, skipped))
}

/// Every tracked `.rs` file under `crates/`, from the root.
fn tracked_rust_files(root: &Path) -> Result<Vec<String>> {
    let output = Command::new("git")
        .current_dir(root)
        .args(["ls-files", "-z", "--", "crates/**/*.rs"])
        .output()
        .context("run git ls-files")?;
    if !output.status.success() {
        bail!("git ls-files failed ({})", output.status);
    }
    Ok(String::from_utf8(output.stdout)
        .context("git ls-files printed something other than UTF-8")?
        .split('\0')
        .filter(|path| !path.is_empty())
        .map(str::to_owned)
        .collect())
}

/// Runs `cargo xtask verusfmt`: whether every file is formatted (`--check`),
/// or formatted now. An error is a run that could not happen.
pub fn run(args: &FmtArgs) -> Result<bool> {
    let metadata = crate::cargo_metadata()?;
    let root = crate::workspace_root(&metadata)?;
    let pin = Pin::read(&root)?;
    let problems = check_list(&root, &pin.verusfmt);
    for problem in &problems {
        println!("verusfmt: {problem}");
    }
    if !problems.is_empty() {
        return Ok(false);
    }
    let (files, skipped) = select(&root, args, &pin.verusfmt)?;
    for file in &skipped {
        println!("verusfmt: {file}: no `verus!` block, skipped");
    }
    if files.is_empty() {
        println!("verusfmt: no file holds a `verus!` block: nothing to format");
        return Ok(true);
    }
    check_version(&pin.verusfmt)?;
    let mut command = Command::new("verusfmt");
    command.current_dir(&root).arg("--verus-only");
    if args.check {
        command.arg("--check");
    }
    let status = command.args(&files).status().with_context(|| {
        format!(
            "run verusfmt (is verusfmt {} on PATH? scripts/verusfmt-install.sh)",
            pin.verusfmt.version
        )
    })?;
    if !status.success() {
        let how = if args.check {
            "verusfmt names above the ones it would change or cannot format; `cargo xtask verusfmt` formats them"
        } else {
            "verusfmt names above the ones it could not format"
        };
        println!(
            "verusfmt: {} files checked, not all formatted ({status}): {how}",
            files.len()
        );
        return Ok(false);
    }
    println!("verusfmt: {} files, formatted", files.len());
    Ok(true)
}

/// `verusfmt --version` is the pinned release: another one formats another
/// way, and CI and a contributor must agree.
fn check_version(verusfmt: &Verusfmt) -> Result<()> {
    let output = Command::new("verusfmt")
        .arg("--version")
        .output()
        .with_context(|| {
            format!(
                "run verusfmt (is verusfmt {} on PATH? scripts/verusfmt-install.sh)",
                verusfmt.version
            )
        })?;
    let printed = String::from_utf8_lossy(&output.stdout);
    let found = printed.split_whitespace().last().unwrap_or_default();
    if found != verusfmt.version {
        bail!(
            "verusfmt {found} is on PATH, xtask/verus.toml pins {}: scripts/verusfmt-install.sh",
            verusfmt.version
        );
    }
    Ok(())
}
