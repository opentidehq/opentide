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
//! rejects the let chains of this workspace). By default it takes every file
//! under `crates/` that holds a `verus!` block, a new one not yet added to git
//! included, so none can be left out; CI's `engine-lint` holds them all with
//! `--check`. The formatter on PATH is used when it is the pinned release;
//! otherwise `scripts/verusfmt-install.sh` provides it.

use crate::pin::{Pin, Verusfmt};
use anyhow::{Context, Result, bail};
use clap::Args;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask verusfmt`'s arguments.
#[derive(Debug, Args)]
pub struct FmtArgs {
    /// Only check: list what verusfmt would change and fail, write nothing
    #[arg(long)]
    pub check: bool,
    /// These files only (from the repository root or absolute); one without
    /// a `verus!` block is skipped. By default, every file under `crates/`
    /// that holds one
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

/// The files to format: the ones named, or every one under `crates/`, each from
/// the root, `/`-separated. The second is the files named that hold no
/// `verus!` block.
fn select(root: &Path, args: &FmtArgs) -> Result<(Vec<String>, Vec<String>)> {
    let named = !args.files.is_empty();
    let candidates: Vec<String> = if named {
        args.files
            .iter()
            .map(|file| {
                let relative = file.strip_prefix(root).unwrap_or(file);
                relative.to_string_lossy().replace('\\', "/")
            })
            .collect()
    } else {
        rust_files(root)?
    };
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

/// Every `.rs` file under `crates/` that git tracks or would add, from the
/// root, sorted; one deleted from the working tree is left out.
fn rust_files(root: &Path) -> Result<Vec<String>> {
    let output = Command::new("git")
        .current_dir(root)
        .args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "crates/**/*.rs",
        ])
        .output()
        .context("run git ls-files")?;
    if !output.status.success() {
        bail!("git ls-files failed ({})", output.status);
    }
    let mut files: Vec<String> = String::from_utf8(output.stdout)
        .context("git ls-files printed something other than UTF-8")?
        .split('\0')
        .filter(|path| !path.is_empty() && root.join(path).exists())
        .map(str::to_owned)
        .collect();
    files.sort();
    // An unmerged path is listed once for each of its stages.
    files.dedup();
    Ok(files)
}

/// Runs `cargo xtask verusfmt`: whether every file is formatted (`--check`),
/// or formatted now. An error is a run that could not happen.
pub fn run(args: &FmtArgs) -> Result<bool> {
    let metadata = crate::cargo_metadata()?;
    let root = crate::workspace_root(&metadata)?;
    let pin = Pin::read(&root)?;
    let (files, skipped) = select(&root, args)?;
    for file in &skipped {
        println!("verusfmt: {file}: no `verus!` block, skipped");
    }
    if files.is_empty() {
        println!("verusfmt: no file holds a `verus!` block: nothing to format");
        return Ok(true);
    }
    let mut command = Command::new(formatter(&root, &pin.verusfmt)?);
    command.current_dir(&root).arg("--verus-only");
    if args.check {
        command.arg("--check");
    }
    let status = command.args(&files).status().context("run verusfmt")?;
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

/// The pinned release's `verusfmt`: the one on PATH when it is that release
/// (another one formats another way, and CI and a contributor must agree), or
/// the one `scripts/verusfmt-install.sh` keeps in its cache, downloaded once.
fn formatter(root: &Path, verusfmt: &Verusfmt) -> Result<OsString> {
    let on_path = Command::new("verusfmt").arg("--version").output();
    if on_path.is_ok_and(|output| {
        String::from_utf8_lossy(&output.stdout)
            .split_whitespace()
            .last()
            == Some(verusfmt.version.as_str())
    }) {
        return Ok("verusfmt".into());
    }
    let installed = Command::new("bash")
        .current_dir(root)
        .arg("scripts/verusfmt-install.sh")
        .stderr(std::process::Stdio::inherit())
        .output()
        .context("run scripts/verusfmt-install.sh")?;
    if !installed.status.success() {
        bail!(
            "verusfmt {} is not on PATH and scripts/verusfmt-install.sh could not install it ({})",
            verusfmt.version,
            installed.status
        );
    }
    let dir = String::from_utf8(installed.stdout)
        .context("scripts/verusfmt-install.sh printed something other than UTF-8")?;
    Ok(Path::new(dir.trim()).join("verusfmt").into_os_string())
}
