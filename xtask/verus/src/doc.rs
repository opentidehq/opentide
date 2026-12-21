//! `cargo xtask verusdoc`: the verified crates' rustdoc with each contract shown (#4122,
//! `.agents/skills/verus/SKILL.md`).
//!
//! Verus's macros write a function's `requires` and `ensures` into its rustdoc when they run in
//! ghost mode with `VERUSDOC=1`; `verusdoc`, Verus's post-processor, then rewrites the HTML so
//! they read as clauses (`verus_builtin_macros/src/rustdoc.rs`). Ghost mode needs the `vstd` of
//! Verus's build, not the one cargo compiles for a normal build (which erased the specifications
//! the contracts are written in), so the workspace crates go through
//! `scripts/ci/verusdoc-wrapper.sh` (`RUSTC_WORKSPACE_WRAPPER` and `RUSTDOC` of one `cargo doc`),
//! on the Rust release Verus runs on. The release does not ship `verusdoc`:
//! `scripts/verusdoc-install.sh` builds it, pinned like Verus (`[verusdoc]` of
//! `xtask/verus.toml`).
//!
//! The result is `<target>/verusdoc/doc`, with an `index.html` of its own that lists the crates.
//! `docs/internal/proofs.md` points at it for the exact contracts.

use crate::pin::Pin;
use anyhow::{Context, Result, bail};
use clap::Args;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `cargo xtask verusdoc`'s arguments.
#[derive(Debug, Args)]
pub struct DocArgs {
    /// Document this crate only (repeatable); by default every crate xtask/verus.toml lists
    #[arg(short = 'p', long = "package", value_name = "CRATE")]
    pub packages: Vec<String>,
}

/// The directory of the Verus release on `PATH`: the one that holds `verus` and the `libvstd.rlib`
/// built with it.
fn verus_dir(path: &std::ffi::OsStr) -> Result<PathBuf> {
    std::env::split_paths(path)
        .find(|dir| dir.join("verus").is_file() && dir.join("libvstd.rlib").is_file())
        .context(
            "no Verus release on PATH (a directory with `verus` and `libvstd.rlib`): \
             export PATH=\"$(scripts/verus-install.sh):$PATH\"",
        )
}

/// The `doc/index.html` that lists the crates documented: rustdoc writes none of its own for
/// several crates without its unstable index page.
#[must_use]
pub fn index_page(crates: &[&str]) -> String {
    let mut items = String::new();
    for name in crates {
        let module = name.replace('-', "_");
        // Writing to a `String` cannot fail.
        let _ = writeln!(
            items,
            "<li><a href=\"{module}/index.html\"><code>{name}</code></a></li>"
        );
    }
    format!(
        "<!DOCTYPE html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">\n\
         <title>opentide's verified crates</title></head><body>\n\
         <h1>opentide's verified crates</h1>\n\
         <p>The crates xtask/verus.toml lists, documented with each function's contract (its \
         <code>requires</code> and <code>ensures</code>, as Verus checks them). \
         <code>docs/internal/proofs.md</code> says what each proves.</p>\n\
         <ul>\n{items}</ul>\n</body></html>\n"
    )
}

/// Runs `cargo xtask verusdoc`: whether the documentation was built. An error is a run that could
/// not happen.
pub fn run(args: &DocArgs) -> Result<bool> {
    let metadata = crate::cargo_metadata()?;
    let root = crate::workspace_root(&metadata)?;
    let pin = Pin::read(&root)?;
    let crates = crate::select(&pin, &args.packages)?;
    let path = std::env::var_os("PATH").unwrap_or_default();
    let verus = verus_dir(&path)?;
    if !find_on_path(&path, "verusdoc") {
        bail!(
            "verusdoc is not on PATH (Verus's documentation post-processor, which the release \
             does not ship): export PATH=\"$(scripts/verusdoc-install.sh):$PATH\""
        );
    }
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map_or_else(|| root.join("target"), PathBuf::from)
        .join("verusdoc");
    let doc = target.join("doc");
    if doc.exists() {
        std::fs::remove_dir_all(&doc).with_context(|| format!("remove {}", doc.display()))?;
    }
    let wrapper = root.join("scripts/ci/verusdoc-wrapper.sh");
    let mut command = Command::new("cargo");
    // rustup's `cargo`, not $CARGO, as `cargo xtask verify` does: the Rust release Verus runs
    // on, never the workspace's rust-toolchain.toml.
    command
        .current_dir(&root)
        .env("RUSTUP_TOOLCHAIN", &pin.verus.rust)
        .env("RUSTC_BOOTSTRAP", "1")
        .env("VERUSDOC", "1")
        .env("VERUS_DIR", &verus)
        .env("RUSTC_WORKSPACE_WRAPPER", &wrapper)
        .env("RUSTDOC", &wrapper)
        .env("CARGO_TARGET_DIR", &target)
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTC_WRAPPER")
        .env_remove("RUSTFLAGS")
        .env_remove("RUSTDOCFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .args(["doc", "--no-deps", "--document-private-items", "--locked"]);
    for name in &crates {
        command.args(["-p", name]);
    }
    let status = command.status().context(
        "run cargo doc (is the Rust release Verus runs on installed? scripts/verus-install.sh)",
    )?;
    if !status.success() {
        println!("verusdoc: cargo doc FAILED ({status})");
        return Ok(false);
    }
    let status = Command::new("verusdoc")
        .current_dir(&target)
        .status()
        .context("run verusdoc")?;
    if !status.success() {
        println!("verusdoc: the post-processor FAILED ({status})");
        return Ok(false);
    }
    std::fs::write(doc.join("index.html"), index_page(&crates))
        .with_context(|| format!("write {}", doc.join("index.html").display()))?;
    println!(
        "verusdoc: {} crates documented in {}",
        crates.len(),
        doc.display()
    );
    Ok(true)
}

/// Whether `name` is an executable file in a directory of `path`.
fn find_on_path(path: &std::ffi::OsStr, name: &str) -> bool {
    std::env::split_paths(path).any(|dir| is_file(&dir.join(name)))
}

fn is_file(path: &Path) -> bool {
    path.is_file()
}
