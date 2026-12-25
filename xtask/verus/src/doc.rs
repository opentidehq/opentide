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
//! The workspace crates a documented crate depends on are compiled by Verus's driver, which keeps
//! their spec functions only for a crate it is told is Verus's: [`driver_env`] sets what
//! `cargo verus` sets for that (the package ids of the crates whose `[package.metadata.verus]`
//! says `verify = true`), with no proof. Without it the driver hands each crate to plain rustc,
//! which compiles the spec functions out, and a documented crate's `#[cfg(verus_keep_ghost)] use`
//! of another crate's spec function does not resolve.
//!
//! A const or a `const fn` with a contract is the exception ([`consts`]): Verus's macros write no
//! `ensures` of a const into its docs, and rustdoc cannot evaluate the ghost-mode body of either,
//! so rustdoc reads the files that have one from a rewritten copy, `<target>/verusdoc/sources`,
//! made from the proved source on each run. A page without the contract fails the run. The docs'
//! Source pages of those files show the copy, where a comment on each such item says what is cut.
//!
//! The result is `<target>/verusdoc/doc`, with an `index.html` of its own that lists the crates.
//! `docs/internal/proofs.md` points at it for the exact contracts.

pub mod consts;
mod source;

use crate::pin::Pin;
use anyhow::{Context, Result, bail};
use clap::Args;
use sha2::{Digest as _, Sha256};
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

/// The environment names Verus's driver reads when cargo runs it (`rust_verify/src/cargo_verus.rs`
/// at the pinned commit, which `cargo verus` sets the same way). [`DRIVER_ARGS`]'s leading space is Verus's.
pub const DRIVER_VIA_CARGO: &str = "__VERUS_DRIVER_VIA_CARGO__";
/// The arguments every crate Verus's driver takes as its own receives, each after [`DRIVER_ARGS_SEP`].
pub const DRIVER_ARGS: &str = " __VERUS_DRIVER_ARGS__";
/// What precedes each argument in [`DRIVER_ARGS`]'s value.
pub const DRIVER_ARGS_SEP: &str = "__VERUS_DRIVER_ARGS_SEP__";
/// The prefix of the variable, `1`, that makes a package Verus's: without it the driver runs rustc.
pub const DRIVER_VERIFY: &str = "__VERUS_DRIVER_VERIFY_";

/// The variable that names the sources rustdoc reads in place of the workspace's
/// ([`consts::mirror`]), for `scripts/ci/verusdoc-wrapper.sh`.
pub const SOURCES: &str = "VERUSDOC_SOURCES";

/// The package id Verus's driver keys a package's variables on: the name, the version and the
/// first 12 hex digits of the SHA-256 of its manifest's path (`mk_package_id`).
#[must_use]
pub fn package_id(name: &str, version: &str, manifest_path: &str) -> String {
    let digest = Sha256::digest(manifest_path.as_bytes());
    let mut hex = String::new();
    for byte in digest.iter().take(6) {
        // Writing to a `String` cannot fail.
        let _ = write!(hex, "{byte:02x}");
    }
    format!("{name}-{version}-{hex}")
}

/// The variables `cargo doc` runs under so that Verus's driver compiles each workspace crate whose
/// `[package.metadata.verus]` has `verify = true` as `cargo verus` compiles a dependency: ghost
/// items kept, its `.vir` exported, nothing proved. `metadata` is `cargo metadata --no-deps`'s
/// document.
///
/// Every such crate is compiled whether or not it is documented too (a documented crate another
/// one depends on is a primary package), and each imports the `.vir` of the verified crates it
/// loads (`import-dep-if-present`, which skips a crate it does not load), and the `vstd.vir` of the
/// release in `verus`, whose `libvstd.rlib` `scripts/ci/verusdoc-wrapper.sh` links (the driver's
/// `import-dep-if-present` would look for `libvstd.vir`). These are the driver's arguments for a
/// crate it takes as Verus's alone: a build script or another crate goes to rustc without them.
pub fn driver_env(metadata: &str, verus: &Path) -> Result<Vec<(String, String)>> {
    let document: serde_json::Value =
        serde_json::from_str(metadata).context("parse the cargo metadata")?;
    let packages = document
        .get("packages")
        .and_then(serde_json::Value::as_array)
        .context("cargo metadata lists no packages")?;
    let mut verified = Vec::new();
    let mut imports = Vec::new();
    for package in packages {
        let verify = package
            .pointer("/metadata/verus/verify")
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false);
        if !verify {
            continue;
        }
        let field = |key: &str| {
            package
                .get(key)
                .and_then(serde_json::Value::as_str)
                .with_context(|| format!("a package of cargo metadata has no {key}"))
        };
        let name = field("name")?;
        verified.push(package_id(name, field("version")?, field("manifest_path")?));
        let lib = package
            .get("targets")
            .and_then(serde_json::Value::as_array)
            .into_iter()
            .flatten()
            .find(|target| {
                target
                    .get("kind")
                    .and_then(serde_json::Value::as_array)
                    .is_some_and(|kinds| kinds.iter().any(|kind| kind == "lib"))
            })
            .and_then(|target| target.get("name"))
            .and_then(serde_json::Value::as_str);
        if let Some(lib) = lib {
            imports.push(lib.to_owned());
        }
    }
    if verified.is_empty() {
        bail!("no workspace crate has `verify = true` in [package.metadata.verus]");
    }
    let mut args = vec![
        "--VIA-CARGO".to_owned(),
        "compile-when-primary-package".to_owned(),
        "--VIA-CARGO".to_owned(),
        "compile-when-not-primary-package".to_owned(),
        "--no-verify".to_owned(),
        "--import".to_owned(),
        format!("vstd={}", verus.join("vstd.vir").display()),
    ];
    for import in &imports {
        args.push("--VIA-CARGO".to_owned());
        args.push(format!("import-dep-if-present={import}"));
    }
    let packed: String = args
        .iter()
        .flat_map(|arg| [DRIVER_ARGS_SEP, arg.as_str()])
        .collect();
    let mut env = vec![
        (DRIVER_VIA_CARGO.to_owned(), "1".to_owned()),
        (DRIVER_ARGS.to_owned(), packed),
    ];
    env.extend(
        verified
            .into_iter()
            .map(|id| (format!("{DRIVER_VERIFY}{id}"), "1".to_owned())),
    );
    Ok(env)
}

/// The `src` folder, from the workspace's root, of each package of `crates` in `metadata`.
fn crate_sources(metadata: &str, root: &Path, crates: &[&str]) -> Result<Vec<(String, PathBuf)>> {
    let packages = crate::scope::packages(metadata, root)?;
    crates
        .iter()
        .map(|name| {
            packages
                .iter()
                .find(|package| package.name == *name)
                .map(|package| ((*name).to_owned(), PathBuf::from(&package.src)))
                .with_context(|| format!("cargo metadata has no package {name}"))
        })
        .collect()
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

/// The `cargo doc` of `crates` into `target`, through `scripts/ci/verusdoc-wrapper.sh` under the
/// Rust release `rust` and the Verus release in `verus`, with [`driver_env`] of `metadata` (`cargo
/// metadata --no-deps` of the workspace at `root`).
pub fn cargo_doc(
    root: &Path,
    target: &Path,
    rust: &str,
    verus: &Path,
    crates: &[&str],
    metadata: &str,
) -> Result<Command> {
    let wrapper = root.join("scripts/ci/verusdoc-wrapper.sh");
    let mut command = Command::new("cargo");
    // rustup's `cargo`, not $CARGO, as `cargo xtask verify` does: the Rust release Verus runs
    // on, never the workspace's rust-toolchain.toml.
    command
        .current_dir(root)
        .env("RUSTUP_TOOLCHAIN", rust)
        .env("RUSTC_BOOTSTRAP", "1")
        .env("VERUS_DIR", verus)
        .env("RUSTC_WORKSPACE_WRAPPER", &wrapper)
        .env("RUSTDOC", &wrapper)
        .env("CARGO_TARGET_DIR", target)
        .envs(driver_env(metadata, verus)?)
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTC_WRAPPER")
        // The wrapper sets VERUSDOC for rustdoc alone: Verus's macros panic on what it makes
        // them write when the driver compiles a crate.
        .env_remove("VERUSDOC")
        .env_remove(SOURCES)
        .env_remove("RUSTFLAGS")
        .env_remove("RUSTDOCFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        // Every crate that can be documented is, and each one that cannot says why, in one run.
        .args([
            "doc",
            "--no-deps",
            "--document-private-items",
            "--locked",
            "--keep-going",
        ]);
    for name in crates {
        command.args(["-p", name]);
    }
    Ok(command)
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
    // Absolute: cargo and the wrapper run in other directories.
    let target = root
        .join(std::env::var_os("CARGO_TARGET_DIR").unwrap_or_else(|| "target".into()))
        .join("verusdoc");
    let doc = target.join("doc");
    if doc.exists() {
        std::fs::remove_dir_all(&doc).with_context(|| format!("remove {}", doc.display()))?;
    }
    let rewritten = consts::Rewritten::of(&root, &crate_sources(&metadata, &root, &crates)?)?;
    let mut command = cargo_doc(&root, &target, &pin.verus.rust, &verus, &crates, &metadata)?;
    if !rewritten.files.is_empty() {
        let sources = target.join("sources");
        consts::mirror(&root, &sources, &rewritten.files)?;
        command.env(SOURCES, sources);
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
    let problems = consts::missing(&doc, &rewritten.consts)?;
    for problem in &problems {
        println!("verusdoc: {problem}");
    }
    if !problems.is_empty() {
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

#[cfg(test)]
mod tests {
    use super::*;
    use std::ffi::OsStr;

    /// `cargo metadata --no-deps` of a workspace of three crates: `a` and `b` verified (`b` with a
    /// binary beside its library), `c` not.
    const METADATA: &str = r#"{
        "workspace_root": "/w",
        "packages": [
            {"name": "a", "version": "1.2.3", "manifest_path": "/w/crates/a/Cargo.toml",
             "metadata": {"verus": {"verify": true}},
             "targets": [{"name": "a", "kind": ["lib"]}]},
            {"name": "b-two", "version": "1.2.3", "manifest_path": "/w/crates/b/Cargo.toml",
             "metadata": {"verus": {"verify": true}, "binstall": {}},
             "targets": [{"name": "b", "kind": ["bin"]}, {"name": "b_two", "kind": ["lib"]}]},
            {"name": "c", "version": "1.2.3", "manifest_path": "/w/crates/c/Cargo.toml",
             "metadata": null,
             "targets": [{"name": "c", "kind": ["lib"]}]}
        ]
    }"#;

    /// What a command does with one variable of its environment.
    #[derive(Debug, PartialEq)]
    enum Var {
        Set(String),
        Removed,
        Inherited,
    }

    fn env_of(command: &Command, key: &str) -> Var {
        match command
            .get_envs()
            .find(|(name, _)| *name == OsStr::new(key))
        {
            Some((_, Some(value))) => Var::Set(value.to_string_lossy().into_owned()),
            Some((_, None)) => Var::Removed,
            None => Var::Inherited,
        }
    }

    #[test]
    fn package_id_is_verus_drivers() {
        // `printf '%s' /w/crates/a/Cargo.toml | sha256sum | cut -c1-12`.
        assert_eq!(
            package_id("a", "1.2.3", "/w/crates/a/Cargo.toml"),
            "a-1.2.3-e78e24a2474e"
        );
    }

    #[test]
    fn driver_env_marks_each_verified_crate_and_nothing_else() {
        let env = driver_env(METADATA, Path::new("/verus")).unwrap();
        let keys: Vec<&str> = env.iter().map(|(key, _)| key.as_str()).collect();
        assert_eq!(
            keys,
            [
                "__VERUS_DRIVER_VIA_CARGO__",
                " __VERUS_DRIVER_ARGS__",
                &format!(
                    "__VERUS_DRIVER_VERIFY_{}",
                    package_id("a", "1.2.3", "/w/crates/a/Cargo.toml")
                ),
                &format!(
                    "__VERUS_DRIVER_VERIFY_{}",
                    package_id("b-two", "1.2.3", "/w/crates/b/Cargo.toml")
                ),
            ]
        );
        assert!(
            env.iter()
                .all(|(key, value)| key == DRIVER_ARGS || value == "1")
        );
    }

    #[test]
    fn driver_args_compile_without_proof_and_import_the_verified_crates() {
        let env = driver_env(METADATA, Path::new("/verus")).unwrap();
        let (_, packed) = env.iter().find(|(key, _)| key == DRIVER_ARGS).unwrap();
        let args: Vec<&str> = packed.split(DRIVER_ARGS_SEP).skip(1).collect();
        let vstd = format!("vstd={}", Path::new("/verus").join("vstd.vir").display());
        assert_eq!(
            args,
            [
                "--VIA-CARGO",
                "compile-when-primary-package",
                "--VIA-CARGO",
                "compile-when-not-primary-package",
                "--no-verify",
                "--import",
                vstd.as_str(),
                "--VIA-CARGO",
                "import-dep-if-present=a",
                "--VIA-CARGO",
                "import-dep-if-present=b_two",
            ]
        );
    }

    #[test]
    fn driver_env_refuses_a_workspace_without_a_verified_crate() {
        let metadata = r#"{"packages": [{"name": "c", "version": "1.0.0",
            "manifest_path": "/w/c/Cargo.toml", "metadata": null, "targets": []}]}"#;
        assert!(driver_env(metadata, Path::new("/verus")).is_err());
        assert!(driver_env("{}", Path::new("/verus")).is_err());
    }

    /// #4123: the nightly's `cargo doc` ran without the driver's variables, so Verus's driver
    /// handed every workspace crate to plain rustc, which compiled their spec functions out, and a
    /// documented crate's `use` of one did not resolve (E0432).
    #[test]
    fn cargo_doc_runs_the_driver_on_the_verified_crates() {
        let command = cargo_doc(
            Path::new("/w"),
            Path::new("/t/verusdoc"),
            "1.100.0",
            Path::new("/verus"),
            &["a", "b-two"],
            METADATA,
        )
        .unwrap();
        let id = package_id("a", "1.2.3", "/w/crates/a/Cargo.toml");
        assert_eq!(
            env_of(&command, &format!("{DRIVER_VERIFY}{id}")),
            Var::Set("1".to_owned())
        );
        assert_eq!(env_of(&command, DRIVER_VIA_CARGO), Var::Set("1".to_owned()));
        assert!(matches!(env_of(&command, DRIVER_ARGS), Var::Set(_)));
        // VERUSDOC is the wrapper's to set, for rustdoc alone.
        assert_eq!(env_of(&command, "VERUSDOC"), Var::Removed);
        let wrapper = Path::new("/w").join("scripts/ci/verusdoc-wrapper.sh");
        let wrapper = Var::Set(wrapper.display().to_string());
        assert_eq!(env_of(&command, "RUSTC_WORKSPACE_WRAPPER"), wrapper);
        assert_eq!(env_of(&command, "RUSTDOC"), wrapper);
        assert_eq!(
            env_of(&command, "RUSTUP_TOOLCHAIN"),
            Var::Set("1.100.0".to_owned())
        );
        let args: Vec<_> = command.get_args().collect();
        assert_eq!(
            args,
            [
                "doc",
                "--no-deps",
                "--document-private-items",
                "--locked",
                "--keep-going",
                "-p",
                "a",
                "-p",
                "b-two"
            ]
        );
    }
}
