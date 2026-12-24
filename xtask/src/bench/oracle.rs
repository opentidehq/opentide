//! The Rust programs the benchmark runs, built from this workspace, and the
//! platforms of the workspace its baselines were measured on.

use anyhow::{Context, Result, bail};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The platforms the benchmarks' workspace holds blocks and configurations
/// for: the ones opentide 0.23.0 knew, which the oracle baselines of
/// `tests/bench/budgets.toml` were measured on (its `[baseline] platforms`
/// names the same list), in the connector order. Another list is another
/// workspace, which those baselines and earlier results do not apply to.
pub const ORACLE_PLATFORMS: &[&str] = &[
    "sentinel",
    "microsoft_defender",
    "splunk",
    "sentinel_one",
    "carbon_black_cloud",
    "crowdstrike",
    "harfanglab",
    "elastic",
    "sysdig",
];

/// Builds opentide-workspace's `load` example (release): the Rust engine's
/// `load` command.
pub fn build_load(root: &Path) -> Result<PathBuf> {
    build_example(root, "load")
}

/// Builds the opentide-workspace example `name` (`--release`); its path.
fn build_example(root: &Path, name: &str) -> Result<PathBuf> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    eprintln!("bench: building opentide-workspace's {name} example (release)");
    let output = Command::new(cargo)
        .current_dir(root)
        .args([
            "build",
            "--release",
            "--locked",
            "--package",
            "opentide-workspace",
            "--example",
            name,
            "--message-format=json-render-diagnostics",
        ])
        .stderr(std::process::Stdio::inherit())
        .output()
        .context("run cargo build")?;
    if !output.status.success() {
        bail!(
            "cargo build -p opentide-workspace --example {name} failed ({})",
            output.status
        );
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|m| m["reason"] == "compiler-artifact" && m["target"]["name"] == name)
        .find_map(|m| m["executable"].as_str().map(PathBuf::from))
        .with_context(|| format!("cargo built no {name} executable"))
}

/// Builds the `opentide` binary (the facade crate with `cli`, as `cargo
/// install opentide --features cli` builds it; release): the Rust engine of
/// every command-line scenario.
pub fn build_cli(root: &Path) -> Result<PathBuf> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    eprintln!("bench: building the opentide binary (release, --features cli)");
    let output = Command::new(cargo)
        .current_dir(root)
        .args([
            "build",
            "--release",
            "--locked",
            "--package",
            "opentide",
            "--features",
            "cli",
            "--bin",
            "opentide",
            "--message-format=json-render-diagnostics",
        ])
        .stderr(std::process::Stdio::inherit())
        .output()
        .context("run cargo build")?;
    if !output.status.success() {
        bail!(
            "cargo build -p opentide --features cli failed ({})",
            output.status
        );
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|m| m["reason"] == "compiler-artifact" && m["target"]["name"] == "opentide")
        .find_map(|m| m["executable"].as_str().map(PathBuf::from))
        .context("cargo built no opentide executable")
}

/// Builds the language server from this workspace (release profile, the
/// lock file as it is) and returns the binary.
pub fn build_lsp(root: &Path) -> Result<PathBuf> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    eprintln!("bench: building opentide-lsp (release)");
    let output = Command::new(cargo)
        .current_dir(root)
        .args([
            "build",
            "--release",
            "--locked",
            "--package",
            "opentide-lsp",
            "--bin",
            "opentide-lsp",
            "--message-format=json-render-diagnostics",
        ])
        .stderr(std::process::Stdio::inherit())
        .output()
        .context("run cargo build")?;
    if !output.status.success() {
        bail!("cargo build -p opentide-lsp failed ({})", output.status);
    }
    String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|m| m["reason"] == "compiler-artifact" && m["target"]["name"] == "opentide-lsp")
        .find_map(|m| m["executable"].as_str().map(PathBuf::from))
        .context("cargo built no opentide-lsp executable")
}
