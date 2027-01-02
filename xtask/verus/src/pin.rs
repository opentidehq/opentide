//! The pin, `xtask/verus.toml`, and the check that the workspace agrees with
//! it (#2588, `.agents/skills/verus/SKILL.md`).
//!
//! `xtask/verus.toml` pins the Verus that proves the verified crates and lists
//! them. Before anything runs, [`check`] holds the pin and the workspace
//! together: the root `Cargo.toml` pins that Verus's `vstd`, `Cargo.lock` holds
//! it and its `verus_builtin*`, and the crates the pin lists are exactly the
//! ones with `[package.metadata.verus] verify = true`.

use anyhow::{Context, Result, bail};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// `xtask/verus.toml`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Pin {
    /// The Verus release.
    pub verus: Verus,
    /// The crates it proves, and the ones it does not.
    pub crates: Crates,
    /// The crates whose proof is split in parts, each of them a job of CI ([`crate::parts`]):
    /// for each crate, the modules of every part but the last, which proves the rest. An entry
    /// names a top-level module, or one inside it (`esql::dates`).
    #[serde(default)]
    pub parts: BTreeMap<String, Vec<Vec<String>>>,
    /// The proof question of each function.
    #[serde(default)]
    pub functions: Functions,
    /// The modules that may hold no proof and no classification yet.
    #[serde(default)]
    pub modules: Modules,
    /// What a proof that prints a warning does to the run.
    #[serde(default)]
    pub warnings: Warnings,
    /// The formatter of what stays in `verus!`.
    pub verusfmt: Verusfmt,
    /// The documentation post-processor of the release.
    pub verusdoc: Verusdoc,
}

/// The `[verusdoc]` table: Verus's rustdoc post-processor, which the release's
/// zip does not ship (`scripts/verusdoc-install.sh` builds it).
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Verusdoc {
    /// The SHA-256 of `source/verusdoc/src/main.rs` at `[verus] commit`.
    pub sha256: String,
}

/// The `[verusfmt]` table: the formatter `cargo xtask verusfmt` runs
/// (`scripts/verusfmt-install.sh` installs it).
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Verusfmt {
    /// The repository whose releases the formatter is installed from.
    pub repository: String,
    /// The release, without the `v` of its tag; `verusfmt --version` prints it.
    pub version: String,
    /// The SHA-256 of the release's `verusfmt-x86_64-unknown-linux-gnu.tar.xz`.
    pub sha256: String,
}

/// The `[verus]` table: what CI builds and the workspace depends on.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Verus {
    /// The repository whose releases Verus is installed from.
    pub repository: String,
    /// The Verus release (its tag is `release/<release>`).
    pub release: String,
    /// The release's commit, which its `version.json` names.
    pub commit: String,
    /// The SHA-256 of the release's `x86-linux` zip.
    pub sha256: String,
    /// The Rust release its driver is built against.
    pub rust: String,
    /// The Z3 release its zip bundles.
    pub z3: String,
    /// The crates.io release of `vstd` at that commit.
    pub vstd: String,
    /// The crates.io release of `verus_builtin` and `verus_builtin_macros`
    /// that `vstd` requires.
    pub verus_builtin: String,
}

/// The `[crates]` table.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Crates {
    /// The crates with verified modules, in the order they are verified.
    pub verified: Vec<String>,
    /// The workspace crates with no proof, each with the rule of the
    /// five-rule test it fails or the issue that plans its proofs
    /// ([`crate::scope`]).
    #[serde(default)]
    pub unverified: Vec<Unverified>,
}

/// One entry of `[crates] unverified`: a crate with no verified module, and
/// why (`cargo xtask verify-scope`, [`crate::scope`]).
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unverified {
    /// The package's name.
    #[serde(rename = "crate")]
    pub krate: String,
    /// The rule of `.agents/skills/verus/SKILL.md` section 1 (1 to 5) the
    /// crate fails: it is out of scope.
    #[serde(default)]
    pub rule: Option<u8>,
    /// The issue that plans the crate's proofs: it is in scope, not proved yet.
    #[serde(default)]
    pub pending: Option<u32>,
    /// One line: what the crate is and why that verdict holds.
    pub reason: String,
    /// `false` for tooling no user runs: its functions are not asked ([`crate::asked`]).
    #[serde(default = "shipped")]
    pub shipped: bool,
}

/// A crate is shipped unless its entry says it is not.
const fn shipped() -> bool {
    true
}

/// The `[functions]` table ([`crate::asked`]).
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Functions {
    /// Whether an unanswered function, a wrong reason or a budget that does not hold fails
    /// `cargo xtask verify-scope`, or is only printed.
    pub enforce: bool,
    /// For each crate, how many functions say `unproved(<cause>)`; a crate not listed has none.
    #[serde(default)]
    pub no: BTreeMap<String, usize>,
}

/// The `[warnings]` table ([`crate::warnings`]).
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Warnings {
    /// Whether a crate of `left` that is not at its number fails `cargo xtask verify`, and so does a
    /// trigger that the solver drops. `false`: both are only printed.
    pub enforce: bool,
    /// For each crate, how many places have a warning; a crate not listed has none, which always
    /// holds.
    #[serde(default)]
    pub left: BTreeMap<String, usize>,
}

/// The `[modules]` table.
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Modules {
    /// The source files of verified crates that hold no proof and carry no
    /// `//! Verus:` line, as of the day the gate landed: sorted paths from the
    /// repository root. The list only shrinks ([`crate::scope`]).
    #[serde(default)]
    pub baseline: Vec<String>,
}

impl Pin {
    /// Reads `xtask/verus.toml`'s text.
    pub fn parse(text: &str) -> Result<Self, toml::de::Error> {
        toml::from_str(text)
    }

    /// Reads the pin of the workspace at `root`.
    pub fn read(root: &Path) -> Result<Self> {
        let path = root.join("xtask/verus.toml");
        let text =
            std::fs::read_to_string(&path).with_context(|| format!("read {}", path.display()))?;
        Self::parse(&text).with_context(|| format!("parse {}", path.display()))
    }
}

/// The part of `cargo metadata --format-version 1 --no-deps` the check reads.
#[derive(Debug, Deserialize)]
struct Metadata {
    packages: Vec<Package>,
}

#[derive(Debug, Deserialize)]
struct Package {
    name: String,
    #[serde(default)]
    metadata: Option<serde_json::Value>,
}

/// The workspace members with `[package.metadata.verus] verify = true`.
pub fn opted_in(metadata_json: &str) -> Result<BTreeSet<String>> {
    let metadata: Metadata =
        serde_json::from_str(metadata_json).context("parse the cargo metadata")?;
    Ok(metadata
        .packages
        .into_iter()
        .filter(|package| {
            package
                .metadata
                .as_ref()
                .and_then(|m| m.pointer("/verus/verify"))
                .and_then(serde_json::Value::as_bool)
                == Some(true)
        })
        .map(|package| package.name)
        .collect())
}

/// What disagrees between the pin, the root `Cargo.toml`, `Cargo.lock` and
/// the crates that opted in; empty when they agree.
pub fn check(
    pin: &Pin,
    root_manifest: &str,
    lock: &str,
    opted_in: &BTreeSet<String>,
) -> Result<Vec<String>> {
    let mut problems = Vec::new();
    let manifest: toml::Table =
        toml::from_str(root_manifest).context("parse the root Cargo.toml")?;
    let declared = manifest
        .get("workspace")
        .and_then(|w| w.get("dependencies"))
        .and_then(|d| d.get("vstd"))
        .and_then(|d| d.get("version").or(Some(d)))
        .and_then(toml::Value::as_str);
    let wanted = format!("={}", pin.verus.vstd);
    if declared != Some(wanted.as_str()) {
        problems.push(format!(
            "the root Cargo.toml's [workspace.dependencies] vstd is {}, xtask/verus.toml pins \"{wanted}\"",
            declared.map_or_else(|| "missing".to_owned(), |v| format!("\"{v}\""))
        ));
    }
    let lock: toml::Table = toml::from_str(lock).context("parse Cargo.lock")?;
    let packages = lock.get("package").and_then(toml::Value::as_array);
    for (name, version) in [
        ("vstd", &pin.verus.vstd),
        ("verus_builtin", &pin.verus.verus_builtin),
        ("verus_builtin_macros", &pin.verus.verus_builtin),
    ] {
        let locked: Vec<&str> = packages
            .into_iter()
            .flatten()
            .filter(|p| p.get("name").and_then(toml::Value::as_str) == Some(name))
            .filter_map(|p| p.get("version").and_then(toml::Value::as_str))
            .collect();
        if locked != [version.as_str()] {
            problems.push(format!(
                "Cargo.lock holds {name} {locked:?}, xtask/verus.toml pins [\"{version}\"]"
            ));
        }
    }
    let listed: BTreeSet<String> = pin.crates.verified.iter().cloned().collect();
    if listed.len() != pin.crates.verified.len() {
        problems.push("xtask/verus.toml lists a crate twice".to_owned());
    }
    for name in listed.difference(opted_in) {
        problems.push(format!(
            "{name}: listed in xtask/verus.toml, but its Cargo.toml has no [package.metadata.verus] verify = true"
        ));
    }
    for name in opted_in.difference(&listed) {
        problems.push(format!(
            "{name}: [package.metadata.verus] verify = true, but xtask/verus.toml does not list it"
        ));
    }
    Ok(problems)
}

/// The crates to verify: `selected` (each one the pin lists), or every crate
/// the pin lists.
pub fn select<'a>(pin: &'a Pin, selected: &'a [String]) -> Result<Vec<&'a str>> {
    if selected.is_empty() {
        return Ok(pin.crates.verified.iter().map(String::as_str).collect());
    }
    for name in selected {
        if !pin.crates.verified.contains(name) {
            bail!("{name} has no verified modules (xtask/verus.toml)");
        }
    }
    Ok(selected.iter().map(String::as_str).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    const PIN: &str = r#"
[verus]
repository = "https://github.com/verus-lang/verus"
release = "0.1.abc"
commit = "abc"
sha256 = "00"
rust = "1.100.1"
z3 = "4.16.0"
vstd = "0.0.0-1"
verus_builtin = "0.0.0-0"

[crates]
verified = ["a", "b"]

[verusfmt]
repository = "https://github.com/verus-lang/verusfmt"
version = "0.1.0"
sha256 = "00"

[verusdoc]
sha256 = "00"
"#;

    const MANIFEST: &str = r#"
[workspace.dependencies]
vstd = "=0.0.0-1"
"#;

    const LOCK: &str = r#"
[[package]]
name = "verus_builtin"
version = "0.0.0-0"

[[package]]
name = "verus_builtin_macros"
version = "0.0.0-0"

[[package]]
name = "vstd"
version = "0.0.0-1"
"#;

    fn names(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|&n| n.to_owned()).collect()
    }

    #[test]
    fn a_crate_with_no_proof_is_shipped_unless_it_says_not() {
        let entries = "unverified = [\n\
                       { crate = \"c\", rule = 1, reason = \"x\" },\n\
                       { crate = \"d\", rule = 1, reason = \"x\", shipped = false },\n\
                       ]\n\n[verusfmt]";
        let pin = Pin::parse(&PIN.replace("\n[verusfmt]", entries)).unwrap();
        let shipped: Vec<_> = pin.crates.unverified.iter().map(|e| e.shipped).collect();
        assert_eq!(shipped, [true, false]);
    }

    #[test]
    fn agreeing_pin_manifest_and_crates_pass() {
        let pin = Pin::parse(PIN).unwrap();
        assert_eq!(
            check(&pin, MANIFEST, LOCK, &names(&["a", "b"])).unwrap(),
            Vec::<String>::new()
        );
    }

    #[test]
    fn a_vstd_bumped_without_the_pin_fails() {
        let pin = Pin::parse(PIN).unwrap();
        let bumped = MANIFEST.replace("=0.0.0-1", "=0.0.0-2");
        let relocked = LOCK.replace("0.0.0-1", "0.0.0-2");
        let problems = check(&pin, &bumped, &relocked, &names(&["a", "b"])).unwrap();
        assert_eq!(problems.len(), 2, "{problems:?}");
        assert!(problems.iter().all(|p| p.contains("vstd")), "{problems:?}");
    }

    #[test]
    fn a_caret_requirement_is_not_a_pin() {
        let pin = Pin::parse(PIN).unwrap();
        let loose = MANIFEST.replace("\"=0.0.0-1\"", "\"0.0.0-1\"");
        let problems = check(&pin, &loose, LOCK, &names(&["a", "b"])).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
    }

    #[test]
    fn a_builtin_locked_at_another_release_fails() {
        let pin = Pin::parse(PIN).unwrap();
        let relocked = LOCK.replacen("0.0.0-0", "0.0.0-9", 1);
        let problems = check(&pin, MANIFEST, &relocked, &names(&["a", "b"])).unwrap();
        assert_eq!(problems.len(), 1, "{problems:?}");
        assert!(problems[0].contains("verus_builtin "), "{problems:?}");
    }

    #[test]
    fn the_list_and_the_opt_ins_must_be_equal() {
        let pin = Pin::parse(PIN).unwrap();
        let problems = check(&pin, MANIFEST, LOCK, &names(&["a", "c"])).unwrap();
        assert_eq!(problems.len(), 2, "{problems:?}");
        assert!(
            problems.iter().any(|p| p.starts_with("b: listed")),
            "{problems:?}"
        );
        assert!(
            problems.iter().any(|p| p.starts_with("c: [package")),
            "{problems:?}"
        );
    }

    #[test]
    fn opted_in_reads_the_verus_table() {
        let json = r#"{"packages": [
            {"name": "a", "metadata": {"verus": {"verify": true}}},
            {"name": "b", "metadata": {"verus": {"verify": false}}},
            {"name": "c", "metadata": null},
            {"name": "d"}
        ]}"#;
        assert_eq!(opted_in(json).unwrap(), names(&["a"]));
    }

    #[test]
    fn select_refuses_a_crate_without_proofs() {
        let pin = Pin::parse(PIN).unwrap();
        assert_eq!(select(&pin, &[]).unwrap(), ["a", "b"]);
        assert_eq!(select(&pin, &["b".to_owned()]).unwrap(), ["b"]);
        assert!(select(&pin, &["z".to_owned()]).is_err());
    }

    /// #6103: a table that is taken out would read as `enforce = false` and let every warning by.
    #[test]
    fn the_workspace_lets_no_warning_by() {
        let pin = Pin::parse(include_str!("../../verus.toml")).unwrap();
        assert!(pin.warnings.enforce && pin.warnings.left.is_empty());
    }

    #[test]
    fn the_workspace_pin_agrees_with_the_workspace() {
        // xtask/verus/ is two levels below the workspace root.
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(2)
            .unwrap();
        let pin = Pin::read(root).unwrap();
        let manifest = std::fs::read_to_string(root.join("Cargo.toml")).unwrap();
        let lock = std::fs::read_to_string(root.join("Cargo.lock")).unwrap();
        let mut opted = BTreeSet::new();
        for entry in std::fs::read_dir(root.join("crates")).unwrap() {
            let path = entry.unwrap().path().join("Cargo.toml");
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            let table: toml::Table = toml::from_str(&text).unwrap();
            let name = table["package"]["name"].as_str().unwrap().to_owned();
            let verify = table
                .get("package")
                .and_then(|p| p.get("metadata"))
                .and_then(|m| m.get("verus"))
                .and_then(|v| v.get("verify"))
                .and_then(toml::Value::as_bool);
            if verify == Some(true) {
                opted.insert(name);
            }
        }
        assert_eq!(
            check(&pin, &manifest, &lock, &opted).unwrap(),
            Vec::<String>::new()
        );
    }
}
