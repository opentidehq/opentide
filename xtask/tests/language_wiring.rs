//! Every query language is wired everywhere a language must be: the
//! repository passes `cargo xtask check-languages` (`src/languages.rs`, #2237)
//! with its exceptions, so the check holds under `nextest` alone; and the
//! registry's own tables agree with each other.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]

use std::collections::BTreeSet;
use std::path::PathBuf;

use opentide_core::LanguageId;
use opentide_schema::platforms::{PLATFORMS, TIDE_SUFFIXES};
use xtask::languages::{self, EXCEPTIONS};

fn root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

fn read(relative: &str) -> String {
    let path = root().join(relative);
    std::fs::read_to_string(&path).unwrap_or_else(|err| panic!("{}: {err}", path.display()))
}

/// The text between `open` and the next `close` after it in `text`.
fn between<'t>(text: &'t str, open: &str, close: &str) -> &'t str {
    let start = text
        .find(open)
        .unwrap_or_else(|| panic!("{open:?} not found"))
        + open.len();
    let rest = &text[start..];
    &rest[..rest
        .find(close)
        .unwrap_or_else(|| panic!("{close:?} not found after {open:?}"))]
}

#[test]
fn every_query_language_is_wired() {
    let (query_languages, registry) = languages::repository_inputs();
    assert!(query_languages.len() >= 12, "{query_languages:?}");
    let report = languages::check(
        &root(),
        &query_languages,
        &registry,
        EXCEPTIONS,
        languages::parse_name,
    );
    let messages: Vec<String> = report.violations.iter().map(ToString::to_string).collect();
    assert!(
        report.passed(),
        "cargo xtask check-languages (the add-language skill, \
         .agents/skills/add-language/SKILL.md, says what each one needs):\n  {}",
        messages.join("\n  ")
    );
    assert_eq!(report.waived, EXCEPTIONS.len());
}

/// The text-level check above reads the `language!` list; this one holds it to the harness itself:
/// every query language has a target in `opentide_fuzz::all()` and a class in `xtask/fuzz.toml`
/// (which `crates/opentide-fuzz/tests/classes.rs` holds to the same list).
#[test]
fn every_query_language_has_a_fuzz_target_and_class() {
    let (query_languages, _) = languages::repository_inputs();
    let classes = read("xtask/fuzz.toml");
    let targets = classes
        .split_once("\n[target]")
        .expect("xtask/fuzz.toml has a [target] table")
        .1;
    for language in &query_languages {
        let id = language.id;
        assert!(
            opentide_fuzz::find(id).is_some(),
            "{id}: no target in opentide_fuzz::all() (crates/opentide-fuzz/src/targets/lang.rs)"
        );
        assert!(
            targets.lines().any(|line| line
                .split_once('=')
                .is_some_and(|(key, _)| key.trim() == id)),
            "{id}: no class under [target] in xtask/fuzz.toml"
        );
    }
}

/// The registry's query files and its offline languages say the same thing:
/// each suffix `validate query` accepts for a platform is in a language the
/// platform checks offline, and each of those languages has a suffix. Tide's own
/// suffixes (`TIDE_SUFFIXES`: `.yml` and `.yaml`) are no language's, though HarfangLab
/// reads a Sigma document under them (`query_file_suffixes_of`).
#[test]
fn the_registry_s_suffixes_match_its_offline_languages() {
    let mut mismatched = Vec::new();
    for platform in PLATFORMS {
        let by_suffix: BTreeSet<&str> = platform
            .query_file_suffixes
            .iter()
            .filter(|suffix| !TIDE_SUFFIXES.contains(suffix))
            .map(|suffix| LanguageId::from_extension(suffix).map_or("?", LanguageId::as_str))
            .collect();
        let offline: BTreeSet<&str> = platform.offline_languages.iter().copied().collect();
        if by_suffix != offline {
            mismatched.push(format!(
                "{}: query_file_suffixes {:?} read as {by_suffix:?}, offline_languages {offline:?}",
                platform.id, platform.query_file_suffixes
            ));
        }
    }
    assert!(
        mismatched.is_empty(),
        "crates/opentide-schema/src/platforms.rs:\n  {}",
        mismatched.join("\n  ")
    );
}

/// The MCP manifest's `validate_query` says which platforms it checks
/// offline and which on the tenant; those lists are the registry's.
#[test]
fn the_mcp_manifest_names_the_registry_s_platforms() {
    let manifest = read("crates/opentide-cli/data/mcp/manifest.json");
    let listed = |open: &str, close: &str| -> BTreeSet<String> {
        between(&manifest, open, close)
            .split(", ")
            .map(|id| id.trim().to_owned())
            .collect()
    };
    let registry = |keep: fn(&opentide_schema::platforms::Platform) -> bool| -> BTreeSet<String> {
        PLATFORMS
            .iter()
            .filter(|platform| keep(platform))
            .map(|platform| platform.id.to_owned())
            .collect()
    };
    assert_eq!(
        listed("Offline: ", "."),
        registry(|platform| !platform.offline_languages.is_empty()),
        "validate_query's \"Offline:\" list (crates/opentide-cli/data/mcp/manifest.json) is the \
         registry's platforms with offline_languages"
    );
    assert_eq!(
        listed("Platforms: ", ";"),
        registry(|platform| platform.live_check),
        "validate_query's \"Platforms:\" list (crates/opentide-cli/data/mcp/manifest.json) is the \
         registry's platforms with live_check"
    );
}
