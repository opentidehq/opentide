//! `opentide validate` and the Falco engine over the `[[macros]]` and
//! `[[lists]]` of `platforms/sysdig.toml` (sysdig-falco 1.0, #3493, #3560): a
//! macro's condition is parsed, an append is parsed after its base and has
//! to have one, and an offline run reports the missing base as a warning.
//! 1.3.0's `platforms/sysdig-falco.toml` is refused.

#![cfg(feature = "queries")]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use opentide::{Options, ValidateOptions, Workspace};

const SYSDIG: &str = "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n";

/// The lines of [`SYSDIG`], before the entries.
const SYSDIG_LINES: usize = 5;

/// Each finding's code and line.
type Found = Vec<(String, Option<usize>)>;

/// The findings at `file` of a workspace whose `sysdig.toml` is [`SYSDIG`]'s
/// tenants, then `falco`'s entries, and that has `moved`, when given, as its
/// `platforms/sysdig-falco.toml`: errors then warnings, each with its line
/// (in `falco`, for `sysdig.toml`).
fn findings_at(file: &str, falco: &str, moved: Option<&str>) -> (Found, Found) {
    let dir = common::tide_corpus();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(platforms.join("sysdig.toml"), format!("{SYSDIG}{falco}")).unwrap();
    if let Some(moved) = moved {
        std::fs::write(platforms.join("sysdig-falco.toml"), moved).unwrap();
    }
    let ws = Workspace::open(dir.path(), &Options::default()).unwrap();
    let validation = ws.validate(&ValidateOptions::default());
    let shift = if file == "sysdig.toml" {
        SYSDIG_LINES
    } else {
        0
    };
    let ours = |list: &[opentide::Diagnostic]| {
        list.iter()
            .filter(|d| {
                d.path
                    .as_deref()
                    .is_some_and(|p| p.ends_with(&format!("platforms/{file}")))
                    // The entries' codes: the platform file's own (its
                    // tenants have no `setup` here) are not these tests'.
                    && (d.code.starts_with("sysdig_falco") || d.code.starts_with("falco_"))
            })
            .map(|d| (d.code.clone(), d.line.map(|line| line - shift)))
            .collect::<Vec<_>>()
    };
    (
        ours(&validation.report.issues),
        ours(&validation.report.warnings),
    )
}

fn findings(falco: &str) -> (Found, Found) {
    findings_at("sysdig.toml", falco, None)
}

/// #3560: a workspace that still has 1.3.0's file is refused, at the start of
/// it, whatever it holds, and its entries are not read: a rule-free workspace
/// with no other finding there.
#[test]
fn the_moved_file_is_refused_and_not_read() {
    let entry =
        "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = = execve\"\n";
    for moved in [entry, "not [[ toml", ""] {
        let (errors, warnings) = findings_at("sysdig-falco.toml", "", Some(moved));
        assert_eq!(
            errors,
            [("sysdig_falco_file_moved".to_owned(), Some(1))],
            "{moved:?}"
        );
        assert!(warnings.is_empty(), "{warnings:?}");
    }
    // The entries of `sysdig.toml` are still read beside it.
    let (errors, _) = findings_at("sysdig.toml", entry, Some(entry));
    assert_eq!(errors, [("falco_parse_error".to_owned(), Some(4))]);
}

#[test]
fn a_macros_condition_is_parsed() {
    let (errors, warnings) = findings(
        "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = = execve\"\n",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0], ("falco_parse_error".to_owned(), Some(4)));
    assert!(warnings.is_empty(), "{warnings:?}");
    let (errors, warnings) = findings(
        "[[macros]]\nname = \"m\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n",
    );
    assert!(
        errors.is_empty() && warnings.is_empty(),
        "{errors:?} {warnings:?}"
    );
}

#[test]
fn an_appends_base_is_looked_for_in_the_file_the_snapshot_and_the_defaults() {
    let append = |name: &str| {
        format!(
            "[[macros]]\nname = \"{name}\"\ntenants = [\"eu3\"]\nappend = true\ncondition = \"and proc.name = x\"\n"
        )
    };
    // No base anywhere, no snapshot: a warning at the name.
    let (errors, warnings) = findings(&append("ws_hook"));
    assert!(errors.is_empty(), "{errors:?}");
    assert_eq!(
        warnings,
        [("sysdig_falco_base_missing".to_owned(), Some(2))]
    );
    // A bundled default is its base.
    let (errors, warnings) = findings(&append("spawned_process"));
    assert!(
        errors.is_empty() && warnings.is_empty(),
        "{errors:?} {warnings:?}"
    );
    // So is a base of the file.
    let both = format!(
        "[[macros]]\nname = \"ws_hook\"\ntenants = [\"eu3\"]\ncondition = \"evt.type = execve\"\n{}",
        append("ws_hook")
    );
    let (errors, warnings) = findings(&both);
    assert!(
        errors.is_empty() && warnings.is_empty(),
        "{errors:?} {warnings:?}"
    );
}
