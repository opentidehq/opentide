//! `opentide validate` and the Falco engine over `platforms/sysdig-falco.toml`
//! (sysdig-falco 1.0, #3493): a macro's condition is parsed, an append is
//! parsed after its base and has to have one, and an offline run reports
//! the missing base as a warning.

#![cfg(feature = "queries")]
#![expect(
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use opentide::{Options, ValidateOptions, Workspace};

const SYSDIG: &str = "enabled = true\n[[tenants]]\nname = \"eu3\"\n[[tenants]]\nname = \"us2\"\n";

/// The codes of the findings at the Falco file, errors then warnings, each
/// with its line.
/// Each finding's code and line.
type Found = Vec<(String, Option<usize>)>;

fn findings(falco: &str) -> (Found, Found) {
    let dir = common::tide_corpus();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(platforms.join("sysdig.toml"), SYSDIG).unwrap();
    std::fs::write(platforms.join("sysdig-falco.toml"), falco).unwrap();
    let ws = Workspace::open(dir.path(), &Options::default()).unwrap();
    let validation = ws.validate(&ValidateOptions::default());
    let ours = |list: &[opentide::Diagnostic]| {
        list.iter()
            .filter(|d| {
                d.path
                    .as_deref()
                    .is_some_and(|p| p.ends_with("sysdig-falco.toml"))
            })
            .map(|d| (d.code.clone(), d.line))
            .collect::<Vec<_>>()
    };
    (
        ours(&validation.report.issues),
        ours(&validation.report.warnings),
    )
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
