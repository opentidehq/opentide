//! Every run of `validate` that finds an error fails at least one of the
//! checks it lists (#4723): the exit code and `checks` never disagree.

#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace they open resolves"
)]

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Arc;

use opentide_workspace::validate::{
    Check, CompileCheck, CompileFailure, CompileRule, DriftPolicyCheck, DriftPolicyFault, Options,
    Validation,
};
use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Workspace};

const UUID: &str = "11111111-1111-4111-8111-111111111111";

/// A workspace of the one rule *rule*.
fn open(rule: &str) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.write(
        "/ws/.opentide/configurations/platforms/google_secops.toml",
        "[platform]\nenabled = true\n",
    );
    fs.write("/ws/objects/rules/a.yaml", rule);
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

/// A `drift.toml` with a fault.
struct Faulty;

impl DriftPolicyCheck for Faulty {
    fn check(&self, _: &dyn FileSystem, _: &[PathBuf], _: &[String]) -> Vec<DriftPolicyFault> {
        self.check_text("", &[])
    }

    fn check_text(&self, _: &str, _: &[String]) -> Vec<DriftPolicyFault> {
        vec![DriftPolicyFault::new("policy 1 and policy 2 overlap")]
    }
}

/// The codes of the errors *validation* found, and the checks it says failed.
fn verdict(validation: &Validation) -> (Vec<&str>, Vec<Check>) {
    let codes = validation
        .report
        .issues
        .iter()
        .map(|issue| issue.code.as_str());
    let failed = validation
        .checks
        .iter()
        .filter(|(_, status)| *status == "failed")
        .map(|(check, _)| *check);
    (codes.collect(), failed.collect())
}

/// A rule every default check accepts, *condition* its YARA-L condition.
fn rule(condition: &str) -> String {
    format!(
        "name: A\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: \"2026-01-01\"\n  modified: \"2026-01-02\"\n  tlp: clear\ndescription: &text \
         |\n  $e\nresponse:\n  alert_severity: High\nconfigurations:\n  google_secops:\n    \
         enabled: true\n    schema: platform::google_secops::1.0\n    status: STAGING\n    \
         run_frequency: LIVE\n    events: |\n      $e.metadata.event_type = \
         \"PROCESS_LAUNCH\"\n    outcome: |\n      $risk_score = 70\n    condition: {condition}\n"
    )
}

/// The exit code is 0 exactly when no check failed: a rule with no error, and
/// one with an error of the `schema` check.
#[test]
fn a_run_passes_with_every_check_and_fails_with_the_check_that_failed() {
    let passed = open(&rule("$e")).validate(&Options::default());
    assert_eq!(verdict(&passed), (vec![], vec![]));
    assert_eq!(passed.exit_code(), 0);
    let failed = open("name: A\n").validate(&Options::default());
    assert_eq!(
        verdict(&failed),
        (vec!["missing_uuid"], vec![Check::Schema, Check::Queries])
    );
    assert_eq!(failed.exit_code(), 1);
}

/// The drift policy's findings name no object type, by which the
/// `configuration` check tells its others.
#[test]
fn a_faulty_drift_policy_fails_the_configuration_check() {
    let workspace = open(&rule("$e"));
    for check in [None, Some(Check::Configuration)] {
        let validation = workspace.validate(&Options {
            check,
            drift_policy: Some(&Faulty),
            ..Options::default()
        });
        assert_eq!(validation.exit_code(), 1);
        assert_eq!(
            verdict(&validation),
            (vec!["drift_policy_invalid"], vec![Check::Configuration]),
            "{check:?}"
        );
    }
}

/// `yaral_section_alias` (as `yara_signature_alias`) is read off the YAML
/// node, so no model lists it: the `schema` check does.
#[test]
fn a_section_written_as_an_alias_fails_the_schema_check() {
    let workspace = open(&rule("*text"));
    for check in [None, Some(Check::Schema)] {
        let validation = workspace.validate(&Options {
            check,
            ..Options::default()
        });
        assert_eq!(validation.exit_code(), 1);
        assert_eq!(
            verdict(&validation),
            (vec!["yaral_section_alias"], vec![Check::Schema]),
            "{check:?}"
        );
    }
}

/// `--check queries` reports the files that did not load: their queries are
/// not checked.
#[test]
fn a_file_with_no_uuid_fails_the_queries_check_alone() {
    let validation = open("name: A\n").validate(&Options {
        check: Some(Check::Queries),
        ..Options::default()
    });
    assert_eq!(validation.exit_code(), 1);
    assert_eq!(
        verdict(&validation),
        (vec!["missing_uuid"], vec![Check::Queries])
    );
}

/// A host's compiler that refuses every rule under a code of its own.
struct Foreign;

impl CompileCheck for Foreign {
    fn check(
        &self,
        _: &Workspace,
        rules: &[CompileRule<'_>],
        _: &BTreeSet<String>,
    ) -> Vec<Vec<CompileFailure>> {
        let failure = || CompileFailure {
            platform: "google_secops".to_owned(),
            code: "a_code_no_check_lists".to_owned(),
            message: "refused".to_owned(),
            hint: None,
            field_path: Vec::new(),
        };
        rules.iter().map(|_| vec![failure()]).collect()
    }
}

/// An error under a code no check lists is the `schema` check's, which runs
/// the compile check, and never no check's.
#[test]
fn an_error_no_check_owns_fails_the_schema_check() {
    let workspace = open(&rule("$e"));
    for check in [None, Some(Check::Schema)] {
        let validation = workspace.validate(&Options {
            check,
            compile_check: Some(&Foreign),
            ..Options::default()
        });
        assert_eq!(validation.exit_code(), 1);
        assert_eq!(
            verdict(&validation),
            (vec!["a_code_no_check_lists"], vec![Check::Schema]),
            "{check:?}"
        );
    }
}
