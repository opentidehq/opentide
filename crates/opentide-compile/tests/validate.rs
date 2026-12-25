//! `validate`'s compile check (#660; UC-2.2, #817): what a deploy would
//! compile must compile. The tide corpus, in today's layout, with one change
//! each; the codes, paths and lines are opentide 0.23.0's (0.23.0, its recordings
//! of `validate/*/tide-corpus-compile-*`, retired in #1142).
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: the corpus reads and every workspace here opens"
)]

use std::path::{Path, PathBuf};
use std::sync::Arc;

use opentide_compile::validate::Compilers;
use opentide_workspace::diagnostic::ContextValue;
use opentide_workspace::validate::{
    Check, CompileCheck, CompileFailure, CompileRule, Options as ValidateOptions, Validation,
};
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

const SENTINEL_RULE: &str = "/ws/objects/rules/rule-0001-sentinel-kql.yaml";
const SENTINEL_UUID: &str = "00000000-0000-4000-8003-000000000001";

/// Every file under `dir`, by its path from `dir`.
fn files(dir: &Path, prefix: &Path, out: &mut Vec<(PathBuf, String)>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let relative = prefix.join(path.file_name().unwrap());
        if path.is_dir() {
            files(&path, &relative, out);
        } else {
            out.push((relative, std::fs::read_to_string(&path).unwrap()));
        }
    }
}

/// The tide corpus under `/ws`, with `edits` (a file's
/// path under `/ws`, the text to find once, its replacement) applied.
fn corpus(edits: &[(&str, &str, &str)]) -> Workspace {
    corpus_with(edits, &[])
}

/// [`corpus`], and each of `extra` (a file's path under `/ws`, its text) added.
fn corpus_with(edits: &[(&str, &str, &str)], extra: &[(&str, String)]) -> Workspace {
    let source =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/tide_corpus/current");
    let fs = Arc::new(MemoryFs::new());
    for today in [
        ".opentide/configurations",
        "objects/threats",
        "objects/objectives",
        "objects/rules",
    ] {
        let mut found = Vec::new();
        files(&source.join(today), Path::new(""), &mut found);
        let base = Path::new("/ws").join(today);
        fs.create_dir(&base);
        for (relative, mut text) in found {
            let path = base.join(relative);
            for (file, find, replace) in edits {
                if path == Path::new(file) {
                    assert_eq!(text.matches(find).count(), 1, "{find:?} in {file}");
                    text = text.replace(find, replace);
                }
            }
            if let Some(parent) = path.parent() {
                fs.create_dir(parent);
            }
            fs.write(&path, text);
        }
    }
    for (path, text) in extra {
        fs.write(Path::new(path), text.clone());
    }
    Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .unwrap()
}

fn validate(ws: &Workspace, check: Option<Check>) -> Validation {
    ws.validate(&ValidateOptions {
        check,
        compile_check: Some(&Compilers),
        drift_policy: None,
        ..ValidateOptions::default()
    })
}

fn codes(validation: &Validation) -> Vec<&str> {
    validation
        .report
        .issues
        .iter()
        .map(|issue| issue.code.as_str())
        .collect()
}

const NO_GROUPING: (&str, &str, &str) = (
    SENTINEL_RULE,
    "\n      alert:\n        enabled: false\n",
    "\n",
);

#[test]
fn the_corpus_compiles() {
    let validation = validate(&corpus(&[]), None);
    assert!(validation.report.ok, "{:?}", codes(&validation));
}

#[test]
fn a_rule_sentinel_cannot_compile_fails_validate() {
    let ws = corpus(&[NO_GROUPING]);
    let validation = validate(&ws, None);
    assert_eq!(codes(&validation), ["compile_missing_field"]);
    assert_eq!(validation.exit_code(), 1);
    let issue = &validation.report.issues[0];
    assert_eq!(issue.object_uuid, SENTINEL_UUID);
    assert_eq!(issue.object_type, "rule");
    assert_eq!(issue.file_path.as_deref(), Some(Path::new(SENTINEL_RULE)));
    assert_eq!(
        issue.field_path,
        ["configurations", "sentinel", "grouping", "alert"]
    );
    assert_eq!(
        issue.message,
        "configurations.sentinel.grouping.alert is missing"
    );
    assert_eq!(
        issue.suggestion.as_deref(),
        Some("Sentinel deploy requires incident grouping (grouping.alert.enabled)")
    );
    assert_eq!(
        issue.context.get("platform").and_then(ContextValue::as_str),
        Some("sentinel")
    );
    // The deepest key the file has: `grouping`, line 37 (36 from 0).
    assert_eq!(issue.yaml_line, Some(36));
    assert_eq!((issue.line, issue.column), (Some(37), Some(5)));
    // The compile check is the `schema` check's, so a compile code fails it
    // and no other (#1909; 0.23.0 reported it `passed`).
    assert_eq!(statuses(&validation), schema_failed());
}

/// `checks`, as (check, status) pairs.
fn statuses(validation: &Validation) -> Vec<(Check, &'static str)> {
    validation.checks.clone()
}

/// The default checks' statuses of a run only `schema` fails.
fn schema_failed() -> Vec<(Check, &'static str)> {
    Check::DEFAULT
        .into_iter()
        .map(|check| {
            (
                check,
                if check == Check::Schema {
                    "failed"
                } else {
                    "passed"
                },
            )
        })
        .collect()
}

/// A stand-in compiler that refuses every rule once under each code the
/// compilers have.
struct EveryCode;

impl CompileCheck for EveryCode {
    fn check(
        &self,
        _ws: &Workspace,
        rules: &[CompileRule<'_>],
        _enabled: &std::collections::BTreeSet<String>,
    ) -> Vec<Vec<CompileFailure>> {
        rules
            .iter()
            .map(|_| {
                opentide_compile::rule::codes::ALL
                    .iter()
                    .map(|code| CompileFailure {
                        platform: "sentinel".to_owned(),
                        code: (*code).to_owned(),
                        message: format!("{code} here"),
                        hint: None,
                        field_path: Vec::new(),
                    })
                    .collect()
            })
            .collect()
    }
}

/// Each code of the compilers' list fails the `schema` check, not only the
/// three the corpus edits reach (#1909).
#[test]
fn every_compile_code_fails_the_schema_check() {
    for code in opentide_compile::rule::codes::ALL {
        struct One(&'static str);
        impl CompileCheck for One {
            fn check(
                &self,
                ws: &Workspace,
                rules: &[CompileRule<'_>],
                enabled: &std::collections::BTreeSet<String>,
            ) -> Vec<Vec<CompileFailure>> {
                let mut found = EveryCode.check(ws, rules, enabled);
                for failures in &mut found {
                    failures.retain(|failure| failure.code == self.0);
                }
                found
            }
        }
        let validation = corpus(&[]).validate(&ValidateOptions {
            compile_check: Some(&One(code)),
            drift_policy: None,
            ..ValidateOptions::default()
        });
        assert!(
            codes(&validation).iter().all(|found| *found == code) && !codes(&validation).is_empty(),
            "{code}: {:?}",
            codes(&validation)
        );
        assert_eq!(statuses(&validation), schema_failed(), "{code}");
    }
}

#[test]
fn the_codes_are_the_compilers() {
    for (edit, code, field_path) in [
        (
            (
                SENTINEL_RULE,
                "      suppression: false\n",
                "      suppression: true\n",
            ),
            "compile_invalid_value",
            &["configurations", "sentinel", "alert", "suppression"][..],
        ),
        (
            (
                SENTINEL_RULE,
                "\nresponse:\n  alert_severity: High\n",
                "\nresponse:\n",
            ),
            "compile_empty_block",
            &["response"][..],
        ),
    ] {
        let validation = validate(&corpus(&[edit]), None);
        assert_eq!(codes(&validation), [code]);
        assert_eq!(validation.report.issues[0].field_path, field_path);
    }
}

/// The snapshot of tenant `staging` (`opentide sync sysdig`), whose policy 7
/// has type `kind`.
fn snapshot(kind: &str) -> Vec<(&'static str, String)> {
    let folder = "/ws/.opentide/catalogs/sysdig/staging";
    let leaked =
        |file: &str| -> &'static str { Box::leak(format!("{folder}/{file}").into_boxed_str()) };
    vec![
        (
            leaked("meta.json"),
            r#"{"taken": "t", "tenant": "staging", "url": "https://s.example"}"#.to_owned(),
        ),
        (
            leaked("policies.json"),
            format!(
                r#"[{{"enabled": true, "id": 7, "managed": false, "name": "p", "type": "{kind}"}}]"#
            ),
        ),
        (leaked("rules.json"), "[]".to_owned()),
        (leaked("macros.json"), "[]".to_owned()),
        (leaked("lists.json"), "[]".to_owned()),
    ]
}

/// sysdig-1.1, Requirements: with a tenant configured, validation resolves a
/// new rule's policies on each tenant it reaches, where the tenant's snapshot
/// gives the policy types. The corpus's syscall rule on a tenant that lists
/// only policy 7, an `okta` policy on the tenant, would join none:
/// `sysdig_policy_required`, at the block's `policies`. A `falco` policy
/// passes, and a tenant without a snapshot is not asked: the type is the
/// tenant's to say. A tenant whose strategies the rule's status does not
/// reach is not asked either.
#[test]
fn a_sysdig_rule_no_tenant_policy_holds_fails_validate() {
    const SYSDIG_TENANT: &str = "/ws/.opentide/configurations/platforms/sysdig.toml";
    let no_edit: [(&str, &str, &str); 0] = [];
    let validation = validate(&corpus_with(&no_edit, &snapshot("okta")), None);
    assert_eq!(codes(&validation), ["sysdig_policy_required"]);
    let issue = &validation.report.issues[0];
    assert_eq!(issue.field_path, ["configurations", "sysdig", "policies"]);
    assert!(issue.message.contains("type falco"), "{}", issue.message);
    assert!(codes(&validate(&corpus_with(&no_edit, &snapshot("falco")), None)).is_empty());
    assert!(codes(&validate(&corpus(&no_edit), None)).is_empty());
    // A tenant that lists no policy at all is the certain case, reported
    // with no snapshot to say.
    let none = (
        SYSDIG_TENANT,
        "\n[[tenants.setup.policies]]\nid = 7\nname = \"opentide managed detections\"",
        "",
    );
    let validation = validate(&corpus(&[none]), None);
    assert_eq!(codes(&validation), ["sysdig_policy_required"]);
    assert!(
        !validation.report.issues[0].message.contains("snapshot"),
        "{}",
        validation.report.issues[0].message
    );
    // The same tenant, taking only RELEASE: the STAGING rule never reaches it.
    let release_only = (
        SYSDIG_TENANT,
        "strategies = [\"PREVIEW\"]",
        "strategies = [\"RELEASE\"]",
    );
    assert!(
        codes(&validate(
            &corpus_with(&[release_only], &snapshot("okta")),
            None
        ))
        .is_empty()
    );
}

/// sysdig-1.1, Tenant policy checks: each policy the tenant lists is checked
/// once against its snapshot, whatever the rules: an id the snapshot lacks is
/// the warning `sysdig_policy_missing`, a Sysdig-managed one the error
/// `sysdig_policy_managed`; a tenant without a snapshot is not checked.
#[test]
fn the_tenants_listed_policies_are_checked_once_from_the_snapshot() {
    let no_edit: [(&str, &str, &str); 0] = [];
    let folder = "/ws/.opentide/catalogs/sysdig/staging";
    let with = |policies: &str| {
        let mut files = snapshot("falco");
        files.retain(|(path, _)| !path.ends_with("policies.json"));
        files.push((
            Box::leak(format!("{folder}/policies.json").into_boxed_str()),
            policies.to_owned(),
        ));
        corpus_with(&no_edit, &files)
    };
    let warned = |validation: &Validation| -> Vec<String> {
        let mut found: Vec<String> = validation
            .report
            .warnings
            .iter()
            .map(|warning| warning.code.clone())
            .filter(|code| code.starts_with("sysdig_policy_"))
            .collect();
        found.sort_unstable();
        found
    };
    // The corpus rule then also joins no policy of the type: its own error.
    let missing = validate(&with("[]"), None);
    assert_eq!(warned(&missing), ["sysdig_policy_missing"]);
    let warning = &missing.report.warnings[0];
    assert_eq!(
        warning.field_path,
        ["tenants", "0", "setup", "policies", "0", "id"]
    );
    let managed = validate(
        &with(
            r#"[{"enabled": true, "id": 7, "managed": true, "name": "opentide managed detections", "type": "falco"}]"#,
        ),
        None,
    );
    assert!(codes(&managed).contains(&"sysdig_policy_managed"));
    assert!(!managed.report.ok);
    let renamed = validate(
        &with(
            r#"[{"enabled": false, "id": 7, "managed": false, "name": "other", "type": "falco"}]"#,
        ),
        None,
    );
    assert_eq!(
        warned(&renamed),
        ["sysdig_policy_disabled", "sysdig_policy_renamed"]
    );
    assert!(
        codes(&validate(&corpus(&no_edit), None)).is_empty(),
        "no snapshot"
    );
}

#[test]
fn only_a_clean_run_compiles() {
    // KG-10: an unrelated error elsewhere hides every compile finding.
    let ws = corpus(&[
        NO_GROUPING,
        (
            "/ws/objects/rules/rule-0002-defender-kql.yaml",
            "  tlp: clear\n",
            "  tlp: clearr\n",
        ),
    ]);
    assert_eq!(codes(&validate(&ws, None)), ["vocab_unknown"]);
}

#[test]
fn only_what_a_deploy_compiles_is_compiled() {
    // An inert status, a disabled platform, a run without the schema check
    // and a host without the compilers compile nothing.
    let design = (
        SENTINEL_RULE,
        "    status: STAGING\n",
        "    status: DESIGN\n",
    );
    assert!(validate(&corpus(&[NO_GROUPING, design]), None).report.ok);
    let disabled = (
        "/ws/.opentide/configurations/platforms/sentinel.toml",
        "enabled = true",
        "enabled = false",
    );
    let validation = validate(&corpus(&[NO_GROUPING, disabled]), None);
    assert!(
        !codes(&validation).contains(&"compile_missing_field"),
        "{:?}",
        codes(&validation)
    );
    let ws = corpus(&[NO_GROUPING]);
    assert!(validate(&ws, Some(Check::Queries)).report.ok);
    assert_eq!(
        codes(&validate(&ws, Some(Check::Schema))),
        ["compile_missing_field"]
    );
    assert!(ws.validate(&ValidateOptions::default()).report.ok);
}

/// The fixture's HarfangLab YARA rule, named `name` and with the uuid `uuid`.
fn harfanglab_yara(name: &str, uuid: &str) -> String {
    let text = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/fixtures/harfanglab/harfanglab-yara.yaml"),
    )
    .unwrap();
    text.replace("HarfangLab YARA platform block", name)
        .replace("00000000-0000-4000-8003-000000000018", uuid)
}

/// Two HarfangLab rules of one YARA name (`a b`, `a-b`) each fail validate's
/// compile check, naming both; a third of another name does not (#3267).
#[test]
fn two_harfanglab_rules_of_one_yara_name_fail_validate() {
    let (a, b, c) = (
        "00000000-0000-4000-8003-0000000000a1",
        "00000000-0000-4000-8003-0000000000a2",
        "00000000-0000-4000-8003-0000000000a3",
    );
    let ws = corpus_with(
        &[],
        &[
            ("/ws/objects/rules/a.yaml", harfanglab_yara("a b", a)),
            ("/ws/objects/rules/b.yaml", harfanglab_yara("a-b", b)),
            ("/ws/objects/rules/c.yaml", harfanglab_yara("a c", c)),
        ],
    );
    let validation = validate(&ws, None);
    let clashes: Vec<_> = validation
        .report
        .issues
        .iter()
        .filter(|issue| issue.code == "compile_failed")
        .collect();
    let mut uuids: Vec<&str> = clashes
        .iter()
        .map(|issue| issue.object_uuid.as_str())
        .collect();
    uuids.sort_unstable();
    assert_eq!(uuids, [a, b], "{:?}", codes(&validation));
    for issue in clashes {
        let message = format!("{issue:?}");
        for part in [a, b, "\\\"a b\\\"", "\\\"a-b\\\"", "`a_b`"] {
            assert!(message.contains(part), "{part}: {message}");
        }
    }
    assert_eq!(validation.exit_code(), 1);
}

// --- backtest.toml against the catalogue (#3635) ---------------------------------------------

const BACKTEST_FILE: &str = "/ws/.opentide/configurations/backtest.toml";
const SENTINEL_FILE: &str = "/ws/.opentide/configurations/platforms/sentinel.toml";

/// The corpus with one Sentinel tenant, `sentinel-prod`, and `backtest.toml`
/// holding `text`.
fn with_backtest(text: &str) -> Workspace {
    let platform = "[platform]\nenabled = true\nname = \"Microsoft Sentinel\"\n\n[[tenants]]\nname = \"sentinel-prod\"\n";
    corpus_with(
        &[],
        &[
            (SENTINEL_FILE, platform.to_owned()),
            (BACKTEST_FILE, text.to_owned()),
        ],
    )
}

fn backtest_validate(ws: &Workspace) -> Validation {
    ws.validate(&ValidateOptions {
        check: Some(Check::Configuration),
        compile_check: Some(&Compilers),
        today: Some(jiff::civil::date(2026, 12, 13)),
        ..ValidateOptions::default()
    })
}

fn backtest_findings(validation: &Validation) -> Vec<(String, Vec<String>, bool)> {
    validation
        .report
        .issues
        .iter()
        .chain(&validation.report.warnings)
        .filter(|issue| issue.code.starts_with("backtest_"))
        .map(|issue| {
            (
                issue.code.clone(),
                issue.field_path.clone(),
                issue.file_path.as_deref() == Some(Path::new(BACKTEST_FILE)),
            )
        })
        .collect()
}

#[test]
fn a_sound_budget_file_has_no_catalogue_finding() {
    let ws = with_backtest(&format!(
        "[[overrides]]\nname = \"high\"\nconditions = {{ severity = [\"High\"], tenants = [\"sentinel-prod\"], platforms = [\"sentinel\"], status = [\"STAGING\"] }}\ndaily_mean = 2\ndaily_peak = 10\n\n\
         [[exceptions]]\nname = \"DET-1\"\nrule = \"{SENTINEL_UUID}\"\ntenants = [\"sentinel-prod\"]\ndaily_mean = 6\ndaily_peak = 30\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n"
    ));
    assert_eq!(backtest_findings(&backtest_validate(&ws)), vec![]);
}

#[test]
fn the_catalogue_codes_are_found_in_the_workspace_file_at_the_entry() {
    let ws = with_backtest(&format!(
        "[[overrides]]\nname = \"fine\"\nconditions = {{ severity = [\"Low\"] }}\ndaily_mean = 1\ndaily_peak = 5\n\n\
         [[overrides]]\nname = \"lowercase\"\nconditions = {{ severity = [\"High\", \"high\"] }}\ndaily_mean = 2\ndaily_peak = 10\n\n\
         [[exceptions]]\nname = \"loud\"\nrule = \"{SENTINEL_UUID}\"\ntenants = [\"sentinel-prod\", \"gone\"]\ndaily_mean = 60\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n\n\
         [[exceptions]]\nname = \"twice\"\nrule = \"{SENTINEL_UUID}\"\ntenants = [\"sentinel-prod\"]\ndaily_mean = 3\ndaily_peak = 9\nreason = \"r\"\nowner = \"o\"\nexpires = 2027-01-15\n"
    ));
    let path = |parts: &[&str]| parts.iter().map(|p| (*p).to_owned()).collect::<Vec<_>>();
    assert_eq!(
        backtest_findings(&backtest_validate(&ws)),
        [
            // `validate` lists its findings by file, then key path.
            (
                "backtest_peak_below_mean".to_owned(),
                path(&["exceptions", "0", "daily_mean"]),
                true
            ),
            (
                "backtest_exception_overlap".to_owned(),
                path(&["exceptions", "1"]),
                true
            ),
            (
                "backtest_unknown_selector".to_owned(),
                path(&["overrides", "1", "conditions", "severity", "1"]),
                true
            ),
            // The warning is listed after the errors.
            (
                "backtest_exception_stale".to_owned(),
                path(&["exceptions", "0", "tenants", "1"]),
                true
            ),
        ]
    );
}

#[test]
fn a_file_with_an_error_of_its_own_runs_no_catalogue_check() {
    let ws = with_backtest(
        "[[overrides]]\nname = \"lowercase\"\nconditions = { severity = [\"high\"] }\ndaily_mean = 2\ndaily_peak = 10\n\n[budget]\nbreach = \"fail\"\n",
    );
    let found = backtest_findings(&backtest_validate(&ws));
    assert_eq!(
        found
            .iter()
            .map(|(code, _, _)| code.as_str())
            .collect::<Vec<_>>(),
        ["backtest_invalid_value"]
    );
}

#[test]
fn a_host_without_the_hook_reports_no_catalogue_code() {
    struct Silent;
    impl CompileCheck for Silent {
        fn check(
            &self,
            _: &Workspace,
            rules: &[CompileRule<'_>],
            _: &std::collections::BTreeSet<String>,
        ) -> Vec<Vec<CompileFailure>> {
            rules.iter().map(|_| Vec::new()).collect()
        }
    }
    let ws = with_backtest(
        "[[overrides]]\nname = \"lowercase\"\nconditions = { severity = [\"high\"] }\ndaily_mean = 2\ndaily_peak = 10\n",
    );
    let validation = ws.validate(&ValidateOptions {
        check: Some(Check::Configuration),
        compile_check: Some(&Silent),
        today: Some(jiff::civil::date(2026, 12, 13)),
        ..ValidateOptions::default()
    });
    assert_eq!(backtest_findings(&validation), vec![]);
}

/// RFC 0025: what only the compiled query shows of an exclusion fails
/// validate, on the key it is in.
#[test]
fn an_exclusion_the_compiled_query_refuses_fails_validate() {
    let excluding = |entry: &str| {
        let find = "    scheduling:\n      frequency: PT1H";
        let replace = format!(
            "    exclusions:\n      - name: a\n        reason: r\n        owner: o\n{entry}{find}"
        );
        corpus(&[(SENTINEL_RULE, find, &replace)])
    };
    let found = |entry: &str| {
        let validation = validate(&excluding(entry), None);
        validation
            .report
            .issues
            .iter()
            .map(|issue| (issue.code.clone(), issue.field_path.join(".")))
            .collect::<Vec<_>>()
    };
    assert_eq!(found("        raw: '| where EventID != 1'\n"), []);
    for (entry, code, key) in [
        ("        raw: '| take 1'\n", "exclusion_not_a_filter", "raw"),
        // The form before exclusions 1.0 is not read as `raw`.
        (
            "        query: '| where EventID != 1'\n",
            "exclusion_invalid",
            "query",
        ),
        ("        raw: '| where ('\n", "exclusion_query", "raw"),
    ] {
        assert_eq!(
            found(entry),
            [(
                code.to_owned(),
                format!("configurations.sentinel.exclusions.0.{key}")
            )],
            "{entry}"
        );
    }
}

#[test]
fn a_misspelt_key_hides_no_finding_that_needs_the_configuration() {
    // A run refuses the file (#5167); `validate` reports the key beside the rest.
    let misspelt = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"sentinel-prod\"\n\
                    strategis = [\"PREVIEW\"]\n";
    let rules = corpus_with(&[NO_GROUPING], &[(SENTINEL_FILE, misspelt.to_owned())]);
    assert_eq!(
        codes(&validate(&rules, Some(Check::Schema))),
        ["compile_missing_field"]
    );
    let budget = "[[overrides]]\nname = \"gone\"\nconditions = { tenants = [\"gone\"] }\n\
                  daily_mean = 1\ndaily_peak = 5\n";
    let found = |platform: &str| {
        let ws = corpus_with(
            &[],
            &[
                (SENTINEL_FILE, platform.to_owned()),
                (BACKTEST_FILE, budget.to_owned()),
            ],
        );
        backtest_findings(&backtest_validate(&ws))
    };
    assert_eq!(found(misspelt).len(), 1);
    assert_eq!(
        found(misspelt),
        found(&misspelt.replace("strategis", "strategies"))
    );
}
