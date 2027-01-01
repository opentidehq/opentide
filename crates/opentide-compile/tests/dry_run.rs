//! `deploy --dry-run`'s result over an in-memory workspace: selection by
//! strategy, tenants, deployment state, skipped blocks, refused vendor ids,
//! unset variables and the usage failures.
#![expect(
    clippy::unwrap_used,
    reason = "test helpers: every workspace here opens"
)]

use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::Owned;
use opentide_compile::dry_run::{self, Outcome, Request, UsageCode};
use opentide_compile::plan::Scope;
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};

fn rule(uuid: &str, platform: &str, status: &str, extra: &str) -> String {
    format!(
        "name: Rule {uuid}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\ndescription: d\n\
         configurations:\n  {platform}:\n    status: {status}\n{extra}"
    )
}

fn workspace(files: &[(&str, &str)]) -> Workspace {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    for (path, text) in files {
        fs.write(format!("/ws/{path}"), *text);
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

fn run(workspace: &Workspace, request: Request, set: &[&str]) -> Outcome {
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap()
    // As `opentide deploy --dry-run` reads the tenants' snapshots.
    .with_sysdig_policy_types(opentide_workspace::catalogs::sysdig::policy_types(
        workspace.fs().as_ref(),
        workspace.root(),
    ));
    let changed =
        |_: &std::path::Path, _: &str| -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            Err("no git here".to_owned().into())
        };
    let is_set = |name: &str| set.contains(&name);
    dry_run::run(workspace, &owned, &request, &changed, &is_set)
}

fn all(strategies: &[&str]) -> Request {
    Request {
        records_inflight: false,
        strategies: strategies.iter().map(|s| (*s).to_owned()).collect(),
        all: true,
        cwd: PathBuf::from("/ws"),
        ..Request::default()
    }
}

fn text(outcome: &Outcome, key: &str) -> String {
    outcome
        .payload
        .get(key)
        .map(opentide_compile::Json::to_compact)
        .unwrap_or_default()
}

/// The keys a Microsoft Defender block requires, then `extra`.
fn defender(extra: &str) -> String {
    format!("    query: DeviceEvents\n    schedule:\n      frequency: 1H\n{extra}")
}

const DEFENDER: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\n\
    tenant_id = \"$DEFENDER_TENANT\"\nclient_id = \"$DEFENDER_CLIENT\"\n\n[[tenants]]\n\
    name = \"two\"\ndescription = \"d\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\nssl = true\n";

#[test]
fn a_preview_run_plans_an_upsert_of_each_rule_by_its_uuid() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "STAGING",
                &defender(""),
            ),
        ),
        (
            "objects/rules/b.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000b",
                "microsoft_defender",
                "STAGING",
                &defender(""),
            ),
        ),
    ]);
    let outcome = run(&ws, all(&["preview"]), &["DEFENDER_CLIENT"]);
    assert_eq!(outcome.exit_code, 0);
    assert_eq!(
        text(&outcome, "message"),
        "\"Plan: 0 to create, 0 to update, 2 to create or update, 0 to disable, 0 to delete\""
    );
    assert_eq!(
        text(&outcome, "tenants"),
        r#"{"microsoft_defender":{"one":["00000000-0000-4000-8000-00000000000a","00000000-0000-4000-8000-00000000000b"]}}"#
    );
    assert_eq!(
        text(&outcome, "warnings"),
        r#"["a real deploy would need $DEFENDER_TENANT, which is unset"]"#
    );
    assert_eq!(outcome.outcome_kind, Some("plan"));
    // Defender keeps no deployment state: a deploy's first request is the
    // PATCH of the rule `opentide-<uuid>` names (#1886: Graph refuses an id
    // that begins with a digit, as these uuids do).
    let body = |uuid: &str| {
        format!(
            r#"{{"displayName":"Rule {uuid}","description":"d","status":"enabled","queryCondition":{{"queryText":"DeviceEvents"}},"schedule":{{"frequency":"PT1H","lookback":"PT4H"}},"detectionAction":{{"alertTemplate":{{"title":"Rule {uuid}","description":"d","severity":"medium","recommendedActions":"","entityMappings":{{"hosts":[],"accounts":[],"mailboxes":[],"files":[],"processes":[],"ips":[],"urls":[],"dns":[],"registryValues":[],"mailMessages":[],"mailClusters":[],"cloudApplications":[],"oAuthApplications":[],"securityGroups":[],"azureResources":[],"amazonResources":[],"googleCloudResources":[]}},"customDetails":{{}},"eventGroupingKind":"alertPerEvent"}},"automatedActions":{{"isolateDevices":[],"collectInvestigationPackages":[],"runAntivirusScans":[],"initiateInvestigations":[],"restrictAppExecutions":[],"allowFiles":[],"blockFiles":[],"stopAndQuarantineFiles":[],"disableUsers":[],"forceUserPasswordResets":[],"markUsersAsCompromised":[],"softDeleteEmails":[],"hardDeleteEmails":[],"moveEmailsToDeletedItems":[],"moveEmailsToInbox":[],"moveEmailsToJunk":[]}},"organizationalScope":{{"deviceGroups":[]}},"incidentConfiguration":{{"isExcludedFromIncidentCorrelation":false}}}}}}"#
        )
    };
    let (a, b) = (
        "00000000-0000-4000-8000-00000000000a",
        "00000000-0000-4000-8000-00000000000b",
    );
    let endpoint = "https://graph.microsoft.com/beta/security/rules/detectionRules";
    assert_eq!(
        text(&outcome, "payloads"),
        format!(
            r#"{{"microsoft_defender":[{{"uuid":"{a}","name":"Rule {a}","api_request":[{{"method":"PATCH","url":"{endpoint}/opentide-{a}","body":{}}}],"tenant":"one","bodies":{{"one":[{{"method":"PATCH","url":"{endpoint}/opentide-{a}","body":{}}}]}}}},{{"uuid":"{b}","name":"Rule {b}","api_request":[{{"method":"PATCH","url":"{endpoint}/opentide-{b}","body":{}}}],"tenant":"one","bodies":{{"one":[{{"method":"PATCH","url":"{endpoint}/opentide-{b}","body":{}}}]}}}}]}}"#,
            body(a),
            body(a),
            body(b),
            body(b)
        )
    );
}

const TWO_STRATEGIES: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\n\
    description = \"d\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\n\
    tenant_id = \"$X\"\nclient_id = \"c\"\n\n[[tenants]]\nname = \"prod\"\n\
    description = \"d\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\nssl = true\n\
    tenant_id = \"$Y\"\nclient_id = \"c\"\n";

#[test]
fn the_unset_variable_warning_counts_only_the_tenants_the_plan_reaches() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            TWO_STRATEGIES,
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "STAGING",
                &defender(""),
            ),
        ),
    ]);
    // A PREVIEW plan reaches `lab` only: `$Y` is prod's, not this run's.
    let outcome = run(&ws, all(&["preview"]), &[]);
    assert_eq!(
        text(&outcome, "tenants"),
        r#"{"microsoft_defender":{"lab":["00000000-0000-4000-8000-00000000000a"]}}"#
    );
    assert_eq!(
        text(&outcome, "warnings"),
        r#"["a real deploy would need $X, which is unset"]"#
    );
    // A plan that routes no rule needs no variable at all.
    let empty = run(&ws, all(&["release"]), &[]);
    assert!(
        !text(&empty, "warnings").contains("a real deploy would need"),
        "{}",
        text(&empty, "warnings")
    );
}

#[test]
fn a_defender_rules_alert_techniques_are_in_the_dry_runs_request() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "STAGING",
                &defender("    alert:\n      techniques: [T1528, T1059.001]\n"),
            ),
        ),
    ]);
    let outcome = run(&ws, all(&["preview"]), &["DEFENDER_CLIENT"]);
    assert_eq!(outcome.exit_code, 0);
    let payloads = text(&outcome, "payloads");
    assert!(
        payloads.contains(
            r#""tactics":[{"tactic":"Execution","techniques":[{"technique":"T1059","subTechniques":["T1059.001"]}]},{"tactic":"CredentialAccess","techniques":[{"technique":"T1528"}]}]"#
        ),
        "{payloads}"
    );
}

#[test]
fn blocks_no_run_deploys_are_counted_and_a_release_run_retires() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "PRODUCTION",
                &defender(""),
            ),
        ),
        (
            "objects/rules/b.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000b",
                "microsoft_defender",
                "DISABLED",
                &defender(""),
            ),
        ),
    ]);
    let preview = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(text(&preview, "status"), "\"skipped\"");
    assert_eq!(
        preview.outcome_line.as_deref(),
        Some("No rule has a status PREVIEW deploys · 1 rule in PRODUCTION")
    );
    let release = run(
        &ws,
        Request {
            keep_deprecated: Some(true),
            ..all(&["RELEASE"])
        },
        &[],
    );
    assert_eq!(
        text(&release, "message"),
        "\"Plan: 0 to create, 0 to update, 1 to create or update, 1 to disable, 0 to delete\""
    );
}

/// Under `--platform`, the blocks a status kept out are that platform's
/// only: another platform's PRODUCTION block is not "not in the plan" of a
/// PREVIEW run of this one (#1662, D11).
#[test]
fn a_platform_run_counts_only_its_own_blocks_as_left_out() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            ".opentide/configurations/platforms/sentinel.toml",
            "[platform]\nenabled = true\n",
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "STAGING",
                &defender(""),
            ),
        ),
        (
            "objects/rules/b.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000b",
                "sentinel",
                "PRODUCTION",
                "",
            ),
        ),
    ]);
    let all_platforms = run(&ws, all(&["PREVIEW"]), &[]);
    assert!(
        text(&all_platforms, "detail").contains("not in the plan: 1 rule in PRODUCTION"),
        "{}",
        text(&all_platforms, "detail")
    );
    let defender = run(
        &ws,
        Request {
            platform: Some("microsoft_defender".to_owned()),
            ..all(&["PREVIEW"])
        },
        &[],
    );
    assert_eq!(text(&defender, "detail"), "");
    assert_eq!(text(&defender, "skipped"), "");
}

#[test]
fn a_rule_with_a_vendor_id_is_refused_and_fails_the_run() {
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            "objects/rules/a.yaml",
            &rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                "STAGING",
                "    rule_id: 7\n",
            ),
        ),
    ]);
    let outcome = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(outcome.exit_code, 1);
    assert!(
        text(&outcome, "message")
            .contains("external_id_in_rule: 1 rule(s) still carry vendor rule ids")
    );
}

#[test]
fn usage_failures_name_the_option() {
    let ws = workspace(&[]);
    let missing = run(&ws, all(&[]), &[]);
    assert_eq!(missing.exit_code, 2);
    assert_eq!(
        missing.usage.as_ref().unwrap().code,
        UsageCode::MissingOption
    );
    assert_eq!(missing.usage.unwrap().code.as_str(), "usage_missing_option");
    for none in [&[""][..], &[","], &["", " , "]] {
        let usage = run(&ws, all(none), &[]).usage.unwrap();
        assert_eq!(usage.code, UsageCode::MissingOption, "{none:?}");
    }
    assert!(run(&ws, all(&["", "PREVIEW,"]), &[]).usage.is_none());
    let typo = run(&ws, all(&["PREVEW"]), &[]);
    let usage = typo.usage.unwrap();
    assert_eq!(usage.code.as_str(), "usage_invalid_choice");
    assert_eq!(usage.code, UsageCode::InvalidChoice);
    assert_eq!(usage.suggestion.as_deref(), Some("PREVIEW"));
    let removed = run(
        &ws,
        Request {
            removed_plan: Some("STAGING".into()),
            ..all(&["PREVIEW"])
        },
        &[],
    );
    let usage = removed.usage.unwrap();
    assert_eq!(usage.code, UsageCode::InvalidValue);
    assert_eq!(usage.code.as_str(), "usage_invalid_value");
}

/// The suggestion is for the first value that is no strategy; with none such,
/// there is nothing to suggest.
#[test]
fn a_strategy_is_suggested_only_for_a_value_that_is_none() {
    let suggest = |values: &[&str]| {
        let values: Vec<String> = values.iter().map(|value| (*value).to_owned()).collect();
        dry_run::strategy_suggestion(&values)
    };
    assert_eq!(suggest(&["preview, RELEASE", ""]), None);
    assert_eq!(
        suggest(&["release", "preview,PREVEW"]).as_deref(),
        Some("PREVIEW")
    );
}

#[test]
fn a_selection_that_matches_nothing_fails() {
    let ws = workspace(&[(
        "objects/rules/a.yaml",
        &rule(
            "00000000-0000-4000-8000-00000000000a",
            "sentinel",
            "STAGING",
            "",
        ),
    )]);
    let outcome = run(
        &ws,
        Request {
            all: false,
            uuids: vec!["00000000-0000-4000-8000-00000000000A".into(), "nope".into()],
            files: vec!["missing.yaml".into()],
            ..all(&["PREVIEW"])
        },
        &[],
    );
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(
        text(&outcome, "message"),
        "\"No rule file directly in objects/rules matched: missing.yaml, nope\""
    );
}

/// What a `--uuid` selects (RFC 0011, #4071): the argument is typed, so the blanks around it go
/// and ASCII letters compare without regard to case; the file's own UUID is compared as written,
/// so a padded one is matched by no argument, and a letter beyond ASCII is its own.
#[test]
fn a_uuid_argument_matches_the_files_own_uuid_by_ascii_fold_without_trimming_the_file() {
    let plain = "00000000-0000-4000-8000-00000000000a";
    let selected = |files: &[(&str, &str)], uuid: &str| {
        let ws = workspace(files);
        let outcome = run(
            &ws,
            Request {
                all: false,
                uuids: vec![uuid.to_owned()],
                ..all(&["PREVIEW"])
            },
            &[],
        );
        // A selection that matches nothing is the one that fails with this message.
        !text(&outcome, "message").contains("matched:")
    };
    let file = rule(plain, "sentinel", "STAGING", "");
    let files = [("objects/rules/a.yaml", file.as_str())];
    assert!(selected(&files, plain));
    assert!(selected(&files, &plain.to_uppercase()));
    assert!(selected(&files, &format!(" {plain}\t")));
    assert!(!selected(&files, "00000000-0000-4000-8000-00000000000b"));
    // A UUID the file writes with blanks around it is the file's own name for itself.
    let padded = rule(&format!("'  {plain} '"), "sentinel", "STAGING", "");
    let files = [("objects/rules/a.yaml", padded.as_str())];
    assert!(
        !selected(&files, plain),
        "the argument names the unpadded UUID"
    );
    assert!(!selected(&files, &format!(" {plain} ")));
    // `X-\u{c9}` and `x-\u{e9}` are two UUIDs.
    let accented = rule("X-\u{c9}", "sentinel", "STAGING", "");
    let files = [("objects/rules/a.yaml", accented.as_str())];
    assert!(selected(&files, "X-\u{c9}"));
    assert!(selected(&files, "x-\u{c9}"));
    assert!(!selected(&files, "x-\u{e9}"));
    assert!(!selected(&files, "X-\u{e9}"));
}

#[test]
fn a_selected_rule_without_a_status_fails_the_plan_and_keeps_the_scope() {
    let ws = workspace(&[(
        "objects/rules/a.yaml",
        "name: A\nmetadata:\n  uuid: 00000000-0000-4000-8000-00000000000a\n  schema: rule::1.0\n\
         description: d\nconfigurations:\n  sentinel:\n    query: x\n",
    )]);
    let selected = Request {
        all: false,
        uuids: vec!["00000000-0000-4000-8000-00000000000a".into()],
        ..all(&["PREVIEW"])
    };
    let outcome = run(&ws, selected, &[]);
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(
        text(&outcome, "message"),
        "\"\\\"A\\\" (00000000-0000-4000-8000-00000000000a): configurations.sentinel.status is \
         required for deployment\""
    );
    let keys: Vec<&String> = outcome.payload.keys().collect();
    assert_eq!(keys, ["status", "message", "scope"]);
    assert_eq!(text(&outcome, "scope"), "\"selected\"");
    // Without a selection, no scope.
    let outcome = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(outcome.exit_code, 1);
    assert!(!outcome.payload.contains_key("scope"));
}

#[test]
fn without_a_checkout_the_changed_rules_fail_with_the_baselines_message() {
    let ws = workspace(&[]);
    let outcome = run(
        &ws,
        Request {
            all: false,
            ..all(&["PREVIEW"])
        },
        &[],
    );
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(text(&outcome, "message"), "\"no git here\"");
}

const SYSDIG: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\n[tenants.setup]\nssl = true\nurl = \"https://s.example.org\"\n\
    api_token = \"$SYSDIG_TOKEN\"\n\
    [[tenants.setup.policies]]\nid = 7\n";

/// The snapshot of tenant `one` (`opentide sync sysdig`), whose policy 7 has
/// type `kind`.
fn snapshot(kind: &str) -> Vec<(String, String)> {
    let folder = ".opentide/catalogs/sysdig/one";
    let policies = format!(
        r#"[{{"enabled": true, "id": 7, "managed": false, "name": "p", "type": "{kind}"}}]"#
    );
    vec![
        (
            format!("{folder}/meta.json"),
            r#"{"taken": "t", "tenant": "one", "url": "https://s.example.org"}"#.to_owned(),
        ),
        (format!("{folder}/policies.json"), policies),
        (format!("{folder}/rules.json"), "[]".to_owned()),
        (format!("{folder}/macros.json"), "[]".to_owned()),
        (format!("{folder}/lists.json"), "[]".to_owned()),
    ]
}

/// sysdig-1.1, Policy resolution: on a tenant none of whose listed policies
/// has the rule's type in its snapshot, a rule whose block names none would
/// join no policy; the dry run reports it as `sysdig_policy_required` at the
/// block's `policies`, and a rule that names its own, or a tuning, compiles.
/// The type is the tenant's: a listed policy of the type passes, and a
/// tenant without a snapshot is not asked.
#[test]
fn a_sysdig_rule_that_would_join_no_policy_is_a_diagnostic_of_the_plan() {
    let rules = [
        (
            "objects/rules/none.yaml",
            rule(
                "00000000-0000-4000-8000-0000000000c1",
                "sysdig",
                "STAGING",
                "    condition: proc.name = x\n",
            ),
        ),
        (
            "objects/rules/own.yaml",
            rule(
                "00000000-0000-4000-8000-0000000000c2",
                "sysdig",
                "STAGING",
                "    condition: proc.name = y\n    policies: [7]\n",
            ),
        ),
        (
            "objects/rules/tuning.yaml",
            rule(
                "00000000-0000-4000-8000-0000000000c3",
                "sysdig",
                "STAGING",
                "    append_to_rule: Terminal shell in container\n    condition: and proc.name = z\n",
            ),
        ),
    ];
    let open = |snapshot: Vec<(String, String)>| {
        let mut files: Vec<(&str, &str)> =
            vec![(".opentide/configurations/platforms/sysdig.toml", SYSDIG)];
        files.extend(rules.iter().map(|(path, text)| (*path, text.as_str())));
        files.extend(
            snapshot
                .iter()
                .map(|(path, text)| (path.as_str(), text.as_str())),
        );
        workspace(&files)
    };
    let ws = open(snapshot("okta"));
    let outcome = run(&ws, all(&["PREVIEW"]), &["SYSDIG_TOKEN"]);
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(text(&outcome, "error"), "\"1 rule would fail to deploy\"");
    let diagnostics = text(&outcome, "diagnostics");
    assert!(
        diagnostics.contains("\"code\":\"sysdig_policy_required\""),
        "{diagnostics}"
    );
    assert!(
        diagnostics.contains("00000000-0000-4000-8000-0000000000c1"),
        "{diagnostics}"
    );
    // Policy 7 is a `falco` policy on the tenant: the rule joins it.
    let outcome = run(
        &open(snapshot("falco")),
        all(&["PREVIEW"]),
        &["SYSDIG_TOKEN"],
    );
    assert_eq!(outcome.exit_code, 0, "{}", text(&outcome, "diagnostics"));
    // No snapshot, no types: never a guess.
    let outcome = run(&open(Vec::new()), all(&["PREVIEW"]), &["SYSDIG_TOKEN"]);
    assert_eq!(outcome.exit_code, 0, "{}", text(&outcome, "diagnostics"));
}

#[test]
fn a_block_that_cannot_compile_is_a_diagnostic_of_the_plan() {
    let ws = workspace(&[
        (".opentide/configurations/platforms/sysdig.toml", SYSDIG),
        (
            "objects/rules/bad.yaml",
            &rule(
                "00000000-0000-4000-8000-0000000000b1",
                "sysdig",
                "STAGING",
                "    condition: proc.name = x\n    priority: urgent\n",
            ),
        ),
        (
            "objects/rules/good.yaml",
            &rule(
                "00000000-0000-4000-8000-0000000000b2",
                "sysdig",
                "STAGING",
                "    condition: proc.name = y\n",
            ),
        ),
    ]);
    let outcome = run(&ws, all(&["PREVIEW"]), &["SYSDIG_TOKEN"]);
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(text(&outcome, "status"), "\"failed\"");
    assert_eq!(text(&outcome, "error"), "\"1 rule would fail to deploy\"");
    // `file_path` is the platform's path, `\ws\objects\rules\bad.yaml` on
    // Windows, which JSON writes with each backslash doubled.
    assert_eq!(
        text(&outcome, "diagnostics").replace("\\\\", "/"),
        "[{\"code\":\"compile_failed\",\"severity\":\"error\",\"message\":\"Sysdig cannot \
         compile this rule: unknown priority \\\"URGENT\\\" (expected EMERGENCY, ALERT, \
         CRITICAL, ERROR, WARNING, NOTICE, INFORMATIONAL or DEBUG) (tenant 'one')\",\"help\":null,\"path\":\"objects/rules/bad.yaml\",\
         \"file_path\":\"/ws/objects/rules/bad.yaml\",\
         \"platform\":\"sysdig\",\"uuid\":\"00000000-0000-4000-8000-0000000000b1\",\
         \"name\":\"Rule 00000000-0000-4000-8000-0000000000b1\"}]"
    );
    let payloads = text(&outcome, "payloads");
    assert!(
        payloads
            .contains("\"api_request\":{\"name\":\"Rule 00000000-0000-4000-8000-0000000000b2\""),
        "{payloads}"
    );
}

#[test]
fn a_scope_failure_stops_the_run_with_its_own_exit_code() {
    let ws = workspace(&[(
        "objects/rules/a.yaml",
        &rule(
            "00000000-0000-4000-8000-00000000000a",
            "microsoft_defender",
            "STAGING",
            &defender(""),
        ),
    )]);
    let owned = Owned::new(&Vocabularies::bundled(), &ws.configuration().resolved).unwrap();
    let run_with = |exit_code: i32| {
        let changed = move |_: &std::path::Path,
                            _: &str|
              -> Result<(Scope, Option<String>), dry_run::ScopeError> {
            Err(dry_run::ScopeError {
                message: "OPENTIDE_PUSH_BASE=x is not an ancestor of HEAD (y)".to_owned(),
                exit_code,
            })
        };
        let request = Request {
            records_inflight: false,
            strategies: vec!["preview".to_owned()],
            cwd: PathBuf::from("/ws"),
            ..Request::default()
        };
        dry_run::run(&ws, &owned, &request, &changed, &|_: &str| false).exit_code
    };
    assert_eq!(run_with(2), 2);
    assert_eq!(run_with(1), 1);
}

/// A Defender platform file with one tenant whose `strategies` line is `line`
/// (#2517).
fn one_tenant(line: &str, status: &str) -> Vec<(&'static str, String)> {
    let config = format!(
        "[platform]\nenabled = true\n\n[[tenants]]\nname = \"solo\"\ndescription = \"d\"\n{line}\n\
         [tenants.setup]\nssl = true\n"
    );
    vec![
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            config,
        ),
        (
            "objects/rules/a.yaml",
            rule(
                "00000000-0000-4000-8000-00000000000a",
                "microsoft_defender",
                status,
                &defender(""),
            ),
        ),
    ]
}

/// Whether the tenant `solo` receives the rule under a run of `strategy`.
fn solo_reached(line: &str, strategy: &str) -> bool {
    // STAGING maps to PREVIEW and PRODUCTION to RELEASE: a run deploys its own.
    let status = if strategy == "preview" {
        "STAGING"
    } else {
        "PRODUCTION"
    };
    let files = one_tenant(line, status);
    let refs: Vec<(&str, &str)> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let outcome = run(&workspace(&refs), all(&[strategy]), &[]);
    text(&outcome, "tenants").contains("solo")
}

#[test]
fn a_tenant_whose_strategies_is_one_string_takes_that_strategy_only() {
    // The docs read `strategies = "PREVIEW"` as the one strategy (#2517).
    assert!(solo_reached(r#"strategies = "PREVIEW""#, "preview"));
    assert!(!solo_reached(r#"strategies = "PREVIEW""#, "release"));
    assert!(solo_reached(r#"strategies = " release ""#, "release"));
    assert!(!solo_reached(r#"strategies = " release ""#, "preview"));
}

#[test]
fn a_tenant_whose_strategies_is_a_list_takes_those_strategies() {
    assert!(solo_reached(r#"strategies = ["PREVIEW"]"#, "preview"));
    assert!(!solo_reached(r#"strategies = ["PREVIEW"]"#, "release"));
    assert!(solo_reached(
        r#"strategies = ["PREVIEW", "RELEASE"]"#,
        "release"
    ));
}

#[test]
fn a_tenant_without_strategies_takes_both() {
    assert!(solo_reached("", "preview"));
    assert!(solo_reached("", "release"));
}

/// #2937: `plan::targets`, the routing the deploy and the dry run share,
/// lists a rule the index does not hold and one whose status names no
/// strategy under `unrouted`, with why, in the rules' order, and two
/// tenants of one name receive each rule once.
#[test]
fn targets_lists_every_rule_it_does_not_send_and_each_rule_once_a_name() {
    let tenants = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
        description = \"d\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\n\n\
        [[tenants]]\nname = \"two\"\ndescription = \"d\"\nstrategies = [\"PREVIEW\"]\n\
        [tenants.setup]\nssl = true\n";
    let a = "00000000-0000-4000-8000-00000000000a";
    let b = "00000000-0000-4000-8000-00000000000b";
    let missing = "00000000-0000-4000-8000-0000000000ff";
    let workspace = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            tenants,
        ),
        (
            "objects/rules/a.yaml",
            &rule(a, "microsoft_defender", "STAGING", &defender("")),
        ),
        (
            "objects/rules/b.yaml",
            &rule(b, "microsoft_defender", "NOPE", &defender("")),
        ),
    ]);
    let mut owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )
    .unwrap();
    // A configuration with two tenants of one name is refused as it loads
    // (#4684), so the second is renamed once read.
    owned
        .config
        .platforms
        .get_mut("microsoft_defender")
        .unwrap()
        .tenants[1]
        .name = "one".to_owned();
    let deployment: indexmap::IndexMap<String, Vec<String>> = [(
        "microsoft_defender".to_owned(),
        vec![missing.to_owned(), a.to_owned(), b.to_owned()],
    )]
    .into_iter()
    .collect();
    let runs = [opentide_compile::strategy::StatusStrategy::Preview];
    let (targets, unrouted) =
        opentide_compile::plan::targets(&workspace, &owned, &deployment, &[], &runs, false);
    let sent: Vec<(&str, &Vec<String>)> = targets["microsoft_defender"]
        .iter()
        .map(|(name, rules)| (name.as_str(), rules))
        .collect();
    assert_eq!(sent, [("one", &vec![a.to_owned()])]);
    let listed: Vec<(&str, &str)> = unrouted
        .iter()
        .map(|(_, uuid, reason)| (uuid.as_str(), reason.as_str()))
        .collect();
    assert_eq!(listed[0], (missing, opentide_compile::plan::UNREAD_REASON));
    assert_eq!(listed[1].0, b);
    assert!(
        listed[1]
            .1
            .starts_with("not sent: Status \"NOPE\" is not defined"),
        "{}",
        listed[1].1
    );
    assert_eq!(listed.len(), 2);
}

/// #3149: a status YAML reads as a number (`status: 1`, a status
/// `deployment.toml` names `"1"` and maps to DELETION) is the change list's
/// `"1"`, as the routing reads it: the change is a delete. It read `""`:
/// `"status":"","action":"upsert"`, and the compile failed on `Status ""`.
#[test]
fn a_numeric_status_is_read_as_its_text_in_the_change_list() {
    let deployment = "[[statuses]]\nname = \"1\"\ndescription = \"d\"\nstrategy = \"DELETION\"\n";
    let tenants = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
        description = \"d\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\nssl = true\n";
    let a = "00000000-0000-4000-8000-00000000000a";
    let workspace = workspace(&[
        (".opentide/configurations/deployment.toml", deployment),
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            tenants,
        ),
        (
            "objects/rules/a.yaml",
            &rule(a, "microsoft_defender", "1", &defender("")),
        ),
    ]);
    let request = Request {
        keep_deprecated: Some(true),
        ..all(&["RELEASE"])
    };
    let outcome = run(&workspace, request, &[]);
    let changes = text(&outcome, "changes");
    assert!(changes.contains(r#""status":"1""#), "{changes}");
    assert!(changes.contains(r#""action":"delete""#), "{changes}");
    assert!(!changes.contains(r#""fails":true"#), "{changes}");
}

const HARFANGLAB: &str = "[platform]\nenabled = true\n\n[[tenants]]\nname = \"one\"\n\
    description = \"d\"\nstrategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\n\
    url = \"https://hl.example\"\nsource_id = \"src\"\n\n[[tenants]]\nname = \"two\"\n\
    description = \"d\"\nstrategies = [\"RELEASE\"]\n[tenants.setup]\nssl = true\n\
    url = \"https://hl.example\"\nsource_id = \"src\"\n";

/// A HarfangLab YARA rule named `name`.
fn harfanglab_yara(name: &str, uuid: &str, status: &str) -> String {
    format!(
        "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\ndescription: d\n\
         configurations:\n  harfanglab:\n    status: {status}\n    yara:\n      meta:\n        \
         context: [file]\n        os: Linux\n      strings: '$a = \"x\"'\n      condition: $a\n"
    )
}

/// Two rules a tenant receives that are one YARA rule name (`a b`, `a-b`)
/// fail the plan, each diagnostic naming both rules; a rule of another name,
/// and one of the same name that another tenant receives, are left alone (#3267).
#[test]
fn two_harfanglab_rules_of_one_yara_name_on_a_tenant_fail_the_plan() {
    let (a, b, c, d) = (
        "00000000-0000-4000-8005-0000000000a1",
        "00000000-0000-4000-8005-0000000000a2",
        "00000000-0000-4000-8005-0000000000a3",
        "00000000-0000-4000-8005-0000000000a4",
    );
    let files = [
        (
            ".opentide/configurations/platforms/harfanglab.toml",
            HARFANGLAB.to_owned(),
        ),
        ("objects/rules/a.yaml", harfanglab_yara("a b", a, "STAGING")),
        ("objects/rules/b.yaml", harfanglab_yara("a-b", b, "STAGING")),
        ("objects/rules/c.yaml", harfanglab_yara("a c", c, "STAGING")),
        // The same name on the other tenant: not one ruleset.
        (
            "objects/rules/d.yaml",
            harfanglab_yara("a_b", d, "PRODUCTION"),
        ),
    ];
    let refs: Vec<(&str, &str)> = files.iter().map(|(p, t)| (*p, t.as_str())).collect();
    let ws = workspace(&refs);
    let outcome = run(&ws, all(&["PREVIEW", "RELEASE"]), &[]);
    assert_eq!(outcome.exit_code, 1);
    assert_eq!(text(&outcome, "error"), "\"2 rules would fail to deploy\"");
    let diagnostics = text(&outcome, "diagnostics");
    assert_eq!(
        diagnostics.matches("\"code\":\"compile_failed\"").count(),
        2,
        "{diagnostics}"
    );
    for part in [a, b, "`a_b`", "\\\"a b\\\"", "\\\"a-b\\\""] {
        assert!(diagnostics.contains(part), "{part}: {diagnostics}");
    }
    assert!(
        !diagnostics.contains(c) && !diagnostics.contains(d),
        "{diagnostics}"
    );
}

/// `specs/backtest.md`, Layers and trust: `opentide deploy` never reads
/// `backtest.toml`. The budget is a review gate, not a deploy gate, so a
/// dry run over a workspace gives the same plan with the file absent, with a
/// sound one that sets every limit to zero, and with one that is not even
/// TOML.
#[test]
fn a_dry_run_never_reads_backtest_toml() {
    const UUID: &str = "00000000-0000-4000-8000-00000000000a";
    let plan = |backtest: Option<&str>| {
        let rule_text = rule(UUID, "microsoft_defender", "STAGING", &defender(""));
        let mut files = vec![
            (
                ".opentide/configurations/platforms/microsoft_defender.toml",
                DEFENDER,
            ),
            ("objects/rules/a.yaml", rule_text.as_str()),
        ];
        if let Some(text) = backtest {
            files.push((".opentide/configurations/backtest.toml", text));
        }
        let outcome = run(&workspace(&files), all(&["preview"]), &["DEFENDER_CLIENT"]);
        (
            outcome.exit_code,
            text(&outcome, "message"),
            text(&outcome, "tenants"),
            text(&outcome, "warnings"),
            text(&outcome, "payloads"),
        )
    };
    let without = plan(None);
    assert_eq!(without.0, 0);
    assert!(without.4.contains(UUID), "{}", without.4);
    let zero = "[budget]\nbreach = \"error\"\ndaily_mean = 0\ndaily_peak = 0\n";
    assert_eq!(plan(Some(zero)), without);
    assert_eq!(plan(Some("[budget\nbreach = ")), without);
}

#[test]
fn a_request_names_each_platform_it_is_narrowed_to_once() {
    let none = Request::default();
    assert!(none.narrowed_to().is_empty());
    let request = Request {
        platform: Some("sentinel".into()),
        platforms: vec!["datadog".into(), "sentinel".into(), "datadog".into()],
        ..Request::default()
    };
    assert_eq!(request.narrowed_to(), ["sentinel", "datadog"]);
}

/// A pull or merge request run's dry run reads the inflight id record after
/// the shard, as its deploy does: a rule the record binds is planned an
/// update by that id, never `adopt`. A run that does not record knows no id
/// for it.
#[test]
fn a_records_binding_is_planned_an_update_only_where_the_run_records() {
    const UUID: &str = "00000000-0000-4000-8000-0000000000e1";
    let rule = format!(
        "name: Adopted rule\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: Adopted.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel_one:\n    status: \
         STAGING\n    condition:\n      type: Single Event\n      single_event:\n        query: \
         src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: Malicious\n      \
         network_quarantine: false\n"
    );
    let record = format!(
        "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \
         \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
         \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \"{UUID}\", \
         \"platforms\": {{\"sentinel_one\": {{\"lab\": \"1900000000000000042\"}}}}, \"schema\": \
         \"inflight.deployment::1.0\"}}\n"
    );
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/sentinel_one.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndescription = \"d\"\n\
             strategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\nurl = \
             \"https://s1.invalid\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n",
        ),
        ("objects/rules/a.yaml", &rule),
        (
            &format!(".opentide/inflight/deployment/{UUID}.json"),
            &record,
        ),
    ]);
    let action = |records_inflight: bool| {
        let outcome = run(
            &ws,
            Request {
                records_inflight,
                ..all(&["PREVIEW"])
            },
            &["S1_API_TOKEN"],
        );
        let changes = outcome.payload.get("changes").cloned();
        let row = match changes {
            Some(opentide_compile::Json::Array(rows)) if rows.len() == 1 => rows[0].clone(),
            other => panic!("not one change: {other:?}"),
        };
        row.get("action")
            .and_then(opentide_compile::Json::as_str)
            .map(str::to_owned)
    };
    assert_eq!(action(true).as_deref(), Some("update"));
    // No record read: no id known, so the plan is the one a first deploy
    // makes (`create`, or `adopt` where the platform adopts by marker).
    assert_ne!(action(false).as_deref(), Some("update"));
}

/// A pull or merge request run's dry run fails a rule whose inflight id
/// record does not read, as its deploy refuses it, with the state's code;
/// a run that does not record never reads it.
#[test]
fn an_unreadable_record_fails_the_dry_run_only_where_the_run_records() {
    const UUID: &str = "00000000-0000-4000-8000-0000000000e2";
    let rule = format!(
        "name: Unreadable\nmetadata:\n  uuid: {UUID}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: d.\n\
         response:\n  alert_severity: High\nconfigurations:\n  sentinel_one:\n    status: \
         STAGING\n    condition:\n      type: Single Event\n      single_event:\n        query: \
         src.process.name = 'cmd.exe'\n    response:\n      treat_as_threat: Malicious\n      \
         network_quarantine: false\n"
    );
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/sentinel_one.toml",
            "[platform]\nenabled = true\n\n[[tenants]]\nname = \"lab\"\ndescription = \"d\"\n\
             strategies = [\"PREVIEW\"]\n[tenants.setup]\nssl = true\nurl = \
             \"https://s1.invalid\"\naccount_id = 1001\napi_token = \"$S1_API_TOKEN\"\n",
        ),
        ("objects/rules/a.yaml", &rule),
        (
            &format!(".opentide/inflight/deployment/{UUID}.json"),
            "{ not json",
        ),
    ]);
    let outcome = |records_inflight: bool| {
        run(
            &ws,
            Request {
                records_inflight,
                ..all(&["PREVIEW"])
            },
            &["S1_API_TOKEN"],
        )
    };
    let refused = outcome(true);
    assert_eq!(refused.exit_code, 1);
    let diagnostics = text(&refused, "diagnostics");
    assert!(diagnostics.contains("deployment_state"), "{diagnostics}");
    assert!(diagnostics.contains(UUID), "{diagnostics}");
    assert!(text(&refused, "changes").contains("\"fails\":true"));
    let read = outcome(false);
    assert_eq!(read.exit_code, 0, "{}", text(&read, "diagnostics"));
}

/// A failed plan still says which rule files it did not read.
#[test]
fn a_failed_plan_names_the_nested_rule_files_it_left_out() {
    let ws = workspace(&[
        (
            "objects/rules/a.yaml",
            "name: A\nmetadata:\n  uuid: 00000000-0000-4000-8000-00000000000a\n  schema: rule::1.0\n\
             description: d\nconfigurations:\n  sentinel:\n    query: x\n",
        ),
        ("objects/rules/sub/b.yaml", "name: B\n"),
    ]);
    let outcome = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(outcome.exit_code, 1);
    let warnings = text(&outcome, "warnings");
    assert!(warnings.contains("objects/rules/sub/b.yaml"), "{warnings}");
}

/// A rule the workspace index refuses (its `uuid` is a list) is listed with no
/// payload, and the warning names its file.
#[test]
fn a_rule_the_index_refuses_has_no_payload() {
    let id = "00000000-0000-4000-8000-00000000000a";
    let body = rule(id, "microsoft_defender", "STAGING", &defender(""));
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        ("objects/rules/a.yaml", &format!("uuid: [x]\n{body}")),
    ]);
    let outcome = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(text(&outcome, "payloads"), r#"{"microsoft_defender":[]}"#);
    let warnings = text(&outcome, "warnings");
    assert!(
        warnings.contains(
            "1 object file could not be read: objects/rules/a.yaml; opentide validate shows where"
        ),
        "{warnings}"
    );
}

/// Object files of any family that do not read are counted and named.
#[test]
fn object_files_that_cannot_be_read_are_warned_about() {
    let ws = workspace(&[
        ("objects/threats/x.yaml", "a: [1,\n"),
        ("objects/threats/y.yaml", "b: [1,\n"),
    ]);
    let outcome = run(&ws, all(&["PREVIEW"]), &[]);
    assert_eq!(
        text(&outcome, "warnings"),
        r#"["2 object files could not be read: objects/threats/x.yaml, objects/threats/y.yaml; opentide validate shows where"]"#
    );
}

/// A run that refused a rule and has nothing left for its `--platform` fails,
/// and says both.
#[test]
fn a_platform_with_nothing_left_after_a_refusal_fails_and_says_so() {
    let held = rule(
        "00000000-0000-4000-8000-00000000000a",
        "microsoft_defender",
        "STAGING",
        "    rule_id: 7\n",
    );
    let other = rule(
        "00000000-0000-4000-8000-00000000000b",
        "sentinel",
        "STAGING",
        "",
    );
    let narrowed = |files: &[(&str, &str)]| {
        let ws = workspace(files);
        run(
            &ws,
            Request {
                platform: Some("microsoft_defender".to_owned()),
                ..all(&["PREVIEW"])
            },
            &[],
        )
    };
    let platforms = [
        (
            ".opentide/configurations/platforms/microsoft_defender.toml",
            DEFENDER,
        ),
        (
            ".opentide/configurations/platforms/sentinel.toml",
            "[platform]\nenabled = true\n",
        ),
        ("objects/rules/b.yaml", other.as_str()),
    ];
    let clean = narrowed(&platforms);
    assert_eq!(clean.exit_code, 0);
    assert_eq!(
        text(&clean, "message"),
        "\"No rules to deploy for this platform\""
    );
    let mut files = platforms.to_vec();
    files.push(("objects/rules/a.yaml", held.as_str()));
    let refused = narrowed(&files);
    assert_eq!(refused.exit_code, 1);
    assert_eq!(text(&refused, "status"), "\"failed\"");
    assert_eq!(
        text(&refused, "message"),
        "\"No rules to deploy for this platform; planning reported rule errors\""
    );
}

/// The statuses left out are counted, the most common first.
#[test]
fn left_out_statuses_are_listed_by_count() {
    let block = |n: u8, status: &str| {
        rule(
            &format!("00000000-0000-4000-8000-00000000000{n}"),
            "sentinel",
            status,
            "",
        )
    };
    let [a, b, c] = [
        block(1, "PRODUCTION"),
        block(2, "DISABLED"),
        block(3, "DISABLED"),
    ];
    let ws = workspace(&[
        (
            ".opentide/configurations/platforms/sentinel.toml",
            "[platform]\nenabled = true\n",
        ),
        ("objects/rules/a.yaml", &a),
        ("objects/rules/b.yaml", &b),
        ("objects/rules/c.yaml", &c),
    ]);
    let outcome = run(
        &ws,
        Request {
            keep_deprecated: Some(true),
            ..all(&["PREVIEW"])
        },
        &[],
    );
    assert_eq!(
        outcome.outcome_line.as_deref(),
        Some(
            "No rule has a status PREVIEW deploys · 3 rules left out: 2 in DISABLED, 1 in PRODUCTION"
        )
    );
}

/// The advice names the one status that would deploy the rule, or says that
/// no configured status does.
#[test]
fn the_advice_names_the_statuses_the_workspace_configures() {
    let status = |name: &str, strategy: &str| {
        format!("[[statuses]]\nname = \"{name}\"\ndescription = \"d\"\nstrategy = \"{strategy}\"\n")
    };
    let file = rule(
        "00000000-0000-4000-8000-00000000000a",
        "sentinel",
        "PRODUCTION",
        "",
    );
    let advice = |deployment: &str| {
        let ws = workspace(&[
            (
                ".opentide/configurations/platforms/sentinel.toml",
                "[platform]\nenabled = true\n",
            ),
            (".opentide/configurations/deployment.toml", deployment),
            ("objects/rules/a.yaml", &file),
        ]);
        text(&run(&ws, all(&["PREVIEW"]), &[]), "advice")
    };
    let production = status("PRODUCTION", "RELEASE");
    assert_eq!(
        advice(&format!("{production}{}", status("STAGING", "PREVIEW"))),
        "\"set a platform block's status to STAGING for PREVIEW to deploy it\""
    );
    assert_eq!(
        advice(&production),
        "\"no configured status deploys with PREVIEW\""
    );
}
