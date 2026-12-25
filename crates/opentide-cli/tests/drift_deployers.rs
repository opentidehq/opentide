//! `opentide drift` of the deployer platforms that write one rule with one
//! request (CrowdStrike, SentinelOne, Microsoft Defender): the dry run's body
//! for each rule, read by `opentide drift` as the real dry run shows it,
//! reaches the platform's own comparison (`opentide_connectors::<platform>::
//! audit_held`) and finds a tenant that holds the rule a deploy left in sync.
//!
//! The connectors' tests feed their comparison the body already unwrapped (the
//! specifications' fixtures); the command line's tests feed a scripted auditor.
//! Nothing joined the two, and drift reported every one of these rules as
//! drifted right after a clean deploy. This file is that join: the workspace
//! is `tests/golden/fixtures/deploy-tenants`, the body is what `compare` took
//! from the real dry run, and the held rule is what each tenant would answer
//! after the deploy, written here from the write's own body.
//!
//! A deployer platform that writes one rule with one request is added by one
//! row of [`platforms`].

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::drift::{Args, Comparison, Context, compare};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::{Audit, AuditRequest, AuditState, Expect};
use opentide_connectors::{Registry, crowdstrike, microsoft_defender, sentinel_one};

/// One platform's rule, as drift compares it.
struct Case {
    /// The platform's id, as `--platform` names it.
    platform: &'static str,
    /// The rule's UUID in `tests/golden/fixtures/deploy-tenants`.
    uuid: &'static str,
    /// The platform's read-back comparison.
    audit_held: fn(&AuditRequest, Option<&Json>) -> Audit,
    /// What the tenant holds after the deploy wrote `sent`, the one write's
    /// body: the body, in the form the tenant answers it.
    held: fn(&Json) -> Json,
    /// An edit of the held rule that a deploy would write back: where, and to
    /// what.
    edit: (&'static [&'static str], &'static str),
}

/// Every rule of the fixture that a clean deploy leaves on its tenant.
fn platforms() -> [Case; 4] {
    [
        Case {
            platform: "crowdstrike",
            // `crowdstrike-b-update`: PATCH `[update_rule]`.
            uuid: "00000000-0000-4000-8047-000000000022",
            audit_held: crowdstrike::audit_held,
            // The update's one rule, with the members Falcon writes itself.
            held: |sent| {
                with(
                    sent.as_array().unwrap()[0].clone(),
                    &[
                        ("rule_id", r#""stable-1""#),
                        ("created_on", r#""2026-01-01T10:00:00Z""#),
                        ("last_updated_on", r#""2026-01-02T10:00:00Z""#),
                        ("version", "3"),
                        ("user_id", r#""u-1""#),
                        ("user_uuid", r#""00000000-0000-4000-8000-000000000001""#),
                    ],
                )
            },
            edit: (&["search", "filter"], r##""#event_simpleName=Edited""##),
        },
        Case {
            platform: "sentinel_one",
            // `sentinel-one-d-update`: PUT `{data, filter}`.
            uuid: "00000000-0000-4000-8047-000000000014",
            audit_held: sentinel_one::audit_held,
            // The rule's `data` where the console answers it, in the account
            // the filter names, with the members the console writes itself.
            held: |sent| {
                with(
                    sent.get("data").unwrap().clone(),
                    &[
                        ("id", r#""1800000000000000014""#),
                        ("accountId", r#""1001""#),
                        ("accountName", r#""Account""#),
                        ("scope", r#""account""#),
                        ("createdAt", r#""2026-01-01T09:14:07.123456Z""#),
                        ("updatedAt", r#""2026-01-02T09:14:07.123456Z""#),
                        ("creator", r#""opentide""#),
                        ("generatedAlerts", "0"),
                    ],
                )
            },
            edit: (&["s1ql"], r#""src.process.name = 'edited.exe'""#),
        },
        Case {
            platform: "microsoft_defender",
            // `microsoft-defender-b-update`: one PATCH.
            uuid: "00000000-0000-4000-8047-0000000000d2",
            audit_held: microsoft_defender::audit_held,
            held: graph_answers,
            edit: (
                &["detectionAction", "alertTemplate", "severity"],
                r#""low""#,
            ),
        },
        Case {
            platform: "microsoft_defender",
            // `microsoft-defender-h-unchanged`: the tenant holds it in
            // Graph's own form of a duration (`P1D` for `PT24H`).
            uuid: "00000000-0000-4000-8047-0000000000d8",
            audit_held: microsoft_defender::audit_held,
            held: |sent| {
                let mut held = graph_answers(sent);
                set(&mut held, &["schedule", "frequency"], "\"P1D\"");
                set(&mut held, &["schedule", "lookback"], "\"P30D\"");
                held
            },
            edit: (
                &["queryCondition", "queryText"],
                r#""DeviceProcessEvents | take 2""#,
            ),
        },
    ]
}

/// What Graph answers after the PATCH of `sent`: the body and the members
/// Graph writes itself.
fn graph_answers(sent: &Json) -> Json {
    with(
        sent.clone(),
        &[
            ("id", r#""opentide-00000000-0000-4000-8047-0000000000d2""#),
            ("isEnabled", "true"),
            ("createdBy", r#""opentide-app-id""#),
            ("createdDateTime", r#""2026-01-01T09:00:00.000Z""#),
            ("lastModifiedBy", r#""opentide-app-id""#),
            ("lastModifiedDateTime", r#""2026-01-02T09:00:00.000Z""#),
        ],
    )
}

/// `rule` with each of `members` (name, JSON text) added.
fn with(mut rule: Json, members: &[(&str, &str)]) -> Json {
    let object = rule.as_object_mut().unwrap();
    for (name, text) in members {
        object.insert((*name).to_owned(), Json::parse(text).unwrap());
    }
    rule
}

/// `value` with the member at `path` set to the JSON `text`.
fn set(value: &mut Json, path: &[&str], text: &str) {
    let (last, parents) = path.split_last().unwrap();
    let mut at = value;
    for key in parents {
        at = at.get_mut(key).unwrap();
    }
    at.as_object_mut()
        .unwrap()
        .insert((*last).to_owned(), Json::parse(text).unwrap());
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// What drift expects of the fixture's rules, from the real dry run: the
/// platforms are not registered, so no tenant is read.
fn comparison() -> Comparison {
    let dir = tempfile::tempdir().unwrap();
    copy(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants"),
        dir.path(),
    );
    // The tenants' `$VARS`: the dry run only needs them set.
    let env = Env::from_pairs([
        ("CROWDSTRIKE_CLIENT_SECRET", "dummy-secret-1"),
        ("S1_API_TOKEN", "dummy-token-1"),
        ("DEFENDER_CLIENT_SECRET", "dummy-secret-2"),
    ]);
    let never = || false;
    let repo = dir.path().to_string_lossy().into_owned();
    let args = Args {
        platforms: ["crowdstrike", "sentinel_one", "microsoft_defender"]
            .map(str::to_owned)
            .to_vec(),
        ..Args::default()
    };
    let cx = Context {
        repo: Some(&repo),
        env: &env,
        cwd: dir.path(),
        proxy: None,
        version: "9.9.9",
        interrupted: &never,
        now: jiff::Timestamp::now(),
    };
    compare(&args, &cx, &Registry::new())
        .map_err(|report| format!("{:?}", report.outcome))
        .unwrap()
}

/// The request drift makes of `case`'s rule: the body the dry run compiles.
fn request(comparison: &Comparison, case: &Case) -> AuditRequest {
    let finding = comparison
        .findings
        .iter()
        .find(|finding| {
            finding.expected.platform == case.platform && finding.expected.uuid == case.uuid
        })
        .unwrap_or_else(|| panic!("{} {}: not planned", case.platform, case.uuid));
    // An update (CrowdStrike, SentinelOne) or Defender's upsert: a write.
    assert!(
        ["update", "upsert"].contains(&finding.expected.action.as_str()),
        "{}: {}",
        case.uuid,
        finding.expected.action
    );
    AuditRequest {
        uuid: None,
        rule_id: "remote-id".into(),
        expect: Expect::Present,
        disabled: false,
        body: finding.expected.body.clone(),
        compiled: finding.expected.compiled.clone(),
    }
}

/// The dry run shows these platforms' request as the list of its writes, and
/// the one write of an update has the method, the URL and the body.
fn the_one_write(body: &Json) -> &Json {
    let writes = body.as_array().unwrap();
    assert_eq!(writes.len(), 1, "{body:?}");
    for member in ["method", "url", "body"] {
        assert!(writes[0].get(member).is_some(), "{member}: {body:?}");
    }
    writes[0].get("body").unwrap()
}

#[test]
fn a_rule_the_dry_run_sends_is_in_sync_on_the_tenant_a_clean_deploy_left() {
    let comparison = comparison();
    for case in platforms() {
        let request = request(&comparison, &case);
        let sent = the_one_write(&request.body);
        let held = (case.held)(sent);
        let audited = (case.audit_held)(&request, Some(&held));
        assert_eq!(
            audited.state,
            AuditState::InSync,
            "{} {}: {:?}",
            case.platform,
            case.uuid,
            audited.differences
        );
        assert!(audited.differences.is_empty(), "{}", case.platform);
    }
}

#[test]
fn a_field_changed_on_the_tenant_is_drift_in_that_field() {
    let comparison = comparison();
    for case in platforms() {
        let request = request(&comparison, &case);
        let mut held = (case.held)(the_one_write(&request.body));
        let (path, text) = case.edit;
        set(&mut held, path, text);
        let audited = (case.audit_held)(&request, Some(&held));
        assert_eq!(
            audited.state,
            AuditState::Drifted,
            "{} {}",
            case.platform,
            case.uuid
        );
        let paths: Vec<&str> = audited
            .differences
            .iter()
            .map(|difference| difference.path.as_str())
            .collect();
        assert_eq!(paths, [path.join(".")], "{} {}", case.platform, case.uuid);
    }
}

#[test]
fn a_rule_the_tenant_does_not_hold_is_missing() {
    let comparison = comparison();
    for case in platforms() {
        let request = request(&comparison, &case);
        let audited = (case.audit_held)(&request, None);
        assert_eq!(audited.state, AuditState::Missing, "{}", case.platform);
    }
}
