//! Deploy verification (RFC 0034, #4039) against each platform's own
//! comparison: the run is `opentide deploy`'s own flow on the
//! `deploy-tenants` fixture, the deployer takes the write, and the auditor is
//! the platform's real read-back comparison (`opentide_connectors::<platform>::
//! audit_held`), fed the body the tenant would hold after the write: the
//! body of the dry run that verification takes as the rule's expectation, as
//! the vendor answers it.
//!
//! `deploy_verify.rs` holds the run's behaviour (the window, `--strict`, the
//! rows) with a scripted verdict; this file holds the join the first
//! `opentide drift` of these platforms lacked (`drift_deployers.rs`): a rule
//! a deploy wrote and the tenant holds as sent is verified, and one field
//! the tenant changed (a defect of the class RFC 0034 section 11.2 names: a
//! write the vendor accepts and does not keep) is `deploy_unverified`, naming
//! the field, with exit 0 and, under `--strict`, exit 1. A platform is one row
//! of [`platforms`].

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use opentide_cli::commands::deploy_send::{Args, Context, Lines, Pace, Sent, run};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, Auditor, BoxFuture, DeployError, DeployOutcome, DeployRequest,
    Deployer, Platform, TenantContext, deploying,
};
use opentide_connectors::{Registry, crowdstrike, elastic, microsoft_defender, sentinel_one};

/// One platform's rule, as a deploy writes it and verification reads it.
struct Case {
    /// The platform's id, as `--platform` names it.
    platform: &'static str,
    /// The rule's UUID in `tests/golden/fixtures/deploy-tenants`.
    uuid: &'static str,
    /// The platform's read-back comparison.
    audit_held: fn(&AuditRequest, Option<&Json>) -> Audit,
    /// What the tenant holds after the deploy wrote `expected`, the dry run's
    /// body for the rule: in the form the tenant answers it.
    held: fn(&Json) -> Json,
    /// What the tenant changed after the write: where, and to what.
    edit: (&'static [&'static str], &'static str),
}

fn platforms() -> [Case; 4] {
    [
        Case {
            platform: "crowdstrike",
            // `crowdstrike-b-update`: PATCH `[update_rule]`.
            uuid: "00000000-0000-4000-8047-000000000022",
            audit_held: crowdstrike::audit_held,
            held: |expected| {
                with(
                    the_one_write(expected).as_array().unwrap()[0].clone(),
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
            held: |expected| {
                with(
                    the_one_write(expected).get("data").unwrap().clone(),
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
            held: |expected| {
                with(
                    the_one_write(expected).clone(),
                    &[
                        ("id", r#""opentide-00000000-0000-4000-8047-0000000000d2""#),
                        ("isEnabled", "true"),
                        ("createdBy", r#""opentide-app-id""#),
                        ("createdDateTime", r#""2026-01-01T09:00:00.000Z""#),
                        ("lastModifiedBy", r#""opentide-app-id""#),
                        ("lastModifiedDateTime", r#""2026-01-02T09:00:00.000Z""#),
                    ],
                )
            },
            edit: (
                &["detectionAction", "alertTemplate", "severity"],
                r#""low""#,
            ),
        },
        Case {
            platform: "elastic",
            // `elastic-b-update`: one PUT of the rule.
            uuid: "6b2e9c14-7a31-4f58-9d0c-1e8a4b7c0002",
            audit_held: elastic::audit_held,
            // The dry run's body is `{payload, block}`: Kibana holds the payload.
            held: |expected| {
                with(
                    expected.get("payload").unwrap().clone(),
                    &[("id", r#""kb-2""#)],
                )
            },
            edit: (&["severity"], r#""low""#),
        },
    ]
}

/// The dry run shows these platforms' request as the list of its writes; the
/// one write of an update has the method, the URL and the body, and its body
/// is returned. Elastic's body is not a list and is returned as is.
fn the_one_write(expected: &Json) -> &Json {
    match expected.as_array() {
        Some(writes) => {
            assert_eq!(writes.len(), 1, "{expected:?}");
            writes[0].get("body").unwrap()
        }
        None => expected,
    }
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

/// A tenant that takes every write and holds what the case says it holds:
/// the body verification expects, as the vendor answers it, with the edit
/// when the tenant is to have changed a field.
struct Tenant {
    case: Case,
    edited: AtomicBool,
}

impl Deployer for Tenant {
    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        deploying(async move { Ok(DeployOutcome::new(None, request.operation)) })
    }
}

impl Auditor for Tenant {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let mut held = (self.case.held)(&request.body);
        if self.edited.load(Ordering::SeqCst) {
            let (path, text) = self.case.edit;
            set(&mut held, path, text);
        }
        let audited = (self.case.audit_held)(request, Some(&held));
        Box::pin(async move { Ok(audited) })
    }
}

struct Stand(&'static Tenant, &'static str);

impl Platform for Stand {
    fn id(&self) -> &str {
        self.1
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self.0)
    }

    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self.0)
    }
}

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl std::io::Write for Buffer {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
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

/// `opentide deploy --uuid <case's rule>` on the fixture, verified, with the
/// tenant as the case has it (changed after the write when `edited`).
fn deploy(case: Case, edited: bool, strict: bool) -> (Sent, Vec<Duration>) {
    let platform = case.platform;
    let uuid = case.uuid;
    let tenant: &'static Tenant = Box::leak(Box::new(Tenant {
        case,
        edited: AtomicBool::new(edited),
    }));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Stand(tenant, platform)))
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    copy(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants"),
        dir.path(),
    );
    let env = Env::from_pairs([
        ("CROWDSTRIKE_CLIENT_SECRET", "dummy-secret-1"),
        ("S1_API_TOKEN", "dummy-token-1"),
        ("DEFENDER_CLIENT_SECRET", "dummy-secret-2"),
        ("ELASTIC_API_KEY", "dummy-key-1"),
    ]);
    let waited = Arc::new(Mutex::new(Vec::new()));
    let sink = Arc::clone(&waited);
    let args = Args {
        strategies: vec!["PREVIEW".into(), "RELEASE".into()],
        uuids: vec![uuid.to_owned()],
        platform: Some(platform.to_owned()),
        keep_deprecated: Some(true),
        verify: true,
        strict,
        pace: Pace::new(move |wait| sink.lock().unwrap().push(wait)),
        ..Args::default()
    };
    let buffer = Buffer::default();
    let lines = Lines {
        sink: Arc::new(Mutex::new(buffer)),
        console: Console {
            colour: Colour::None,
            width: None,
        },
        silent: false,
        quiet: false,
        progress: false,
        terminal: false,
        live: None,
    };
    let never = || false;
    let sent = run(
        &args,
        &Context {
            repo: Some(dir.path().to_str().unwrap()),
            env: &env,
            cwd: dir.path(),
            proxy: None,
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            registry: &registry,
            lines,
            debug: false,
        },
    );
    let waits = waited.lock().unwrap().clone();
    (sent, waits)
}

fn the_row(sent: &Sent) -> Json {
    let rows = sent
        .result
        .get("results")
        .and_then(Json::as_array)
        .unwrap()
        .clone();
    assert_eq!(rows.len(), 1, "{rows:?}");
    rows[0].clone()
}

#[test]
fn a_rule_the_tenant_holds_as_sent_is_verified() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let (sent, waits) = deploy(case, false, true);
        let row = the_row(&sent);
        assert_eq!(
            row.get("status").and_then(Json::as_str),
            Some("deployed"),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verified"),
            Some(&Json::Bool(true)),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("verified"),
            "{name}"
        );
        assert!(
            waits.is_empty(),
            "{name}: a rule held at once is not read again"
        );
        assert_eq!(sent.result.exit, ExitCode::Success, "{name}");
        assert_eq!(sent.result.status, Status::Completed, "{name}");
    }
}

#[test]
fn a_field_the_tenant_did_not_keep_is_unverified_and_named() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let path = case.edit.0.join(".");
        let (sent, waits) = deploy(case, true, false);
        let row = the_row(&sent);
        assert_eq!(
            row.get("verified"),
            Some(&Json::Bool(false)),
            "{name}: {row:?}"
        );
        assert_eq!(
            row.get("verification").and_then(Json::as_str),
            Some("unverified"),
            "{name}"
        );
        let differences = row.get("differences").and_then(Json::as_array).unwrap();
        let paths: Vec<&str> = differences
            .iter()
            .map(|difference| difference.get("path").and_then(Json::as_str).unwrap())
            .collect();
        assert_eq!(paths, [path.as_str()], "{name}: {row:?}");
        // The whole window was used: the platform's answer never changed.
        assert_eq!(waits, [1, 2, 4, 8, 15].map(Duration::from_secs), "{name}");
        // A warning, not a failure.
        assert_eq!(sent.result.exit, ExitCode::Success, "{name}");
        assert!(
            sent.result
                .warnings
                .iter()
                .any(|warning| warning.starts_with("deploy_unverified: ")),
            "{name}: {:?}",
            sent.result.warnings
        );
    }
}

#[test]
fn strict_fails_the_run_that_left_a_field_unkept() {
    for case in platforms() {
        let name = format!("{} {}", case.platform, case.uuid);
        let (sent, _) = deploy(case, true, true);
        assert_eq!(sent.result.exit, ExitCode::Failure, "{name}");
        assert_eq!(sent.result.status, Status::Failed, "{name}");
        let code = sent.result.failure.code.as_deref();
        assert_eq!(code, Some("deploy_unverified"), "{name}");
    }
}
