//! `opentide drift`'s inflight reconciliation (specifications `specs/drift.md`,
//! *Inflight*) through the CLI flow: a Datadog workspace whose `eu` tenant
//! accepts `PREVIEW` alone and `us` both strategies, three rules in
//! DEVELOPMENT (`tests/golden/fixtures/drift-inflight`), each with a bound
//! vendor id, and an inflight shard for each. The tenant is a scripted
//! auditor that holds one `name` per remote id and calls a rule in sync when
//! the expected body's `name` is the held one, so the tests choose which
//! version of a rule a tenant holds.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::collections::HashMap;
use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, Expect, Held as HeldBody,
    Platform, TenantContext,
};
use opentide_connectors::drift::{Difference, Kind};

const A: &str = "00000000-0000-4000-8052-000000000001";
const B: &str = "00000000-0000-4000-8052-000000000002";
const C: &str = "00000000-0000-4000-8052-000000000003";

const A_COMMITTED: &str = "Fresh shard";
const A_SHARD: &str = "Fresh shard, pull request's version";
const B_COMMITTED: &str = "Stale shard";
const B_SHARD: &str = "Stale shard, pull request's version";
const C_SHARD: &str = "New in a pull request";
/// Held under an id whose every read the tenant refuses.
const UNREADABLE: &str = "a read the tenant refuses";

/// A Datadog that holds `names[remote id]` and records `(tenant, remote id)`
/// of every read.
struct Held {
    names: HashMap<String, String>,
    /// A remote id whose second read fails (the shard's side of a rule).
    second_fails: Option<String>,
    asked: Arc<Mutex<Vec<(String, String)>>>,
}

impl Auditor for Held {
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let earlier = {
            let mut asked = self.asked.lock().unwrap();
            asked.push((cx.tenant.label.tenant.clone(), request.rule_id.clone()));
            asked
                .iter()
                .filter(|(_, id)| *id == request.rule_id)
                .count()
        };
        if earlier > 1 && self.second_fails.as_deref() == Some(request.rule_id.as_str()) {
            return Box::pin(async { Err(AuditError::answered(500)) });
        }
        let expected = request
            .body
            .get("name")
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned();
        let audit = match self.names.get(&request.rule_id) {
            Some(held) if held == UNREADABLE => Err(AuditError::answered(500)),
            // A rule expected absent: held absent is the deletion's result.
            None if request.expect == Expect::Absent => Ok(Audit {
                found: None,
                state: AuditState::InSync,
                held: None,
                differences: Vec::new(),
            }),
            Some(_) if request.expect == Expect::Absent => Ok(Audit {
                found: None,
                state: AuditState::Lingering,
                held: None,
                differences: Vec::new(),
            }),
            None => Ok(Audit {
                found: None,
                state: AuditState::Missing,
                held: None,
                differences: Vec::new(),
            }),
            Some(held) if *held == expected => Ok(Audit {
                found: None,
                state: AuditState::InSync,
                held: None,
                differences: Vec::new(),
            }),
            Some(held) => Ok(Audit {
                found: None,
                state: AuditState::Drifted,
                held: Some(HeldBody::new(Json::object([("name", Json::str(held))]))),
                differences: vec![Difference {
                    path: "name".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::str(&expected)),
                    observed: Some(Json::str(held)),
                }],
            }),
        };
        Box::pin(async move { audit })
    }
}

impl Platform for Held {
    fn id(&self) -> &'static str {
        "datadog"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

/// What a run of the workspace found.
struct Run {
    report: opentide_cli::commands::Report,
    asked: Vec<(String, String)>,
}

impl Run {
    fn finding(&self, tenant: &str, uuid: &str) -> Option<&Json> {
        self.report.outcome.data["findings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| {
                row.get("tenant").and_then(Json::as_str) == Some(tenant)
                    && row.get("uuid").and_then(Json::as_str) == Some(uuid)
            })
    }

    fn state(&self, tenant: &str, uuid: &str) -> String {
        self.finding(tenant, uuid)
            .and_then(|row| row.get("state"))
            .and_then(Json::as_str)
            .unwrap_or("in_sync")
            .to_owned()
    }

    fn notes(&self, tenant: &str, uuid: &str) -> Vec<String> {
        self.finding(tenant, uuid)
            .and_then(|row| row.get("notes"))
            .and_then(Json::as_array)
            .map(|notes| {
                notes
                    .iter()
                    .filter_map(|note| note.as_str().map(str::to_owned))
                    .collect()
            })
            .unwrap_or_default()
    }

    fn reads(&self, tenant: &str, id: &str) -> usize {
        self.asked
            .iter()
            .filter(|(t, i)| t == tenant && i == id)
            .count()
    }
}

/// The value at a `/`-separated path of keys and list indexes; `null` when
/// there is none.
fn at<'a>(value: &'a Json, path: &str) -> &'a Json {
    static NULL: Json = Json::Null;
    path.split('/').fold(value, |value, step| {
        let next = match step.parse::<usize>() {
            Ok(index) => value.as_array().and_then(|items| items.get(index)),
            Err(_) => value.get(step),
        };
        next.unwrap_or(&NULL)
    })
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

/// The workspace, with every rule bound to `<letter>-eu` and `<letter>-us`
/// (a rule only a shard holds, `c`, on `eu` alone) and `unbind` named rules
/// left unbound.
fn workspace(unbind: &[&str]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let from =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/drift-inflight");
    copy(&from, dir.path());
    let states = dir.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    for (letter, uuid) in [("a", A), ("b", B), ("c", C)] {
        if unbind.contains(&letter) {
            continue;
        }
        let tenants = if letter == "c" {
            format!("\"eu\": \"{letter}-eu\"")
        } else {
            format!("\"eu\": \"{letter}-eu\", \"us\": \"{letter}-us\"")
        };
        std::fs::write(
            states.join(format!("{uuid}.json")),
            format!(
                "{{\"object_uuid\": \"{uuid}\", \"platforms\": {{\"datadog\": {{{tenants}}}}}, \
                 \"schema\": \"deployment.state::1.0\"}}"
            ),
        )
        .unwrap();
    }
    dir
}

/// Rewrites `file` of the workspace: `from` is replaced by `to`.
fn edit(ws: &Path, file: &str, from: &str, to: &str) {
    let path = ws.join(file);
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains(from), "{file} has no {from:?}");
    std::fs::write(path, text.replacen(from, to, 1)).unwrap();
}

fn shard_file(uuid: &str) -> String {
    format!(".opentide/inflight/{uuid}.json")
}

fn run(ws: &Path, held: &[(&str, &str)], args: &Args) -> Run {
    run_failing(ws, held, args, None)
}

fn run_failing(ws: &Path, held: &[(&str, &str)], args: &Args, second_fails: Option<&str>) -> Run {
    let asked = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Held {
            second_fails: second_fails.map(str::to_owned),
            names: held
                .iter()
                .map(|(id, name)| ((*id).to_owned(), (*name).to_owned()))
                .collect(),
            asked: Arc::clone(&asked),
        }))
        .unwrap();
    let env = Env::from_pairs([
        ("DATADOG_EU_API_KEY", "key-eu-secret-1"),
        ("DATADOG_EU_APP_KEY", "app-eu-secret-1"),
        ("DATADOG_US_API_KEY", "key-us-secret-1"),
        ("DATADOG_US_APP_KEY", "app-us-secret-1"),
    ]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    let report = run_with(
        args,
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &registry,
    );
    let asked = asked.lock().unwrap().clone();
    let report = output_schema::checked(report);
    Run { report, asked }
}

/// Everything in sync but what a test changes: each rule's committed version
/// on both tenants, and the new rule absent.
fn committed() -> Vec<(&'static str, &'static str)> {
    vec![
        ("a-eu", A_COMMITTED),
        ("a-us", A_COMMITTED),
        ("b-eu", B_COMMITTED),
        ("b-us", B_COMMITTED),
    ]
}

fn with<'a>(
    mut held: Vec<(&'a str, &'a str)>,
    id: &'a str,
    name: &'a str,
) -> Vec<(&'a str, &'a str)> {
    held.retain(|(held, _)| *held != id);
    held.push((id, name));
    held
}

#[test]
fn a_body_matching_the_committed_object_is_in_sync_and_read_once() {
    let ws = workspace(&[]);
    let found = run(ws.path(), &committed(), &Args::default());
    assert_eq!(found.state("eu", A), "in_sync");
    assert_eq!(found.state("eu", B), "in_sync");
    // The shard's expectation is asked only when the committed one rejects.
    assert_eq!(found.reads("eu", "a-eu"), 1);
    assert_eq!(found.report.outcome.status, Status::Passed);
    assert_eq!(found.report.outcome.exit_code, ExitCode::Success);
}

#[test]
fn a_body_matching_only_the_shards_version_is_inflight_with_the_committed_differences() {
    let ws = workspace(&[]);
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "inflight");
    let row = found.finding("eu", A).unwrap();
    // The differences are against the committed expectation.
    assert_eq!(*at(row, "differences/0/path"), Json::str("name"));
    assert_eq!(*at(row, "differences/0/expected"), Json::str(A_COMMITTED));
    assert_eq!(*at(row, "differences/0/observed"), Json::str(A_SHARD));
    // The finding names the shard's pull request.
    assert_eq!(*at(row, "inflight/number"), Json::from(11_i64));
    assert_eq!(
        *at(row, "inflight/url"),
        Json::str("https://github.com/example/detections/pull/11")
    );
    assert_eq!(
        *at(row, "inflight/written_at"),
        Json::str("2999-01-01T00:00:00+00:00")
    );
    assert_eq!(*at(row, "inflight/differences"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 2);
    // Not drift: the run passes, and the summary counts it.
    assert_eq!(found.report.outcome.status, Status::Passed);
    assert_eq!(found.report.outcome.exit_code, ExitCode::Success);
    assert_eq!(
        *at(&found.report.outcome.data["summary"], "inflight"),
        Json::from(1_usize)
    );
    assert_eq!(
        *at(&found.report.outcome.data["summary"], "drifted"),
        Json::from(0_usize)
    );
}

/// A rule of another platform that does not compile leaves the shards applicable (#4223): the
/// plan with them fails only on that rule, so a body matching the shard's version stays
/// `inflight`, not `drifted`.
#[test]
fn a_rule_that_does_not_compile_leaves_the_shards_applicable() {
    let ws = workspace(&[]);
    let tenants =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants");
    std::fs::copy(
        tenants.join(".opentide/configurations/platforms/microsoft_defender.toml"),
        ws.path()
            .join(".opentide/configurations/platforms/microsoft_defender.toml"),
    )
    .unwrap();
    let rule =
        std::fs::read_to_string(tenants.join("objects/rules/microsoft-defender-a-create.yaml"))
            .unwrap();
    let broken = rule.replace("    schedule:\n      frequency: 1H\n", "");
    assert_ne!(broken, rule);
    std::fs::write(ws.path().join("objects/rules/broken.yaml"), broken).unwrap();
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(
        found.state("eu", A),
        "inflight",
        "{:?}",
        found.report.warnings
    );
    assert_eq!(found.state("eu", B), "in_sync");
}

#[test]
fn a_body_matching_neither_is_drifted_with_both_sets_of_differences() {
    let ws = workspace(&[]);
    let held = with(committed(), "a-eu", "edited on top of a preview");
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    let row = found.finding("eu", A).unwrap();
    assert_eq!(*at(row, "differences/0/expected"), Json::str(A_COMMITTED));
    assert_eq!(
        *at(row, "inflight/differences/0/expected"),
        Json::str(A_SHARD)
    );
    assert_eq!(
        *at(row, "inflight/differences/0/observed"),
        Json::str("edited on top of a preview")
    );
    assert_eq!(*at(row, "inflight/number"), Json::from(11_i64));
    assert_eq!(found.report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(
        found.report.outcome.failure.as_ref().unwrap().code,
        "drift_found"
    );
}

#[test]
fn a_tenant_that_accepts_both_strategies_takes_no_shard() {
    let ws = workspace(&[]);
    let held = with(committed(), "a-us", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("us", A), "drifted");
    assert_eq!(*at(found.finding("us", A).unwrap(), "inflight"), Json::Null);
    // One read: the shard's expectation was never made.
    assert_eq!(found.reads("us", "a-us"), 1);
}

#[test]
fn a_release_only_tenant_takes_no_shard() {
    let ws = workspace(&[]);
    edit(
        ws.path(),
        "objects/rules/datadog-a-fresh.yaml",
        "status: DEVELOPMENT",
        "status: PRODUCTION",
    );
    edit(
        ws.path(),
        ".opentide/configurations/platforms/datadog.toml",
        "strategies = [\"PREVIEW\"]\n",
        "strategies = [\"RELEASE\"]\n",
    );
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 1);
}

#[test]
fn a_rule_only_a_shard_holds_is_inflight_when_held_and_no_finding_when_not() {
    let ws = workspace(&[]);
    let found = run(
        ws.path(),
        &with(committed(), "c-eu", C_SHARD),
        &Args::default(),
    );
    assert_eq!(found.state("eu", C), "inflight");
    let row = found.finding("eu", C).unwrap();
    assert_eq!(*at(row, "inflight/number"), Json::from(13_i64));
    assert_eq!(*at(row, "differences"), Json::Array(Vec::new()));
    assert_eq!(found.state("us", C), "in_sync");
    assert!(found.finding("us", C).is_none());
    // Held, but not as the pull request has it: drifted against the shard.
    let found = run(
        ws.path(),
        &with(committed(), "c-eu", "something else"),
        &Args::default(),
    );
    assert_eq!(found.state("eu", C), "drifted");
    assert_eq!(
        *at(found.finding("eu", C).unwrap(), "inflight/number"),
        Json::from(13_i64)
    );
    assert_eq!(
        *at(found.finding("eu", C).unwrap(), "differences/0/expected"),
        Json::str(C_SHARD)
    );
    // Not held: the pull request's rule was never deployed, which is no
    // finding.
    let found = run(ws.path(), &committed(), &Args::default());
    assert!(found.finding("eu", C).is_none());
    assert_eq!(found.report.outcome.status, Status::Passed);
    // Bound to nothing: nothing to read, and no finding either.
    let ws = workspace(&["c"]);
    let found = run(ws.path(), &committed(), &Args::default());
    assert!(found.finding("eu", C).is_none());
    assert_eq!(found.reads("eu", "c-eu"), 0);
}

#[test]
fn a_stale_shard_is_noted_and_the_rule_is_compared_with_the_committed_object_alone() {
    let ws = workspace(&[]);
    // Written in 2001: far older than 14 days.
    let held = with(committed(), "b-eu", B_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", B), "drifted");
    assert_eq!(found.notes("eu", B), vec!["stale_inflight"]);
    assert_eq!(*at(found.finding("eu", B).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "b-eu"), 1);
    // Held as committed, the rule is in sync, and the note is still said.
    let found = run(ws.path(), &committed(), &Args::default());
    assert_eq!(found.state("eu", B), "in_sync");
    assert_eq!(found.notes("eu", B), vec!["stale_inflight"]);
    // A tenant that takes no shard says nothing of it.
    assert!(found.notes("us", B).is_empty());
    // The fresh shard is not stale.
    assert!(found.notes("eu", A).is_empty());
}

#[test]
fn inflight_max_age_decides_which_shard_is_stale_by_whole_days() {
    let now = jiff::Timestamp::now();
    let written = |days: i64, hours: i64| {
        let at = now - jiff::SignedDuration::from_hours(days * 24 + hours);
        at.to_string()
    };
    let held = with(committed(), "a-eu", A_SHARD);
    let rewrite = |ws: &Path, at: &str| {
        let path = ws.join(shard_file(A));
        let text = std::fs::read_to_string(&path).unwrap();
        let text = text.replace("2999-01-01T00:00:00+00:00", at);
        std::fs::write(path, text).unwrap();
    };
    for (days, hours, max_age, stale) in [
        // 14 days and an hour old: 14 whole days, not past 14.
        (14, 1, Some(14), false),
        (14, 1, None, false),
        // 15 days and an hour old: past 14, not past 30.
        (15, 1, Some(14), true),
        (15, 1, None, true),
        (15, 1, Some(30), false),
        (1, 1, Some(1), false),
        (2, 1, Some(1), true),
    ] {
        let ws = workspace(&[]);
        rewrite(ws.path(), &written(days, hours));
        let args = Args {
            inflight_max_age: max_age,
            only: Vec::new(),
            ..Args::default()
        };
        let found = run(ws.path(), &held, &args);
        let case = format!("{days}d{hours}h, max {max_age:?}");
        if stale {
            assert_eq!(found.state("eu", A), "drifted", "{case}");
            assert_eq!(found.notes("eu", A), vec!["stale_inflight"], "{case}");
        } else {
            assert_eq!(found.state("eu", A), "inflight", "{case}");
            assert!(found.notes("eu", A).is_empty(), "{case}");
        }
    }
}

#[test]
fn a_shard_whose_written_at_does_not_read_is_stale() {
    let ws = workspace(&[]);
    edit(
        ws.path(),
        &shard_file(A),
        "2999-01-01T00:00:00+00:00",
        "last tuesday",
    );
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(found.notes("eu", A), vec!["stale_inflight"]);
}

#[test]
fn a_shard_applies_by_the_overlay_rule_a_higher_version_or_an_equal_one_in_a_wrapped_shard() {
    let held = with(committed(), "a-eu", A_SHARD);
    // Equal version, wrapped: the preview wins the tie.
    let ws = workspace(&[]);
    edit(
        ws.path(),
        &shard_file(A),
        "\"version\": 2",
        "\"version\": 1",
    );
    assert_eq!(
        run(ws.path(), &held, &Args::default()).state("eu", A),
        "inflight"
    );
    // A lower version: the committed object stays, the shard does not apply.
    let ws = workspace(&[]);
    edit(
        ws.path(),
        &shard_file(A),
        "\"version\": 2",
        "\"version\": 0",
    );
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 1);
}

#[test]
fn a_run_with_no_shard_changes_nothing() {
    let ws = workspace(&[]);
    std::fs::remove_dir_all(ws.path().join(".opentide/inflight")).unwrap();
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert!(found.notes("eu", A).is_empty());
    assert!(found.report.warnings.is_empty());
}

#[test]
fn a_rule_missing_from_the_tenant_stays_missing_when_the_shard_does_not_hold_it_either() {
    let ws = workspace(&[]);
    // No answer for the rule on the tenant: missing stays missing.
    let held: Vec<(&str, &str)> = committed()
        .into_iter()
        .filter(|(id, _)| *id != "a-eu")
        .collect();
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "missing");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 2);
}

/// Rule A's shard with the status the test names (the committed object stays
/// as the fixture has it).
fn shard_status(ws: &Path, status: &str) {
    edit(
        ws,
        &shard_file(A),
        "\"status\": \"DEVELOPMENT\"",
        &format!("\"status\": \"{status}\""),
    );
}

/// The bundled statuses the fixture uses, and `EVERYWHERE`, which maps to
/// `UNIVERSAL`: a workspace's list replaces the bundled one.
const WITH_UNIVERSAL: &str = "[[statuses]]\nname = \"DEVELOPMENT\"\ndescription = \"DEVELOPMENT\"\n\
     strategy = \"PREVIEW\"\n\n[[statuses]]\nname = \"PRODUCTION\"\ndescription = \"PRODUCTION\"\n\
     strategy = \"RELEASE\"\n\n[[statuses]]\nname = \"REMOVED\"\ndescription = \"REMOVED\"\n\
     strategy = \"DELETION\"\n\n[[statuses]]\nname = \"EVERYWHERE\"\ndescription = \"EVERYWHERE\"\n\
     strategy = \"UNIVERSAL\"\n";

/// The workspace with [`WITH_UNIVERSAL`]'s statuses.
fn universal_workspace() -> tempfile::TempDir {
    let ws = workspace(&[]);
    std::fs::write(
        ws.path().join(".opentide/configurations/deployment.toml"),
        WITH_UNIVERSAL,
    )
    .unwrap();
    ws
}

/// A rule whose status deploys under every strategy reaches the production
/// tenants whatever they accept, so no shard applies to it: not when the
/// shard's version has such a status, and not when the committed one has.
/// The tenant holding the shard's version is then drifted, read once.
#[test]
fn a_universal_status_on_either_side_takes_no_shard() {
    let held = with(committed(), "a-eu", A_SHARD);
    // The statuses alone change nothing: the shard applies.
    let ws = universal_workspace();
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "inflight");
    // The shard's version is universal.
    let ws = universal_workspace();
    shard_status(ws.path(), "EVERYWHERE");
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 1);
    // The committed version is universal.
    let ws = universal_workspace();
    edit(
        ws.path(),
        "objects/rules/datadog-a-fresh.yaml",
        "status: DEVELOPMENT",
        "status: EVERYWHERE",
    );
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 1);
}

#[test]
fn a_shard_that_deletes_a_rule_is_not_planned_for_a_preview_only_tenant() {
    // The committed object expects the rule present; the shard's status is a
    // deletion, which only a RELEASE run carries out, so a tenant that accepts
    // PREVIEW alone has no shard expectation for it and a rule it no longer
    // holds is `missing`: a pull request's PREVIEW deploy never deletes it.
    let ws = workspace(&[]);
    shard_status(ws.path(), "REMOVED");
    let held: Vec<(&str, &str)> = committed()
        .into_iter()
        .filter(|(id, _)| *id != "a-eu")
        .collect();
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "missing");
    assert_eq!(found.reads("eu", "a-eu"), 1);
}

#[test]
fn a_rule_the_pull_request_restores_is_inflight_when_the_tenant_holds_it() {
    // The committed object deletes the rule (no expectation on a PREVIEW-only
    // tenant), the shard restores it: the shard alone expects it there.
    let ws = workspace(&[]);
    edit(
        ws.path(),
        "objects/rules/datadog-a-fresh.yaml",
        "status: DEVELOPMENT",
        "status: REMOVED",
    );
    let found = run(
        ws.path(),
        &with(committed(), "a-eu", A_SHARD),
        &Args::default(),
    );
    assert_eq!(found.state("eu", A), "inflight");
    assert_eq!(
        *at(found.finding("eu", A).unwrap(), "inflight/number"),
        Json::from(11_i64)
    );
}

/// A shard whose rule has a status the deployment configuration does not
/// define still reads, but the second plan fails with a failure and no usage
/// error: the shards are not applied, a warning says so, and every rule is
/// compared with its committed object (`a-eu` holds the shard's version, so
/// it is drifted).
#[test]
fn a_second_plan_that_fails_is_a_warning_and_the_committed_verdicts() {
    let ws = workspace(&[]);
    edit(
        ws.path(),
        &shard_file(A),
        "\"status\": \"DEVELOPMENT\"",
        "\"status\": \"NOPE\"",
    );
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(
        found.report.warnings,
        [
            "inflight shards were not applied: the plan with them failed, so every rule is \
             compared with its committed object"
        ]
    );
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
}

/// A shard whose object fails the model check is left out of the overlay: the
/// run says so, plans no second time with it, and compares the rule with its
/// committed object (`a-eu` holds the shard's version, so it is drifted).
#[test]
fn a_shard_that_fails_the_model_check_is_skipped_and_the_rule_compared_alone() {
    let ws = workspace(&[]);
    edit(
        ws.path(),
        &shard_file(A),
        "\"description\": \"A Datadog rule in development.\"",
        "\"description\": 5",
    );
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run(ws.path(), &held, &Args::default());
    let [warning] = &found.report.warnings[..] else {
        panic!("{:?}", found.report.warnings);
    };
    assert!(
        warning.starts_with(&format!(
            "inflight preview {} skipped: {A} \"{A_SHARD}\"",
            shard_file(A)
        )),
        "{warning}"
    );
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 1);
}

#[test]
fn a_rule_only_a_shard_holds_stays_unreadable_when_its_read_fails() {
    let ws = workspace(&[]);
    let found = run(
        ws.path(),
        &with(committed(), "c-eu", UNREADABLE),
        &Args::default(),
    );
    assert_eq!(found.state("eu", C), "unreadable");
    assert_eq!(*at(found.finding("eu", C).unwrap(), "inflight"), Json::Null);
}

#[test]
fn a_failed_read_of_the_shards_side_keeps_the_committed_verdict() {
    let ws = workspace(&[]);
    let held = with(committed(), "a-eu", A_SHARD);
    let found = run_failing(ws.path(), &held, &Args::default(), Some("a-eu"));
    assert_eq!(found.state("eu", A), "drifted");
    assert_eq!(*at(found.finding("eu", A).unwrap(), "inflight"), Json::Null);
    assert_eq!(found.reads("eu", "a-eu"), 2);
    assert_eq!(found.report.outcome.exit_code, ExitCode::Failure);
}

#[test]
fn the_policys_inflight_max_age_decides_which_shard_is_stale() {
    let now = jiff::Timestamp::now();
    let written = |days: i64, hours: i64| {
        (now - jiff::SignedDuration::from_hours(days * 24 + hours)).to_string()
    };
    let held = with(committed(), "a-eu", A_SHARD);
    for (days, hours, policy, args_max, stale) in [
        // The policy's days, 14 without a key.
        (15, 1, Some("inflight_max_age = 30\n"), None, false),
        (15, 1, Some("inflight_max_age = 14\n"), None, true),
        (15, 1, Some("default = \"report\"\n"), None, true),
        (15, 1, None, None, true),
        (2, 1, Some("inflight_max_age = 1\n"), None, true),
        (2, 1, Some("inflight_max_age = 2\n"), None, false),
        // A number of days beyond `u32` saturates: nothing is stale.
        (
            400,
            1,
            Some("inflight_max_age = 9223372036854775807\n"),
            None,
            false,
        ),
        // The run's own days win over the policy's.
        (15, 1, Some("inflight_max_age = 30\n"), Some(14), true),
        (15, 1, Some("inflight_max_age = 14\n"), Some(30), false),
    ] {
        let ws = workspace(&[]);
        let path = ws.path().join(shard_file(A));
        let text = std::fs::read_to_string(&path).unwrap();
        std::fs::write(
            &path,
            text.replace("2999-01-01T00:00:00+00:00", &written(days, hours)),
        )
        .unwrap();
        if let Some(policy) = policy {
            let folder = ws.path().join(".opentide/configurations");
            std::fs::create_dir_all(&folder).unwrap();
            std::fs::write(folder.join("drift.toml"), policy).unwrap();
        }
        let args = Args {
            inflight_max_age: args_max,
            only: Vec::new(),
            ..Args::default()
        };
        let found = run(ws.path(), &held, &args);
        let case = format!("{days}d{hours}h, policy {policy:?}, run {args_max:?}");
        if stale {
            assert_eq!(found.notes("eu", A), vec!["stale_inflight"], "{case}");
        } else {
            assert_eq!(found.state("eu", A), "inflight", "{case}");
            assert!(found.notes("eu", A).is_empty(), "{case}");
        }
    }
}

/// The findings of a run, as the comparison holds them.
fn findings_of(ws: &Path, held: &[(&str, &str)]) -> Vec<opentide_cli::commands::drift::Finding> {
    let mut registry = Registry::new();
    registry
        .register(Box::new(Held {
            second_fails: None,
            names: held
                .iter()
                .map(|(id, name)| ((*id).to_owned(), (*name).to_owned()))
                .collect(),
            asked: Arc::new(Mutex::new(Vec::new())),
        }))
        .unwrap();
    let env = Env::from_pairs([
        ("DATADOG_EU_API_KEY", "key-eu-secret-1"),
        ("DATADOG_EU_APP_KEY", "app-eu-secret-1"),
        ("DATADOG_US_API_KEY", "key-us-secret-1"),
        ("DATADOG_US_APP_KEY", "app-us-secret-1"),
    ]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    opentide_cli::commands::drift::compare(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &registry,
    )
    .unwrap()
    .findings
}

fn found<'a>(
    findings: &'a [opentide_cli::commands::drift::Finding],
    tenant: &str,
    uuid: &str,
) -> &'a opentide_cli::commands::drift::Finding {
    findings
        .iter()
        .find(|finding| finding.expected.tenant == tenant && finding.expected.uuid == uuid)
        .unwrap()
}

#[test]
fn only_a_drifted_finding_keeps_the_body_the_tenant_held() {
    let ws = workspace(&[]);
    // Held as the pull request's version: the committed read drifted, then
    // the shard's read matched, and the finding is `inflight`: no body.
    let findings = findings_of(ws.path(), &with(committed(), "a-eu", A_SHARD));
    let finding = found(&findings, "eu", A);
    assert_eq!(finding.state, "inflight");
    assert!(finding.held.is_none(), "an inflight finding holds no body");
    // Held as neither: drifted against the shard too, and the body stays.
    let findings = findings_of(ws.path(), &with(committed(), "a-eu", "something else"));
    let finding = found(&findings, "eu", A);
    assert_eq!(finding.state, "drifted");
    assert!(finding.held.is_some());
    // A rule only a pull request holds, held as it has it: inflight, no
    // body; held otherwise: drifted, with the body.
    let findings = findings_of(ws.path(), &with(committed(), "c-eu", C_SHARD));
    let finding = found(&findings, "eu", C);
    assert_eq!(finding.state, "inflight");
    assert!(finding.held.is_none());
    let findings = findings_of(ws.path(), &with(committed(), "c-eu", "other"));
    let finding = found(&findings, "eu", C);
    assert_eq!(finding.state, "drifted");
    assert!(finding.held.is_some());
}

/// Writes *uuid*'s inflight id record (pull request 11's) binding it on
/// *tenants*, `(tenant, id)`.
fn record(ws: &Path, uuid: &str, tenants: &[(&str, &str)]) {
    let bound = tenants
        .iter()
        .map(|(tenant, id)| format!("\"{tenant}\": \"{id}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let changes = tenants
        .iter()
        .map(|(tenant, _)| {
            format!(
                "\"{tenant}\": [{{\"number\": 11, \"platform\": \"github\", \"recorded_at\": \
                 \"2999-01-01T00:00:00+00:00\", \"url\": \
                 \"https://github.com/example/detections/pull/11\", \"version\": 1}}]"
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let path = ws.join(format!(".opentide/inflight/deployment/{uuid}.json"));
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        path,
        format!(
            "{{\"changes\": {{\"datadog\": {{{changes}}}}}, \"object_uuid\": \"{uuid}\", \
             \"platforms\": {{\"datadog\": {{{bound}}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
}

/// #4350 (deployment-state 1.23, "Drift"): on a tenant that accepts only
/// `PREVIEW` the inflight id record is that tenant's state, read after the
/// shard. A rule the shard binds on `us` alone is read on `eu` under the
/// record's id, and on `us`, which takes `RELEASE`, under the shard's: the
/// record is not read there.
#[test]
fn a_preview_only_tenant_reads_a_rule_under_its_inflight_records_id() {
    let ws = workspace(&[]);
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/deployment/{A}.json")),
        format!(
            "{{\"object_uuid\": \"{A}\", \"platforms\": {{\"datadog\": {{\"us\": \"a-us\"}}}}, \
             \"schema\": \"deployment.state::1.0\"}}"
        ),
    )
    .unwrap();
    record(ws.path(), A, &[("eu", "a-record"), ("us", "a-record-us")]);
    let held = with(committed(), "a-record", A_COMMITTED);
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(
        found.state("eu", A),
        "in_sync",
        "{:?}",
        found.finding("eu", A)
    );
    assert_eq!(found.reads("eu", "a-record"), 1, "{:?}", found.asked);
    assert_eq!(found.reads("us", "a-us"), 1, "{:?}", found.asked);
    assert_eq!(found.reads("us", "a-record-us"), 0, "{:?}", found.asked);
    assert_eq!(found.report.outcome.exit_code, ExitCode::Success);
}

/// A rule held under the record's id on a `PREVIEW`-only tenant that the
/// shard does not bind there drifts against that id.
#[test]
fn a_preview_only_tenant_reports_drift_against_the_records_id() {
    let ws = workspace(&[]);
    std::fs::write(
        ws.path()
            .join(format!(".opentide/states/deployment/{A}.json")),
        format!(
            "{{\"object_uuid\": \"{A}\", \"platforms\": {{\"datadog\": {{\"us\": \"a-us\"}}}}, \
             \"schema\": \"deployment.state::1.0\"}}"
        ),
    )
    .unwrap();
    record(ws.path(), A, &[("eu", "a-record")]);
    let held = with(committed(), "a-record", "Edited on the tenant");
    let found = run(ws.path(), &held, &Args::default());
    assert_eq!(found.state("eu", A), "drifted");
    let row = found.finding("eu", A).unwrap();
    assert_eq!(*at(row, "remote_id"), Json::str("a-record"));
}

/// Row 2: a record that does not read leaves what a `PREVIEW`-only tenant
/// holds the rule under unknown: the rule is `unreadable` there with the
/// state's code, nothing is read for it, and the `us` tenant, whose state is
/// the shard alone, is read as before.
#[test]
fn a_record_that_does_not_read_leaves_the_rule_unreadable_on_a_preview_only_tenant() {
    let ws = workspace(&[]);
    let path = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{A}.json"));
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, "{}").unwrap();
    let found = run(ws.path(), &committed(), &Args::default());
    assert_eq!(found.state("eu", A), "unreadable");
    let reason = at(found.finding("eu", A).unwrap(), "reason");
    assert!(
        reason
            .as_str()
            .is_some_and(|reason| reason.contains("deployment_state_shape")),
        "{reason:?}"
    );
    assert_eq!(found.reads("eu", "a-eu"), 0, "{:?}", found.asked);
    assert_eq!(found.state("us", A), "in_sync");
    assert_eq!(found.state("eu", B), "in_sync");
    assert_eq!(found.report.outcome.exit_code, ExitCode::Failure);
}
