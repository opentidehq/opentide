//! `opentide deploy retire-staging` end to end (deployment-state, "Closed
//! without merging"): a git workspace at its default-branch tip, inflight id
//! records, and a stand-in GravityZone tenant for the platform that makes
//! the ownership check.

#![cfg(unix)]
#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

#[path = "common/isolate.rs"]
mod isolate;
#[path = "common/output_schema.rs"]
mod output_schema;
use isolate::git;

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::Report;
use opentide_cli::commands::deploy_retire_staging::{Args, Context, report};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::{
    BoxFuture, DeployError, DeployOutcome, DeployRequest, Deployer, Retired, StagedDelete,
    TenantContext,
};
use opentide_connectors::{Platform, Registry};

const UUID: &str = "00000000-0000-4000-8099-000000000201";
const OTHER: &str = "00000000-0000-4000-8099-000000000202";
const COPY: &str = "aaaaaaaaaaaaaaaaaaaaaaaa";

/// A rule of one Bitdefender block at *status*.
fn rule(uuid: &str, status: &str) -> String {
    format!(
        "name: Staged rule\nmetadata:\n  uuid: {uuid}\n  schema: rule::1.0\n  version: 1\n  \
         created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\ndescription: A \
         rule.\nresponse:\n  alert_severity: High\nconfigurations:\n  bitdefender:\n    enabled: \
         true\n    schema: platform::bitdefender::1.0\n    status: {status}\n    detection:\n      \
         target: process\n      criteria:\n        - field: Process.Name\n          is: evil.exe\n"
    )
}

/// A workspace whose Bitdefender tenant `lab` takes *strategies* at *url*,
/// holding *rules* (uuid, status), committed, its `origin/main` at `HEAD`.
fn workspace(strategies: &str, url: &str, rules: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let platforms = dir.path().join(".opentide/configurations/platforms");
    std::fs::create_dir_all(&platforms).unwrap();
    std::fs::write(
        platforms.join("bitdefender.toml"),
        format!(
            "[platform]\nenabled = true\nname = \"Stand-in\"\n\n[[tenants]]\nname = \
             \"lab\"\nstrategies = {strategies}\n[tenants.setup]\nssl = false\nurl = \
             \"{url}/api\"\napi_key = \"$GRAVITYZONE_API_KEY\"\n"
        ),
    )
    .unwrap();
    let rules_dir = dir.path().join("objects/rules");
    std::fs::create_dir_all(&rules_dir).unwrap();
    for (uuid, status) in rules {
        std::fs::write(rules_dir.join(format!("{uuid}.yaml")), rule(uuid, status)).unwrap();
    }
    git(dir.path(), &["init", "-q", "-b", "main"]);
    git(dir.path(), &["add", "-A"]);
    git(dir.path(), &["commit", "-q", "-m", "tip"]);
    git(
        dir.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    dir
}

/// Adds *tenants* (name, strategy) to the platform's configuration, each of
/// the backend of `lab`, at *url*.
fn add_tenants(ws: &Path, url: &str, tenants: &[(&str, &str)]) {
    let config = ws.join(".opentide/configurations/platforms/bitdefender.toml");
    let mut text = std::fs::read_to_string(&config).unwrap();
    for (name, strategy) in tenants {
        text.push_str(&format!(
            "\n[[tenants]]\nname = \"{name}\"\nstrategies = [\"{strategy}\"]\n\
             [tenants.setup]\nssl = false\nurl = \"{url}/api\"\n\
             api_key = \"$GRAVITYZONE_API_KEY\"\n"
        ));
    }
    std::fs::write(&config, text).unwrap();
}

/// A `deployment.toml` whose production push moves no status.
const PROMOTION_OFF: &str = "[promotion]\nenabled = false\n";

/// Writes *text* as the workspace's `deployment.toml`; the bundled one, with
/// promotion on, when empty.
fn write_deployment(ws: &Path, text: &str) {
    if !text.is_empty() {
        std::fs::write(ws.join(".opentide/configurations/deployment.toml"), text).unwrap();
    }
}

/// The record of *uuid*: its Bitdefender binding on `lab`, *id*, held by
/// change 41 (`merged` as given), and *extra* top-level members.
fn write_record(ws: &Path, uuid: &str, id: &str, merged: bool, extra: &str) -> std::path::PathBuf {
    let merged = if merged { "\"merged\": true, " } else { "" };
    let dir = ws.join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{uuid}.json"));
    std::fs::write(
        &path,
        format!(
            "{{\"changes\": {{\"bitdefender\": {{\"lab\": [{{{merged}\"number\": 41, \"platform\": \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
             \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, {extra}\"object_uuid\": \
             \"{uuid}\", \"platforms\": {{\"bitdefender\": {{\"lab\": \"{id}\"}}}}, \"schema\": \
             \"inflight.deployment::1.0\"}}\n"
        ),
    )
    .unwrap();
    path
}

/// A stand-in GravityZone: its listing holds *held* (id, marker uuid), and
/// it answers `deleteCustomRule` with *delete* (`None`: deleted). The
/// methods it was called with.
struct Tenant {
    _rt: tokio::runtime::Runtime,
    server: wiremock::MockServer,
    calls: Arc<Mutex<Vec<String>>>,
}

fn tenant(held: &[(&str, &str)], delete: Option<serde_json::Value>) -> Tenant {
    tenant_then(held, delete, || {})
}

/// [`tenant`], running *during* while it answers `deleteCustomRule`.
fn tenant_then(
    held: &[(&str, &str)],
    delete: Option<serde_json::Value>,
    during: impl Fn() + Send + Sync + 'static,
) -> Tenant {
    use wiremock::matchers::{method, path};
    let rt = tokio::runtime::Runtime::new().unwrap();
    let server = rt.block_on(wiremock::MockServer::start());
    let calls = Arc::new(Mutex::new(Vec::new()));
    let seen = Arc::clone(&calls);
    let items: Vec<serde_json::Value> = held
        .iter()
        .map(|(id, uuid)| {
            serde_json::json!({"id": id, "name": "Staged rule", "tags": [format!("opentide:{uuid}")]})
        })
        .collect();
    let respond = move |request: &wiremock::Request| {
        let body: serde_json::Value = serde_json::from_slice(&request.body).unwrap();
        let call = body["method"].as_str().unwrap_or_default().to_owned();
        let id = body["id"].clone();
        let answer = match call.as_str() {
            "getCustomRulesList" => serde_json::json!({
                "jsonrpc": "2.0", "id": id, "result": {"items": items, "pagesCount": 1}
            }),
            "deleteCustomRule" => match &delete {
                None => serde_json::json!({"jsonrpc": "2.0", "id": id, "result": true}),
                Some(error) => serde_json::json!({"jsonrpc": "2.0", "id": id, "error": error}),
            },
            _ => serde_json::json!({
                "jsonrpc": "2.0", "id": id, "error": {"code": -32601, "message": "Method not found"}
            }),
        };
        if call == "deleteCustomRule" {
            during();
        }
        seen.lock().unwrap().push(call);
        wiremock::ResponseTemplate::new(200).set_body_json(answer)
    };
    rt.block_on(
        wiremock::Mock::given(method("POST"))
            .and(path("/api/v1.0/jsonrpc/incidents"))
            .respond_with(respond)
            .mount(&server),
    );
    Tenant {
        _rt: rt,
        server,
        calls,
    }
}

impl Tenant {
    fn calls(&self) -> Vec<String> {
        self.calls.lock().unwrap().clone()
    }
}

/// Runs the command in *ws* with *args* and *env* (the key set).
fn retire(ws: &Path, args: &Args, env: &[(&str, &str)]) -> Report {
    retire_with(ws, args, env, &opentide_connectors::builtin())
}

/// [`retire`] against *registry*.
fn retire_with(ws: &Path, args: &Args, env: &[(&str, &str)], registry: &Registry) -> Report {
    retire_in(ws, args, env, registry, &|| false)
}

/// [`retire_with`], the run interrupted once *interrupted* says so.
fn retire_in(
    ws: &Path,
    args: &Args,
    env: &[(&str, &str)],
    registry: &Registry,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> Report {
    let mut pairs = vec![
        ("GRAVITYZONE_API_KEY".to_owned(), "key".to_owned()),
        ("OPENTIDE_DEFAULT_BRANCH".to_owned(), "main".to_owned()),
    ];
    pairs.extend(
        env.iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned())),
    );
    let env = Env::from_pairs(pairs);
    output_schema::checked(report(
        args,
        &Context {
            repo: Some(ws.to_str().unwrap()),
            env: &env,
            cwd: ws,
            proxy: None,
            interrupted,
            registry,
            now: "2026-12-22T12:00:00Z".parse().unwrap(),
        },
    ))
}

/// `--forge github --closed-unmerged 41`.
fn closed_41() -> Args {
    Args {
        closed_unmerged: vec![41],
        forge: Some("github".to_owned()),
        change_states: None,
    }
}

fn entries<'r>(report: &'r Report, key: &str) -> &'r [Json] {
    match report.outcome.data.get(key) {
        Some(Json::Array(entries)) => entries,
        other => panic!("{key}: {other:?}"),
    }
}

fn field<'j>(entry: &'j Json, key: &str) -> &'j str {
    match entry {
        Json::Object(members) => match members.get(key) {
            Some(Json::Str(text)) => text,
            other => panic!("{key}: {other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

fn code(report: &Report) -> &str {
    report
        .outcome
        .failure
        .as_ref()
        .map_or("", |failure| failure.code.as_str())
}

/// A closed change's copy on a PREVIEW-only tenant carries the rule's
/// marker: it is deleted, and the record, left holding nothing, removed.
#[test]
fn a_closed_changes_copy_is_deleted_and_its_record_removed() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    let retired = entries(&report, "staging_retired");
    assert_eq!(retired.len(), 1);
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    assert_eq!(field(&retired[0], "id"), COPY);
    assert_eq!(field(&retired[0], "held"), "binding");
    assert!(!record.exists());
    assert_eq!(
        entries(&report, "removed"),
        [Json::str(format!(
            ".opentide/inflight/deployment/{UUID}.json"
        ))]
    );
}

/// A delete the tenant refuses keeps the binding, its list the closed
/// change, for the next run: `staging_retire_failed`, exit 1.
#[test]
fn a_refused_delete_keeps_the_binding_and_fails_the_run() {
    let gz = tenant(
        &[(COPY, UUID)],
        Some(serde_json::json!({"code": -32602, "message": "Invalid params"})),
    );
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.status, Status::Failed);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "staging_retire_failed");
    let failed = entries(&report, "staging_retire_failed");
    assert_eq!(failed.len(), 1);
    assert_eq!(field(&failed[0], "outcome"), "failed");
    let kept = std::fs::read_to_string(&record).unwrap();
    assert!(kept.contains(COPY), "{kept}");
    assert!(kept.contains("\"number\": 41"), "{kept}");
}

/// A copy without the rule's marker fails the check: it is left on the
/// tenant, and the record forgets it.
#[test]
fn a_copy_without_the_marker_is_left_and_forgotten() {
    let gz = tenant(&[(COPY, OTHER)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList"]);
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert!(field(&retired[0], "reason").contains("marker"));
    assert!(!record.exists());
}

/// A change that did not close keeps its binding: nothing is sent, and the
/// record is not written.
#[test]
fn an_open_changes_binding_is_kept_and_nothing_is_sent() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let before = std::fs::read_to_string(&record).unwrap();
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(gz.calls().is_empty());
    assert!(entries(&report, "staging_retired").is_empty());
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    // Named by another forge, the number is another change.
    let other_forge = Args {
        forge: Some("gitlab".to_owned()),
        ..closed_41()
    };
    let report = retire(ws.path(), &other_forge, &[]);
    assert!(entries(&report, "staging_retired").is_empty(), "{report:?}");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// The forge's answers close a change as `--closed-unmerged` does; a change
/// they report merged is never retired.
#[test]
fn a_change_the_forge_reports_closed_is_retired() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let states = ws.path().join("states.json");
    std::fs::write(&states, "{\"github\": {\"41\": \"closed\"}}").unwrap();
    let args = Args {
        change_states: Some("states.json".to_owned()),
        ..Args::default()
    };
    std::fs::write(&states, "{\"github\": {\"41\": \"merged\"}}").unwrap();
    let before = std::fs::read_to_string(&record).unwrap();
    let report = retire(ws.path(), &args, &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(gz.calls().is_empty());
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    std::fs::write(&states, "{\"github\": {\"41\": \"closed\"}}").unwrap();
    let report = retire(ws.path(), &args, &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    assert!(!record.exists());
}

/// On a tenant that accepts RELEASE, a rule the tip deploys there is
/// production's: left, and the binding removed, with nothing sent.
#[test]
fn a_rule_the_tip_deploys_on_a_release_tenant_is_left() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        &gz.server.uri(),
        &[(UUID, "PRODUCTION")],
    );
    let record = write_record(ws.path(), UUID, COPY, false, "");
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "record"]);
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(gz.calls().is_empty());
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert_eq!(
        field(&retired[0], "reason"),
        "deployed by the default branch"
    );
    assert!(!record.exists());
    // A rule the tip holds at a status RELEASE does not deploy, with no
    // promotion to move it, is the staging copy's: deleted.
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        &gz.server.uri(),
        &[(UUID, "STAGING")],
    );
    write_deployment(ws.path(), PROMOTION_OFF);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    assert!(!record.exists());
}

/// #4645: a rule the tip only deletes is not one production deploys, so a
/// closed change's copy of it is deleted, not left enabled with nothing
/// naming it.
#[test]
fn a_copy_of_a_rule_the_tip_retires_is_deleted_on_a_release_tenant() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        &gz.server.uri(),
        &[(UUID, "REMOVED")],
    );
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    assert!(!record.exists());
}

/// #4773: a rule the tip disables is one production never creates. With no
/// binding in the shard, production has no copy, so a closed change's copy is
/// deleted. Bound to that id, the rule is production's, and is left.
#[test]
fn a_copy_of_a_rule_the_tip_disables_is_deleted_unless_the_shard_binds_it() {
    for (bound, calls, outcome) in [
        (
            false,
            &["getCustomRulesList", "deleteCustomRule"][..],
            "deleted",
        ),
        (true, &[], "left"),
    ] {
        let gz = tenant(&[(COPY, UUID)], None);
        let ws = workspace(
            "[\"PREVIEW\", \"RELEASE\"]",
            &gz.server.uri(),
            &[(UUID, "DISABLED")],
        );
        if bound {
            write_shard(ws.path(), UUID, COPY);
        }
        let record = write_record(ws.path(), UUID, COPY, false, "");
        commit_tip(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(gz.calls(), calls, "{bound}");
        let retired = entries(&report, "staging_retired");
        assert_eq!(field(&retired[0], "outcome"), outcome, "{bound}");
        assert!(!record.exists(), "{bound}");
    }
}

/// #4678: production's copy was deleted by hand, so a pull request's run
/// created the rule again, under an id the shard does not bind. Production
/// does not deploy that id: the copy goes with its change.
#[test]
fn a_copy_beside_the_shards_binding_is_deleted_on_a_release_tenant() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace(
        "[\"PREVIEW\", \"RELEASE\"]",
        &gz.server.uri(),
        &[(UUID, "PRODUCTION")],
    );
    write_shard(ws.path(), UUID, "65f000000000000000000001");
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    assert!(!record.exists());
}

/// Production's push creates the rule under the status `[promotion]` gives
/// it, and its write-back, which carries the shard and that status, fails or
/// has not landed: the tip still has the rule at the status it was merged at,
/// and no shard. A closed change that adopted the rule by its marker leaves
/// it, on production's tenant and on another of its backend. It is deleted
/// where production does not have it: promotion is off, or the shard binds
/// production's rule to another id (#4678).
#[test]
fn a_rule_production_deployed_before_its_write_back_landed_is_left() {
    let other = "65f000000000000000000001";
    for (tenants, status, deployment, bound, left) in [
        (&[][..], "STAGING", "", "", true),
        (&[], "DESIGN", "", "", true),
        (&[("production", "RELEASE")], "STAGING", "", "", true),
        (&[], "STAGING", PROMOTION_OFF, "", false),
        (&[], "STAGING", "", other, false),
    ] {
        let case = format!("{tenants:?} {status} {deployment:?} {bound:?}");
        let gz = tenant(&[(COPY, UUID)], None);
        let strategies = if tenants.is_empty() {
            "[\"PREVIEW\", \"RELEASE\"]"
        } else {
            "[\"PREVIEW\"]"
        };
        let ws = workspace(strategies, &gz.server.uri(), &[(UUID, status)]);
        add_tenants(ws.path(), &gz.server.uri(), tenants);
        write_deployment(ws.path(), deployment);
        if !bound.is_empty() {
            write_shard(ws.path(), UUID, bound);
        }
        let record = write_record(ws.path(), UUID, COPY, false, "");
        commit_tip(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(
            report.outcome.exit_code,
            ExitCode::Success,
            "{case}: {report:?}"
        );
        let retired = &entries(&report, "staging_retired")[0];
        if left {
            assert!(gz.calls().is_empty(), "{case}: {:?}", gz.calls());
            assert_eq!(field(retired, "outcome"), "left", "{case}");
            assert!(
                field(retired, "reason").starts_with("deployed by the default branch"),
                "{case}: {retired:?}"
            );
        } else {
            assert_eq!(
                gz.calls(),
                ["getCustomRulesList", "deleteCustomRule"],
                "{case}"
            );
            assert_eq!(field(retired, "outcome"), "deleted", "{case}");
        }
        assert!(!record.exists(), "{case}");
    }
}

/// #4678: only a production tenant whose rule the shard binds to another id
/// is ruled out. One the shard does not bind may have taken the copy, so it
/// is left, and the reason names that tenant.
#[test]
fn a_copy_another_production_tenant_may_have_taken_is_left() {
    const OTHER_ID: &str = "65f000000000000000000001";
    // The tenants the shard binds, and `lab`'s strategies.
    for (bound, strategies, named) in [
        ("\"lab\": \"ID\"", "[\"PREVIEW\"]", "first"),
        ("\"first\": \"ID\"", "[\"PREVIEW\"]", "second"),
        (
            "\"lab\": \"ID\", \"first\": \"ID\"",
            "[\"PREVIEW\", \"RELEASE\"]",
            "second",
        ),
    ] {
        let gz = tenant(&[(COPY, UUID)], None);
        let ws = workspace(strategies, &gz.server.uri(), &[(UUID, "PRODUCTION")]);
        add_tenants(
            ws.path(),
            &gz.server.uri(),
            &[("first", "RELEASE"), ("second", "RELEASE")],
        );
        write_shard(ws.path(), UUID, "ID");
        let shard = ws
            .path()
            .join(format!(".opentide/states/deployment/{UUID}.json"));
        let text = std::fs::read_to_string(&shard).unwrap();
        assert!(text.contains("\"lab\": \"ID\""), "{text}");
        let text = text.replace("\"lab\": \"ID\"", bound);
        std::fs::write(&shard, text.replace("\"ID\"", &format!("\"{OTHER_ID}\""))).unwrap();
        write_record(ws.path(), UUID, COPY, false, "");
        commit_tip(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert!(gz.calls().is_empty(), "{bound}: {:?}", gz.calls());
        let retired = &entries(&report, "staging_retired")[0];
        assert!(
            field(retired, "reason").contains(&format!("on the tenant \"{named}\"")),
            "{bound}: {retired:?}"
        );
    }
}

/// Two open pull requests reach one copy through two tenants of a backend:
/// it stays while the second is open, and goes when both have closed.
#[test]
fn a_copy_another_tenants_change_holds_is_left() {
    for (strategy, other, deleted) in [
        ("RELEASE", 42, false),
        ("PREVIEW", 42, false),
        ("PREVIEW", 41, true),
    ] {
        let case = format!("{strategy} {other}");
        let gz = tenant(&[(COPY, UUID)], None);
        let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
        add_tenants(
            ws.path(),
            &gz.server.uri(),
            &[("beside", strategy), ("production", "RELEASE")],
        );
        let record = write_record(ws.path(), UUID, COPY, false, "");
        let mut value: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
        let mut change = value["changes"]["bitdefender"]["lab"].clone();
        change[0]["number"] = other.into();
        change[0]["url"] = format!("https://github.com/o/r/pull/{other}").into();
        value["changes"]["bitdefender"]["beside"] = change;
        value["platforms"]["bitdefender"]["beside"] = COPY.into();
        std::fs::write(&record, value.to_string()).unwrap();
        commit_tip(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(
            gz.calls().contains(&"deleteCustomRule".to_owned()),
            deleted,
            "{case}: {report:?}"
        );
        assert_eq!(record.exists(), !deleted, "{case}");
        if !deleted {
            let kept = std::fs::read_to_string(&record).unwrap();
            assert!(kept.contains("beside") && !kept.contains("lab"), "{kept}");
        }
    }
}

/// An id another record binds is not this record's: left and forgotten,
/// never deleted; the other record keeps it.
#[test]
fn an_id_another_record_binds_is_left() {
    let gz = tenant(&[(COPY, UUID)], None);
    // The other rule is at the tip and still targets the tenant: its merged
    // binding is that tenant's state, not pruned.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[(OTHER, "STAGING")]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let other = write_record(ws.path(), OTHER, COPY, true, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    let retired = entries(&report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "reason"), "bound elsewhere");
    assert!(!record.exists());
    assert!(other.exists());
}

/// Two records naming one copy: the first forgets it as the other's, and
/// the second, no longer sharing it, deletes it. Neither leaves it to the
/// other.
#[test]
fn a_copy_two_closed_records_name_is_deleted_once() {
    let gz = tenant(&[(COPY, OTHER)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let first = write_record(ws.path(), UUID, COPY, false, "");
    let second = write_record(ws.path(), OTHER, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    let outcomes: Vec<_> = entries(&report, "staging_retired")
        .iter()
        .map(|entry| (field(entry, "object_uuid"), field(entry, "outcome")))
        .collect();
    assert_eq!(outcomes, [(UUID, "left"), (OTHER, "deleted")]);
    assert!(!first.exists() && !second.exists());
}

/// A platform whose connector cannot make the ownership check keeps its
/// entry, opens no tenant (its key is not even set), and exits 0
/// (deployment-state 1.27).
#[test]
fn a_platform_without_the_check_keeps_its_entry_and_opens_no_tenant() {
    let gz = tenant(&[], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let dir = ws.path().join(".opentide/inflight/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    let record = dir.join(format!("{UUID}.json"));
    let text = format!(
        "{{\"changes\": {{\"sentinel_one\": {{\"lab\": [{{\"number\": 41, \"platform\": \"github\", \"recorded_at\": \"2026-12-21T10:15:00+00:00\", \"url\": \
         \"https://github.com/o/r/pull/41\", \"version\": 1}}]}}}}, \"object_uuid\": \"{UUID}\", \
         \"platforms\": {{\"sentinel_one\": {{\"lab\": \"1234\"}}}}, \"schema\": \
         \"inflight.deployment::1.0\"}}\n"
    );
    std::fs::write(&record, &text).unwrap();
    // A connector that keeps the trait's default: no ownership check.
    let opened = Arc::new(Mutex::new(Vec::new()));
    let mut registry = Registry::new();
    registry
        .register(Box::new(Unchecked(Arc::clone(&opened))))
        .unwrap();
    let report = retire_with(ws.path(), &closed_41(), &[], &registry);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert_eq!(
        field(&retired[0], "reason"),
        "ownership check not available"
    );
    // Kept as it was: the binding and its change, for a later run.
    let kept = std::fs::read_to_string(&record).unwrap();
    assert!(kept.contains("\"1234\""), "{kept}");
    assert!(kept.contains("\"number\": 41"), "{kept}");
    assert_eq!(*opened.lock().unwrap(), Vec::<String>::new());
}

/// A SentinelOne stand-in that keeps [`Deployer::retires_staged`]'s
/// default: it records any call the command makes on it, which must be none.
struct Unchecked(Arc<Mutex<Vec<String>>>);

impl Platform for Unchecked {
    fn id(&self) -> &'static str {
        "sentinel_one"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for Unchecked {
    fn open<'a>(&'a self, _cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        self.0.lock().unwrap().push("open".to_owned());
        Box::pin(async { Ok(()) })
    }

    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.0.lock().unwrap().push("deploy".to_owned());
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(None, operation)) })
    }
}

/// A checkout that is not the fetched default-branch tip is refused before
/// any record is read: nothing is sent or written.
#[test]
fn a_checkout_off_the_default_branch_tip_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    git(ws.path(), &["add", "-A"]);
    git(ws.path(), &["commit", "-q", "-m", "ahead of the tip"]);
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "staging_tip_unread");
    assert!(gz.calls().is_empty());
    assert!(record.exists());
    // The tip `origin/HEAD` points to serves when no default branch is
    // named; a missing one is refused the same way.
    git(
        ws.path(),
        &["update-ref", "refs/remotes/origin/main", "HEAD"],
    );
    git(
        ws.path(),
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/main",
        ],
    );
    let report = retire(ws.path(), &closed_41(), &[("OPENTIDE_DEFAULT_BRANCH", "")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists());
    let report = retire(
        ws.path(),
        &closed_41(),
        &[("OPENTIDE_DEFAULT_BRANCH", "trunk")],
    );
    assert_eq!(code(&report), "staging_tip_unread");
}

/// `--closed-unmerged` outside CI names no forge without `--forge`: refused.
#[test]
fn a_change_without_a_forge_is_refused_outside_ci() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let args = Args {
        forge: None,
        ..closed_41()
    };
    let report = retire(ws.path(), &args, &[]);
    assert_eq!(code(&report), "change_forge_unknown");
    assert!(record.exists());
    // In GitHub Actions the number is a GitHub pull request's.
    let report = retire(ws.path(), &args, &[("GITHUB_ACTIONS", "true")]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists());
}

/// On Azure Pipelines the number belongs to the repository's host: a record
/// of a GitHub pull request is retired where the pipeline builds a GitHub
/// repository, and kept where it builds one of Azure Repos.
#[test]
fn an_azure_pipelines_change_belongs_to_the_repositorys_host() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let args = Args {
        forge: None,
        ..closed_41()
    };
    let azure = |provider| {
        [
            ("TF_BUILD", "True"),
            ("BUILD_REPOSITORY_PROVIDER", provider),
        ]
    };
    let report = retire(ws.path(), &args, &azure("TfsGit"));
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(record.exists());
    let report = retire(ws.path(), &args, &azure("GitHub"));
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists());
}

/// A record that does not read is kept, fails the run, and makes every
/// other record's ownership unknown: no copy is deleted on its strength.
#[test]
fn an_unreadable_record_fails_the_run_and_deletes_nothing() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let broken = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{OTHER}.json"));
    std::fs::write(&broken, "{not json").unwrap();
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert!(gz.calls().is_empty());
    // The broken record, and the readable one, whose ownership answers are
    // errors while another record's ids are unknown.
    assert_eq!(entries(&report, "records_unread").len(), 2);
    assert!(record.exists() && broken.exists());
}

/// A `displaced` id is deleted whatever any change's state, without the
/// marker check (the shard it came from proved it this rule's); the
/// record's binding, whose change is open, stays.
#[test]
fn a_displaced_id_is_deleted_without_the_marker_check() {
    const FORMER: &str = "bbbbbbbbbbbbbbbbbbbbbbbb";
    let gz = tenant(&[(COPY, UUID), (FORMER, OTHER)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(
        ws.path(),
        UUID,
        COPY,
        false,
        &format!("\"displaced\": {{\"bitdefender\": {{\"lab\": [\"{FORMER}\"]}}}}, "),
    );
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(
        gz.calls().ends_with(&["deleteCustomRule".to_owned()]),
        "{:?}",
        gz.calls()
    );
    let retired = entries(&report, "staging_retired");
    assert_eq!(retired.len(), 1, "{report:?}");
    assert_eq!(field(&retired[0], "id"), FORMER);
    assert_eq!(field(&retired[0], "held"), "displaced");
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    let kept = std::fs::read_to_string(&record).unwrap();
    assert!(kept.contains(COPY) && !kept.contains(FORMER), "{kept}");
}

/// A pull request the GitHub event says merged did not close without
/// merging: its copies may be production's before the fold reaches the
/// tip, so the run is refused, and nothing is sent or written.
#[test]
fn a_pull_request_the_event_says_merged_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let before = std::fs::read_to_string(&record).unwrap();
    let events = tempfile::tempdir().unwrap();
    let event = events.path().join("event.json");
    let path = event.to_str().unwrap();
    std::fs::write(
        &event,
        "{\"action\": \"closed\", \"pull_request\": {\"number\": 41, \"merged\": true}}",
    )
    .unwrap();
    let ci = [("GITHUB_ACTIONS", "true"), ("GITHUB_EVENT_PATH", path)];
    let report = retire(ws.path(), &closed_41(), &ci);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "change_merged");
    assert!(gz.calls().is_empty());
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    // Closed without merging, by the same event: retired.
    std::fs::write(
        &event,
        "{\"action\": \"closed\", \"pull_request\": {\"number\": 41, \"merged\": false}}",
    )
    .unwrap();
    let report = retire(ws.path(), &closed_41(), &ci);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists());
}

/// Commits everything and moves `origin/main` to it.
fn commit_tip(ws: &Path) {
    git(ws, &["add", "-A"]);
    git(ws, &["commit", "-q", "-m", "tip"]);
    git(ws, &["update-ref", "refs/remotes/origin/main", "HEAD"]);
}

/// The shard of *uuid*, binding *id* on Bitdefender's `lab`.
fn write_shard(ws: &Path, uuid: &str, id: &str) {
    let dir = ws.join(".opentide/states/deployment");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join(format!("{uuid}.json")),
        format!(
            "{{\"schema\": \"deployment.state::1.0\", \"object_uuid\": \"{uuid}\", \
             \"platforms\": {{\"bitdefender\": {{\"lab\": \"{id}\"}}}}}}\n"
        ),
    )
    .unwrap();
}

/// Moves the record at *path* from change 41 to *number*.
fn held_by(path: &Path, number: u64) {
    let text = std::fs::read_to_string(path)
        .unwrap()
        .replace("\"number\": 41", &format!("\"number\": {number}"))
        .replace("pull/41", &format!("pull/{number}"));
    std::fs::write(path, text).unwrap();
}

/// A shard, configuration or rule the working tree changed, added or
/// deleted since `HEAD` would stand in for the tip: refused before a record
/// is read. The records the command writes are not looked at.
#[test]
fn uncommitted_changes_to_what_the_run_reads_are_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    type Change = fn(&Path);
    let changes: [(&str, Change); 4] = [
        ("a rule edited", |ws| {
            let path = ws.join(format!("objects/rules/{OTHER}.yaml"));
            let text = std::fs::read_to_string(&path).unwrap();
            std::fs::write(path, text.replace("evil.exe", "good.exe")).unwrap();
        }),
        ("a rule deleted", |ws| {
            std::fs::remove_file(ws.join(format!("objects/rules/{OTHER}.yaml"))).unwrap();
        }),
        ("a shard deleted", |ws| {
            std::fs::remove_file(ws.join(format!(".opentide/states/deployment/{OTHER}.json")))
                .unwrap();
        }),
        ("a configuration added", |ws| {
            std::fs::write(ws.join(".opentide/configurations/extra.toml"), "").unwrap();
        }),
    ];
    for (what, change) in changes {
        let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[(OTHER, "STAGING")]);
        write_shard(ws.path(), OTHER, "bbbbbbbbbbbbbbbbbbbbbbbb");
        commit_tip(ws.path());
        let record = write_record(ws.path(), UUID, COPY, false, "");
        let before = std::fs::read_to_string(&record).unwrap();
        change(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{what}");
        assert_eq!(code(&report), "staging_tip_unread", "{what}");
        assert!(
            report.outcome.message.contains("uncommitted changes"),
            "{what}: {}",
            report.outcome.message
        );
        assert_eq!(std::fs::read_to_string(&record).unwrap(), before, "{what}");
    }
    assert!(gz.calls().is_empty());
    // An uncommitted record (the command's own output) is not a change of
    // the tip: retired.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(!record.exists());
}

/// `--closed-unmerged` never overrides the forge: a flagged change
/// `--change-states` says merged or open refuses the run, and nothing is
/// sent or written.
#[test]
fn a_flagged_change_the_forge_says_merged_or_open_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let before = std::fs::read_to_string(&record).unwrap();
    let states = ws.path().join("states.json");
    for (state, expected) in [("merged", "change_merged"), ("open", "change_open")] {
        std::fs::write(&states, format!("{{\"github\": {{\"41\": \"{state}\"}}}}")).unwrap();
        let args = Args {
            change_states: Some(states.to_str().unwrap().to_owned()),
            ..closed_41()
        };
        let report = retire(ws.path(), &args, &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{state}");
        assert_eq!(code(&report), expected);
        assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    }
    assert!(gz.calls().is_empty());
}

/// A rule file at the tip that does not load leaves what the tip deploys
/// unknown: on a tenant that accepts `RELEASE`, nothing is deleted.
#[test]
fn a_rule_the_tip_cannot_load_deletes_nothing_on_a_release_tenant() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\", \"RELEASE\"]", &gz.server.uri(), &[]);
    std::fs::write(
        ws.path().join(format!("objects/rules/{UUID}.yaml")),
        "name: [\n",
    )
    .unwrap();
    commit_tip(ws.path());
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(gz.calls().is_empty());
    assert!(record.exists());
}

/// A shards folder that cannot be listed leaves every owner unknown:
/// nothing is deleted.
#[test]
fn an_unlistable_shards_folder_deletes_nothing() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::create_dir_all(ws.path().join(".opentide/states")).unwrap();
    std::fs::write(ws.path().join(".opentide/states/deployment"), "").unwrap();
    commit_tip(ws.path());
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(gz.calls().is_empty());
    assert!(record.exists());
}

/// An id a shard binds is production's: left, never deleted.
#[test]
fn an_id_a_shard_binds_is_left() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    write_shard(ws.path(), OTHER, COPY);
    commit_tip(ws.path());
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(gz.calls().is_empty());
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert_eq!(field(&retired[0], "reason"), "bound elsewhere");
    assert!(!record.exists());
}

/// A copy a closed change's record and an open change's record both name
/// is kept, whichever record is read first.
#[test]
fn a_copy_an_open_change_also_names_is_kept_in_either_order() {
    let gz = tenant(&[(COPY, UUID), (COPY, OTHER)], None);
    for open in [UUID, OTHER] {
        let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
        let first = write_record(ws.path(), UUID, COPY, false, "");
        let second = write_record(ws.path(), OTHER, COPY, false, "");
        held_by(if open == UUID { &first } else { &second }, 42);
        let kept = if open == UUID { &first } else { &second };
        let before = std::fs::read_to_string(kept).unwrap();
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(std::fs::read_to_string(kept).unwrap(), before, "{open}");
        let retired = entries(&report, "staging_retired");
        assert_eq!(retired.len(), 1, "{report:?}");
        assert_eq!(field(&retired[0], "outcome"), "left");
    }
    assert!(gz.calls().is_empty());
}

/// A tenant that refuses the key fails the rest of its deletes without
/// sending them: each kept for the next run.
#[test]
fn a_tenant_failure_fails_its_other_deletes_unsent() {
    const SECOND: &str = "cccccccccccccccccccccccc";
    let gz = tenant(
        &[(COPY, UUID), (SECOND, OTHER)],
        Some(serde_json::json!({"code": -32001, "message": "no"})),
    );
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let first = write_record(ws.path(), UUID, COPY, false, "");
    let second = write_record(ws.path(), OTHER, SECOND, false, "");
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    let deletes = gz
        .calls()
        .iter()
        .filter(|call| *call == "deleteCustomRule")
        .count();
    assert_eq!(deletes, 1, "{:?}", gz.calls());
    assert_eq!(
        entries(&report, "staging_retire_failed").len(),
        2,
        "{report:?}"
    );
    assert!(first.exists() && second.exists());
}

/// Moves the record at *path*'s change to *recorded_at*.
fn recorded(path: &Path, recorded_at: &str) {
    let text = std::fs::read_to_string(path)
        .unwrap()
        .replace("2026-12-21T10:15:00+00:00", recorded_at);
    std::fs::write(path, text).unwrap();
}

/// No forge answer: a change whose newest run is older than
/// `inflight_max_age` (14 days by default) counts as closed, unless the tip
/// holds its rule at its version (merged) or the forge says otherwise.
#[test]
fn a_change_the_forge_did_not_answer_closes_once_stale() {
    const STALE: &str = "2026-11-01T10:15:00+00:00";
    let gz = tenant(&[(COPY, UUID)], None);
    // Stale, and the tip does not hold the rule: deleted.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    recorded(&record, STALE);
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    assert!(!record.exists());

    let kept = |ws: &Path, args: &Args, why: &str| {
        let record = write_record(ws, UUID, COPY, false, "");
        recorded(&record, STALE);
        let before = std::fs::read_to_string(&record).unwrap();
        let report = retire(ws, args, &[]);
        assert_eq!(
            report.outcome.exit_code,
            ExitCode::Success,
            "{why}: {report:?}"
        );
        assert_eq!(std::fs::read_to_string(&record).unwrap(), before, "{why}");
    };
    // The tip holds the rule at the change's version: merged, not closed.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[(UUID, "STAGING")]);
    kept(ws.path(), &Args::default(), "the tip holds it");
    // The forge says it is open.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let states = ws.path().join("states.json");
    std::fs::write(&states, "{\"github\": {\"41\": \"open\"}}").unwrap();
    let open = Args {
        change_states: Some(states.to_str().unwrap().to_owned()),
        ..Args::default()
    };
    kept(ws.path(), &open, "the forge says open");
    // A longer inflight_max_age keeps it.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::write(
        ws.path().join(".opentide/configurations/drift.toml"),
        "inflight_max_age = 90\n",
    )
    .unwrap();
    commit_tip(ws.path());
    kept(ws.path(), &Args::default(), "inflight_max_age 90");
    // So does one too large to subtract ("never stale").
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::write(
        ws.path().join(".opentide/configurations/drift.toml"),
        "inflight_max_age = 9223372036854775807\n",
    )
    .unwrap();
    commit_tip(ws.path());
    kept(ws.path(), &Args::default(), "inflight_max_age i64::MAX");
    // The event run names another change: no other change goes stale in it.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let other = Args {
        closed_unmerged: vec![99],
        forge: Some("github".to_owned()),
        ..Args::default()
    };
    kept(ws.path(), &other, "the event run names #99");
    // A recent run of the same change, on another rule, keeps it open.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    write_record(ws.path(), OTHER, "bbbbbbbbbbbbbbbbbbbbbbbb", false, "");
    kept(ws.path(), &Args::default(), "a recent run elsewhere");
    // A tip whose rules do not all load decides nothing stale.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::write(
        ws.path().join(format!("objects/rules/{OTHER}.yaml")),
        "name: [\n",
    )
    .unwrap();
    commit_tip(ws.path());
    kept(ws.path(), &Args::default(), "an unloadable tip");
    assert_eq!(gz.calls().len(), 2, "{:?}", gz.calls());
}

/// An unread record may hold a newer run of a change: while one is unread,
/// no change goes stale, so no record's change list is edited on the
/// strength of staleness either (a stale #41 beside a recent #43 stays, or
/// #43 closing later would delete a copy #41 still holds).
#[test]
fn an_unread_record_makes_no_change_stale() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    recorded(&record, "2026-11-01T10:15:00+00:00");
    let text = std::fs::read_to_string(&record).unwrap().replace(
        "\"version\": 1}]",
        "\"version\": 1}, {\"number\": 43, \"platform\": \"github\", \"recorded_at\": \
         \"2026-12-21T10:15:00+00:00\", \"url\": \"https://github.com/o/r/pull/43\", \
         \"version\": 1}]",
    );
    std::fs::write(&record, &text).unwrap();
    let broken = ws
        .path()
        .join(format!(".opentide/inflight/deployment/{OTHER}.json"));
    std::fs::write(&broken, "{not json").unwrap();
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    assert_eq!(std::fs::read_to_string(&record).unwrap(), text);
    // Readable again, the same run retires #41 from the binding #43 holds.
    std::fs::remove_file(&broken).unwrap();
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let after = std::fs::read_to_string(&record).unwrap();
    assert!(
        !after.contains("pull/41") && after.contains("pull/43"),
        "{after}"
    );
}

/// A `PREVIEW`-only tenant's own prune: a binding only merged changes hold,
/// whose rule the tip no longer routes to that tenant, is deleted; one the
/// tip still routes there is that tenant's state, and kept.
#[test]
fn a_preview_only_binding_the_tip_no_longer_routes_there_is_pruned() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[(UUID, "STAGING")]);
    let record = write_record(ws.path(), UUID, COPY, true, "");
    let before = std::fs::read_to_string(&record).unwrap();
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(gz.calls().is_empty());
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
    // The rule's status no longer maps to PREVIEW: pruned.
    for status in ["PRODUCTION", ""] {
        let rules: &[(&str, &str)] = if status.is_empty() {
            &[]
        } else {
            &[(UUID, status)]
        };
        let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), rules);
        let record = write_record(ws.path(), UUID, COPY, true, "");
        let report = retire(ws.path(), &Args::default(), &[]);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        let retired = entries(&report, "staging_retired");
        assert_eq!(field(&retired[0], "outcome"), "deleted", "{status:?}");
        assert!(!record.exists(), "{status:?}");
    }
}

/// #4644: on a tenant that accepts `RELEASE`, a binding only merged changes
/// hold is the fold's to take, and kept, unless the tip does not have the rule
/// for the tenant and no shard binds one there: its pull request took the rule
/// back before it merged, so production never had the copy.
#[test]
fn a_merged_copy_of_a_rule_the_tip_does_not_have_is_pruned_on_a_release_tenant() {
    let gz = tenant(&[(COPY, UUID)], None);
    let elsewhere = rule(UUID, "PRODUCTION").replace("status:", "tenants: [other]\n    status:");
    let ran = |rules: &[(&str, &str)], file: Option<&str>, bound: bool| {
        let ws = workspace("[\"PREVIEW\", \"RELEASE\"]", &gz.server.uri(), rules);
        if let Some(text) = file {
            std::fs::write(ws.path().join("objects/rules/rule.yaml"), text).unwrap();
        }
        if bound {
            write_shard(ws.path(), UUID, "65f000000000000000000001");
        }
        let record = write_record(ws.path(), UUID, COPY, true, "");
        commit_tip(ws.path());
        let report = retire(ws.path(), &Args::default(), &[]);
        let calls = std::mem::take(&mut *gz.calls.lock().unwrap());
        (report, record.exists(), calls)
    };
    let gone: &[(&str, &str)] = &[];
    for file in [None, Some(elsewhere.as_str())] {
        let (report, recorded, calls) = ran(gone, file, false);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert_eq!(calls, ["getCustomRulesList", "deleteCustomRule"]);
        assert!(!recorded, "{file:?}");
    }
    // The tip has the rule, whatever its status, or a shard binds one: the
    // next push's fold decides.
    for (rules, bound) in [
        (&[(UUID, "PRODUCTION")][..], false),
        (&[(UUID, "STAGING")], false),
        (&[(UUID, "REMOVED")], false),
        (gone, true),
    ] {
        let (report, recorded, calls) = ran(rules, None, bound);
        assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
        assert!(calls.is_empty(), "{rules:?}: {calls:?}");
        assert!(recorded, "{rules:?}");
    }
    // A tenant the configuration no longer has takes no delete, and fails no
    // run: its record is kept.
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let toml = ws
        .path()
        .join(".opentide/configurations/platforms/bitdefender.toml");
    let text = std::fs::read_to_string(&toml).unwrap();
    std::fs::write(&toml, text.replace("\"lab\"", "\"renamed\"")).unwrap();
    let record = write_record(ws.path(), UUID, COPY, true, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &Args::default(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(record.exists());
    // A tip that does not read may have it: nothing is deleted.
    let (report, recorded, calls) = ran(gone, Some("name: [unclosed\n"), false);
    assert_ne!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert!(calls.is_empty(), "{calls:?}");
    assert!(recorded);
}

/// #4606: the staging copy of `lab`, which takes `PREVIEW` alone, is left
/// when `production`, a `RELEASE` tenant of the same backend, may deploy it:
/// the tip deploys the rule there, or the shard binds the id there. It is
/// deleted when `production` is another backend, when it does not deploy the
/// rule (no promotion moves its status), or once the shard binds production's
/// rule to another id (#4678).
#[test]
fn a_copy_on_a_backend_production_shares_is_left() {
    const SAME: &str = "$GRAVITYZONE_API_KEY";
    const UNSET: &str = "$PRODUCTION_KEY";
    let named = |reaches: &str| {
        format!(
            "deployed by the default branch on the tenant \"production\", which {reaches} the same \
             backend as \"lab\""
        )
    };
    let elsewhere = || Some("bound elsewhere".to_owned());
    let cases = [
        (SAME, true, "", "PRODUCTION", Some(named("reaches"))),
        (UNSET, true, "", "PRODUCTION", Some(named("may reach"))),
        (SAME, true, COPY, "PRODUCTION", elsewhere()),
        (UNSET, true, COPY, "STAGING", elsewhere()),
        (SAME, true, "cccccccccccccccccccccccc", "PRODUCTION", None),
        (UNSET, true, "cccccccccccccccccccccccc", "PRODUCTION", None),
        (SAME, true, "", "STAGING", Some(named("reaches"))),
        (SAME, true, "", "STAGING_UNPROMOTED", None),
        (SAME, false, "", "PRODUCTION", None),
    ];
    for (key, shares, bound, status, left) in cases {
        let case = format!("{key} {shares} {bound:?} {status}");
        let gz = tenant(&[(COPY, UUID)], None);
        let (status, promotion) = match status.strip_suffix("_UNPROMOTED") {
            Some(status) => (status, PROMOTION_OFF),
            None => (status, ""),
        };
        let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[(UUID, status)]);
        write_deployment(ws.path(), promotion);
        let config = ws
            .path()
            .join(".opentide/configurations/platforms/bitdefender.toml");
        let text = std::fs::read_to_string(&config).unwrap();
        let url = if shares {
            format!("{}/api", gz.server.uri())
        } else {
            "https://elsewhere.invalid/api".to_owned()
        };
        std::fs::write(
            &config,
            format!(
                "{text}\n[[tenants]]\nname = \"production\"\nstrategies = [\"RELEASE\"]\n\
                 [tenants.setup]\nssl = false\nurl = \"{url}\"\napi_key = \"{key}\"\n"
            ),
        )
        .unwrap();
        if !bound.is_empty() {
            write_shard(ws.path(), UUID, bound);
            let shard = ws
                .path()
                .join(format!(".opentide/states/deployment/{UUID}.json"));
            let text = std::fs::read_to_string(&shard).unwrap();
            std::fs::write(&shard, text.replace("\"lab\"", "\"production\"")).unwrap();
        }
        let record = write_record(ws.path(), UUID, COPY, false, "");
        commit_tip(ws.path());
        let report = retire(ws.path(), &closed_41(), &[]);
        assert_eq!(
            report.outcome.exit_code,
            ExitCode::Success,
            "{case}: {report:?}"
        );
        let retired = &entries(&report, "staging_retired")[0];
        if let Some(reason) = left {
            assert_eq!(field(retired, "reason"), reason, "{case}");
            assert!(gz.calls().is_empty(), "{case}: {:?}", gz.calls());
        } else {
            assert_eq!(field(retired, "outcome"), "deleted", "{case}");
            assert!(
                gz.calls().contains(&"deleteCustomRule".to_owned()),
                "{case}"
            );
        }
        assert!(!record.exists(), "{case}");
    }
}

#[test]
fn a_forge_the_command_does_not_know_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let args = Args {
        forge: Some("bitbucket".to_owned()),
        ..closed_41()
    };
    let report = retire(ws.path(), &args, &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "change_forge_unknown");
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.contains("--forge bitbucket: not github, gitlab or azure"),
        "{message}"
    );
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    assert!(record.exists());
}

/// A records folder that cannot be listed is not one without records: the
/// run fails and says why.
#[test]
fn a_records_folder_that_cannot_be_listed_fails_the_run() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::create_dir_all(ws.path().join(".opentide/inflight")).unwrap();
    std::fs::write(ws.path().join(".opentide/inflight/deployment"), "").unwrap();
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "command_failed");
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("could not be read"), "{message}");
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
}

/// What the tip deploys cannot be told from rules outside it, so nothing is
/// deleted.
#[test]
fn a_rules_folder_outside_the_workspace_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let outside = tempfile::tempdir().unwrap();
    std::fs::write(
        ws.path().join(".opentide/configurations/paths.toml"),
        format!("[paths.objects]\nrule = \"{}\"\n", outside.path().display()),
    )
    .unwrap();
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "staging_tip_unread");
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(message.contains("is outside the workspace"), "{message}");
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    assert!(record.exists());
}

#[test]
fn a_drift_policy_that_does_not_read_is_refused() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    std::fs::write(
        ws.path().join(".opentide/configurations/drift.toml"),
        "nonsense = 1\n",
    )
    .unwrap();
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert_eq!(code(&report), "drift_policy_invalid");
    let message = &report.outcome.failure.as_ref().unwrap().message;
    assert!(
        message.starts_with("The drift policy is invalid: "),
        "{message}"
    );
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    assert!(record.exists());
}

/// A shard that does not read may bind the copy, so no record's copy is
/// deleted, and the run says so.
#[test]
fn an_unreadable_shard_fails_the_run_and_deletes_nothing() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(states.join(format!("{OTHER}.json")), "{not json").unwrap();
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let before = std::fs::read_to_string(&record).unwrap();
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    let unread = entries(&report, "records_unread");
    assert_eq!(unread.len(), 1, "{report:?}");
    assert!(field(&unread[0], "message").contains(OTHER), "{report:?}");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// A file of the state folder that is no shard binds nothing.
#[test]
fn a_note_in_the_state_folder_binds_nothing() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let states = ws.path().join(".opentide/states/deployment");
    std::fs::create_dir_all(&states).unwrap();
    std::fs::write(states.join("README.md"), "Deployment state.\n").unwrap();
    std::fs::write(states.join(".gitkeep"), "").unwrap();
    let record = write_record(ws.path(), UUID, COPY, false, "");
    commit_tip(ws.path());
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    assert!(!record.exists());
}

/// A record that cannot be written after its copy was deleted fails the run
/// and is named, so nothing is taken for forgotten.
#[test]
fn a_record_that_cannot_be_written_is_named_and_fails_the_run() {
    let slot: Arc<Mutex<Option<std::path::PathBuf>>> = Arc::default();
    let replaced = Arc::clone(&slot);
    let gz = tenant_then(&[(COPY, UUID)], None, move || {
        let path = replaced.lock().unwrap().clone().unwrap();
        std::fs::remove_file(&path).unwrap();
        std::fs::create_dir(&path).unwrap();
        std::fs::write(path.join("in-the-way"), "").unwrap();
    });
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    *slot.lock().unwrap() = Some(record);
    let report = retire(ws.path(), &closed_41(), &[]);
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert_eq!(gz.calls(), ["getCustomRulesList", "deleteCustomRule"]);
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "deleted");
    let unread = entries(&report, "records_unread");
    assert_eq!(unread.len(), 1, "{report:?}");
    let message = field(&unread[0], "message");
    assert!(message.starts_with("could not be written ("), "{message}");
    assert!(entries(&report, "removed").is_empty(), "{report:?}");
}

/// An interrupted run asks the tenant nothing and keeps the binding.
#[test]
fn an_interrupted_run_deletes_nothing_and_keeps_the_binding() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let before = std::fs::read_to_string(&record).unwrap();
    let report = retire_in(
        ws.path(),
        &closed_41(),
        &[],
        &opentide_connectors::builtin(),
        &|| true,
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure, "{report:?}");
    assert!(gz.calls().is_empty(), "{:?}", gz.calls());
    let failed = entries(&report, "staging_retire_failed");
    assert_eq!(field(&failed[0], "outcome"), "failed");
    assert_eq!(field(&failed[0], "message"), "interrupted");
    assert_eq!(std::fs::read_to_string(&record).unwrap(), before);
}

/// A Bitdefender stand-in whose connector says it cannot make the ownership
/// check once asked.
struct CannotTell;

impl Platform for CannotTell {
    fn id(&self) -> &'static str {
        "bitdefender"
    }

    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
}

impl Deployer for CannotTell {
    fn open<'a>(&'a self, _cx: TenantContext<'a>) -> BoxFuture<'a, Result<(), DeployError>> {
        Box::pin(async { Ok(()) })
    }

    fn deploy<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        let operation = request.operation;
        Box::pin(async move { Ok(DeployOutcome::new(None, operation)) })
    }

    fn retires_staged(&self) -> bool {
        true
    }

    fn retire_staged<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        _request: &'a StagedDelete,
    ) -> BoxFuture<'a, Result<Retired, DeployError>> {
        Box::pin(async { Ok(Retired::Unavailable) })
    }
}

#[test]
fn a_copy_whose_check_is_not_available_is_left_and_stays_bound() {
    let gz = tenant(&[(COPY, UUID)], None);
    let ws = workspace("[\"PREVIEW\"]", &gz.server.uri(), &[]);
    let record = write_record(ws.path(), UUID, COPY, false, "");
    let mut registry = Registry::new();
    registry.register(Box::new(CannotTell)).unwrap();
    let report = retire_with(ws.path(), &closed_41(), &[], &registry);
    assert_eq!(report.outcome.exit_code, ExitCode::Success, "{report:?}");
    let retired = entries(&report, "staging_retired");
    assert_eq!(field(&retired[0], "outcome"), "left");
    assert_eq!(
        field(&retired[0], "reason"),
        "ownership check not available"
    );
    let kept = std::fs::read_to_string(&record).unwrap();
    assert!(
        kept.contains(COPY) && kept.contains("\"number\": 41"),
        "{kept}"
    );
}
