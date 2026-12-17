//! `opentide drift` of the platforms whose dry run shows a rule as a list of
//! one write (`[{"method", "url", "body"}]`): CrowdStrike, SentinelOne and
//! Microsoft Defender. The workspace is the `deploy-tenants` fixture's, its
//! deployment state naming each rule's vendor id; the plan is the real dry
//! run's, and each platform's verdict is its connector's own `audit_held`
//! (`unchanged`) over a rule the stand-in tenant holds. The tenant holds the
//! rule as the deploy leaves it (built from the request the auditor was asked
//! with), so the verdict is `in_sync` only when the body the CLI hands the
//! auditor is the write's own body, not the list the dry run shows. Hand-edited
//! on the tenant, the same rule is `drifted`. The connectors' reads are held
//! by their own tests (`crowdstrike_drift.rs`, `sentinel_one_drift.rs`).

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, Auditor, BoxFuture, Platform, TenantContext,
};
use opentide_connectors::{Registry, crowdstrike, microsoft_defender, sentinel_one};

const CROWDSTRIKE_RULE: &str = "00000000-0000-4000-8047-000000000022";
const SENTINEL_ONE_RULE: &str = "00000000-0000-4000-8047-000000000014";
const DEFENDER_RULE: &str = "00000000-0000-4000-8047-0000000000d2";

/// What a stand-in tenant holds of the rule asked about, from the request.
type Held = fn(&AuditRequest, bool) -> Option<Json>;

/// A platform whose auditor is the connector's verdict over what the tenant
/// holds: `held(request, edited)`, `edited` when the rule was changed by hand.
struct Stand {
    id: &'static str,
    held: Held,
    audit: fn(&AuditRequest, Option<&Json>) -> Audit,
    edited: bool,
}

impl Auditor for Stand {
    fn audit<'a>(
        &'a self,
        _cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        let held = (self.held)(request, self.edited);
        let audit = (self.audit)(request, held.as_ref());
        Box::pin(async move { Ok(audit) })
    }
}

impl Platform for Stand {
    fn id(&self) -> &'static str {
        self.id
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
}

/// CrowdStrike holds what the deploy's update sends: the compiled rule (the
/// one member of the body's list) with the vendor id. A body that is no list
/// of one rule, such as the dry run's list of writes, is a rule the tenant
/// does not hold. Edited, its search filter is another.
fn crowdstrike_held(request: &AuditRequest, edited: bool) -> Option<Json> {
    let [rule] = request.body.as_array()?.as_slice() else {
        return None;
    };
    rule.get("name")?;
    let mut held = opentide_compile::crowdstrike::update_rule(rule, &request.rule_id);
    if edited {
        let Json::Object(members) = &mut held else {
            return None;
        };
        let mut search = members.get("search").cloned()?;
        let Json::Object(search_members) = &mut search else {
            return None;
        };
        search_members.insert("filter".into(), Json::str("edited on the console"));
        members.insert("search".into(), search);
    }
    Some(held)
}

/// SentinelOne holds the `data` the update puts, in the scope its filter
/// names; edited, its name is another.
fn sentinel_one_held(request: &AuditRequest, edited: bool) -> Option<Json> {
    let sent = sentinel_one::sent_by_update(request)?;
    let Json::Object(mut held) = sent.get("data")?.clone() else {
        return None;
    };
    let site = sent
        .get("filter")?
        .get("siteIds")
        .or_else(|| sent.get("filter")?.get("accountIds"))?
        .as_array()?
        .first()?
        .clone();
    let member = if sent.get("filter")?.get("siteIds").is_some() {
        "siteId"
    } else {
        "accountId"
    };
    held.insert(member.into(), site);
    if edited {
        held.insert("name".into(), Json::str("renamed on the console"));
    }
    Some(Json::Object(held))
}

/// Defender holds the body the deploy's `PATCH` sends; edited, its title is
/// another.
fn defender_held(request: &AuditRequest, edited: bool) -> Option<Json> {
    let mut held = request.body.clone();
    if edited {
        let Json::Object(rule) = &mut held else {
            return None;
        };
        rule.insert("displayName".into(), Json::str("renamed on the portal"));
    }
    Some(held)
}

fn registry(edited: bool) -> Registry {
    let mut registry = Registry::new();
    for stand in [
        Stand {
            id: "crowdstrike",
            held: crowdstrike_held,
            audit: crowdstrike::audit_held,
            edited,
        },
        Stand {
            id: "sentinel_one",
            held: sentinel_one_held,
            audit: |request, held| sentinel_one::audit_held(request, held),
            edited,
        },
        Stand {
            id: "microsoft_defender",
            held: defender_held,
            audit: microsoft_defender::audit_held,
            edited,
        },
    ] {
        registry.register(Box::new(stand)).unwrap();
    }
    registry
}

/// The `deploy-tenants` workspace cut to three rules, one per platform, each
/// deployed (its vendor id in the deployment state).
fn workspace() -> tempfile::TempDir {
    let from =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/golden/fixtures/deploy-tenants");
    let dir = tempfile::tempdir().unwrap();
    let copy = |relative: &str| {
        let to = dir.path().join(relative);
        std::fs::create_dir_all(to.parent().unwrap()).unwrap();
        std::fs::copy(from.join(relative), to).unwrap();
    };
    for platform in ["crowdstrike", "sentinel_one", "microsoft_defender"] {
        copy(&format!(
            ".opentide/configurations/platforms/{platform}.toml"
        ));
    }
    for rule in [
        "crowdstrike-b-update",
        "sentinel-one-d-update",
        "microsoft-defender-b-update",
    ] {
        copy(&format!("objects/rules/{rule}.yaml"));
    }
    for (uuid, platform, id) in [
        (CROWDSTRIKE_RULE, "crowdstrike", "cs-rule-9"),
        (SENTINEL_ONE_RULE, "sentinel_one", "1900000000000000014"),
        (DEFENDER_RULE, "microsoft_defender", "opentide-b2"),
    ] {
        let state = dir
            .path()
            .join(format!(".opentide/states/deployment/{uuid}.json"));
        std::fs::create_dir_all(state.parent().unwrap()).unwrap();
        std::fs::write(
            state,
            format!(
                "{{\"object_uuid\":\"{uuid}\",\"platforms\":{{\"{platform}\":{{\"lab\":\"{id}\"}}}},\
                 \"schema\":\"deployment.state::1.0\"}}"
            ),
        )
        .unwrap();
    }
    dir
}

fn drift(ws: &Path, registry: &Registry) -> opentide_cli::commands::Report {
    let env = Env::from_pairs([
        ("CROWDSTRIKE_CLIENT_SECRET", "cs-secret"),
        ("S1_API_TOKEN", "s1-token"),
        ("DEFENDER_CLIENT_SECRET", "defender-secret"),
    ]);
    let never = || false;
    let repo = ws.to_string_lossy().into_owned();
    run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws,
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
        },
        registry,
    )
}

/// `(platform, state)` of each finding, and the paths that differ.
fn findings(report: &opentide_cli::commands::Report) -> Vec<(String, String, Vec<String>)> {
    let text = |row: &Json, key: &str| {
        row.get(key)
            .and_then(Json::as_str)
            .unwrap_or_default()
            .to_owned()
    };
    report.outcome.data["findings"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let paths = row
                .get("differences")
                .and_then(Json::as_array)
                .map(|items| items.iter().map(|item| text(item, "path")).collect())
                .unwrap_or_default();
            (text(row, "platform"), text(row, "state"), paths)
        })
        .collect()
}

#[test]
fn a_rule_the_tenant_holds_as_a_deploy_leaves_it_is_in_sync() {
    let ws = workspace();
    let report = drift(ws.path(), &registry(false));
    // In sync: no finding, and the three rules were compared.
    assert_eq!(findings(&report), Vec::new(), "{:?}", report.outcome.data);
    assert_eq!(
        report.outcome.data["summary"].get("in_sync"),
        Some(&Json::from(3usize))
    );
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
}

#[test]
fn a_rule_edited_on_the_tenant_is_drifted_at_the_field_it_changed() {
    let ws = workspace();
    let report = drift(ws.path(), &registry(true));
    let mut found = findings(&report);
    found.sort();
    assert_eq!(
        found
            .iter()
            .map(|(platform, state, _)| (platform.as_str(), state.as_str()))
            .collect::<Vec<_>>(),
        [
            ("crowdstrike", "drifted"),
            ("microsoft_defender", "drifted"),
            ("sentinel_one", "drifted")
        ]
    );
    // Only the edited field differs: not `method`, `url` or `body`, which the
    // dry run's list of writes would add to every rule.
    let paths: Vec<Vec<String>> = found.into_iter().map(|(_, _, paths)| paths).collect();
    assert_eq!(
        paths,
        [
            vec!["search.filter".to_owned()],
            vec!["displayName".to_owned()],
            vec!["name".to_owned()]
        ]
    );
    assert_eq!(report.outcome.exit_code, ExitCode::Failure);
}
