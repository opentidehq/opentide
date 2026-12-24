//! Live parity on a test tenant (UC-4.2, #832; UC-4.3, #833): a maintainer's step, never
//! run in CI (`#[ignore]`). Each test reads a test tenant's `setup` table from
//! the TOML file `OPENTIDE_LIVE_<PLATFORM>` names (the keys of
//! `[tenants.setup]` in `configurations/platforms/<platform>.toml`, `$NAME`
//! credentials read from the environment) and fails when it is unset: run one by
//! name (`-- --ignored live_elastic`) to reach that tenant alone. It
//! deploys the cassettes' test rule, checks and runs a query, disables the
//! rule and deletes it, and prints what the tenant answered, to set beside
//! the Python CLI's run on the same tenant. **Test tenants only, never
//! production.**
//!
//! ```text
//! OPENTIDE_LIVE_MICROSOFT_DEFENDER=defender.toml \
//! OPENTIDE_LIVE_ELASTIC=elastic.toml OPENTIDE_LIVE_SENTINEL_ONE=s1.toml \
//! OPENTIDE_LIVE_SPLUNK=splunk.toml OPENTIDE_LIVE_CARBON_BLACK_CLOUD=cbc.toml \
//! OPENTIDE_LIVE_SENTINEL=sentinel.toml \
//!   cargo test -p opentide-connectors --test live -- --ignored --nocapture
//! ```

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

mod support;

use opentide_compile::json::Json;
use opentide_connectors::carbon_black::{self, CarbonBlack, ReportDeploy};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::connector::{QueryRequest, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::elastic::{self, Elastic, ElasticRule, Strategy};
use opentide_connectors::microsoft_defender::{self, MicrosoftDefender};
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel::{self, Sentinel};
use opentide_connectors::sentinel_one::{self, SentinelOne};
use opentide_connectors::splunk::{self, Splunk};
use opentide_connectors::{Environment, HttpClient, HttpSettings, Tenant};
use opentide_workspace::state::delete::{Clearance, DeletePermit, Identity};
use tokio_util::sync::CancellationToken;

/// The permit to delete the rule *id*, on this caller's word.
fn permit(id: &str) -> DeletePermit {
    Clearance::by_caller()
        .permit(id, Identity::Recorded)
        .unwrap()
}

/// The test tenant of *platform*; a panic when its variable is unset.
fn tenant(
    platform: &str,
    settings: &HttpSettings,
) -> (Tenant, HttpClient, opentide_core::json::Object) {
    let variable = format!("OPENTIDE_LIVE_{}", platform.to_uppercase());
    let path = std::env::var(&variable)
        .unwrap_or_else(|_| panic!("{variable} names the test tenant's setup file"));
    let setup: opentide_core::json::Object =
        toml::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    let env = Environment::process();
    let tenant =
        Tenant::from_setup(platform, "live", &setup, &env, Resolve::Required, settings).unwrap();
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None).unwrap();
    (tenant, http, setup)
}

fn last_hour() -> TimeWindow {
    let now = jiff::Timestamp::now();
    TimeWindow {
        start: now
            .checked_sub(jiff::SignedDuration::from_hours(1))
            .unwrap(),
        end: now,
    }
}

/// The Graph beta lifecycle on a test tenant (microsoft-defender-1.0,
/// Deploy; docs/internal/microsoft-defender-tenant-test.md): the spec's
/// update body under a fresh uuid, sent as `PATCH` (404) then `POST`, then
/// `PATCH` again, disabled, deleted, and deleted again (404).
#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_MICROSOFT_DEFENDER"]
fn live_microsoft_defender_deploy_validate_query_disable() {
    let (tenant, http, _) = tenant(
        microsoft_defender::PLATFORM,
        &microsoft_defender::http_settings(),
    );
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let golden: Json = serde_json::from_str(
        &std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(
            "../../tests/fixtures/microsoft_defender/rule-microsoft-defender.update.api.json",
        ))
        .unwrap(),
    )
    .unwrap();
    let rule = golden.get("body").unwrap().clone();
    // The Defender rule id deploy gives a rule, `opentide-<uuid>` (#1886).
    let id = opentide_compile::microsoft_defender::rule_id_of(
        &uuid::Uuid::new_v4().hyphenated().to_string(),
    );
    let connector = MicrosoftDefender::new();
    block_on(async {
        println!("upsert {id}: {:?}", connector.upsert(cx, &id, &rule).await);
        println!("upsert {id}: {:?}", connector.upsert(cx, &id, &rule).await);
        let query = "DeviceProcessEvents | project Timestamp, DeviceId, ReportId";
        let now = jiff::Timestamp::now();
        let check = connector
            .check(
                cx,
                &QueryRequest::new(query, "kql", TimeWindow::check(now)),
                now,
            )
            .await;
        println!("check {check:?}");
        let rows = connector
            .run(cx, &QueryRequest::new(query, "kql", last_hour()), now)
            .await;
        println!("query {rows:?}");
        let mut disabled = rule.clone();
        if let Json::Object(top) = &mut disabled {
            top.insert("status".into(), Json::Str("disabled".into()));
        }
        println!(
            "disable {id}: {:?}",
            connector.disable(cx, &id, &disabled).await
        );
        println!("delete {id}: {:?}", connector.delete(cx, permit(&id)).await);
        println!(
            "delete again {id}: {:?}",
            connector.delete(cx, permit(&id)).await
        );
    })
    .unwrap();
}

#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_ELASTIC"]
fn live_elastic_deploy_validate_query_disable() {
    let settings = elastic::http_settings(std::time::Duration::from_secs(30));
    let (tenant, http, setup) = tenant(elastic::PLATFORM, &settings);
    let index: Vec<String> = setup
        .get("index")
        .and_then(opentide_core::json::Json::as_array)
        .map(|items| {
            items
                .iter()
                .filter_map(|i| i.as_str().map(str::to_owned))
                .collect()
        })
        .unwrap_or_default();
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = support::fixture("elastic");
    let raw = &support::items(inputs.get("deploy").unwrap())[0];
    let mut rule = ElasticRule {
        rule_id: support::text(raw.get("rule_id").unwrap()).to_owned(),
        name: support::text(raw.get("name").unwrap()).to_owned(),
        strategy: Strategy::Active,
        block: raw.get("block").unwrap().clone(),
        payload: raw.get("payload").unwrap().clone(),
    };
    block_on(async {
        println!("deploy {:?}", Elastic.deploy_rule(cx, &rule, &index).await);
        let now = jiff::Timestamp::now();
        println!(
            "validate {:?}",
            Elastic.validate_rule(cx, &rule, &index, now).await
        );
        for (language, text) in [
            ("esql", "FROM logs-* | LIMIT 5"),
            ("lucene", "*"),
            ("eql", "any where true"),
            ("kuery", "*"),
        ] {
            let mut request = QueryRequest::new(text, language, last_hour());
            request.limit = 5;
            println!("{language} {:?}", Elastic.run(cx, &request, &index).await);
        }
        rule.strategy = Strategy::Disablement;
        println!("disable {:?}", Elastic.deploy_rule(cx, &rule, &index).await);
        rule.strategy = Strategy::Deletion;
        println!("delete {:?}", Elastic.deploy_rule(cx, &rule, &index).await);
    })
    .unwrap();
}

#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_SENTINEL_ONE"]
fn live_sentinel_one_deploy_validate_query_disable() {
    let (tenant, http, _) = tenant(sentinel_one::PLATFORM, &sentinel_one::http_settings());
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = support::fixture("sentinel_one");
    let rules = support::items(inputs.get("deploy").unwrap().get("rules").unwrap());
    let mut rule = rules[1].clone();
    // The fixture's site; the test tenant's own account or site instead.
    if let Json::Object(top) = &mut rule {
        let mut filter = opentide_compile::json::Object::new();
        let account = tenant.secret("account_id").unwrap().expose().to_owned();
        filter.insert("accountIds".into(), Json::Array(vec![Json::Str(account)]));
        top.insert("filter".into(), Json::Object(filter));
    }
    block_on(async {
        let id = SentinelOne::default()
            .create_update_rule(cx, &rule, None)
            .await
            .unwrap();
        println!("created {id}");
        let query = "src.process.name = 'cmd.exe'";
        let now = jiff::Timestamp::now();
        println!(
            "validate_query {:?}",
            SentinelOne::default().validate_query(cx, query, now).await
        );
        let check = SentinelOne::default()
            .check(
                cx,
                &QueryRequest::new(query, "powerquery", TimeWindow::check(now)),
            )
            .await;
        println!("check {check:?}");
        println!(
            "query {:?}",
            SentinelOne::default()
                .run(cx, &QueryRequest::new(query, "powerquery", last_hour()))
                .await
        );
        SentinelOne::default().disable_rule(cx, id).await.unwrap();
        println!("disabled {id}");
        SentinelOne::default()
            .delete_rule(cx, permit(&id.to_string()))
            .await
            .unwrap();
        println!("deleted {id}");
    })
    .unwrap();
}

#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_SPLUNK"]
fn live_splunk_deploy_validate_query_delete() {
    let settings = splunk::http_settings(std::time::Duration::from_secs(120));
    let (tenant, http, _) = tenant(splunk::PLATFORM, &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = support::fixture("splunk");
    let step = &support::items(inputs.get("deploy").unwrap())[0];
    let saved = step.get("body").unwrap().as_object().unwrap().clone();
    let name = "opentide live parity (UC-4.3)";
    let connector = Splunk::new();
    block_on(async {
        println!(
            "deployed {:?}",
            connector.apply_saved_search(cx, name, &saved, false).await
        );
        let request = QueryRequest::new("index=_internal | head 5", "spl", last_hour());
        println!("check {:?}", connector.check(cx, &request).await);
        println!("query {:?}", connector.run(cx, &request).await);
        println!(
            "deleted {:?}",
            connector.apply_saved_search(cx, name, &saved, true).await
        );
    })
    .unwrap();
}

#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_CARBON_BLACK_CLOUD"]
fn live_carbon_black_deploy_validate_query_retire() {
    let settings = carbon_black::http_settings(std::time::Duration::from_secs(120));
    let (tenant, http, setup) = tenant(carbon_black::PLATFORM, &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let watchlist = setup
        .get("watchlist")
        .and_then(opentide_core::json::Json::as_str)
        .unwrap_or("opentide")
        .to_owned();
    let mut plan = ReportDeploy {
        uuid: "00000000-0000-4000-8003-0000000004c3".into(),
        name: "opentide live parity (UC-4.3)".into(),
        description: "Created and deleted by opentide's live parity test.".into(),
        query: "process_name:cmd.exe".into(),
        deployment: true,
        tags: vec!["STAGING".into()],
        severity: 3,
        watchlist,
        now: jiff::Timestamp::now().as_second(),
    };
    block_on(async {
        println!(
            "deployed {:?}",
            CarbonBlack::default().deploy_report(cx, &plan).await
        );
        let request = QueryRequest::new("process_name:cmd.exe", "lucene", last_hour());
        println!(
            "check {:?}",
            CarbonBlack::default().check(cx, &request).await
        );
        println!("query {:?}", CarbonBlack::default().run(cx, &request).await);
        plan.deployment = false;
        println!(
            "retired {:?}",
            CarbonBlack::default().deploy_report(cx, &plan).await
        );
    })
    .unwrap();
}

#[test]
#[ignore = "reaches a live test tenant: OPENTIDE_LIVE_SENTINEL"]
fn live_sentinel_deploy_validate_query_delete() {
    let settings = sentinel::http_settings(std::time::Duration::from_secs(300));
    let (tenant, http, _) = tenant(sentinel::PLATFORM, &settings);
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let inputs = support::fixture("sentinel");
    let deploy = inputs.get("deploy").unwrap();
    let rule_id = support::text(deploy.get("rule_id").unwrap());
    let rule: &Json = deploy.get("rule").unwrap();
    let connector = Sentinel::new();
    block_on(async {
        println!(
            "deployed {:?}",
            connector.create_or_update(cx, rule_id, rule).await
        );
        let request = QueryRequest::new("SecurityEvent | take 5", "kql", last_hour());
        println!("check {:?}", connector.check(cx, &request).await);
        println!("query {:?}", connector.run(cx, &request).await);
        println!(
            "listed {:?}",
            connector.list(cx).await.map(|rules| rules.map(|r| r.len()))
        );
        println!("deleted {:?}", connector.delete(cx, permit(rule_id)).await);
    })
    .unwrap();
}
