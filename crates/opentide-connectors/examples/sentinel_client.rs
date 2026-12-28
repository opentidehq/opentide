//! The Rust client of the `sentinel/validate` cassette scenario
//! (`tests/cassettes/scenarios.toml`), since opentide asks Log Analytics how
//! long a query ran, which the frozen Python client did not (#5138).
//!
//! `validate` sends the queries of `tests/fixtures/sentinel.json` (written by
//! `tests/cassettes/sentinel/client.py fixture`) through the Sentinel
//! `LiveValidator`, as `opentide validate query --live` does, with the client
//! secret in `AZURE_CLIENT_SECRET`. Run behind `opentide-cassette`'s recording
//! proxy (its `HTTPS_PROXY` and CA bundle) against
//! `tests/cassettes/sentinel/tenant.py`, it records the scenario. Each query's
//! outcome is printed, one JSON line each.
//!
//! Run from the repository root:
//! `cargo run -p opentide-connectors --example sentinel_client -- validate`.

use std::error::Error;
use std::time::Duration;

use opentide_compile::json::{Json, Object};
use opentide_connectors::connector::{LiveValidator as _, QueryRequest, TenantContext, TimeWindow};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sentinel::{self, Sentinel};
use opentide_connectors::{Environment, HttpClient, Tenant};
use tokio_util::sync::CancellationToken;

type Failed = Box<dyn Error>;

/// The scenario's queries and their window.
const FIXTURE: &str = "crates/opentide-connectors/tests/fixtures/sentinel.json";
/// The scenario's tenant: `client.py`'s.
const SETUP: &str = r#"
ssl = true
resource_group = "soc-rg"
workspace_name = "soc workspace"
workspace_id = "11111111-2222-4333-8444-555555555555"
azure_tenant_id = "contoso-tenant-id"
azure_subscription_id = "sub-0001"
azure_client_id = "opentide-app-id"
azure_client_secret = "$AZURE_CLIENT_SECRET"
"#;

fn main() -> Result<(), Failed> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args != ["validate"] {
        return Err("usage: sentinel_client validate".into());
    }
    validate()
}

fn validate() -> Result<(), Failed> {
    let fixture = serde_json::from_str::<Json>(&std::fs::read_to_string(FIXTURE)?)?;
    let inputs = fixture
        .get("validate")
        .ok_or("the fixture has no `validate`")?;
    let Some(Json::Array(ends)) = inputs.get("window") else {
        return Err("the fixture has no window".into());
    };
    let edge = |end: usize| -> Result<jiff::Timestamp, Failed> {
        let text = ends.get(end).and_then(Json::as_str);
        Ok(text.ok_or("the window lacks an end")?.parse()?)
    };
    let window = TimeWindow {
        start: edge(0)?,
        end: edge(1)?,
    };
    let Some(Json::Array(queries)) = inputs.get("queries") else {
        return Err("the fixture has no queries".into());
    };
    let env = Environment::process();
    let setup: opentide_core::json::Object = toml::from_str(SETUP)?;
    let tenant = Tenant::from_setup(
        sentinel::PLATFORM,
        "soc",
        &setup,
        &env,
        Resolve::Required,
        &sentinel::http_settings(Duration::from_secs(120)),
    )?;
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None)?;
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let connector = Sentinel::new();
    for query in queries {
        let request = QueryRequest::new(query.as_str().unwrap_or_default(), "kql", window);
        let (check, run_time) = block_on(async { connector.validate_timed(cx, &request).await })??;
        let rows = check.result.map_or(0, |result| result.rows.len());
        let mut printed = Object::new();
        printed.insert("rows".into(), Json::from(rows));
        printed.insert(
            "run_time_ms".into(),
            run_time.map_or(Json::Null, |time| {
                Json::from(u64::try_from(time.as_millis()).unwrap_or(u64::MAX))
            }),
        );
        println!("{}", Json::Object(printed).to_compact());
    }
    Ok(())
}
