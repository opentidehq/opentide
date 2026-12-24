//! The Rust client of the `sysdig/deploy` cassette scenario
//! (`tests/cassettes/scenarios.toml`), since the deploy reads each policy by
//! id before it writes it and reads it back after (#3450), which the frozen
//! Python client never did.
//!
//! The tide corpus's Falco rule (`rule-0013-sysdig-falco.yaml`), compiled as
//! `crates/opentide-connectors/tests/sysdig.rs` compiles it, goes through
//! [`deploy_rule`] on one tenant, `sysdig-tenant.invalid` with the token in
//! `SYSDIG_SECURE_API_TOKEN`, in the eleven steps of the test: created (and
//! added to the tenant's runtime policy), updated (its output changed),
//! renamed (a replacement, #3449: a new rule under the new name joins the
//! policy, then the old one leaves it and is deleted), disabled (taken out
//! of the policy), deleted; a recorded rule the tenant no longer holds
//! created again, or forgotten when it is to be disabled; then a create whose
//! name the rule created again holds and one naming a policy the tenant does
//! not have, both refused by the preflight before any write (#3451), a rule
//! the tenant will not compile, and a token the tenant refuses. Each step is a rule of its own, which lists the policies
//! for itself. Run behind `opentide-cassette`'s recording proxy (its
//! `HTTPS_PROXY` and CA bundle) against `tests/cassettes/sysdig/tenant.py`, it
//! records the scenario. Each step's outcome is printed, one line each.
//!
//! Run from the repository root:
//! `cargo run -p opentide-connectors --example sysdig_client`.

use std::error::Error;
use std::path::PathBuf;
use std::sync::Arc;

use opentide_compile::strategy::StatusStrategy;
use opentide_compile::{Owned, Rule, sysdig as compile};
use opentide_connectors::connector::TenantContext;
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::runtime::block_on;
use opentide_connectors::sysdig::{self, Action, RuleDeploy, deploy_rule};
use opentide_connectors::{Environment, HttpClient, Tenant};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::state::delete::{Clearance, Identity};
use opentide_workspace::{FileSystem, MemoryFs, Options, RootOptions, Workspace};
use tokio_util::sync::CancellationToken;

type Failed = Box<dyn Error>;

/// The tide corpus's Sysdig rule.
const RULE: &str = "tests/fixtures/tide_corpus/current/objects/rules/rule-0013-sysdig-falco.yaml";
const UUID: &str = "00000000-0000-4000-8003-0000005d1a90";
/// The tenant's runtime policy, by its id ("opentide managed detections").
const POLICY: &str = "7";
/// The scenario's tenant.
const SETUP: &str = "ssl = true\nurl = \"https://sysdig-tenant.invalid/\"\n\
                     api_token = \"$SYSDIG_SECURE_API_TOKEN\"\n";

/// The corpus rule at *status*, renamed to *name* when given, compiled for a
/// tenant tagged `team-blue`.
fn step(
    action: Action,
    status: &str,
    name: Option<&str>,
    policies: &[&str],
) -> Result<RuleDeploy, Failed> {
    let text = std::fs::read_to_string(RULE)?;
    let mut text = text.replace("    status: STAGING", &format!("    status: {status}"));
    if let Some(name) = name {
        text = text.replacen("name: Sysdig Falco Rule\n", &format!("name: {name}\n"), 1);
    }
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    fs.create_dir("/ws/objects/rules");
    fs.write("/ws/objects/rules/rule-0013-sysdig-falco.yaml", text);
    let workspace = Workspace::open(
        fs as Arc<dyn FileSystem>,
        Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )?;
    let owned = Owned::new(
        &Vocabularies::bundled(),
        &workspace.configuration().resolved,
    )?;
    let index = workspace.index().clone();
    let cx = owned.context(&index);
    let object = index
        .get("rule", UUID)
        .ok_or("the corpus rule is not indexed")?;
    let rule = Rule::new(object.root().ok_or("the corpus rule did not parse")?, None);
    let strategy = compile::strategy(&cx, &rule)?;
    let falco = compile::compile(&cx, &rule, strategy, &["team-blue".to_owned()])?;
    let body = serde_json::to_vec(&compile::api_body(&falco)?)?;
    Ok(RuleDeploy {
        action,
        body,
        name: falco.name,
        tuning: falco.tuning,
        disable: strategy == StatusStrategy::Disablement,
        policies: policies.iter().map(|policy| (*policy).to_owned()).collect(),
        by_type: None,
        recorded: None,
        recreate_refusal: None,
    })
}

/// *rule* with its `details.output` changed, so its update is sent.
fn changed_output(mut rule: RuleDeploy) -> Result<RuleDeploy, Failed> {
    let mut body: serde_json::Value = serde_json::from_slice(&rule.body)?;
    let output = format!(
        "{} (updated)",
        body["details"]["output"].as_str().ok_or("no output")?
    );
    body["details"]["output"] = output.into();
    rule.body = serde_json::to_vec(&body)?;
    Ok(rule)
}

fn main() -> Result<(), Failed> {
    let env = Environment::process();
    let setup: opentide_core::json::Object = toml::from_str(SETUP)?;
    let tenant = Tenant::from_setup(
        sysdig::PLATFORM,
        "staging",
        &setup,
        &env,
        Resolve::Required,
        &sysdig::http_defaults(),
    )?;
    let http = HttpClient::new(&tenant.label, &tenant.http, &env, None)?;
    let cancel = CancellationToken::new();
    let cx = TenantContext {
        tenant: &tenant,
        http: &http,
        cancel: &cancel,
    };
    let update = |id: &str| Action::Update(id.to_owned());
    let renamed = Some("Sysdig Falco Rule (renamed)");
    let steps = [
        step(Action::Create, "STAGING", None, &[POLICY])?,
        changed_output(step(update("42"), "STAGING", None, &[POLICY])?)?,
        step(update("42"), "STAGING", renamed, &[POLICY])?,
        step(update("43"), "DISABLED", renamed, &[POLICY])?,
        step(
            Action::Delete(
                Clearance::by_caller()
                    .permit("43", Identity::Recorded)
                    .map_err(|why| format!("{why:?}"))?,
            ),
            "REMOVED",
            renamed,
            &[POLICY],
        )?,
        step(update("43"), "STAGING", None, &[POLICY])?,
        step(update("99"), "DISABLED", None, &[POLICY])?,
        step(Action::Create, "STAGING", None, &[POLICY])?,
        step(Action::Create, "STAGING", None, &[POLICY, "99"])?,
        step(Action::Create, "STAGING", Some("Rejected rule"), &[POLICY])?,
        step(update("401"), "STAGING", None, &[POLICY])?,
    ];
    for rule in &steps {
        match block_on(async { deploy_rule(cx, rule).await })? {
            Ok(outcome) => println!("{outcome:?}"),
            Err(error) => println!("tenant failed: {error}"),
        }
    }
    Ok(())
}
