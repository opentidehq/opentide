//! `opentide drift` and `opentide drift fix` on platform plugins' tenants
//! (UC-4.5b): the dry run plans the plugins' blocks as a deploy does, so each
//! rule of a plugin's platform is read back through the plugin's auditor, by
//! the id deployment state records, and a fix is sent to the platform whose
//! tenant drifted. A plugin host made here stands in for the Python binding's.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::deploy_send::Lines;
use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::drift_fix;
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_cli::render::outcome::Console;
use opentide_cli::render::text::Colour;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, DeployError, DeployOutcome,
    DeployRequest, Deployer, Platform, TenantContext, deploying,
};
use opentide_connectors::drift::{Difference, Kind};
use opentide_connectors::plugin::{PluginError, PluginHost};

const RULE: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a01";

/// What a plugin's platform was asked: (tenant, remote or rule id).
type Asked = Arc<Mutex<Vec<(String, String)>>>;

/// A plugin's platform: each rule it is asked for is in sync, or drifted at
/// `enabled`, and it keeps the `(tenant, remote id)` of each read and the
/// `(tenant, rule id)` of each deploy.
#[derive(Clone, Default)]
struct Plugin {
    id: &'static str,
    drifted: bool,
    asked: Asked,
    sent: Asked,
}

impl Plugin {
    fn new(id: &'static str, drifted: bool) -> Self {
        Self {
            id,
            drifted,
            ..Self::default()
        }
    }
}

impl Auditor for Plugin {
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.asked
            .lock()
            .unwrap()
            .push((cx.tenant.label.tenant.clone(), request.rule_id.clone()));
        let audit = if self.drifted {
            Audit {
                found: None,
                state: AuditState::Drifted,
                held: None,
                differences: vec![Difference {
                    path: "enabled".into(),
                    kind: Kind::Changed,
                    expected: Some(Json::Bool(true)),
                    observed: Some(Json::Bool(false)),
                }],
            }
        } else {
            Audit {
                found: None,
                state: AuditState::InSync,
                held: None,
                differences: Vec::new(),
            }
        };
        Box::pin(async { Ok(audit) })
    }
}

impl Deployer for Plugin {
    fn deploy<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a DeployRequest,
    ) -> BoxFuture<'a, Result<DeployOutcome, DeployError>> {
        self.sent
            .lock()
            .unwrap()
            .push((cx.tenant.label.tenant.clone(), request.rule_id.clone()));
        deploying(async move { Ok(DeployOutcome::new(None, request.operation)) })
    }
}

impl Platform for Plugin {
    fn id(&self) -> &str {
        self.id
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
    fn deployer(&self) -> Option<&dyn Deployer> {
        Some(self)
    }
    fn is_plugin(&self) -> bool {
        true
    }
}

/// The host's plugins: the platforms `acme` and `beta`.
struct Plugins;

impl PluginHost for Plugins {
    fn platforms(&self) -> Vec<Result<Box<dyn Platform>, PluginError>> {
        vec![
            Ok(Box::new(Plugin::new("acme", false))),
            Ok(Box::new(Plugin::new("beta", false))),
        ]
    }
}

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A workspace with the plugins' `platforms` enabled, each with a tenant
/// `lab`, and one rule with a block for each, deployed to each `lab` as
/// `<platform>-rule-17`.
fn workspace(platforms: &[&str]) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    let mut blocks = String::new();
    let mut deployed = Vec::new();
    for platform in platforms {
        write(
            ws,
            &format!(".opentide/configurations/platforms/{platform}.toml"),
            &format!(
                "[platform]\nenabled = true\nname = \"{platform}\"\n\n[[tenants]]\n\
                 name = \"lab\"\n[tenants.setup]\nurl = \"https://{platform}.invalid\"\n"
            ),
        );
        blocks.push_str(&format!(
            "  {platform}:\n    status: STAGING\n    \
             query: process where name == \"cmd.exe\"\n    severity: 3\n"
        ));
        deployed.push(format!(
            "\"{platform}\": {{\"lab\": \"{platform}-rule-17\"}}"
        ));
    }
    write(
        ws,
        "objects/rules/plugins.yaml",
        &format!(
            "name: Plugin Suspicious Shell\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  \
             version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: A rule for the platform plugins.\nresponse:\n  \
             alert_severity: High\nconfigurations:\n{blocks}"
        ),
    );
    write(
        ws,
        &format!(".opentide/states/deployment/{RULE}.json"),
        &format!(
            "{{\"object_uuid\": \"{RULE}\", \"platforms\": {{{}}}, \
             \"schema\": \"deployment.state::1.0\"}}",
            deployed.join(", ")
        ),
    );
    dir
}

fn registry(platforms: &[&Plugin]) -> Registry {
    let mut registry = Registry::new();
    for platform in platforms {
        registry.register(Box::new((*platform).clone())).unwrap();
    }
    registry
}

#[test]
fn a_plugin_platforms_rule_is_read_back_through_the_plugin() {
    opentide_cli::plugins::set_host(Box::new(Plugins));
    let ws = workspace(&["acme"]);
    let acme = Plugin::new("acme", false);
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = run_with(
        &Args::default(),
        &Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::now(),
        },
        &registry(&[&acme]),
    );
    assert_eq!(
        *acme.asked.lock().unwrap(),
        [("lab".to_owned(), "acme-rule-17".to_owned())],
        "{:?}",
        report.outcome
    );
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    // An object in sync is counted, not listed.
    assert_eq!(
        report.outcome.data["findings"].as_array().unwrap(),
        &Vec::<Json>::new()
    );
    let summary = &report.outcome.data["summary"];
    assert_eq!(summary.get("objects"), Some(&Json::from(1_usize)));
    assert_eq!(summary.get("in_sync"), Some(&Json::from(1_usize)));
}

/// Two platforms name a tenant `lab` and deploy the same rule there; only
/// `acme`'s has drifted. The fix is sent to `acme`'s `lab` alone: the rule
/// in sync on `beta`'s `lab` is left as it is.
#[test]
fn a_fix_is_sent_to_the_platform_whose_tenant_drifted_not_its_namesake() {
    opentide_cli::plugins::set_host(Box::new(Plugins));
    let ws = workspace(&["acme", "beta"]);
    let acme = Plugin::new("acme", true);
    let beta = Plugin::new("beta", false);
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = drift_fix::run_with(
        &drift_fix::Args {
            to: Some(drift_fix::To::Direction(drift_fix::Direction::Tenant)),
            yes: true,
            ..drift_fix::Args::default()
        },
        &drift_fix::Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: jiff::Timestamp::from_second(0).unwrap(),
            lines: Lines {
                sink: Arc::new(Mutex::new(std::io::sink())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: true,
                quiet: true,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
        &registry(&[&acme, &beta]),
        Some(&drift_fix::NoPolicy),
    );
    // Both tenants were read; one drifted.
    assert_eq!(
        *acme.asked.lock().unwrap(),
        [("lab".to_owned(), "acme-rule-17".to_owned())],
        "{:?}",
        report.outcome
    );
    assert_eq!(
        *beta.asked.lock().unwrap(),
        [("lab".to_owned(), "beta-rule-17".to_owned())]
    );
    // The deploy names the rule by its uuid.
    assert_eq!(
        *acme.sent.lock().unwrap(),
        [("lab".to_owned(), RULE.to_owned())],
        "{:?}",
        report.outcome
    );
    assert_eq!(*beta.sent.lock().unwrap(), []);
    assert_eq!(report.outcome.status, Status::Passed);
    assert_eq!(report.outcome.exit_code, ExitCode::Success);
    let fixes = report.outcome.data["fixes"].as_array().unwrap();
    assert_eq!(fixes.len(), 1, "{fixes:?}");
    assert_eq!(fixes[0].get("platform"), Some(&Json::str("acme")));
    assert_eq!(fixes[0].get("result"), Some(&Json::str("applied")));
}

/// A plugin's platform compiles no exclusions, so the hygiene job judges none of
/// its targets and still warns about the workspace's own entries.
#[test]
fn a_plugin_platform_gives_the_hygiene_job_no_target() {
    use opentide_cli::commands::exclusions_hygiene;

    opentide_cli::plugins::set_host(Box::new(Plugins));
    let ws = workspace(&["acme"]);
    let entry = |name: &str, expires: &str| {
        format!(
            "[[exclusions]]\nname = \"{name}\"\nreason = \"r\"\nowner = \"soc\"\n\
             expires = {expires}\n[exclusions.conditions]\nrules = [\"{RULE}\"]\n\
             [[exclusions.match.sentinel]]\nfield = \"Computer\"\nis = \"a\"\n"
        )
    };
    write(
        ws.path(),
        ".opentide/configurations/exclusions.toml",
        &format!(
            "{}{}",
            entry("live", "2027-01-01"),
            entry("over", "2026-01-01")
        ),
    );
    let env = Env::from_pairs(Vec::<(String, String)>::new());
    let never = || false;
    let repo = ws.path().to_string_lossy().into_owned();
    let report = exclusions_hygiene::run_with(
        &exclusions_hygiene::Args::default(),
        &exclusions_hygiene::Context {
            repo: Some(&repo),
            env: &env,
            cwd: ws.path(),
            proxy: None,
            version: "9.9.9",
            interrupted: &never,
            now: "2026-12-23T00:30:00Z".parse().unwrap(),
            lines: Lines {
                sink: Arc::new(Mutex::new(std::io::sink())),
                console: Console {
                    colour: Colour::None,
                    width: None,
                },
                silent: true,
                quiet: true,
                progress: false,
                terminal: false,
                live: None,
            },
            debug: false,
        },
        &registry(&[&Plugin::new("acme", false)]),
    );
    assert_eq!(
        report.outcome.status,
        Status::Passed,
        "{:?}",
        report.outcome
    );
    assert_eq!(report.outcome.data["targets"], Json::Array(Vec::new()));
    assert!(report.warnings.is_empty(), "{:?}", report.warnings);
    let expired = report.outcome.data["expired"].as_array().unwrap()[0]
        .get("entries")
        .and_then(Json::as_array)
        .unwrap()
        .iter()
        .map(|entry| entry.get("name").and_then(Json::as_str).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(expired, ["over"]);
}
