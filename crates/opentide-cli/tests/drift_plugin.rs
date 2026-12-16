//! `opentide drift` on a platform plugin's tenant (UC-4.5b): the dry run
//! plans the plugin's blocks as a deploy does, so each rule of the plugin's
//! platform is read back through the plugin's auditor, by the id deployment
//! state records. A plugin host made here stands in for the Python binding's.

#![expect(clippy::unwrap_used, reason = "a test: a failed set-up is a failure")]

use std::path::Path;
use std::sync::{Arc, Mutex};

use opentide_cli::commands::drift::{Args, Context, run_with};
use opentide_cli::commands::result::{ExitCode, Status};
use opentide_cli::env::Env;
use opentide_cli::json::Json;
use opentide_connectors::Registry;
use opentide_connectors::connector::{
    Audit, AuditError, AuditRequest, AuditState, Auditor, BoxFuture, Platform, TenantContext,
};
use opentide_connectors::plugin::{PluginError, PluginHost};

const RULE: &str = "7f0c2a51-3a9e-4d7e-9d6b-2f1a8c0e5a01";

/// The plugin's platform, `acme`: every rule it is asked for is in sync, and
/// it keeps the `(tenant, remote id)` of each read.
#[derive(Clone, Default)]
struct Acme {
    asked: Arc<Mutex<Vec<(String, String)>>>,
}

impl Auditor for Acme {
    fn audit<'a>(
        &'a self,
        cx: TenantContext<'a>,
        request: &'a AuditRequest,
    ) -> BoxFuture<'a, Result<Audit, AuditError>> {
        self.asked
            .lock()
            .unwrap()
            .push((cx.tenant.label.tenant.clone(), request.rule_id.clone()));
        Box::pin(async {
            Ok(Audit {
                state: AuditState::InSync,
                held: None,
                differences: Vec::new(),
            })
        })
    }
}

impl Platform for Acme {
    fn id(&self) -> &'static str {
        "acme"
    }
    fn auditor(&self) -> Option<&dyn Auditor> {
        Some(self)
    }
    fn is_plugin(&self) -> bool {
        true
    }
}

struct Plugins;

impl PluginHost for Plugins {
    fn platforms(&self) -> Vec<Result<Box<dyn Platform>, PluginError>> {
        vec![Ok(Box::new(Acme::default()))]
    }
}

fn write(ws: &Path, path: &str, text: &str) {
    let file = ws.join(path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// A workspace with the plugin's platform enabled, one rule of it, and the
/// rule deployed to its tenant `lab` as `acme-rule-17`.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let ws = dir.path();
    write(
        ws,
        ".opentide/configurations/platforms/acme.toml",
        "[platform]\nenabled = true\nname = \"Acme\"\n\n[[tenants]]\nname = \"lab\"\n\
         [tenants.setup]\nurl = \"https://acme.invalid\"\n",
    );
    write(
        ws,
        "objects/rules/acme.yaml",
        &format!(
            "name: Acme Suspicious Shell\nmetadata:\n  uuid: {RULE}\n  schema: rule::1.0\n  \
             version: 1\n  created: 2026-01-01\n  modified: 2026-01-02\n  tlp: clear\n\
             description: A rule for the Acme platform plugin.\nresponse:\n  \
             alert_severity: High\nconfigurations:\n  acme:\n    status: STAGING\n    \
             query: process where name == \"cmd.exe\"\n    severity: 3\n"
        ),
    );
    write(
        ws,
        &format!(".opentide/states/deployment/{RULE}.json"),
        &format!(
            "{{\"object_uuid\": \"{RULE}\", \"platforms\": {{\"acme\": {{\"lab\": \
             \"acme-rule-17\"}}}}, \"schema\": \"deployment.state::1.0\"}}"
        ),
    );
    dir
}

#[test]
fn a_plugin_platforms_rule_is_read_back_through_the_plugin() {
    opentide_cli::plugins::set_host(Box::new(Plugins));
    let ws = workspace();
    let acme = Acme::default();
    let mut registry = Registry::new();
    registry.register(Box::new(acme.clone())).unwrap();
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
        },
        &registry,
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
