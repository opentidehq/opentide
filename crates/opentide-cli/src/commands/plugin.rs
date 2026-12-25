//! `validate query --live` on a platform plugin (UC-4.5, #835).
//!
//! A plugin platform has no compiler of its own in Rust: what it checks live
//! is the `query` of each rule's block of `configurations` for it. Each rule
//! that has the platform's block goes to each of the platform's tenants
//! (`platforms/<id>.toml`'s `[[tenants]]`), through the connectors'
//! [`LiveValidator`] as the plugin implements it ([`crate::plugins`]). A
//! tenant that fails fails the run (exit 1); the others still run.
//!
//! A plugin's `deploy` is the built-in platforms' (`deploy_send`, UC-4.5b):
//! strategies, deployment state and the dry run's plan.
//!
//! [`LiveValidator`]: opentide_connectors::connector::LiveValidator

use std::path::Path;
use std::time::Duration;

use super::interrupt::watched;
use opentide_compile::Json as Compiled;
use opentide_connectors::connector::{
    LiveCheck, LiveValidator, QueryRequest, TenantContext, TimeWindow,
};
use opentide_connectors::credentials::Mode as Resolve;
use opentide_connectors::{ConnectorError, Environment, HttpClient, HttpSettings, Tenant};
use opentide_schema::platforms::PlatformKey;
use tokio_util::sync::CancellationToken;

use super::{Report, open, placement};
use crate::commands::result::{ExitCode, Status};
use crate::env::Env;
use crate::envelope::{Failure, Outcome};
use crate::json::{Json, Object};

/// What a run reads besides its options.
pub struct Context<'a> {
    /// `--repo`.
    pub repo: Option<&'a str>,
    /// The environment.
    pub env: &'a Env,
    /// The working directory.
    pub cwd: &'a Path,
    /// `--proxy`.
    pub proxy: Option<&'a str>,
    /// Whether Ctrl-C was pressed.
    pub interrupted: &'a (dyn Fn() -> bool + Sync),
    /// Now, for a live check's window.
    pub now: jiff::Timestamp,
}

/// Which rules a run takes.
#[derive(Clone, Debug, Default)]
pub struct Selection {
    /// `--all`.
    pub all: bool,
    /// `--uuid` values.
    pub uuids: Vec<String>,
    /// `--file` values.
    pub files: Vec<String>,
}

impl Selection {
    fn is_empty(&self) -> bool {
        !self.all && self.uuids.is_empty() && self.files.is_empty()
    }

    fn takes(&self, uuid: &str, path: &Path, cwd: &Path) -> bool {
        if self.all {
            return true;
        }
        if self.uuids.iter().any(|wanted| wanted == uuid) {
            return true;
        }
        self.files.iter().any(|file| {
            let given = cwd.join(file);
            given == path
                || std::fs::canonicalize(&given)
                    .ok()
                    .zip(std::fs::canonicalize(path).ok())
                    .is_some_and(|(given, path)| given == path)
        })
    }
}

/// One rule with the platform's block.
struct Rule {
    uuid: String,
    name: String,
    block: Compiled,
}

/// One configured tenant.
struct Configured {
    name: String,
    setup: opentide_compile::json::Object,
}

/// The workspace's rules with the platform's block that *selection* takes,
/// and the platform's tenants.
fn read(
    platform: &str,
    selection: &Selection,
    cx: &Context<'_>,
) -> Result<(Vec<Rule>, Vec<Configured>), String> {
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    let workspace = open(options)?;
    let mut rules = Vec::new();
    if let Some(objects) = workspace.index().objects.get("rule") {
        for object in objects.values() {
            let Some(root) = object.document.root_node() else {
                continue;
            };
            let document = Compiled::from_node(root);
            let Some(block) = document
                .get("configurations")
                .and_then(|blocks| blocks.get(platform))
                .cloned()
            else {
                continue;
            };
            if !selection.takes(&object.uuid, &object.path, cx.cwd) {
                continue;
            }
            rules.push(Rule {
                uuid: object.uuid.clone(),
                name: document
                    .get("name")
                    .and_then(Compiled::as_str)
                    .unwrap_or_default()
                    .to_owned(),
                block,
            });
        }
    }
    let config = opentide_compile::config::Config::for_platform(
        &workspace.configuration().resolved,
        platform,
    )
    .map_err(|error| error.to_string())?;
    let tenants = opentide_compile::plan::tenants(&config, &PlatformKey::new(platform))
        .iter()
        .map(|tenant| Configured {
            name: tenant.name.clone(),
            setup: tenant.setup.as_object().cloned().unwrap_or_default(),
        })
        .collect();
    crate::app::release(workspace);
    Ok((rules, tenants))
}

/// The tenant and its client, or why not.
fn connect(
    platform: &str,
    configured: &Configured,
    environment: &Environment,
    proxy: Option<&str>,
) -> Result<(Tenant, HttpClient), ConnectorError> {
    opentide_connectors::connect(
        platform,
        &configured.name,
        &configured.setup,
        environment,
        Resolve::Required,
        &HttpSettings::default(),
        proxy,
    )
}

/// Runs *work* (an operation on *tenant*, cancelled through *cancel*),
/// stopped by Ctrl-C.
fn on_tenant<T: Send>(
    tenant: &Tenant,
    cancel: &CancellationToken,
    interrupted: &(dyn Fn() -> bool + Sync),
    work: opentide_connectors::connector::BoxFuture<'_, Result<T, ConnectorError>>,
) -> Result<T, ConnectorError> {
    // A host (the Node SDK's `runJson`) may run the command inside its own
    // runtime: `block_on_anywhere` serves it there (#1558).
    let ran = opentide_connectors::runtime::block_on_anywhere(watched(work, cancel, interrupted));
    ran.map_err(|message| ConnectorError::Crashed {
        platform: tenant.label.platform.clone(),
        tenant: tenant.label.tenant.clone(),
        message: message.to_string(),
    })?
}

/// What a tenant's failure reads as.
fn failure_text(error: &ConnectorError) -> String {
    match error {
        ConnectorError::Refused {
            message,
            detail: Some(detail),
            ..
        } => format!("{message}: {detail}"),
        other => other.to_string(),
    }
}

fn finished(
    command: &str,
    data: Object,
    summary: Object,
    failed: Option<String>,
    message: String,
) -> Report {
    let mut report = Report::failed(command, ExitCode::Failure, Failure::new("", ""));
    report.outcome = match failed {
        Some(first) => Outcome {
            command: command.to_owned(),
            status: Status::Failed,
            message: first.clone(),
            data,
            exit_code: ExitCode::Failure,
            summary,
            next_actions: Vec::new(),
            failure: Some(Failure::new(super::COMMAND_FAILED, first)),
        },
        None => Outcome {
            command: command.to_owned(),
            status: Status::Completed,
            message,
            data,
            exit_code: ExitCode::Success,
            summary,
            next_actions: Vec::new(),
            failure: None,
        },
    };
    report
}

fn queries(count: usize) -> String {
    format!("{count} quer{}", if count == 1 { "y" } else { "ies" })
}

/// The refusal for a configuration that does not load, if there is one.
fn configuration_refusal(cx: &Context<'_>, platform: &str) -> Option<Report> {
    const COMMAND: &str = "validate query";
    // A configuration file that does not parse is `config_parse`, its place
    // and its diagnostic (#1659).
    let (_, options) = placement(cx.repo, cx.env, cx.cwd);
    match super::open_for(COMMAND, options) {
        Ok(workspace) => {
            let typed = opentide_compile::config::Config::for_platform(
                &workspace.configuration().resolved,
                platform,
            );
            crate::app::release(workspace);
            if let Err(error) = typed {
                return Some(super::config_invalid(COMMAND, &error));
            }
        }
        Err(refused) => return Some(*refused),
    }
    None
}

/// What the live checks of every rule on every tenant found.
struct LiveRun {
    /// One entry per check, as the envelope reports it.
    results: Vec<Json>,
    /// One line per check that failed.
    failures: Vec<String>,
    /// How many checks ran.
    checked: usize,
}

/// One rule's query checked on one tenant: its errors and warnings.
fn check_one(
    validator: &dyn LiveValidator,
    connected: &Result<(Tenant, HttpClient), ConnectorError>,
    request: &QueryRequest,
    cx: &Context<'_>,
) -> (Vec<String>, Vec<String>) {
    let verdict: Result<LiveCheck, String> = match connected {
        Err(error) => Err(error.to_string()),
        Ok((tenant, http)) => {
            let cancel = CancellationToken::new();
            let context = TenantContext {
                tenant,
                http,
                cancel: &cancel,
            };
            on_tenant(
                tenant,
                &cancel,
                cx.interrupted,
                validator.validate(context, request),
            )
            .map_err(|error| failure_text(&error))
        }
    };
    match verdict {
        Ok(check) => (check.errors, check.warnings),
        Err(message) => (vec![message], Vec::new()),
    }
}

/// Each rule's query checked on each tenant.
fn check_tenants(
    platform: &str,
    validator: &dyn LiveValidator,
    rules: &[Rule],
    tenants: &[Configured],
    timeout: Duration,
    cx: &Context<'_>,
) -> LiveRun {
    let environment = Environment::from_pairs(cx.env.iter());
    let mut results = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    let mut checked = 0;
    for configured in tenants {
        let connected = connect(platform, configured, &environment, cx.proxy);
        for rule in rules {
            let Some(query) = rule.block.get("query").and_then(Compiled::as_str) else {
                continue;
            };
            if (cx.interrupted)() {
                break;
            }
            checked += 1;
            let language = rule
                .block
                .get("language")
                .and_then(Compiled::as_str)
                .unwrap_or_default();
            let mut request = QueryRequest::new(query, language, TimeWindow::check(cx.now));
            request.timeout = timeout;
            let request = request.for_check();
            let (errors, warnings) = check_one(validator, &connected, &request, cx);
            if let Some(first) = errors.first() {
                failures.push(format!(
                    "{} on tenant {}: {first}",
                    rule.name, configured.name
                ));
            }
            results.push(Json::object([
                ("uuid", Json::str(&rule.uuid)),
                ("name", Json::str(&rule.name)),
                ("tenant", Json::str(&configured.name)),
                ("valid", Json::Bool(errors.is_empty())),
                (
                    "errors",
                    Json::Array(errors.iter().map(Json::str).collect()),
                ),
                (
                    "warnings",
                    Json::Array(warnings.iter().map(Json::str).collect()),
                ),
            ]));
        }
    }
    LiveRun {
        results,
        failures,
        checked,
    }
}

/// `opentide validate query --live --platform <plugin>`: each selected
/// rule's `configurations.<platform>.query` checked on each tenant.
pub fn validate_live(
    platform: &str,
    selection: &Selection,
    timeout: Duration,
    cx: &Context<'_>,
) -> Report {
    const COMMAND: &str = "validate query";
    let registry =
        crate::plugins::registry(&opentide_connectors::Environment::from_pairs(cx.env.iter()));
    let Some(validator) = registry
        .get(platform)
        .and_then(opentide_connectors::Platform::live_validator)
    else {
        let mut report = Report::failed(
            COMMAND,
            ExitCode::Failure,
            Failure::new(
                super::COMMAND_FAILED,
                format!("query validation not supported for {platform}"),
            ),
        );
        report.outcome.data = Object::from([
            ("platform".into(), Json::str(platform)),
            ("valid".into(), Json::Null),
            ("supported".into(), Json::Bool(false)),
        ]);
        return report;
    };
    let all = Selection {
        all: selection.is_empty(),
        ..selection.clone()
    };
    if let Some(refused) = configuration_refusal(cx, platform) {
        return refused;
    }
    let (rules, tenants) = match read(platform, &all, cx) {
        Ok(read) => read,
        Err(message) => return Report::error(COMMAND, message),
    };
    let LiveRun {
        results,
        failures,
        checked,
    } = check_tenants(platform, validator, &rules, &tenants, timeout, cx);
    let data = Object::from([
        ("platform".to_owned(), Json::str(platform)),
        ("supported".to_owned(), Json::Bool(true)),
        ("valid".to_owned(), Json::Bool(failures.is_empty())),
        ("results".to_owned(), Json::Array(results)),
    ]);
    let summary = Object::from([
        ("checked".to_owned(), Json::from(checked)),
        ("failed".to_owned(), Json::from(failures.len())),
    ]);
    let failed = failures.first().map(|first| {
        format!(
            "{} of {} live checks failed on {platform}: {first}",
            failures.len(),
            queries(checked)
        )
    });
    finished(
        COMMAND,
        data,
        summary,
        failed,
        format!(
            "{} valid on {} {platform} tenant{}",
            queries(checked),
            tenants.len(),
            if tenants.len() == 1 { "" } else { "s" }
        ),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_selection_takes_every_rule_its_uuids_or_its_files() {
        let cwd = Path::new("/ws");
        let path = Path::new("/ws/rules/a.yaml");
        assert!(Selection::default().is_empty());
        let all = Selection {
            all: true,
            ..Selection::default()
        };
        assert!(all.takes("u", path, cwd));
        let uuid = Selection {
            uuids: vec!["u".into()],
            ..Selection::default()
        };
        assert!(uuid.takes("u", path, cwd) && !uuid.takes("v", path, cwd));
        let file = Selection {
            files: vec!["rules/a.yaml".into()],
            ..Selection::default()
        };
        assert!(file.takes("v", path, cwd));
        assert!(!file.takes("v", Path::new("/ws/rules/b.yaml"), cwd));
    }

    #[test]
    fn failures_read_with_the_tenants_reason() {
        let refused = ConnectorError::Refused {
            status: None,
            platform: "acme".into(),
            tenant: "t".into(),
            message: "rule refused".into(),
            detail: Some("bad field".into()),
        };
        assert_eq!(failure_text(&refused), "rule refused: bad field");
        assert_eq!(failure_text(&ConnectorError::Cancelled), "interrupted");
        assert_eq!(queries(1), "1 query");
        assert_eq!(queries(0), "0 queries");
    }

    /// What a run reads, at `cwd`.
    fn context<'a>(
        env: &'a Env,
        cwd: &'a Path,
        interrupted: &'a (dyn Fn() -> bool + Sync),
    ) -> Context<'a> {
        Context {
            repo: None,
            env,
            cwd,
            proxy: None,
            interrupted,
            now: jiff::Timestamp::UNIX_EPOCH,
        }
    }

    /// A validator that finds nothing wrong.
    struct Valid;

    impl LiveValidator for Valid {
        fn validate<'a>(
            &'a self,
            _cx: TenantContext<'a>,
            _request: &'a QueryRequest,
        ) -> opentide_connectors::connector::BoxFuture<'a, Result<LiveCheck, ConnectorError>>
        {
            Box::pin(async {
                Ok(LiveCheck {
                    result: None,
                    errors: Vec::new(),
                    warnings: Vec::new(),
                })
            })
        }
    }

    #[test]
    fn a_platform_without_a_live_check_says_it_is_not_supported() {
        let env = Env::from_pairs::<&str, &str>([]);
        let report = validate_live(
            "crowdstrike",
            &Selection::default(),
            Duration::from_secs(5),
            &context(&env, Path::new("/nowhere"), &|| false),
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        assert_eq!(
            report.outcome.failure.map(|f| (f.code, f.message)),
            Some((
                crate::commands::COMMAND_FAILED.to_owned(),
                "query validation not supported for crowdstrike".to_owned()
            ))
        );
        assert_eq!(
            report.outcome.data,
            Object::from([
                ("platform".to_owned(), Json::str("crowdstrike")),
                ("valid".to_owned(), Json::Null),
                ("supported".to_owned(), Json::Bool(false)),
            ])
        );
    }

    /// A platform file that is off and at fault is why it has no tenant: the
    /// run says the fault, not that everything is valid on no tenant.
    #[test]
    fn a_platform_file_at_fault_refuses_the_live_check() {
        let scratch = tempfile::tempdir().unwrap();
        let platforms = scratch.path().join(".opentide/configurations/platforms");
        std::fs::create_dir_all(&platforms).unwrap();
        std::fs::write(
            platforms.join("elastic.toml"),
            "tenants = \"one\"\n[platform]\nenabled = false\n",
        )
        .unwrap();
        let env = Env::from_pairs::<&str, &str>([]);
        let report = validate_live(
            "elastic",
            &Selection::default(),
            Duration::from_secs(5),
            &context(&env, scratch.path(), &|| false),
        );
        assert_eq!(report.outcome.exit_code, ExitCode::Failure);
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, "schema_validation");
        assert!(
            failure.message.contains("elastic.toml: tenants"),
            "{}",
            failure.message
        );
    }

    #[test]
    fn ctrl_c_stops_the_checks_before_the_next_rule() {
        let rule = |name: &str| Rule {
            uuid: name.to_owned(),
            name: name.to_owned(),
            block: Compiled::Object(opentide_compile::json::Object::from_iter([(
                "query".to_owned(),
                Compiled::str("q"),
            )])),
        };
        let tenant = Configured {
            name: "lab".into(),
            setup: opentide_compile::json::Object::new(),
        };
        let env = Env::from_pairs::<&str, &str>([]);
        let asked = std::sync::atomic::AtomicUsize::new(0);
        let pressed_after_one = || asked.fetch_add(1, std::sync::atomic::Ordering::SeqCst) > 0;
        let run = check_tenants(
            "acme",
            &Valid,
            &[rule("first"), rule("second")],
            &[tenant],
            Duration::from_secs(5),
            &context(&env, Path::new("/nowhere"), &pressed_after_one),
        );
        assert_eq!(run.checked, 1);
        assert_eq!(run.results.len(), 1);
    }

    /// Called from a thread that drives the network runtime, a check cannot
    /// block on it again: it is the tenant's failure.
    #[test]
    fn a_check_that_cannot_run_is_the_tenants_failure() {
        let (tenant, _http) = connect(
            "acme",
            &Configured {
                name: "lab".into(),
                setup: opentide_compile::json::Object::new(),
            },
            &Environment::default(),
            None,
        )
        .unwrap();
        let cancel = CancellationToken::new();
        let error = opentide_connectors::runtime::block_on(async {
            on_tenant(&tenant, &cancel, &|| false, Box::pin(async { Ok(()) }))
        })
        .unwrap()
        .unwrap_err();
        assert_eq!(
            failure_text(&error),
            format!(
                "acme tenant 'lab': the connector stopped unexpectedly: {}",
                opentide_connectors::runtime::INSIDE_THE_RUNTIME
            )
        );
    }
}
