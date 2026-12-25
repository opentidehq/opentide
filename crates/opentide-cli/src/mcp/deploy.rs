//! `deploy_rule`: one rule's deployment to a platform,
//! previewed (`dry_run`, the default: nothing is sent), or with `dry_run`
//! false the command line's own `deploy --uuid` for that rule, run in this
//! process with the run strategies the rule's platform status maps to.

use opentide_compile::strategy::{StatusStrategy, Statuses, deployed_by};
use opentide_schema::tree::{Node, Value};
use opentide_workspace::Workspace;

use super::catalog::{known_platform, require};
use super::tools::Context;
use crate::json::{Json, Object};

fn error(uuid: &str, status: &str, dry_run: bool, rest: Object) -> Json {
    let mut members = Object::from([
        ("action".to_owned(), Json::str("error")),
        ("tenant".to_owned(), Json::Null),
        ("rule_id".to_owned(), Json::str(uuid)),
        ("status".to_owned(), Json::str(status)),
        ("dry_run".to_owned(), Json::Bool(dry_run)),
    ]);
    members.extend(rest);
    Json::Object(members)
}

/// The refusal of a deploy to `platform` when its merged configuration
/// declares no `[[tenants]]` table.
fn missing_tenants(workspace: &Workspace, uuid: &str, platform: &str) -> Option<Json> {
    let tenants = workspace
        .configuration()
        .resolved
        .platforms()
        .and_then(|platforms| platforms.get(platform))
        .and_then(|system| system.get("tenants"));
    if let Some(Value::Seq(items)) = tenants.map(Node::value)
        && items
            .iter()
            .any(|item| matches!(item.value(), Value::Map(_)))
    {
        return None;
    }
    let path = format!(".opentide/configurations/platforms/{platform}.toml");
    Some(error(
        uuid,
        "failed",
        false,
        Object::from([
            ("platform".to_owned(), Json::str(platform)),
            (
                "message".to_owned(),
                Json::Str(format!(
                    "Cannot deploy: {platform} has no tenants configured in {path}"
                )),
            ),
            (
                "advice".to_owned(),
                Json::Str(format!("add (or uncomment) a [[tenants]] entry in {path}")),
            ),
            (
                "missing_tenants".to_owned(),
                Json::object([(platform, Json::Str(path))]),
            ),
        ]),
    ))
}

/// Why a deploy failed, from its `--json` document: its `error`, which names
/// the rule and the tenant's or the platform's own words (the `message` is
/// only the tally). An `error` equal to the message is the envelope's copy of
/// the tally, no cause: then the first failure's own `error`. Empty when the
/// document names none.
fn failure_cause(document: Option<&Json>, message: &str) -> String {
    let text = |value: Option<&Json>| {
        value
            .and_then(Json::as_str)
            .map(str::trim)
            .filter(|text| !text.is_empty())
            .map(str::to_owned)
    };
    let error = text(document.and_then(|document| document.get("error")))
        .filter(|error| error != message.trim());
    error
        .or_else(|| {
            let first = match document.and_then(|document| document.get("failures")) {
                Some(Json::Array(items)) => items.first(),
                _ => None,
            };
            text(first.and_then(|failure| failure.get("error")))
        })
        .unwrap_or_default()
}

/// The platform of a rule that names exactly one block in `configurations`,
/// for a call that left `platform` out; else the refusal, as data, listing them.
fn only_platform<'a>(
    rule: &'a opentide_workspace::Object,
    uuid: &str,
    dry_run: bool,
) -> Result<&'a str, Json> {
    let names: Vec<&str> = match rule
        .root()
        .and_then(|root| root.get("configurations"))
        .map(Node::value)
    {
        Some(Value::Map(entries)) => entries
            .iter()
            .filter(|entry| matches!(entry.value.value(), Value::Map(_)))
            .filter_map(|entry| entry.key.as_str())
            .collect(),
        _ => Vec::new(),
    };
    if let [name] = names[..] {
        return Ok(name);
    }
    let message = if names.is_empty() {
        "The rule has no platform block to deploy; pass platform".to_owned()
    } else {
        format!(
            "The rule has {} platform blocks ({}); pass platform to choose one",
            names.len(),
            names.join(", ")
        )
    };
    Err(error(
        uuid,
        "error",
        dry_run,
        Object::from([
            ("message".to_owned(), Json::Str(message)),
            (
                "platforms".to_owned(),
                Json::Array(names.iter().map(|name| Json::str(*name)).collect()),
            ),
        ]),
    ))
}

/// A dry run's answer: the header the tool always had, `would_deploy`, then
/// what the command line's `deploy --dry-run` reported (`plan`, `changes`,
/// `payloads`, diagnostics, ...) under its own keys. `status` stays the rule's
/// block status; the command's is `deploy_status`. `message` is the command's
/// when it gave one.
fn preview(uuid: &str, status: &str, platform: &str, message: &str, cli: Option<&Json>) -> Json {
    let nonempty = |value: Option<&Json>| match value {
        Some(Json::Object(map)) => map.values().any(|rules| match rules {
            Json::Array(items) => !items.is_empty(),
            _ => true,
        }),
        _ => false,
    };
    let would_deploy = nonempty(cli.and_then(|document| document.get("plan")));
    let mut members = Object::from([
        ("action".to_owned(), Json::str("dry-run")),
        ("tenant".to_owned(), Json::Null),
        ("rule_id".to_owned(), Json::str(uuid)),
        ("status".to_owned(), Json::str(status)),
        ("dry_run".to_owned(), Json::Bool(true)),
        ("platform".to_owned(), Json::str(platform)),
        ("would_deploy".to_owned(), Json::Bool(would_deploy)),
        (
            "message".to_owned(),
            Json::str(if message.is_empty() {
                "dry-run"
            } else {
                message
            }),
        ),
    ]);
    match cli {
        Some(Json::Object(entries)) => {
            for (key, value) in entries {
                let key = if key == "status" {
                    "deploy_status"
                } else {
                    key
                };
                members
                    .entry(key.to_owned())
                    .or_insert_with(|| value.clone());
            }
        }
        // Nothing would run: the command's own skip path has these empty.
        _ => {
            members.insert("plan".to_owned(), Json::Object(Object::new()));
            members.insert("changes".to_owned(), Json::Array(Vec::new()));
            members.insert("payloads".to_owned(), Json::Object(Object::new()));
        }
    }
    Json::Object(members)
}

/// Whether the merged configuration enables `platform`
/// (`platforms.<platform>.platform.enabled` is `true`).
fn platform_enabled(workspace: &Workspace, platform: &str) -> bool {
    workspace
        .configuration()
        .resolved
        .platform_enabled(platform)
}

/// What a deploy of one rule resolves to before anything runs.
struct Resolved {
    platform: String,
    status: String,
    strategy: StatusStrategy,
}

/// The rule's platform and status, and the strategy the status maps to; or
/// the answer a call that cannot go further gets (the rule is not found, the
/// platform is unknown, has no tenants or no status, or is not enabled). A
/// status the deployment configuration does not define is the outer error.
fn resolve(
    workspace: &Workspace,
    uuid: &str,
    platform: Option<&str>,
    dry_run: bool,
) -> Result<Result<Resolved, Json>, String> {
    let index = workspace.index();
    let Some(rule) = index
        .objects
        .get("rule")
        .and_then(|bucket| bucket.get(uuid))
    else {
        return Ok(Err(error(uuid, "not_found", dry_run, Object::new())));
    };
    let platform = match platform.filter(|name| !name.is_empty()) {
        Some(name) => name,
        None => match only_platform(rule, uuid, dry_run) {
            Ok(name) => name,
            Err(refusal) => return Ok(Err(refusal)),
        },
    };
    if !known_platform(platform) {
        return Ok(Err(error(
            uuid,
            "unknown_platform",
            dry_run,
            Object::from([
                ("platform".to_owned(), Json::str(platform)),
                (
                    "message".to_owned(),
                    Json::Str(format!("Unknown platform {platform:?}")),
                ),
            ]),
        )));
    }
    if !dry_run && let Some(missing) = missing_tenants(workspace, uuid, platform) {
        return Ok(Err(missing));
    }
    let block_status = rule
        .root()
        .and_then(|root| root.get("configurations"))
        .and_then(|blocks| blocks.get(platform))
        .and_then(|block| opentide_compile::deploy::node_status(block.get("status")));
    // Checked before the dry run returns: the preview says what the real
    // call would, and a rule with no block for `platform` deploys nothing.
    let Some(status) = block_status else {
        let name = rule
            .root()
            .and_then(|root| root.get("name"))
            .map(|node| node.to_string())
            .unwrap_or_default();
        return Ok(Err(error(
            uuid,
            "error",
            dry_run,
            Object::from([
                ("platform".to_owned(), Json::str(platform)),
                (
                    "message".to_owned(),
                    Json::Str(format!("Rule {name:?} has no {platform} status to deploy")),
                ),
            ]),
        )));
    };
    // The status resolves to its strategy before the dry run returns too: a
    // status the deployment configuration does not define is refused either way.
    let statuses = Statuses::from_resolved(&workspace.configuration().resolved);
    let strategy = statuses
        .strategy(&status)
        .map_err(|problem| problem.to_string())?;
    if dry_run && !platform_enabled(workspace, platform) {
        let flag = platform.replace('_', "-");
        return Ok(Err(preview(
            uuid,
            &status,
            platform,
            &format!(
                "Nothing would deploy: {platform} is not enabled in this workspace; enable it \
                 with `opentide setup platforms --{flag}`"
            ),
            None,
        )));
    }
    Ok(Ok(Resolved {
        platform: platform.to_owned(),
        status,
        strategy,
    }))
}

/// The command line's own `deploy`, run in this process for `uuid` on
/// `platform` with `runs`, and the document it printed.
fn run_deploy(
    context: &Context<'_>,
    uuid: &str,
    platform: &str,
    dry_run: bool,
    runs: &[StatusStrategy],
) -> (crate::embed::Captured, Option<Json>) {
    let mut argv = vec!["--json".to_owned()];
    if let Some(repo) = context.repo {
        argv.extend(["--repo".to_owned(), repo.to_owned()]);
    }
    argv.push("deploy".to_owned());
    if dry_run {
        argv.push("--dry-run".to_owned());
    }
    argv.extend([
        "--uuid".to_owned(),
        uuid.to_owned(),
        "--platform".to_owned(),
        platform.to_owned(),
    ]);
    for run in runs {
        argv.extend(["--strategy".to_owned(), run.name().to_owned()]);
    }
    let cwd = context.cwd.map_or_else(
        || std::path::PathBuf::from("."),
        std::path::Path::to_path_buf,
    );
    let run = crate::embed::run_interruptible(
        &argv,
        context.env,
        &cwd,
        context.version,
        false,
        context.interrupt.cloned().unwrap_or_default(),
    );
    let document = Json::parse(String::from_utf8_lossy(&run.stdout).trim()).ok();
    (run, document)
}

/// The answer to a deploy the command line failed, its cause and advice
/// read from the document it printed.
fn deployment_failed(uuid: &str, platform: &str, document: Option<&Json>, message: &str) -> Json {
    let cause = failure_cause(document, message);
    let mut rest = Object::from([
        ("platform".to_owned(), Json::str(platform)),
        (
            "message".to_owned(),
            Json::Str(if !cause.is_empty() {
                cause
            } else if message.is_empty() {
                "Deployment failed: the deployer reported a rule error (see the log for its \
                     code, for example external_id_in_rule)"
                    .to_owned()
            } else {
                format!("Deployment failed: {message}")
            }),
        ),
        ("error".to_owned(), Json::str("deployment_failed")),
    ]);
    if let Some(advice) = document
        .and_then(|document| document.get("failure"))
        .and_then(|failure| failure.get("advice"))
        .filter(|advice| !matches!(advice, Json::Null))
    {
        rest.insert("advice".to_owned(), advice.clone());
    }
    error(uuid, "failed", false, rest)
}

/// `deploy_rule`.
pub fn deploy_rule(
    uuid: &str,
    platform: Option<&str>,
    dry_run: bool,
    context: &Context<'_>,
) -> Result<Json, String> {
    let workspace = require(context)?;
    let Resolved {
        platform,
        status,
        strategy,
    } = match resolve(&workspace, uuid, platform, dry_run)? {
        Ok(resolved) => resolved,
        Err(answer) => return Ok(answer),
    };
    let platform = platform.as_str();
    let runs = deployed_by(strategy);
    let deployed = |message: &str| {
        Json::object([
            ("action", Json::str("deploy")),
            ("tenant", Json::Null),
            ("rule_id", Json::str(uuid)),
            ("status", Json::str(&status)),
            ("dry_run", Json::Bool(false)),
            ("platform", Json::str(platform)),
            ("message", Json::str(message)),
        ])
    };
    if runs.is_empty() {
        // INERT: no run deploys it, and nothing is sent.
        let message = if dry_run {
            format!("Nothing would deploy: status {status} is INERT, no strategy deploys it")
        } else {
            String::new()
        };
        return Ok(if dry_run {
            preview(uuid, &status, platform, &message, None)
        } else {
            deployed(&message)
        });
    }
    let (run, document) = run_deploy(context, uuid, platform, dry_run, &runs);
    let text_of = |key: &str| {
        document
            .as_ref()
            .and_then(|document| document.get(key))
            .and_then(Json::as_str)
            .map(str::trim)
            .unwrap_or_default()
            .to_owned()
    };
    let message = text_of("message");
    if dry_run {
        // Whatever the exit code (it is 1 when a rule would fail), a document
        // with a plan is the preview, its diagnostics in it.
        return Ok(
            match document.as_ref().filter(|doc| doc.get("plan").is_some()) {
                Some(document) => preview(uuid, &status, platform, &message, Some(document)),
                None => error(
                    uuid,
                    "failed",
                    true,
                    Object::from([
                        ("platform".to_owned(), Json::str(platform)),
                        (
                            "message".to_owned(),
                            Json::Str(format!(
                                "The dry run produced no plan (exit code {})",
                                run.exit_code
                            )),
                        ),
                        ("error".to_owned(), Json::str("dry_run_failed")),
                    ]),
                ),
            },
        );
    }
    if run.exit_code != 0 {
        return Ok(deployment_failed(
            uuid,
            platform,
            document.as_ref(),
            &message,
        ));
    }
    Ok(deployed(&message))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::Env;

    #[test]
    fn without_a_workspace_the_deploy_is_refused() {
        let env = Env::default();
        let context = Context {
            env: &env,
            cwd: None,
            repo: None,
            version: "1",
            workspace_problem: Some("workspace_not_found: none".into()),
            interrupt: None,
        };
        assert_eq!(
            deploy_rule("u", Some("sentinel"), true, &context),
            Err("workspace_not_found: none".to_owned())
        );
    }

    #[test]
    fn the_cause_is_the_error_unless_it_is_the_tally() {
        let tally = "Deployment failed · 1 failed, 0 not attempted · 0.0s";
        let parse = |text: &str| Json::parse(text).unwrap();
        let own = parse(r#"{"message": "t", "error": "Deployment to x failed on R: why"}"#);
        assert_eq!(
            failure_cause(Some(&own), "t"),
            "Deployment to x failed on R: why"
        );
        // The envelope copies the tally into `error`: the first failure says why.
        let copied = parse(&format!(
            r#"{{"message": "{tally}", "error": "{tally}", "failures": [{{"id": "u", "error": "refused"}}]}}"#
        ));
        assert_eq!(failure_cause(Some(&copied), tally), "refused");
        let bare = parse(&format!(r#"{{"message": "{tally}", "error": "{tally}"}}"#));
        assert_eq!(failure_cause(Some(&bare), tally), "");
        assert_eq!(failure_cause(None, ""), "");
    }

    #[test]
    fn an_error_names_the_rule_and_its_status() {
        let json = error("u", "not_found", true, Object::new());
        assert_eq!(json.get("action"), Some(&Json::str("error")));
        assert_eq!(json.get("tenant"), Some(&Json::Null));
        assert_eq!(json.get("dry_run"), Some(&Json::Bool(true)));
    }

    /// A failed deploy says the cause the document gives; without one, the
    /// run's own message, and without either, where to look. The command's
    /// advice goes with it.
    #[test]
    fn a_failed_deploy_says_what_it_can_and_keeps_the_advice() {
        let answer = |document: &str, message: &str| {
            let document = Json::parse(document).unwrap();
            deployment_failed("u", "sentinel", Some(&document), message)
        };
        let tally = answer(
            r#"{"error": "1 failed", "failure": {"advice": "set the token"}}"#,
            "1 failed",
        );
        assert_eq!(
            tally.get("message"),
            Some(&Json::str("Deployment failed: 1 failed"))
        );
        assert_eq!(tally.get("advice"), Some(&Json::str("set the token")));
        let silent = answer(r#"{"failure": {"advice": null}}"#, "");
        assert_eq!(
            silent.get("message"),
            Some(&Json::str(
                "Deployment failed: the deployer reported a rule error (see the log for its \
                 code, for example external_id_in_rule)"
            ))
        );
        assert_eq!(silent.get("advice"), None);
    }
}
