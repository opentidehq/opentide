//! The tools ([`super::TOOLS`]): each returns its payload as an MCP tool
//! result: an object is one text block holding the JSON, and `isError`
//! false; a list is one text block per item and its `structuredContent`; a
//! refusal is one text block and `isError` true.

use std::path::Path;

use serde_json::{Map, Value, json};

use super::args::Args;
use super::{backtest, catalog, deploy, exclusions, graph, queries};
use crate::env::Env;
use crate::json::{Json, Object, document_text};

/// What a tool runs against.
pub struct Context<'a> {
    /// The server's environment, once the host started.
    pub env: &'a Env,
    /// The server's working directory.
    pub cwd: Option<&'a Path>,
    /// `--repo`, resolved.
    pub repo: Option<&'a str>,
    /// The package's version.
    pub version: &'a str,
    /// Why there is no workspace to serve (`workspace_not_found`), if so.
    pub workspace_problem: Option<String>,
    /// What stops this call's command runs (the client's
    /// `notifications/cancelled`); none, a run no one stops.
    pub interrupt: Option<&'a crate::app::Interrupt>,
}

/// What a tool returns.
enum Payload {
    /// An object.
    One(Json),
    /// A list (`search`).
    List(Vec<Json>),
}

/// The `tools/call` result of the tool `name`, on the process's warm
/// workspace (#1942): a call that only reads opens it through the session
/// ([`opentide_workspace::session`]), which re-reads only the files changed
/// on disk since the last call. A deploy that is not a dry run may write the
/// workspace: it opens it afresh, and the session then forgets what it kept,
/// as `serve` does after a run that may write.
pub fn call(name: &str, arguments: &Map<String, Value>, context: &Context<'_>) -> Value {
    let writes = name == "deploy_rule" && Args::new(arguments).boolean("dry_run", true) != Ok(true);
    if writes {
        let result = answer(name, arguments, context);
        opentide_workspace::session::clear();
        return result;
    }
    let _warm = opentide_workspace::session::activate();
    answer(name, arguments, context)
}

/// [`call`]'s answer.
fn answer(name: &str, arguments: &Map<String, Value>, context: &Context<'_>) -> Value {
    let args = Args::new(arguments);
    let payload = match name {
        "explain" => args
            .string("code", "")
            .map(|code| Payload::One(explain(&code))),
        "validation_report" => (|| {
            let file = args.string("file", "")?;
            let uuid = args.string("uuid", "")?;
            let object_type = args.string("object_type", "")?;
            let queries = args.string("queries", "error")?;
            validation_report(&file, &uuid, &object_type, &queries, context).map(Payload::One)
        })(),
        "search" => (|| {
            let query = args.required("query")?;
            let filters = catalog::Filters {
                family: object_type(&args)?,
                platform: args.string("platform", "")?,
                status: args.string("status", "")?,
                technique: args.string("technique", "")?,
                actor: args.string("actor", "")?,
            };
            let workspace = catalog::require(context)?;
            Ok(Payload::List(catalog::search(
                workspace.index(),
                &query,
                &filters,
            )))
        })(),
        "get_chaining" => (|| {
            let uuid = args.required("uuid")?;
            let depth = args
                .optional_count("depth")?
                .unwrap_or(catalog::DEFAULT_CHAINING_DEPTH);
            let workspace = catalog::require(context)?;
            Ok(Payload::One(catalog::get_chaining(
                workspace.index(),
                &uuid,
                depth,
            )))
        })(),
        "coverage" => (|| {
            let technique = args.string("technique", "")?;
            let tactic = args.string("tactic", "")?;
            let workspace = catalog::require(context)?;
            Ok(Payload::One(catalog::coverage(
                workspace.index(),
                &technique,
                &tactic,
            )))
        })(),
        "graph" => graph::tool(&args, context).map(Payload::One),
        "validate_rule" => (|| {
            let uuid = args.required("uuid")?;
            catalog::validate_rule(context, &uuid).map(Payload::One)
        })(),
        "deployment_status" => (|| {
            let uuid = args.required("uuid")?;
            let workspace = catalog::require(context)?;
            Ok(Payload::One(catalog::deployment_status(&workspace, &uuid)))
        })(),
        "list_exclusions" => exclusions::list(&args, context).map(Payload::One),
        "explain_exclusions" => exclusions::explain(&args, context).map(Payload::One),
        "validate_query" => (|| {
            let request = queries::QueryCheck {
                query: args.required("query")?,
                platform: args.required("platform")?,
                live: args.boolean("live", false)?,
                language: args.string("language", "")?,
                stack: args.string("stack", "")?,
                position: args.string("position", "search")?,
            };
            queries::validate_query(&request, context).map(Payload::One)
        })(),
        "explain_query" => explain_query(&args, context).map(Payload::One),
        "run_query" => run_query(&args, context).map(Payload::One),
        "deploy_rule" => deploy_rule(&args, context).map(Payload::One),
        backtest::TOOL => backtest::tool(&args, context).map(Payload::One),
        other => return error_result(&format!("Unknown tool: {other}")),
    };
    match payload {
        Ok(Payload::One(payload)) if is_failure(name, &payload) => failed_result(&payload),
        Ok(Payload::One(payload)) => ok_result(&payload),
        Ok(Payload::List(items)) => list_result(&items),
        // A tool that raised is reported as an error result naming it.
        Err(message) => error_result(&format!("Error executing tool {name}: {message}")),
    }
}

/// `run_query`'s arguments, for a workspace that can be read.
fn run_query(args: &Args<'_>, context: &Context<'_>) -> Result<Json, String> {
    let request = queries::QueryRun {
        query: args.required("query")?,
        platform: args.required("platform")?,
        tenant: args.string("tenant", "")?,
        live: args.boolean("live", false)?,
        rule: args.string("rule", "")?,
        since: args.string("since", "24h")?,
        limit: args.integer("limit", queries::MAX_QUERY_ROWS)?,
        language: args.string("language", "")?,
        index: args.string("index", "")?,
    };
    if let Some(problem) = &context.workspace_problem {
        return Err(problem.clone());
    }
    queries::run_query(&request, context)
}

/// `explain_query`'s arguments: a query, or a rule.
fn explain_query(args: &Args<'_>, context: &Context<'_>) -> Result<Json, String> {
    let request = queries::QueryExplained {
        query: args.string("query", "")?,
        platform: args.string("platform", "")?,
        language: args.string("language", "")?,
        rule: args.string("rule", "")?,
        tenant: args.string("tenant", "")?,
    };
    queries::explain_query(&request, context)
}

/// `deploy_rule`'s arguments; `platform` may be left out.
fn deploy_rule(args: &Args<'_>, context: &Context<'_>) -> Result<Json, String> {
    let uuid = args.required("uuid")?;
    let platform = args.string("platform", "")?;
    let dry_run = args.boolean("dry_run", true)?;
    deploy::deploy_rule(
        &uuid,
        (!platform.is_empty()).then_some(platform.as_str()),
        dry_run,
        context,
    )
}

/// `search`'s `type`: empty, or one of the object families; any other value
/// is refused, naming them, rather than matching nothing.
fn object_type(args: &Args<'_>) -> Result<String, String> {
    let family = args.string("type", "")?;
    if family.is_empty() || catalog::FAMILIES.contains(&family.as_str()) {
        return Ok(family);
    }
    Err(format!(
        "argument type must be one of {}, not {family:?}",
        catalog::FAMILIES.join(", ")
    ))
}

/// A list payload: a text block per item, and the list as
/// `structuredContent.result`.
pub fn list_result(items: &[Json]) -> Value {
    let content: Vec<Value> = items
        .iter()
        .map(|item| {
            let text = document_text(item, true);
            json!({"type": "text", "text": text.trim_end_matches('\n')})
        })
        .collect();
    let structured: Vec<Value> = items
        .iter()
        .map(|item| serde_json::to_value(item).unwrap_or(Value::Null))
        .collect();
    json!({
        "content": content,
        "isError": false,
        "structuredContent": {"result": structured},
    })
}

/// A tool's payload as an object: its JSON in one text block.
pub fn ok_result(payload: &Json) -> Value {
    let text = document_text(payload, true);
    json!({
        "content": [{"type": "text", "text": text.trim_end_matches('\n')}],
        "isError": false,
    })
}

/// A tool that ran and could not do what it was asked: its payload as
/// [`ok_result`] has it, so a client that reads the JSON sees what it always
/// did, with `isError` true (MCP's tool-level error).
pub fn failed_result(payload: &Json) -> Value {
    let mut result = ok_result(payload);
    result["isError"] = Value::Bool(true);
    result
}

/// Whether the payload of the tool `name` says the call failed, as opposed to
/// answering with what it found (MCP's `isError`):
///
/// - `validate_query`: nothing was checked (`valid` is not a verdict: an
///   unsupported platform, a language with no offline engine, a tenant that
///   could not be reached or refused the credential, `network_unavailable`).
///   A verdict is the answer, `valid: false` included: the offline check of an
///   invalid query, and a live check every tenant answered (the MCP payload
///   adds `valid` to it).
/// - `explain_query`: nothing was explained (an argument is refused, the rule is not
///   found, or no query of it has a module).
/// - `run_query`: the call failed (`status: "failed"`, `supported: false`): it
///   did not run, or no tenant answered it. A call that failed on some tenants
///   and answered on others is a failure too: its rows are in the payload.
/// - `backtest_rule`: the call was refused or the command failed (`code` is
///   set, `supported: false`); a run whose gate failed (exit code 1, a result over
///   its budget or unmeasured at `error`) is an answer.
/// - `deploy_rule`: `action: "error"`, a rule that could not be deployed or
///   previewed (a real deploy that failed or was refused included).
/// - `validate_rule`: the rule is not in the catalogue (missing input).
///
/// - `validation_report`: a `queries` mode that is not one, an invalid
///   argument (the payload is `{"ok": false, "error": ...}`).
///
/// What stays an answer, not a failure: the findings of
/// `validation_report` and `validate_rule`, and a lookup that finds nothing
/// (`found: false`).
fn is_failure(name: &str, payload: &Json) -> bool {
    let text = |key: &str| payload.get(key).and_then(Json::as_str);
    let flag = |key: &str| payload.get(key).and_then(Json::as_bool);
    match name {
        "validate_query" => {
            flag("supported") == Some(false)
                || (text("status") == Some("failed") && flag("valid") != Some(false))
        }
        "explain_query" => text("status") == Some("failed"),
        "run_query" => flag("supported") == Some(false) || text("status") == Some("failed"),
        backtest::TOOL => backtest::is_failure(payload),
        "deploy_rule" => text("action") == Some("error"),
        // A rule that is not in the catalogue: missing input, as `deploy_rule` has it.
        // (A rule that is invalid has issues; this one has none, only the error.)
        "validate_rule" => {
            flag("valid") == Some(false)
                && payload
                    .get("issues")
                    .and_then(Json::as_array)
                    .is_some_and(Vec::is_empty)
                && payload
                    .get("errors")
                    .and_then(Json::as_array)
                    .is_some_and(|errors| !errors.is_empty())
        }
        // A `queries` mode that is not one: an invalid argument, as every other
        // argument error is (the payload is `{"ok": false, "error": ...}`).
        "validation_report" => flag("ok") == Some(false) && text("error").is_some(),
        _ => false,
    }
}

/// A tool that refused: its message in one text block, `isError` true.
pub fn error_result(message: &str) -> Value {
    json!({"content": [{"type": "text", "text": message}], "isError": true})
}

/// `explain`: the page for `code`, every code when it is blank.
pub fn explain(code: &str) -> Json {
    let wanted = code.trim();
    if wanted.is_empty() {
        let codes = crate::explain::all()
            .into_iter()
            .map(|page| {
                Json::object([
                    ("code", Json::Str(page.code)),
                    ("meaning", Json::Str(page.summary)),
                ])
            })
            .collect();
        return Json::object([("found", Json::Bool(true)), ("codes", Json::Array(codes))]);
    }
    match crate::explain::page(wanted) {
        Some(page) => Json::object([
            ("found", Json::Bool(true)),
            ("code", Json::Str(page.code)),
            ("meaning", Json::Str(page.summary)),
            ("markdown", Json::Str(page.markdown)),
        ]),
        None => Json::object([
            ("found", Json::Bool(false)),
            ("code", Json::str(wanted)),
            (
                "message",
                Json::Str(format!(
                    "No diagnostic code {wanted:?}. Call explain with no code to list them."
                )),
            ),
            (
                "suggestion",
                Json::opt_str(crate::suggest::did_you_mean(
                    wanted,
                    crate::explain::codes(),
                )),
            ),
        ]),
    }
}

/// The modes of `validate --queries`, in the order the refusal lists them.
const QUERIES_MODES: [&str; 3] = ["error", "warn", "off"];

/// `validate`'s report for `request`, or the refusal of a run that has none.
pub fn report(
    request: &crate::embed::ValidateRequest,
    env: &Env,
    cwd: &Path,
) -> Result<Json, String> {
    let text = crate::embed::validate_json(request, env, cwd);
    let result = Json::parse(&text).map_err(|error| format!("command_failed: {error}"))?;
    if let Some(error) = result.get("error") {
        let field = |name: &str| match error.get(name) {
            Some(Json::Str(text)) => text.clone(),
            _ => String::new(),
        };
        return Err(format!("{}: {}", field("code"), field("message")));
    }
    match result.get("report") {
        Some(report @ Json::Object(_)) => Ok(report.clone()),
        _ => Err("command_failed: validate returned no report".into()),
    }
}

/// `validation_report`: `validate`'s report on the selection, with the next
/// steps; `Err` is a refusal (`isError`).
pub fn validation_report(
    file: &str,
    uuid: &str,
    object_type: &str,
    queries: &str,
    context: &Context<'_>,
) -> Result<Json, String> {
    // The workspace is required before any argument is read.
    if let Some(problem) = &context.workspace_problem {
        return Err(problem.clone());
    }
    if !QUERIES_MODES.contains(&queries) {
        return Ok(Json::object([
            ("ok", Json::Bool(false)),
            (
                "error",
                Json::Str(format!(
                    "queries must be one of {}, got {queries:?}",
                    QUERIES_MODES.join(", "),
                )),
            ),
        ]));
    }
    let one = |value: &str| {
        if value.is_empty() {
            Vec::new()
        } else {
            vec![value.to_owned()]
        }
    };
    let request = crate::embed::ValidateRequest {
        files: one(file),
        uuids: one(uuid),
        types: one(object_type),
        queries: queries.to_owned(),
        repo: context.repo.map(str::to_owned),
        ..crate::embed::ValidateRequest::default()
    };
    let cwd = context
        .cwd
        .map_or_else(|| std::path::PathBuf::from("."), Path::to_path_buf);
    let Json::Object(mut payload) = report(&request, context.env, &cwd)? else {
        return Err("command_failed: validate returned no report".into());
    };
    let diagnostics = diagnostics_of(&payload);
    let again = again_action(file, uuid, object_type, queries);
    payload.insert(
        "next_actions".into(),
        Json::Array(validation_next_actions(&diagnostics, again)),
    );
    Ok(Json::Object(payload))
}

/// The report's issues, then its warnings: every diagnostic a next step reads.
fn diagnostics_of(payload: &Object) -> Vec<Json> {
    let mut diagnostics = Vec::new();
    for bucket in ["issues", "warnings"] {
        if let Some(Json::Array(items)) = payload.get(bucket) {
            diagnostics.extend(items.iter().cloned());
        }
    }
    diagnostics
}

/// The same report again, as an MCP call and as the command line that keeps
/// the selection and a `--queries` mode that is not the default.
fn again_action(file: &str, uuid: &str, object_type: &str, queries: &str) -> Json {
    let mut arguments = Object::new();
    let mut flags = String::new();
    for (key, flag, value) in [
        ("file", "file", file),
        ("uuid", "uuid", uuid),
        ("object_type", "type", object_type),
    ] {
        if !value.is_empty() {
            arguments.insert(key.to_owned(), Json::str(value));
            flags.push_str(&format!(" --{flag} {}", quote(value)));
        }
    }
    if queries != "error" {
        flags.push_str(&format!(" --queries {queries}"));
        arguments.insert("queries".to_owned(), Json::str(queries));
    }
    next_action(
        "validation_report",
        Json::Object(arguments),
        &format!("opentide --json validate{flags}"),
        "",
    )
}

/// A word of a command line, quoted for a POSIX shell when it needs it.
pub fn quote(word: &str) -> String {
    opentide_core::text::shell_word(word).into_owned()
}

/// A tool call worth making next: the CLI's `{command, reason}` plus the MCP call.
pub fn next_action(tool: &str, arguments: Json, command: &str, reason: &str) -> Json {
    Json::object([
        ("tool", Json::str(tool)),
        ("arguments", arguments),
        ("command", Json::str(command)),
        ("reason", Json::str(reason)),
    ])
}

fn set(object: &mut Json, key: &str, value: Json) {
    if let Json::Object(members) = object
        && let Some(slot) = members.get_mut(key)
    {
        *slot = value;
    }
}

/// Explain the first error's code, then validate again once the fixes are
/// written.
pub fn validation_next_actions(diagnostics: &[Json], again: Json) -> Vec<Json> {
    let string = |item: &Json, key: &str| match item.get(key) {
        Some(Json::Str(text)) => Some(text.clone()),
        _ => None,
    };
    let Some(first) = diagnostics
        .iter()
        .find(|item| string(item, "severity").as_deref() == Some("error"))
        .and_then(|item| string(item, "code"))
    else {
        return Vec::new();
    };
    let explain = next_action(
        "explain",
        Json::object([("code", Json::str(&first))]),
        &format!("opentide explain {first}"),
        &format!("what {first} means and how to fix it"),
    );
    let fix = |item: &Json| item.get("fix").filter(|fix| **fix != Json::Null).cloned();
    let mut rerun = again;
    set(
        &mut rerun,
        "reason",
        Json::str("validate again after fixing the issues"),
    );
    if diagnostics
        .iter()
        .filter_map(fix)
        .any(|fix| fix.get("safe") == Some(&Json::Bool(true)))
    {
        const PREFIX: &str = "opentide --json validate";
        if let Some(Json::Str(command)) = rerun.get("command").cloned()
            && let Some(rest) = command.strip_prefix(PREFIX)
        {
            set(
                &mut rerun,
                "command",
                Json::Str(format!("{PREFIX} --fix{rest}")),
            );
        }
        set(
            &mut rerun,
            "reason",
            Json::str("apply the safe fixes, then validate again"),
        );
    } else if diagnostics.iter().any(|item| fix(item).is_some()) {
        set(
            &mut rerun,
            "reason",
            Json::str("validate again after applying the fix edits"),
        );
    }
    vec![explain, rerun]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn context(env: &Env) -> Context<'_> {
        Context {
            env,
            cwd: None,
            repo: None,
            version: "1",
            workspace_problem: None,
            interrupt: None,
        }
    }

    fn text_of(result: &Value) -> Value {
        let text = result["content"][0]["text"].as_str().unwrap();
        serde_json::from_str(text).unwrap()
    }

    #[test]
    fn explain_finds_a_page_in_any_case_and_lists_every_code() {
        let env = Env::from_pairs::<&str, &str>([]);
        let result = call(
            "explain",
            &serde_json::from_value(json!({"code": " INVALID_REF "})).unwrap(),
            &context(&env),
        );
        assert_eq!(result["isError"], false);
        let page = text_of(&result);
        assert_eq!(page["found"], true);
        assert_eq!(page["code"], "invalid_ref");
        assert!(
            page["markdown"]
                .as_str()
                .unwrap()
                .starts_with("# invalid_ref")
        );
        let listing = text_of(&call("explain", &Map::new(), &context(&env)));
        assert_eq!(listing["found"], true);
        let codes: Vec<&str> = listing["codes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| entry["code"].as_str().unwrap())
            .collect();
        assert!(codes.contains(&"invalid_ref") && codes.contains(&"missing_author"));
    }

    /// An agent asking about a warning-only YARA code learns that validate
    /// passes and lint reports it (#1015), as `opentide explain` says.
    #[test]
    fn explain_calls_a_warning_only_yara_code_a_warning() {
        let env = Env::from_pairs::<&str, &str>([]);
        let result = call(
            "explain",
            &serde_json::from_value(json!({"code": "yara_slow_pattern"})).unwrap(),
            &context(&env),
        );
        assert_eq!(result["isError"], false);
        let page = text_of(&result);
        assert_eq!(page["found"], true);
        let markdown = page["markdown"].as_str().unwrap();
        assert_eq!(
            Some(markdown),
            opentide_schema::configuration::pages::markdown("yara_slow_pattern").as_deref()
        );
        let error = text_of(&ok_result(&explain("yara_unknown_module")));
        assert!(
            error["markdown"]
                .as_str()
                .unwrap()
                .contains("as an error, a query the platform would reject")
        );
    }

    #[test]
    fn explain_of_an_unknown_code_suggests_the_closest() {
        let page = text_of(&ok_result(&explain("vocab_unknwn")));
        assert_eq!(page["found"], false);
        assert_eq!(page["code"], "vocab_unknwn");
        assert_eq!(page["suggestion"], "vocab_unknown");
        assert_eq!(
            page["message"],
            "No diagnostic code \"vocab_unknwn\". Call explain with no code to list them."
        );
        let page = text_of(&ok_result(&explain("../vocab_unknown")));
        assert_eq!(page["found"], false);
    }

    #[test]
    fn an_argument_that_is_not_a_string_is_refused() {
        let env = Env::from_pairs::<&str, &str>([]);
        let result = call(
            "explain",
            &serde_json::from_value(json!({"code": 5})).unwrap(),
            &context(&env),
        );
        assert_eq!(result["isError"], true);
        assert_eq!(
            result["content"][0]["text"],
            "Error executing tool explain: argument code must be a string, not a number"
        );
    }

    #[test]
    fn a_verdict_is_an_answer_and_a_check_that_could_not_run_is_an_error() {
        let failure = |name: &str, payload: serde_json::Value| {
            is_failure(name, &Json::parse(&payload.to_string()).unwrap())
        };
        // validate_query: a verdict, whichever it is; no verdict, with a failed status.
        assert!(!failure(
            "validate_query",
            json!({"valid": false, "status": "failed"})
        ));
        assert!(!failure(
            "validate_query",
            json!({"valid": true, "status": "passed"})
        ));
        assert!(failure(
            "validate_query",
            json!({"status": "failed", "message": "unreachable"})
        ));
        assert!(failure(
            "validate_query",
            json!({"valid": null, "supported": false})
        ));
        // validate_rule: an invalid rule has issues; a missing one only the error.
        assert!(!failure(
            "validate_rule",
            json!({"valid": false, "errors": ["x"], "warnings": [], "issues": [{"code": "x"}]})
        ));
        assert!(failure(
            "validate_rule",
            json!({"valid": false, "errors": ["Rule u not found"], "warnings": [], "issues": []})
        ));
        assert!(!failure(
            "validate_rule",
            json!({"valid": true, "errors": [], "issues": []})
        ));
    }

    #[test]
    fn a_bad_queries_mode_is_an_invalid_argument_with_its_reason_as_the_payload() {
        let env = Env::from_pairs::<&str, &str>([]);
        let result = call(
            "validation_report",
            &serde_json::from_value(json!({"queries": "loud"})).unwrap(),
            &context(&env),
        );
        // An invalid argument is a tool error, as the others are: the same JSON.
        assert_eq!(result["isError"], true);
        assert_eq!(
            text_of(&result),
            json!({"ok": false, "error": "queries must be one of error, warn, off, got \"loud\""})
        );
    }

    #[test]
    fn without_a_workspace_the_report_is_refused_with_the_reason() {
        let env = Env::from_pairs::<&str, &str>([]);
        let context = Context {
            env: &env,
            cwd: None,
            repo: None,
            version: "1",
            workspace_problem: Some("workspace_not_found: set OPENTIDE_REPO_ROOT".into()),
            interrupt: None,
        };
        let result = call("validation_report", &Map::new(), &context);
        assert_eq!(result["isError"], true);
        assert_eq!(
            result["content"][0]["text"],
            "Error executing tool validation_report: workspace_not_found: set OPENTIDE_REPO_ROOT"
        );
    }

    #[test]
    fn without_a_workspace_even_a_bad_queries_mode_is_refused_with_the_reason() {
        let env = Env::from_pairs::<&str, &str>([]);
        let context = Context {
            env: &env,
            cwd: None,
            repo: None,
            version: "1",
            workspace_problem: Some("workspace_not_found: no workspace".into()),
            interrupt: None,
        };
        let result = call(
            "validation_report",
            &serde_json::from_value(json!({"queries": "loud"})).unwrap(),
            &context,
        );
        assert_eq!(result["isError"], true);
        assert_eq!(
            result["content"][0]["text"],
            "Error executing tool validation_report: workspace_not_found: no workspace"
        );
    }

    #[test]
    fn validating_again_keeps_the_selection_quoted_and_a_queries_mode() {
        let action = again_action("rules/a b.yaml", "u-1", "rule", "warn");
        assert_eq!(
            action.get("command"),
            Some(&Json::str(
                "opentide --json validate --file 'rules/a b.yaml' --uuid u-1 --type rule --queries warn"
            ))
        );
        assert_eq!(
            action.get("arguments"),
            Some(&Json::object([
                ("file", Json::str("rules/a b.yaml")),
                ("uuid", Json::str("u-1")),
                ("object_type", Json::str("rule")),
                ("queries", Json::str("warn")),
            ]))
        );
        assert_eq!(action.get("tool"), Some(&Json::str("validation_report")));
        let plain = again_action("", "", "", "error");
        assert_eq!(
            plain.get("command"),
            Some(&Json::str("opentide --json validate"))
        );
        assert_eq!(plain.get("arguments"), Some(&Json::object::<&str>([])));
        let off = again_action("", "", "threat", "off");
        assert_eq!(
            off.get("command"),
            Some(&Json::str(
                "opentide --json validate --type threat --queries off"
            ))
        );
    }

    #[test]
    fn a_fix_on_a_warning_alone_still_shapes_the_rerun() {
        let safe = Json::object([("safe", Json::Bool(true))]);
        let payload = Object::from([
            (
                "issues".to_owned(),
                Json::Array(vec![issue("e", "error", Json::Null)]),
            ),
            (
                "warnings".to_owned(),
                Json::Array(vec![issue("w", "warning", safe)]),
            ),
        ]);
        let diagnostics = diagnostics_of(&payload);
        assert_eq!(diagnostics.len(), 2);
        let actions =
            validation_next_actions(&diagnostics, again_action("a b.yaml", "", "", "warn"));
        assert_eq!(
            actions[1].get("command"),
            Some(&Json::str(
                "opentide --json validate --fix --file 'a b.yaml' --queries warn"
            ))
        );
        assert_eq!(
            actions[1].get("reason"),
            Some(&Json::str("apply the safe fixes, then validate again"))
        );
    }

    fn issue(code: &str, severity: &str, fix: Json) -> Json {
        Json::object([
            ("code", Json::str(code)),
            ("severity", Json::str(severity)),
            ("fix", fix),
        ])
    }

    fn again() -> Json {
        next_action(
            "validation_report",
            Json::object([("file", Json::str("a b.yaml"))]),
            "opentide --json validate --file 'a b.yaml'",
            "",
        )
    }

    #[test]
    fn a_diagnostic_without_a_severity_or_a_code_names_no_next_step() {
        let again = Json::str("again");
        for diagnostic in [r#"{"code": "x"}"#, r#"{"severity": "error", "code": 7}"#] {
            let diagnostics = [Json::parse(diagnostic).unwrap()];
            assert_eq!(
                validation_next_actions(&diagnostics, again.clone()),
                Vec::<Json>::new(),
                "{diagnostic}"
            );
        }
    }

    #[test]
    fn next_actions_explain_the_first_error_then_validate_again() {
        let warning_first = [
            issue("w", "warning", Json::Null),
            issue("e1", "error", Json::Null),
            issue("e2", "error", Json::Null),
        ];
        let actions = validation_next_actions(&warning_first, again());
        assert_eq!(actions.len(), 2);
        assert_eq!(
            actions[0].get("arguments"),
            Some(&Json::object([("code", Json::str("e1"))]))
        );
        assert_eq!(
            actions[0].get("command"),
            Some(&Json::str("opentide explain e1"))
        );
        assert_eq!(
            actions[1].get("reason"),
            Some(&Json::str("validate again after fixing the issues"))
        );
        assert_eq!(
            actions[1].get("command"),
            Some(&Json::str("opentide --json validate --file 'a b.yaml'"))
        );
        assert!(validation_next_actions(&[issue("w", "warning", Json::Null)], again()).is_empty());
    }

    #[test]
    fn a_safe_fix_reruns_with_fix_and_an_unsafe_one_says_to_apply_it() {
        let safe = Json::object([("safe", Json::Bool(true))]);
        let actions = validation_next_actions(&[issue("e", "error", safe)], again());
        assert_eq!(
            actions[1].get("command"),
            Some(&Json::str(
                "opentide --json validate --fix --file 'a b.yaml'"
            ))
        );
        assert_eq!(
            actions[1].get("reason"),
            Some(&Json::str("apply the safe fixes, then validate again"))
        );
        let unsafe_fix = Json::object([("safe", Json::Bool(false))]);
        let actions = validation_next_actions(&[issue("e", "error", unsafe_fix)], again());
        assert_eq!(
            actions[1].get("command"),
            Some(&Json::str("opentide --json validate --file 'a b.yaml'"))
        );
        assert_eq!(
            actions[1].get("reason"),
            Some(&Json::str("validate again after applying the fix edits"))
        );
    }
}
