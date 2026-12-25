//! The `backtest_rule` tool (`specs/backtest.md`, MCP and SDK; epic #3632):
//! one rule's alert rate over a past window, so an agent tuning the rule can
//! loop on it: edit the rule, call the tool, read the numbers.
//!
//! The tool **is** the command, run in this process (`opentide backtest
//! --uuid …`, as `run_query` runs `query`): the selection, routing, cache,
//! `[backtest] timeout`, `max_queries_per_rule` and the per-tenant metering are
//! the command's own, so a call here and a call there measure the same and
//! share what they spend. Nothing is selected, routed or counted in this file,
//! and the result is the command's document, never a second serialiser's.
//!
//! - **`live`.** Without it the tool contacts no tenant: it answers with the
//!   plan (what would be measured and where) and a message saying the call that
//!   measures, as `run_query` and `validate_query` do. `plan: true` is the same
//!   answer without the message, and needs no `live`. A call with both is a
//!   plan: `plan` never reaches a tenant.
//! - **Errors are data.** A rule that is not found, a `backtest.toml` that does
//!   not load, a platform with no backtest: a payload with `code` and
//!   `message` (and the command's `failure`), `isError` true, never a protocol
//!   error. A refused argument is the call's own error, in opentide's words.
//! - **Samples.** `samples` is allowed here (the output goes to the agent, not
//!   a pull-request comment) and capped at [`MAX_SAMPLES`].
//! - **Advertised while a backtest is available.** [`advertised`] is the
//!   registry's: while a platform's `backtest` capability is `Available` the
//!   tool is in `tools/list`; if none were, it would be left out and a call to
//!   it would be `operation_unsupported`.

use serde_json::Value;

use super::args::Args;
use super::tools::{Context, next_action, quote};
use crate::json::{Json, Object};

/// The tool's name.
pub const TOOL: &str = "backtest_rule";

/// The most grouping keys `samples` may ask for.
pub const MAX_SAMPLES: i64 = crate::commands::backtest::MAX_SAMPLES as i64;

/// `failure.code` of a call made before a backtest ships.
pub const OPERATION_UNSUPPORTED: &str = "operation_unsupported";

/// The command's failure codes that are an answer, not a failed call: a run
/// that measured, and whose gate failed (exit code 1): a result over its
/// budget at level `error` (`backtest_over_budget`), or one that could not be
/// measured at `error` (`backtest_unmeasured`: `incomplete`, `unreachable`). The
/// results are in the document, each with its own status (`unsupported`,
/// `unreachable` with the note `job_may_remain`, ...); every other failure
/// (`interrupted`, a usage error, a rule that is not found) is a failed call.
pub const GATE_CODES: [&str; 2] = ["backtest_over_budget", "backtest_unmeasured"];

/// The exit code of a run stopped by Ctrl-C or the client's cancel.
const INTERRUPTED_EXIT: i32 = 130;

/// The tool's definition (its description and schema), kept apart from the
/// manifest's tools, which the server lists whatever the registry says.
pub const DEFINITION: &str = include_str!("../../data/mcp/backtest_rule.json");

/// Whether the tool is listed and answers: some platform's backtest has
/// shipped (`BacktestSupport::Available`).
pub fn advertised() -> bool {
    opentide_schema::platforms::PLATFORMS
        .iter()
        .any(|platform| platform.backtest.is_available())
}

/// The tool's definition as the server lists it.
///
/// # Panics
///
/// Never: the definition is compiled in, and a test reads it.
#[must_use]
pub fn definition() -> Value {
    serde_json::from_str(DEFINITION).unwrap_or(Value::Null)
}

/// The arguments of one call.
#[expect(
    clippy::struct_excessive_bools,
    reason = "the tool's flags, each an argument of its own"
)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BacktestRule {
    /// `uuid`: a rule's UUID.
    pub uuid: String,
    /// `file`: a rule file in the workspace.
    pub file: String,
    /// `platform`: one platform; every platform of the rule when empty.
    pub platform: String,
    /// `tenant`: comma-separated names.
    pub tenant: String,
    /// `window`: `14d`; `[backtest] window` when empty.
    pub window: String,
    /// `as_deployed`.
    pub as_deployed: bool,
    /// `exclusions`.
    pub exclusions: bool,
    /// `samples`: grouping keys to add, at most [`MAX_SAMPLES`].
    pub samples: i64,
    /// `plan`.
    pub plan: bool,
    /// `live`.
    pub live: bool,
}

/// What the command printed, and how it ended.
#[derive(Clone, Debug)]
pub struct Run {
    /// The command's JSON document, the envelope included.
    pub document: Json,
    /// Its exit code.
    pub exit_code: i32,
    /// What it logged to standard error (its log sink): where a job that may
    /// remain on a tenant is named (`specs/backtest.md`, Safety and cost).
    pub stderr: Vec<u8>,
}

/// Where a run's standard error goes: a log, never the JSON-RPC stream.
pub type Log<'a> = dyn Fn(&[u8]) + 'a;

/// A run's standard error, written to this process's standard error (the
/// client's server log) and never to standard output, which is the protocol's.
fn to_server_log(bytes: &[u8]) {
    use std::io::Write;
    let _ = std::io::stderr().write_all(bytes);
}

/// Runs the command line with the arguments (after `--json`): the command in
/// this process, or a script in a test. A run that wrote no document is its
/// [`Run`] with `document: null`, never an error of its own.
pub type Runner<'a> = dyn Fn(&[String]) -> Run + 'a;

/// The tool's arguments, read.
///
/// # Errors
///
/// An argument of the wrong type, worded by opentide.
pub fn read(args: &Args<'_>) -> Result<BacktestRule, String> {
    Ok(BacktestRule {
        uuid: args.string("uuid", "")?,
        file: args.string("file", "")?,
        platform: args.string("platform", "")?,
        tenant: args.string("tenant", "")?,
        window: args.string("window", "")?,
        as_deployed: args.boolean("as_deployed", false)?,
        exclusions: args.boolean("exclusions", false)?,
        samples: args.integer("samples", 0)?,
        plan: args.boolean("plan", false)?,
        live: args.boolean("live", false)?,
    })
}

/// `backtest_rule` on the workspace this call serves: the command, run in
/// this process, stopped by the client's `notifications/cancelled`.
///
/// # Errors
///
/// The refusal of an argument or of a workspace that cannot be served.
pub fn tool(args: &Args<'_>, context: &Context<'_>) -> Result<Json, String> {
    tool_when(args, context, advertised())
}

/// [`tool`] with `enabled` in place of the registry's answer (a test's).
fn tool_when(args: &Args<'_>, context: &Context<'_>, enabled: bool) -> Result<Json, String> {
    let request = read(args)?;
    if let Some(problem) = &context.workspace_problem {
        return Err(problem.clone());
    }
    backtest_rule(
        &request,
        enabled,
        &|argv| run_command(argv, context),
        &to_server_log,
    )
}

/// A failed call: `code` and `message` beside the usual keys, so a client
/// reads why without reading the command's envelope.
fn failed(code: &str, message: impl Into<String>, argument: Option<&str>) -> Json {
    let mut payload = Object::from([
        (
            "supported".to_owned(),
            Json::Bool(code != OPERATION_UNSUPPORTED),
        ),
        ("status".to_owned(), Json::str("failed")),
        ("code".to_owned(), Json::str(code)),
        ("message".to_owned(), Json::Str(message.into())),
    ]);
    if let Some(argument) = argument {
        payload.insert("argument".to_owned(), Json::str(argument));
    }
    Json::Object(payload)
}

/// The arguments' own usage errors, before anything is sent to the command.
fn refusal(request: &BacktestRule) -> Option<Json> {
    let uuid = !request.uuid.trim().is_empty();
    let file = !request.file.trim().is_empty();
    match (uuid, file) {
        (false, false) => {
            return Some(failed(
                "usage_missing_option",
                "backtest_rule measures one rule: pass uuid or file",
                Some("uuid"),
            ));
        }
        (true, true) => {
            return Some(failed(
                "usage_error",
                "backtest_rule measures one rule: pass uuid or file, not both",
                Some("file"),
            ));
        }
        _ => {}
    }
    // `platform` is passed to the command as it is: a plugin platform is the
    // command's to report (`unsupported`), as an unknown name is its to refuse.
    if !request.window.trim().is_empty()
        && opentide_schema::configuration::backtest::Window::parse(request.window.trim()).is_none()
    {
        return Some(failed(
            "usage_invalid_value",
            format!(
                "window must be whole days from 1d to {}d, like 14d, not {:?}",
                opentide_schema::configuration::backtest::MAX_WINDOW_DAYS,
                request.window
            ),
            Some("window"),
        ));
    }
    if request.samples < 0 {
        return Some(failed(
            "usage_invalid_value",
            format!("samples must be 0 or more, not {}", request.samples),
            Some("samples"),
        ));
    }
    None
}

/// The command line this call stands for (after `--json`), and whether
/// `samples` was capped. `--plan` unless the call measures: `live` and not
/// `plan`.
fn command(request: &BacktestRule) -> (Vec<String>, bool) {
    let mut argv = vec!["backtest".to_owned()];
    if request.uuid.trim().is_empty() {
        argv.extend(["--file".to_owned(), request.file.trim().to_owned()]);
    } else {
        argv.extend(["--uuid".to_owned(), request.uuid.trim().to_owned()]);
    }
    if !request.platform.trim().is_empty() {
        argv.extend(["--platform".to_owned(), request.platform.trim().to_owned()]);
    }
    for name in request
        .tenant
        .split(',')
        .map(str::trim)
        .filter(|name| !name.is_empty())
    {
        argv.extend(["--tenant".to_owned(), name.to_owned()]);
    }
    if !request.window.trim().is_empty() {
        argv.extend(["--window".to_owned(), request.window.trim().to_owned()]);
    }
    if request.as_deployed {
        argv.push("--as-deployed".to_owned());
    }
    if request.exclusions {
        argv.push("--exclusions".to_owned());
    }
    let capped = request.samples > MAX_SAMPLES;
    let samples = request.samples.min(MAX_SAMPLES);
    if samples > 0 {
        argv.extend(["--samples".to_owned(), samples.to_string()]);
    }
    if request.plan || !request.live {
        argv.push("--plan".to_owned());
    }
    (argv, capped)
}

/// The envelope's keys a payload leaves out: the payload is the result (the
/// document's `data`), with its `summary` and any `failure` kept.
const ENVELOPE_KEYS: [&str; 6] = [
    "ok",
    "schema_version",
    "command",
    "duration_ms",
    "exit_code",
    "next_actions",
];

/// `backtest_rule`'s answer to `request`: the command's, run by `run`, or the
/// refusal of a call that cannot be made. `enabled` is whether a backtest has
/// shipped ([`advertised`]).
pub fn backtest_rule(
    request: &BacktestRule,
    enabled: bool,
    run: &Runner<'_>,
    log: &Log<'_>,
) -> Result<Json, String> {
    if !enabled {
        return Ok(failed(
            OPERATION_UNSUPPORTED,
            "backtest_rule is not available yet: no platform's backtest has shipped, so a rule is \
             not measured here",
            None,
        ));
    }
    if let Some(refused) = refusal(request) {
        return Ok(refused);
    }
    let (argv, capped) = command(request);
    let Run {
        document,
        exit_code,
        stderr,
    } = run(&argv);
    // The run's log goes to the server's log: the name of a job that may
    // remain on a tenant is there and nowhere in the result. A run that wrote
    // no result has its log there too, before the call reports it failed.
    if !stderr.is_empty() {
        log(&stderr);
    }
    let Json::Object(members) = document else {
        return Err(format!(
            "command_failed: opentide {} wrote no result (exit code {exit_code})",
            argv.join(" ")
        ));
    };
    let measuring = !request.plan && request.live;
    let mut payload = Object::from([
        ("supported".to_owned(), Json::Bool(true)),
        (
            "mode".to_owned(),
            Json::str(if measuring { "backtest" } else { "plan" }),
        ),
    ]);
    // The envelope adds `error`, a copy of `message`, to a failed run: left
    // out, as `run_query` leaves it, so the tools have one shape.
    let message = members.get("message").cloned();
    for (key, value) in members {
        let added_error = key == "error" && exit_code != 0 && Some(&value) == message.as_ref();
        if !ENVELOPE_KEYS.contains(&key.as_str()) && !added_error {
            payload.insert(key, value);
        }
    }
    payload.insert("exit_code".to_owned(), Json::Int(i64::from(exit_code)));
    // A document that did not fail has `failure: null`: no failure at all.
    let failure = match payload.get("failure") {
        Some(failure @ Json::Object(_)) => Some(failure.clone()),
        _ => None,
    };
    if failure.is_none() {
        payload.shift_remove("failure");
    }
    let code = failure
        .as_ref()
        .and_then(|failure| failure.get("code"))
        .and_then(Json::as_str)
        .map(str::to_owned);
    // The gate's failure is an answer: the results are the payload, `failure`
    // says the gate failed, and `status` and `exit_code` are the command's.
    let call_failed = code
        .as_deref()
        .is_some_and(|code| !GATE_CODES.contains(&code));
    if call_failed && let Some(failure) = &failure {
        payload.insert("status".to_owned(), Json::str("failed"));
        for key in ["code", "message"] {
            if let Some(value) = failure.get(key) {
                payload.insert(key.to_owned(), value.clone());
            }
        }
        if code.as_deref() == Some(OPERATION_UNSUPPORTED) {
            payload.insert("supported".to_owned(), Json::Bool(false));
        }
    }
    if capped {
        payload.insert("samples_capped".to_owned(), Json::Int(MAX_SAMPLES));
    }
    // Without `live` the call refuses, as `run_query` does: a failed call that
    // still carries the plan, the message and the call that measures. `plan:
    // true` asked for the plan, and is an answer.
    if !request.live && !request.plan && !call_failed {
        payload.insert("status".to_owned(), Json::str("failed"));
        payload.insert("code".to_owned(), Json::str("usage_missing_option"));
        payload.insert("argument".to_owned(), Json::str("live"));
        payload.insert(
            "message".to_owned(),
            Json::str(
                "backtest_rule queries your tenant's data. This is the plan; pass live: true to measure.",
            ),
        );
        payload.insert(
            "next_actions".to_owned(),
            Json::Array(vec![live_step(request)]),
        );
    }
    Ok(Json::Object(payload))
}

/// The call that measures, as `run_query`'s refusal shows its own.
fn live_step(request: &BacktestRule) -> Json {
    let mut arguments = Object::new();
    let mut put = |key: &str, value: Json| {
        arguments.insert(key.to_owned(), value);
    };
    if request.uuid.trim().is_empty() {
        put("file", Json::str(request.file.trim()));
    } else {
        put("uuid", Json::str(request.uuid.trim()));
    }
    for (key, value) in [
        ("platform", &request.platform),
        ("tenant", &request.tenant),
        ("window", &request.window),
    ] {
        if !value.trim().is_empty() {
            put(key, Json::str(value.trim()));
        }
    }
    if request.as_deployed {
        put("as_deployed", Json::Bool(true));
    }
    if request.exclusions {
        put("exclusions", Json::Bool(true));
    }
    if request.samples > 0 {
        put("samples", Json::Int(request.samples.min(MAX_SAMPLES)));
    }
    put("live", Json::Bool(true));
    // Only a plan that was not asked for (`plan` is false) shows this step.
    let live = BacktestRule {
        live: true,
        ..request.clone()
    };
    let (argv, _) = command(&live);
    let shown = ["opentide", "--json"]
        .into_iter()
        .map(str::to_owned)
        .chain(argv)
        .map(|word| quote(&word))
        .collect::<Vec<_>>()
        .join(" ");
    next_action(
        TOOL,
        Json::Object(arguments),
        &shown,
        "measure it: this queries the tenants' data with the configured credentials, so ask a \
         person first",
    )
}

/// The command, run in this process with `argv` (after `--json`): its
/// document whole, the envelope included, and its exit code.
fn run_command(argv: &[String], context: &Context<'_>) -> Run {
    let mut full = vec!["--json".to_owned()];
    if let Some(repo) = context.repo {
        full.push("--repo".to_owned());
        full.push(repo.to_owned());
    }
    full.extend_from_slice(argv);
    let cwd = context.cwd.map_or_else(
        || std::path::PathBuf::from("."),
        std::path::Path::to_path_buf,
    );
    let captured = crate::embed::run_interruptible(
        &full,
        context.env,
        &cwd,
        context.version,
        false,
        context.interrupt.cloned().unwrap_or_default(),
    );
    Run {
        document: document_of(&captured.stdout, captured.exit_code),
        exit_code: captured.exit_code,
        stderr: captured.stderr,
    }
}

/// The document a run printed on `stdout`, read as [`backtest_rule`] reads
/// it: the JSON object, or `null` for a run that printed none (which
/// `backtest_rule` reports as `command_failed`). A run stopped before it
/// printed (the client's cancel reached it at once, exit code 130) is the run
/// path's `interrupted`, as data: the same code a run stopped mid-way has,
/// never a pass.
fn document_of(stdout: &[u8], exit_code: i32) -> Json {
    match Json::parse(String::from_utf8_lossy(stdout).trim()) {
        Ok(document @ Json::Object(_)) => document,
        _ if exit_code == INTERRUPTED_EXIT => Json::object([
            ("ok", Json::Bool(false)),
            ("status", Json::str("failed")),
            (
                "failure",
                Json::object([
                    ("code", Json::str("interrupted")),
                    ("message", Json::str("interrupted")),
                ]),
            ),
        ]),
        _ => Json::Null,
    }
}

/// Whether a payload of this tool says the call failed (MCP's `isError`): a
/// call that was refused, or a failure of the command that is not the gate's
/// (`code` is set, and only then). A run whose gate failed (exit code 1, a
/// `failure` and its `status` kept, no `code`) is an answer.
pub fn is_failure(payload: &Json) -> bool {
    payload.get("supported").and_then(Json::as_bool) == Some(false) || payload.get("code").is_some()
}

#[cfg(test)]
mod tests {
    use std::cell::RefCell;

    use super::*;

    fn request() -> BacktestRule {
        BacktestRule {
            uuid: "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40".to_owned(),
            ..BacktestRule::default()
        }
    }

    fn doc(text: &str) -> Json {
        Json::parse(text).unwrap()
    }

    /// A command that records the arguments it was run with and answers `document`.
    struct Script {
        seen: RefCell<Vec<Vec<String>>>,
        document: Json,
        exit_code: i32,
        stderr: Vec<u8>,
        logged: RefCell<Vec<u8>>,
    }

    impl Script {
        fn new(document: &str, exit_code: i32) -> Self {
            Self {
                seen: RefCell::new(Vec::new()),
                document: doc(document),
                exit_code,
                stderr: Vec::new(),
                logged: RefCell::new(Vec::new()),
            }
        }

        /// The same script, whose run logs `text` on standard error.
        fn logging(mut self, text: &str) -> Self {
            self.stderr = text.as_bytes().to_vec();
            self
        }

        fn run(&self, request: &BacktestRule, enabled: bool) -> Result<Json, String> {
            backtest_rule(
                request,
                enabled,
                &|argv| {
                    self.seen.borrow_mut().push(argv.to_vec());
                    Run {
                        document: self.document.clone(),
                        exit_code: self.exit_code,
                        stderr: self.stderr.clone(),
                    }
                },
                &|bytes| self.logged.borrow_mut().extend_from_slice(bytes),
            )
        }

        fn argv(&self) -> Vec<String> {
            self.seen.borrow().last().cloned().unwrap_or_default()
        }

        fn calls(&self) -> usize {
            self.seen.borrow().len()
        }
    }

    fn plan_document() -> &'static str {
        r#"{"ok": true, "command": "backtest", "exit_code": 0, "schema_version": 1,
            "duration_ms": 3, "summary": {"rules": 1, "tenants": 2},
            "window": {"days": 14}, "rules": [{"uuid": "u", "status": "planned"}]}"#
    }

    fn strings(argv: &[&str]) -> Vec<String> {
        argv.iter().map(|word| (*word).to_owned()).collect()
    }

    fn text(payload: &Json, key: &str) -> Option<String> {
        payload.get(key).and_then(Json::as_str).map(str::to_owned)
    }

    #[test]
    fn a_call_before_a_backtest_has_shipped_is_operation_unsupported_and_runs_nothing() {
        let script = Script::new(plan_document(), 0);
        let payload = script.run(&request(), false).unwrap();
        assert_eq!(
            text(&payload, "code").as_deref(),
            Some("operation_unsupported")
        );
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert_eq!(payload.get("supported"), Some(&Json::Bool(false)));
        assert!(is_failure(&payload));
        assert_eq!(script.calls(), 0);
        // The same for a call that names a plan or `live`.
        for (plan, live) in [(true, false), (false, true), (true, true)] {
            let payload = script
                .run(
                    &BacktestRule {
                        plan,
                        live,
                        ..request()
                    },
                    false,
                )
                .unwrap();
            assert_eq!(
                text(&payload, "code").as_deref(),
                Some("operation_unsupported")
            );
        }
        assert_eq!(script.calls(), 0);
    }

    #[test]
    fn the_registry_says_a_backtest_has_shipped_so_the_tool_is_advertised() {
        assert!(advertised());
    }

    #[test]
    fn live_absent_refuses_as_run_query_does_and_still_carries_the_plan() {
        let script = Script::new(plan_document(), 0);
        let payload = script.run(&request(), true).unwrap();
        assert_eq!(
            script.argv(),
            strings(&[
                "backtest",
                "--uuid",
                "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40",
                "--plan"
            ])
        );
        // A failed call (`isError`), as `run_query` without `live` is.
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert_eq!(
            text(&payload, "code").as_deref(),
            Some("usage_missing_option")
        );
        assert_eq!(text(&payload, "argument").as_deref(), Some("live"));
        assert!(is_failure(&payload));
        assert_eq!(payload.get("supported"), Some(&Json::Bool(true)));
        assert_eq!(text(&payload, "mode").as_deref(), Some("plan"));
        assert!(
            text(&payload, "message")
                .unwrap()
                .contains("queries your tenant's data")
        );
        let step = &payload
            .get("next_actions")
            .and_then(Json::as_array)
            .unwrap()[0];
        assert_eq!(text(step, "tool").as_deref(), Some("backtest_rule"));
        assert_eq!(
            step.get("arguments").unwrap(),
            &doc(r#"{"uuid": "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40", "live": true}"#)
        );
        assert_eq!(
            text(step, "command").as_deref(),
            Some("opentide --json backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40")
        );
        // The plan's own data is carried: the envelope's keys are not.
        assert_eq!(payload.get("rules"), doc(plan_document()).get("rules"));
        assert_eq!(payload.get("summary"), doc(plan_document()).get("summary"));
        assert_eq!(payload.get("ok"), None);
        assert_eq!(payload.get("duration_ms"), None);
        assert_eq!(payload.get("schema_version"), None);
    }

    #[test]
    fn live_false_refuses_like_live_absent() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    live: false,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert!(script.argv().contains(&"--plan".to_owned()));
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert!(is_failure(&payload));
    }

    #[test]
    fn without_live_a_command_that_failed_keeps_its_own_message_and_no_next_action() {
        // `rule_not_found` without `live`: the command's failure is the answer,
        // not the refusal to measure.
        let script = Script::new(
            r#"{"ok": false, "status": "failed", "message": "No rule matches", "error": "No rule matches",
                "command": "backtest", "exit_code": 2,
                "failure": {"code": "rule_not_found", "message": "No rule matches"}}"#,
            2,
        );
        let payload = script.run(&request(), true).unwrap();
        assert_eq!(text(&payload, "code").as_deref(), Some("rule_not_found"));
        assert_eq!(
            text(&payload, "message").as_deref(),
            Some("No rule matches")
        );
        assert_eq!(payload.get("next_actions"), None);
        assert_eq!(payload.get("argument"), None);
        assert!(is_failure(&payload));
    }

    #[test]
    fn a_failed_payload_leaves_out_the_envelopes_copy_of_message() {
        let script = Script::new(
            r#"{"ok": false, "status": "failed", "message": "m", "error": "m",
                "command": "backtest", "exit_code": 2,
                "failure": {"code": "rule_not_found", "message": "m"}}"#,
            2,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(payload.get("error"), None);
        assert_eq!(text(&payload, "message").as_deref(), Some("m"));
        // An `error` that is not that copy is the command's data and stays.
        let script = Script::new(
            r#"{"ok": true, "status": "completed", "message": "m", "error": "other",
                "command": "backtest", "exit_code": 0, "failure": null}"#,
            0,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(text(&payload, "error").as_deref(), Some("other"));
    }

    #[test]
    fn a_runs_standard_error_goes_to_the_server_log_and_never_the_result() {
        // The name of a job that may remain on a Datadog tenant (backtest 1.4)
        // is logged by the run, on standard error, and in no report.
        let line = "ERROR job=dd-historical-4711 may remain on the tenant; delete it by hand\n";
        let script = Script::new(
            r#"{"ok": true, "status": "completed", "message": "m", "command": "backtest",
                "exit_code": 0, "failure": null,
                "results": [{"tenant": "dd", "status": "unreachable", "notes": ["job_may_remain"]}]}"#,
            0,
        )
        .logging(line);
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            String::from_utf8(script.logged.borrow().clone()).unwrap(),
            line
        );
        let shown = crate::json::document_text(&payload, true);
        assert!(!shown.contains("dd-historical-4711"), "{shown}");
        assert!(shown.contains("job_may_remain"), "{shown}");
        // A run that logged nothing logs nothing.
        let quiet = Script::new(plan_document(), 0);
        quiet.run(&request(), true).unwrap();
        assert!(quiet.logged.borrow().is_empty());
    }

    #[test]
    fn a_stopped_runs_standard_error_is_logged_too() {
        let script = Script::new(
            r#"{"ok": false, "status": "failed", "message": "interrupted", "command": "backtest",
                "exit_code": 2, "failure": {"code": "interrupted", "message": "interrupted"}}"#,
            2,
        )
        .logging("ERROR job=dd-1 may remain\n");
        script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            script.logged.borrow().as_slice(),
            b"ERROR job=dd-1 may remain\n"
        );
    }

    #[test]
    fn plan_needs_no_live_and_adds_no_message() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    plan: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert!(script.argv().contains(&"--plan".to_owned()));
        assert_eq!(text(&payload, "mode").as_deref(), Some("plan"));
        assert_eq!(payload.get("message"), None);
        assert_eq!(payload.get("next_actions"), None);
    }

    #[test]
    fn plan_with_live_is_still_a_plan_and_reaches_no_tenant() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    plan: true,
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert!(script.argv().contains(&"--plan".to_owned()));
        assert_eq!(text(&payload, "mode").as_deref(), Some("plan"));
    }

    #[test]
    fn live_true_runs_the_command_without_plan() {
        let script = Script::new(
            r#"{"ok": true, "command": "backtest", "exit_code": 0, "results": []}"#,
            0,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            script.argv(),
            strings(&["backtest", "--uuid", "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"])
        );
        assert_eq!(text(&payload, "mode").as_deref(), Some("backtest"));
        assert_eq!(payload.get("message"), None);
        assert_eq!(payload.get("exit_code"), Some(&Json::Int(0)));
    }

    #[test]
    fn every_choice_is_passed_to_the_command() {
        let script = Script::new(plan_document(), 0);
        script
            .run(
                &BacktestRule {
                    file: " objects/rules/r.yml ".to_owned(),
                    uuid: String::new(),
                    platform: "sentinel".to_owned(),
                    tenant: " prod , ,eu ".to_owned(),
                    window: "7d".to_owned(),
                    as_deployed: true,
                    exclusions: true,
                    samples: 5,
                    plan: false,
                    live: true,
                },
                true,
            )
            .unwrap();
        assert_eq!(
            script.argv(),
            strings(&[
                "backtest",
                "--file",
                "objects/rules/r.yml",
                "--platform",
                "sentinel",
                "--tenant",
                "prod",
                "--tenant",
                "eu",
                "--window",
                "7d",
                "--as-deployed",
                "--exclusions",
                "--samples",
                "5",
            ])
        );
    }

    #[test]
    fn samples_are_capped_at_20_and_0_is_none() {
        for (asked, passed, capped) in [
            (0, None, false),
            (1, Some("1"), false),
            (20, Some("20"), false),
            (21, Some("20"), true),
            (500, Some("20"), true),
        ] {
            let script = Script::new(plan_document(), 0);
            let payload = script
                .run(
                    &BacktestRule {
                        samples: asked,
                        live: true,
                        ..request()
                    },
                    true,
                )
                .unwrap();
            let argv = script.argv();
            let position = argv.iter().position(|word| word == "--samples");
            assert_eq!(
                position.map(|at| argv[at + 1].as_str()),
                passed,
                "samples {asked}"
            );
            assert_eq!(
                payload.get("samples_capped"),
                capped.then_some(&Json::Int(20)),
                "samples {asked}"
            );
        }
    }

    #[test]
    fn a_call_names_one_rule() {
        let script = Script::new(plan_document(), 0);
        let none = script.run(&BacktestRule::default(), true).unwrap();
        assert_eq!(text(&none, "code").as_deref(), Some("usage_missing_option"));
        assert_eq!(text(&none, "argument").as_deref(), Some("uuid"));
        assert!(is_failure(&none));
        let blank = script
            .run(
                &BacktestRule {
                    uuid: "  ".to_owned(),
                    file: " ".to_owned(),
                    ..BacktestRule::default()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            text(&blank, "code").as_deref(),
            Some("usage_missing_option")
        );
        let both = script
            .run(
                &BacktestRule {
                    file: "r.yml".to_owned(),
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(text(&both, "code").as_deref(), Some("usage_error"));
        assert_eq!(text(&both, "argument").as_deref(), Some("file"));
        assert_eq!(script.calls(), 0, "a usage error runs nothing");
    }

    #[test]
    fn a_platform_is_passed_to_the_command_which_judges_it() {
        // Any name, a plugin platform's included: the command refuses what it
        // does not know and reports what it cannot measure `unsupported`.
        for platform in ["sentinel", "google_secops", "my_plugin", "oracle"] {
            let script = Script::new(plan_document(), 0);
            script
                .run(
                    &BacktestRule {
                        platform: platform.to_owned(),
                        plan: true,
                        ..request()
                    },
                    true,
                )
                .unwrap();
            let argv = script.argv();
            let at = argv.iter().position(|word| word == "--platform").unwrap();
            assert_eq!(argv[at + 1], platform);
        }
    }

    #[test]
    fn a_window_is_whole_days_from_1d_to_the_longest() {
        let script = Script::new(plan_document(), 0);
        for bad in ["0d", "14", "2h", "-1d", "1.5d", "91d", "fortnight"] {
            let payload = script
                .run(
                    &BacktestRule {
                        window: bad.to_owned(),
                        ..request()
                    },
                    true,
                )
                .unwrap();
            assert_eq!(
                text(&payload, "code").as_deref(),
                Some("usage_invalid_value"),
                "{bad}"
            );
            assert_eq!(
                text(&payload, "argument").as_deref(),
                Some("window"),
                "{bad}"
            );
        }
        assert_eq!(script.calls(), 0);
        for good in ["1d", "14d", "90d"] {
            script
                .run(
                    &BacktestRule {
                        window: good.to_owned(),
                        ..request()
                    },
                    true,
                )
                .unwrap();
        }
        assert_eq!(script.calls(), 3);
    }

    #[test]
    fn samples_below_zero_are_refused() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    samples: -1,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            text(&payload, "code").as_deref(),
            Some("usage_invalid_value")
        );
        assert_eq!(text(&payload, "argument").as_deref(), Some("samples"));
        assert_eq!(script.calls(), 0);
    }

    #[test]
    fn an_unknown_rule_is_an_error_as_data_with_the_commands_code() {
        let script = Script::new(
            r#"{"ok": false, "command": "backtest", "exit_code": 2,
                "failure": {"code": "rule_not_found", "message": "no rule has that UUID"}}"#,
            2,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(text(&payload, "code").as_deref(), Some("rule_not_found"));
        assert_eq!(
            text(&payload, "message").as_deref(),
            Some("no rule has that UUID")
        );
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert_eq!(payload.get("exit_code"), Some(&Json::Int(2)));
        assert!(payload.get("failure").is_some());
        assert!(is_failure(&payload));
        // The failure is the command's, so the tool still says it is supported.
        assert_eq!(payload.get("supported"), Some(&Json::Bool(true)));
    }

    #[test]
    fn the_commands_own_operation_unsupported_is_unsupported() {
        let script = Script::new(
            r#"{"ok": false, "command": "backtest", "exit_code": 2,
                "failure": {"code": "operation_unsupported", "message": "not available yet"}}"#,
            2,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            text(&payload, "code").as_deref(),
            Some("operation_unsupported")
        );
        assert_eq!(payload.get("supported"), Some(&Json::Bool(false)));
        assert!(is_failure(&payload));
    }

    /// A measured run as the command prints it: `failure: null` when the gate
    /// passed, the gate's failure (exit code 1) when a result is at `error`.
    fn measured(level: &str, status: &str, exit_code: i32, code: Option<&str>) -> String {
        let failure = match code {
            Some(code) => format!(r#"{{"code": "{code}", "message": "1 result at error"}}"#),
            None => "null".to_owned(),
        };
        format!(
            r#"{{"ok": {ok}, "status": "{outcome}", "message": "m", "command": "backtest",
                "exit_code": {exit_code}, "failure": {failure},
                "summary": {{"error": {error}, "warning": 1}},
                "results": [{{"rule": "u", "tenant": "prod", "status": "{status}",
                              "level": "{level}", "mean": 41.5, "peak": 90,
                              "daily": [1, 0, 41, 90]}}]}}"#,
            ok = exit_code == 0,
            outcome = if exit_code == 0 {
                "completed"
            } else {
                "failed"
            },
            error = i32::from(level == "error"),
        )
    }

    #[test]
    fn a_result_at_each_level_is_carried_through_unchanged() {
        for (level, exit_code, code) in [
            ("off", 0, None),
            ("info", 0, None),
            ("warning", 0, None),
            ("error", 1, Some("backtest_over_budget")),
        ] {
            let document = measured(level, "over", exit_code, code);
            let script = Script::new(&document, exit_code);
            let payload = script
                .run(
                    &BacktestRule {
                        live: true,
                        ..request()
                    },
                    true,
                )
                .unwrap();
            assert_eq!(
                payload.get("results"),
                doc(&document).get("results"),
                "{level}"
            );
            assert_eq!(
                payload.get("summary"),
                doc(&document).get("summary"),
                "{level}"
            );
            assert_eq!(
                payload.get("exit_code"),
                Some(&Json::Int(i64::from(exit_code))),
                "{level}"
            );
            // A result over its budget is an answer, not a failed call: the
            // command's `status` and `failure` are kept, and no `code` is set.
            assert!(!is_failure(&payload), "{level}");
            assert_eq!(payload.get("code"), None, "{level}");
            assert_eq!(
                payload.get("status"),
                doc(&document).get("status"),
                "{level}"
            );
            assert_eq!(
                payload.get("failure").is_some(),
                code.is_some(),
                "{level}: a document with `failure: null` has none"
            );
        }
    }

    #[test]
    fn a_run_whose_gate_failed_on_an_unmeasured_result_is_an_answer_too() {
        for status in ["unreachable", "incomplete"] {
            let document = measured("error", status, 1, Some("backtest_unmeasured"));
            let script = Script::new(&document, 1);
            let payload = script
                .run(
                    &BacktestRule {
                        live: true,
                        ..request()
                    },
                    true,
                )
                .unwrap();
            assert!(!is_failure(&payload), "{status}");
            assert_eq!(
                payload.get("results"),
                doc(&document).get("results"),
                "{status}"
            );
            assert_eq!(
                payload.get("failure"),
                doc(&document).get("failure"),
                "{status}"
            );
        }
    }

    #[test]
    fn each_tenants_status_and_notes_come_through_as_the_command_wrote_them() {
        // `unsupported`, `unreachable` with the note `job_may_remain`, and a
        // result with a note: what the run path says, never re-mapped here.
        let document = r#"{"ok": true, "status": "completed", "message": "m", "command": "backtest",
            "exit_code": 0, "failure": null, "summary": {"unsupported": 1, "unreachable": 1},
            "results": [
              {"tenant": "a", "status": "unsupported", "level": "info",
               "reason": "the platform has no backtest"},
              {"tenant": "b", "status": "unreachable", "level": "warning",
               "notes": ["job_may_remain"], "cause": "tenant_timeout"}
            ]}"#;
        let script = Script::new(document, 0);
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(payload.get("results"), doc(document).get("results"));
        assert!(!is_failure(&payload));
        assert_eq!(payload.get("failure"), None);
    }

    #[test]
    fn a_stopped_run_is_a_failed_call_never_a_pass() {
        let script = Script::new(
            r#"{"ok": false, "status": "failed", "message": "interrupted", "command": "backtest",
                "exit_code": 2, "failure": {"code": "interrupted", "message": "interrupted"}}"#,
            2,
        );
        let payload = script
            .run(
                &BacktestRule {
                    live: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(text(&payload, "code").as_deref(), Some("interrupted"));
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert_eq!(payload.get("exit_code"), Some(&Json::Int(2)));
        assert!(is_failure(&payload));
        assert_eq!(payload.get("supported"), Some(&Json::Bool(true)));
    }

    #[test]
    fn a_plan_document_with_a_null_failure_is_no_failure() {
        let script = Script::new(
            r#"{"ok": true, "status": "completed", "command": "backtest", "exit_code": 0,
                "failure": null, "summary": {"rules": 0}}"#,
            0,
        );
        let payload = script
            .run(
                &BacktestRule {
                    plan: true,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert!(!is_failure(&payload));
        assert_eq!(payload.get("failure"), None);
    }

    #[test]
    fn a_command_that_wrote_no_result_is_the_calls_own_error() {
        let error = backtest_rule(
            &BacktestRule {
                live: true,
                ..request()
            },
            true,
            &|_| Run {
                document: Json::Array(Vec::new()),
                exit_code: 3,
                stderr: Vec::new(),
            },
            &|_| {},
        )
        .unwrap_err();
        assert_eq!(
            error,
            "command_failed: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 \
             wrote no result (exit code 3)"
        );
    }

    /// What a run printed is its document: the object it printed whatever its
    /// exit code; nothing printed is `interrupted` only for exit code 130, and
    /// otherwise no document (`null`), which `backtest_rule` reports as
    /// `command_failed`, as it does a document that is not an object, after
    /// the run's standard error has gone to the server's log.
    #[test]
    fn a_run_that_printed_no_document_is_interrupted_only_at_exit_130() {
        let printed = br#"{"ok": false, "status": "failed", "exit_code": 130}"#;
        assert_eq!(
            document_of(printed, INTERRUPTED_EXIT),
            Json::parse(std::str::from_utf8(printed).unwrap()).unwrap()
        );
        assert_eq!(
            document_of(b"  {\"ok\": true}\n", 0),
            Json::object([("ok", Json::Bool(true))])
        );
        let interrupted = Json::object([
            ("ok", Json::Bool(false)),
            ("status", Json::str("failed")),
            (
                "failure",
                Json::object([
                    ("code", Json::str("interrupted")),
                    ("message", Json::str("interrupted")),
                ]),
            ),
        ]);
        assert_eq!(document_of(b"", INTERRUPTED_EXIT), interrupted);
        assert_eq!(document_of(b"[1]", INTERRUPTED_EXIT), interrupted);
        assert_eq!(document_of(b"", 1), Json::Null);
        assert_eq!(document_of(b"not json", 0), Json::Null);
        assert_eq!(document_of(b"[1]", 2), Json::Null);
        let logged = RefCell::new(Vec::new());
        let error = backtest_rule(
            &request(),
            true,
            &|_| Run {
                document: document_of(b"", 70),
                exit_code: 70,
                stderr: "opentide: the tenant ‘lab’ refused the job\n"
                    .as_bytes()
                    .to_vec(),
            },
            &|bytes| logged.borrow_mut().extend_from_slice(bytes),
        )
        .unwrap_err();
        assert_eq!(
            error,
            "command_failed: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 \
             --plan wrote no result (exit code 70)"
        );
        assert_eq!(
            String::from_utf8(logged.into_inner()).unwrap(),
            "opentide: the tenant ‘lab’ refused the job\n"
        );
    }

    #[test]
    fn the_arguments_are_read_leniently() {
        let map = serde_json::json!({
            "uuid": "u", "samples": "3", "live": "yes", "as_deployed": 1, "plan": false,
        });
        let map = map.as_object().unwrap();
        let read = read(&Args::new(map)).unwrap();
        assert_eq!(
            read,
            BacktestRule {
                uuid: "u".to_owned(),
                samples: 3,
                live: true,
                as_deployed: true,
                ..BacktestRule::default()
            }
        );
        let wrong = serde_json::json!({"samples": "many"});
        assert!(super::read(&Args::new(wrong.as_object().unwrap())).is_err());
        let wrong = serde_json::json!({"live": "maybe"});
        assert!(super::read(&Args::new(wrong.as_object().unwrap())).is_err());
    }

    /// The client's `notifications/cancelled` stops the command this call runs:
    /// a run asked to stop is `interrupted`, a failed call, never a pass (the
    /// command's own code, through the real command and a real workspace).
    #[test]
    fn a_cancelled_call_stops_the_command_and_is_interrupted() {
        let root = tempfile::tempdir().unwrap();
        let ws = super::super::tests::corpus(root.path());
        let shown = ws.to_string_lossy().into_owned();
        let env = crate::env::Env::from_pairs([
            ("OPENTIDE_REPO_ROOT", shown.clone()),
            ("OPENTIDE_TIDE_WORKSPACE", shown),
        ]);
        let interrupt = crate::app::Interrupt::default();
        interrupt.request();
        let context = Context {
            env: &env,
            cwd: Some(&ws),
            repo: None,
            version: "1.0.0",
            workspace_problem: None,
            interrupt: Some(&interrupt),
        };
        let arguments = serde_json::json!({
            "uuid": super::super::tests::SENTINEL_RULE,
            "live": true,
        });
        let payload =
            tool_when(&Args::new(arguments.as_object().unwrap()), &context, true).unwrap();
        assert_eq!(text(&payload, "code").as_deref(), Some("interrupted"));
        assert_eq!(text(&payload, "status").as_deref(), Some("failed"));
        assert_eq!(
            payload.get("exit_code"),
            Some(&Json::Int(i64::from(INTERRUPTED_EXIT)))
        );
        assert!(is_failure(&payload));
    }

    /// The tool's plan is the command's own document, not a second
    /// serialisation: on the corpus, through the real command, every member of
    /// `opentide --json backtest --uuid … --plan` but the envelope's is in the
    /// payload as it printed it, and the payload adds only `supported`, `mode`
    /// and `exit_code`.
    #[test]
    fn a_plan_on_the_corpus_is_the_commands_own_document() {
        let root = tempfile::tempdir().unwrap();
        let ws = super::super::tests::corpus(root.path());
        let shown = ws.to_string_lossy().into_owned();
        let env = crate::env::Env::from_pairs([
            ("OPENTIDE_REPO_ROOT", shown.clone()),
            ("OPENTIDE_TIDE_WORKSPACE", shown),
        ]);
        let context = Context {
            env: &env,
            cwd: Some(&ws),
            repo: None,
            version: "1.0.0",
            workspace_problem: None,
            interrupt: None,
        };
        let rule = super::super::tests::SENTINEL_RULE;
        let arguments = serde_json::json!({"uuid": rule, "plan": true});
        let payload =
            tool_when(&Args::new(arguments.as_object().unwrap()), &context, true).unwrap();

        let printed = crate::embed::run_interruptible(
            &strings(&["--json", "backtest", "--uuid", rule, "--plan"]),
            &env,
            &ws,
            "1.0.0",
            false,
            crate::app::Interrupt::default(),
        );
        let Ok(Json::Object(document)) =
            Json::parse(String::from_utf8_lossy(&printed.stdout).trim())
        else {
            panic!(
                "the command wrote no document: {}",
                String::from_utf8_lossy(&printed.stderr)
            );
        };
        assert_eq!(printed.exit_code, 0);
        let mut carried = 0;
        for (key, value) in &document {
            if ENVELOPE_KEYS.contains(&key.as_str()) || key == "duration_ms" || *value == Json::Null
            {
                continue;
            }
            assert_eq!(payload.get(key), Some(value), "{key}");
            carried += 1;
        }
        assert!(
            carried >= 3,
            "the plan's own members are carried: {carried}"
        );
        for key in payload.as_object().unwrap().keys() {
            assert!(
                ["supported", "mode", "exit_code"].contains(&key.as_str())
                    || document.contains_key(key),
                "{key} is not the command's"
            );
        }
        assert_eq!(text(&payload, "mode").as_deref(), Some("plan"));
        assert_eq!(payload.get("exit_code"), Some(&Json::Int(0)));
        assert!(!is_failure(&payload));
    }

    /// The call that measures repeats every choice: the file, the two flags
    /// and the samples, capped.
    #[test]
    fn the_step_that_measures_keeps_the_file_the_flags_and_the_samples() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    file: " rules/a.yaml ".to_owned(),
                    as_deployed: true,
                    exclusions: true,
                    samples: 50,
                    ..BacktestRule::default()
                },
                true,
            )
            .unwrap();
        let step = &payload
            .get("next_actions")
            .and_then(Json::as_array)
            .unwrap()[0];
        assert_eq!(
            step.get("arguments").map(Json::to_compact).as_deref(),
            Some(
                r#"{"file":"rules/a.yaml","as_deployed":true,"exclusions":true,"samples":20,"live":true}"#
            )
        );
        assert_eq!(
            text(step, "command").as_deref(),
            Some(
                "opentide --json backtest --file rules/a.yaml --as-deployed --exclusions \
                 --samples 20"
            )
        );
    }

    /// The command reads the repository `--repo` names; a launch that found
    /// no workspace refuses with its reason instead.
    #[test]
    fn the_tool_runs_on_the_named_repository_or_refuses_without_a_workspace() {
        let root = tempfile::tempdir().unwrap();
        let ws = super::super::tests::corpus(root.path());
        let repo = ws.to_string_lossy().into_owned();
        let env = crate::env::Env::default();
        let context = Context {
            env: &env,
            cwd: None,
            repo: Some(&repo),
            version: "1.0.0",
            workspace_problem: None,
            interrupt: None,
        };
        let arguments = serde_json::json!({
            "uuid": super::super::tests::SENTINEL_RULE,
            "plan": true,
        });
        let arguments = Args::new(arguments.as_object().unwrap());
        let payload = tool_when(&arguments, &context, true).unwrap();
        assert_eq!(text(&payload, "mode").as_deref(), Some("plan"));
        assert_eq!(payload.get("exit_code"), Some(&Json::Int(0)));
        let refused = Context {
            workspace_problem: Some("workspace_not_found: none".into()),
            ..context
        };
        assert_eq!(
            tool_when(&arguments, &refused, true),
            Err("workspace_not_found: none".to_owned())
        );
    }
}
