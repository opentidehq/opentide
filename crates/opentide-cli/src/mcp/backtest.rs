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
//! - **Not advertised until a backtest ships.** [`advertised`] is the
//!   registry's: while no platform's `backtest` capability is `Available`, the
//!   tool is left out of `tools/list` and a call to it is
//!   `operation_unsupported`, so a half-finished release never pretends to
//!   measure (#3667 flips it).

use serde_json::Value;

use super::args::Args;
use super::tools::{Context, next_action, quote};
use crate::json::{Json, Object};
use opentide_schema::platforms::PlatformId;

/// The tool's name.
pub const TOOL: &str = "backtest_rule";

/// The most grouping keys `samples` may ask for.
pub const MAX_SAMPLES: i64 = 20;

/// `failure.code` of a call made before a backtest ships.
pub const OPERATION_UNSUPPORTED: &str = "operation_unsupported";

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
}

/// Runs the command line with the arguments (after `--json`): the command in
/// this process, or a script in a test.
pub type Runner<'a> = dyn Fn(&[String]) -> Result<Run, String> + 'a;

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
    let request = read(args)?;
    if let Some(problem) = &context.workspace_problem {
        return Err(problem.clone());
    }
    backtest_rule(&request, advertised(), &|argv| run_command(argv, context))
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
    if !request.platform.trim().is_empty() && PlatformId::parse(request.platform.trim()).is_none() {
        return Some(failed(
            "usage_invalid_choice",
            format!(
                "platform must be one of {}, not {:?}",
                opentide_schema::platforms::IDS.join(", "),
                request.platform
            ),
            Some("platform"),
        ));
    }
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
    } = run(&argv)?;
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
    for (key, value) in members {
        if !ENVELOPE_KEYS.contains(&key.as_str()) {
            payload.insert(key, value);
        }
    }
    payload.insert("exit_code".to_owned(), Json::Int(i64::from(exit_code)));
    // The command's failure is the payload's `code` and `message` too.
    let failure = payload.get("failure").cloned();
    if let Some(failure) = &failure {
        payload.insert("status".to_owned(), Json::str("failed"));
        for key in ["code", "message"] {
            if let Some(value) = failure.get(key) {
                payload.insert(key.to_owned(), value.clone());
            }
        }
        if payload.get("code").and_then(Json::as_str) == Some(OPERATION_UNSUPPORTED) {
            payload.insert("supported".to_owned(), Json::Bool(false));
        }
    }
    if capped {
        payload.insert("samples_capped".to_owned(), Json::Int(MAX_SAMPLES));
    }
    if !request.live && !request.plan && failure.is_none() {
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
    if request.samples > 0 {
        put("samples", Json::Int(request.samples.min(MAX_SAMPLES)));
    }
    put("live", Json::Bool(true));
    let live = BacktestRule {
        live: true,
        plan: false,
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
fn run_command(argv: &[String], context: &Context<'_>) -> Result<Run, String> {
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
    let text = String::from_utf8_lossy(&captured.stdout);
    match Json::parse(text.trim()) {
        Ok(document @ Json::Object(_)) => Ok(Run {
            document,
            exit_code: captured.exit_code,
        }),
        _ => Err(format!(
            "command_failed: opentide {} wrote no result (exit code {})",
            argv.join(" "),
            captured.exit_code
        )),
    }
}

/// Whether a payload of this tool says the call failed (MCP's `isError`): a
/// call that was refused, or the command's failure. A result that breached the
/// gate (exit code 1) is an answer.
pub fn is_failure(payload: &Json) -> bool {
    payload.get("supported").and_then(Json::as_bool) == Some(false)
        || payload.get("status").and_then(Json::as_str) == Some("failed")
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
    }

    impl Script {
        fn new(document: &str, exit_code: i32) -> Self {
            Self {
                seen: RefCell::new(Vec::new()),
                document: doc(document),
                exit_code,
            }
        }

        fn run(&self, request: &BacktestRule, enabled: bool) -> Result<Json, String> {
            backtest_rule(request, enabled, &|argv| {
                self.seen.borrow_mut().push(argv.to_vec());
                Ok(Run {
                    document: self.document.clone(),
                    exit_code: self.exit_code,
                })
            })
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
    fn the_registry_says_none_has_shipped_so_the_tool_is_not_advertised() {
        assert!(!advertised());
    }

    #[test]
    fn live_absent_answers_with_the_plan_and_the_call_that_measures() {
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
        assert!(!is_failure(&payload));
    }

    #[test]
    fn live_false_is_live_absent() {
        let script = Script::new(plan_document(), 0);
        script
            .run(
                &BacktestRule {
                    live: false,
                    ..request()
                },
                true,
            )
            .unwrap();
        assert!(script.argv().contains(&"--plan".to_owned()));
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
    fn a_platform_that_is_not_one_is_refused_with_the_choices() {
        let script = Script::new(plan_document(), 0);
        let payload = script
            .run(
                &BacktestRule {
                    platform: "oracle".to_owned(),
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(
            text(&payload, "code").as_deref(),
            Some("usage_invalid_choice")
        );
        assert_eq!(text(&payload, "argument").as_deref(), Some("platform"));
        assert!(text(&payload, "message").unwrap().contains("sentinel"));
        assert_eq!(script.calls(), 0);
        // A real one is passed.
        script
            .run(
                &BacktestRule {
                    platform: "google_secops".to_owned(),
                    ..request()
                },
                true,
            )
            .unwrap();
        assert_eq!(script.calls(), 1);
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

    #[test]
    fn a_result_at_each_level_is_carried_through_unchanged() {
        for (level, exit_code) in [("off", 0), ("info", 0), ("warning", 0), ("error", 1)] {
            let document = format!(
                r#"{{"ok": {ok}, "command": "backtest", "exit_code": {exit_code},
                    "summary": {{"error": {error}, "warning": 1}},
                    "results": [{{"rule": "u", "tenant": "prod", "status": "over",
                                  "level": "{level}", "mean": 41.5, "peak": 90,
                                  "daily": [1, 0, 41, 90]}}]}}"#,
                ok = exit_code == 0,
                error = i32::from(level == "error"),
            );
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
            // A result over its budget is an answer, not a failed call.
            assert!(!is_failure(&payload), "{level}");
            assert_eq!(payload.get("failure"), None, "{level}");
        }
    }

    #[test]
    fn a_command_that_wrote_no_result_is_the_calls_own_error() {
        let error = backtest_rule(
            &BacktestRule {
                live: true,
                ..request()
            },
            true,
            &|_| {
                Ok(Run {
                    document: Json::Array(Vec::new()),
                    exit_code: 3,
                })
            },
        )
        .unwrap_err();
        assert_eq!(
            error,
            "command_failed: opentide backtest --uuid 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40 \
             wrote no result (exit code 3)"
        );
        let error = backtest_rule(&request(), true, &|_| Err("boom".to_owned())).unwrap_err();
        assert_eq!(error, "boom");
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
}
