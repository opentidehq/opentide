//! The JSON envelope every `--json` document carries (`docs/cli/json-output.md`).
//!
//! Key order is fixed, as part of the `--json` contract: the command's own
//! keys, then `ok`, `status`, `message`, `warnings` when there are any, then
//! `schema_version`, `command`, `duration_ms`, `exit_code`, `summary`,
//! `next_actions` and `failure`. A non-zero exit always carries `error`: where the command put it,
//! else after `message`.

use crate::commands::result::{ExitCode, Status, effective_exit};
use crate::json::{Json, Object};
use vstd::prelude::*;

verus! {

// The envelope's shape, proved with Verus (#2633,
// `.agents/skills/verus/SKILL.md`): which fields follow the command's own
// keys, and in what order, is `trailer`'s result, and `Outcome::document`
// writes them in that order and no other; a non-zero exit always has an
// `error` (the command's own, else `needs_error`'s) and a `failure`
// (`result::has_failure`). A normal build erases the specs and proofs.

/// Whether the document needs an `error` the command did not write: the run
/// exits non-zero and its own keys have none.
pub fn needs_error(exit: ExitCode, has_error: bool) -> (r: bool)
    ensures
        r == (exit != ExitCode::Success && !has_error),
        exit.number() != 0 ==> (r || has_error),
{
    !exit.is_success() && !has_error
}

/// What follows the command's own keys in an envelope, in the documented
/// order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Field {
    /// `ok`.
    Ok,
    /// `status`.
    Status,
    /// `message`.
    Message,
    /// `error`, when the exit is non-zero and the command wrote none.
    Error,
    /// `schema_version`.
    SchemaVersion,
    /// `command`.
    Command,
    /// `duration_ms`.
    DurationMs,
    /// `exit_code`.
    ExitCodeField,
    /// `summary`.
    Summary,
    /// `next_actions`.
    NextActions,
    /// `failure`.
    Failure,
}

impl Field {
    /// The field's key in the document.
    pub fn key(self) -> &'static str {
        match self {
            Field::Ok => "ok",
            Field::Status => "status",
            Field::Message => "message",
            Field::Error => "error",
            Field::SchemaVersion => "schema_version",
            Field::Command => "command",
            Field::DurationMs => "duration_ms",
            Field::ExitCodeField => "exit_code",
            Field::Summary => "summary",
            Field::NextActions => "next_actions",
            Field::Failure => "failure",
        }
    }
}

/// The fields after the command's own keys, in order: `ok`, `status`,
/// `message`, `error` when `error`, then `schema_version`, `command`,
/// `duration_ms`, `exit_code`, `summary`, `next_actions`, `failure`.
pub fn trailer(error: bool) -> (v: Vec<Field>)
    ensures
        v@ == seq![Field::Ok, Field::Status, Field::Message].add(
            if error { seq![Field::Error] } else { Seq::empty() },
        ).add(
            seq![
                Field::SchemaVersion,
                Field::Command,
                Field::DurationMs,
                Field::ExitCodeField,
                Field::Summary,
                Field::NextActions,
                Field::Failure,
            ],
        ),
{
    let mut v = Vec::new();
    v.push(Field::Ok);
    v.push(Field::Status);
    v.push(Field::Message);
    if error {
        v.push(Field::Error);
    }
    v.push(Field::SchemaVersion);
    v.push(Field::Command);
    v.push(Field::DurationMs);
    v.push(Field::ExitCodeField);
    v.push(Field::Summary);
    v.push(Field::NextActions);
    v.push(Field::Failure);
    proof {
        assert(v@ =~= seq![Field::Ok, Field::Status, Field::Message].add(
            if error { seq![Field::Error] } else { Seq::empty() },
        ).add(
            seq![
                Field::SchemaVersion,
                Field::Command,
                Field::DurationMs,
                Field::ExitCodeField,
                Field::Summary,
                Field::NextActions,
                Field::Failure,
            ],
        ));
    }
    v
}


} // verus!

/// Puts a run's `warnings` in a document's members, after `message`. A
/// command that wrote `warnings` among its own keys keeps them: the run's
/// come first, then the command's that are not already there; a `warnings`
/// that is not an array is kept as one entry.
///
/// With no run warnings the members are untouched, so the command's own
/// `warnings` stay where it put them. With some, the key moves to just after
/// `message` (the end when there is no `message`).
pub fn put_warnings(members: &mut Object, warnings: &[String]) {
    if warnings.is_empty() {
        return;
    }
    let mut all: Vec<Json> = warnings.iter().map(Json::str).collect();
    let own = match members.shift_remove("warnings") {
        Some(Json::Array(own)) => own,
        Some(other) => vec![other],
        None => Vec::new(),
    };
    for item in own {
        if !all.contains(&item) {
            all.push(item);
        }
    }
    let at = members
        .get_index_of("message")
        .map_or(members.len(), |at| at + 1);
    members.shift_insert(at, "warnings".into(), Json::Array(all));
}

/// Bumped only when an existing key changes meaning, which the contract forbids.
pub const SCHEMA_VERSION: i64 = 1;

/// Exit code of every usage error.
pub const USAGE_EXIT_CODE: i32 = 2;
/// Exit code of an unexpected error (`internal`).
pub const CRASH_EXIT_CODE: i32 = 1;
/// Exit code of a run stopped by Ctrl-C: 128 + SIGINT.
pub const INTERRUPTED_EXIT_CODE: i32 = 130;
/// The exit code of a run that did part of its work (`share`'s partial push).
pub const PARTIAL_EXIT_CODE: i32 = 3;

/// `failure.code` values the framework produces.
pub mod code {
    /// No such command.
    pub const USAGE_UNKNOWN_COMMAND: &str = "usage_unknown_command";
    /// No such option for that command.
    pub const USAGE_UNKNOWN_OPTION: &str = "usage_unknown_option";
    /// A value outside the accepted ones.
    pub const USAGE_INVALID_CHOICE: &str = "usage_invalid_choice";
    /// A value that cannot be used.
    pub const USAGE_INVALID_VALUE: &str = "usage_invalid_value";
    /// A required option or argument is missing.
    pub const USAGE_MISSING_OPTION: &str = "usage_missing_option";
    /// Another usage error.
    pub const USAGE_ERROR: &str = "usage_error";
    /// An unexpected error: a bug in opentide.
    pub const INTERNAL: &str = "internal";
}

/// Why a command did not exit 0.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Failure {
    /// Stable snake_case code.
    pub code: String,
    /// The error message.
    pub message: String,
    /// The input at fault (`--type`, the mistyped command).
    pub argument: Option<String>,
    /// The closest valid value.
    pub suggestion: Option<String>,
    /// With `internal`: the crash log's path.
    pub crash_log: Option<String>,
}

impl Failure {
    /// A failure with `code` and `message` and nothing else.
    pub fn new(code: &str, message: impl Into<String>) -> Failure {
        Failure {
            code: code.to_owned(),
            message: message.into(),
            ..Failure::default()
        }
    }

    /// The `failure` object.
    pub fn to_json(&self) -> Json {
        Json::object([
            ("code", Json::str(&self.code)),
            ("message", Json::str(&self.message)),
            ("argument", Json::opt_str(self.argument.clone())),
            ("suggestion", Json::opt_str(self.suggestion.clone())),
            ("crash_log", Json::opt_str(self.crash_log.clone())),
        ])
    }
}

/// A command worth running next, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NextAction {
    /// The command line, `opentide ...`.
    pub command: String,
    /// Why.
    pub reason: String,
}

impl NextAction {
    /// A next action.
    pub fn new(command: impl Into<String>, reason: impl Into<String>) -> NextAction {
        NextAction {
            command: command.into(),
            reason: reason.into(),
        }
    }
}

/// `opentide x` as a JSON reader runs it: `opentide --json x`.
pub fn json_command(command: &str) -> String {
    let words: Vec<&str> = command.split_whitespace().collect();
    if words.first() != Some(&"opentide") || words.contains(&"--json") {
        return command.to_owned();
    }
    // After the prefix, not re-joined by words: a quoted path may hold
    // runs of spaces.
    match command.strip_prefix("opentide ") {
        Some(rest) => format!("opentide --json {rest}"),
        None => "opentide --json".to_owned(),
    }
}

/// A command's result, before it is printed.
#[derive(Clone, Debug, PartialEq)]
pub struct Outcome {
    /// The command path (`validate query`); empty when none was recognised.
    pub command: String,
    /// `completed`, `passed`, `issues`, `skipped` or `failed`.
    pub status: Status,
    /// The outcome in one sentence.
    pub message: String,
    /// The command's own keys, in order.
    pub data: Object,
    /// The exit code the command asked for; the process exits with
    /// [`Outcome::exit`], which never exits 0 for a failed run.
    pub exit_code: ExitCode,
    /// Counts behind the outcome.
    pub summary: Object,
    /// What to run next.
    pub next_actions: Vec<NextAction>,
    /// Why it failed. The document writes it exactly when the run exits
    /// non-zero ([`Outcome::exit`]), with a default when it is `None`.
    pub failure: Option<Failure>,
}

impl Outcome {
    /// A failed run: `error` and `message` are the failure's message.
    pub fn failed(command: &str, exit_code: ExitCode, failure: Failure) -> Outcome {
        Outcome {
            command: command.to_owned(),
            status: Status::Failed,
            message: failure.message.clone(),
            data: Object::from([("error".to_owned(), Json::str(&failure.message))]),
            exit_code,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: Some(failure),
        }
    }

    /// Whether the run succeeded: its status is not [`Status::Failed`].
    pub fn ok(&self) -> bool {
        !self.status.is_failed()
    }

    /// The code the process exits with: [`Outcome::exit_code`], except that a
    /// failed run never exits 0 (it exits [`ExitCode::Failure`]).
    pub fn exit(&self) -> ExitCode {
        effective_exit(self.status.is_failed(), self.exit_code)
    }

    /// The `failure` the document writes: the outcome's own when it exits
    /// non-zero (one with its status's default code and the message when it
    /// has none), and none when it exits 0.
    fn written_failure(&self) -> Option<Failure> {
        if self.exit().is_success() {
            return None;
        }
        Some(self.failure.clone().unwrap_or_else(|| {
            Failure::new(self.status.default_failure_code(), self.message.clone())
        }))
    }

    /// The document, with `duration_ms` as given: the command's own keys,
    /// then the fields of [`trailer`], in its order.
    pub fn document(&self, duration_ms: i64) -> Json {
        let mut members: Object = self.data.clone();
        // `error`, unless the command put it among its own keys, goes after
        // those keys and the message.
        let exit = self.exit();
        let failure = self.written_failure();
        let error = needs_error(exit, matches!(members.get("error"), Some(Json::Str(_))));
        let fields = trailer(error);
        // The envelope's own keys go after the command's, wherever the
        // command put them.
        for field in &fields {
            members.shift_remove(field.key());
        }
        for field in fields {
            let value = match field {
                Field::Ok => Json::Bool(self.ok()),
                Field::Status => Json::str(self.status.as_str()),
                Field::Message => Json::str(&self.message),
                Field::Error => Json::Str(if self.message.is_empty() {
                    failure
                        .as_ref()
                        .map(|f| f.message.clone())
                        .unwrap_or_default()
                } else {
                    self.message.clone()
                }),
                Field::SchemaVersion => Json::Int(SCHEMA_VERSION),
                Field::Command => Json::str(&self.command),
                Field::DurationMs => Json::Int(duration_ms),
                Field::ExitCodeField => Json::Int(i64::from(exit.code())),
                Field::Summary => Json::Object(self.summary.clone()),
                Field::NextActions => Json::Array(
                    self.next_actions
                        .iter()
                        .map(|action| {
                            Json::object([
                                ("command", Json::Str(json_command(&action.command))),
                                ("reason", Json::str(&action.reason)),
                            ])
                        })
                        .collect(),
                ),
                Field::Failure => failure.as_ref().map_or(Json::Null, Failure::to_json),
            };
            members.insert(field.key().to_owned(), value);
        }
        Json::Object(members)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::json::document_text;

    /// `ok`, the outcome's kind and the document's `ok` and `status` read one
    /// status: they cannot disagree (#1949).
    #[test]
    fn ok_and_the_kind_agree_with_the_status_for_every_status() {
        for status in [
            Status::Completed,
            Status::Passed,
            Status::Issues,
            Status::Skipped,
            Status::Failed,
            Status::Other("success".to_owned()),
            Status::Other("réussi 😀".to_owned()),
        ] {
            let mut outcome = Outcome::failed("x", ExitCode::Failure, Failure::new("c", "m"));
            outcome.status = status.clone();
            let failed = status == Status::Failed;
            assert_eq!(outcome.ok(), !failed, "{status:?}");
            assert_eq!(status.is_failed(), failed, "{status:?}");
            assert_eq!(
                crate::render::outcome::OutcomeKind::of(outcome.status.as_str(), outcome.ok())
                    == crate::render::outcome::OutcomeKind::Failed,
                failed,
                "{status:?}"
            );
            let doc = outcome.document(0);
            assert_eq!(doc.get("ok"), Some(&Json::Bool(!failed)), "{status:?}");
            assert_eq!(doc.get("status"), Some(&Json::str(status.as_str())));
        }
    }

    #[test]
    fn every_exit_code_prints_its_number() {
        let mut outcome = Outcome::failed("x", ExitCode::Failure, Failure::new("c", "m"));
        // Not failed: a failed run never exits 0.
        outcome.status = Status::Issues;
        for (exit, code) in [
            (ExitCode::Success, 0),
            (ExitCode::Failure, 1),
            (ExitCode::Usage, 2),
            (ExitCode::Partial, 3),
            (ExitCode::Interrupted, 130),
        ] {
            outcome.exit_code = exit;
            assert_eq!(outcome.document(0).get("exit_code"), Some(&Json::Int(code)));
        }
    }

    #[test]
    fn framework_envelope_a_usage_error_document_keeps_its_key_order() {
        let mut failure = Failure::new(code::USAGE_UNKNOWN_COMMAND, "No such command 'valdiate'.");
        failure.argument = Some("valdiate".into());
        failure.suggestion = Some("validate".into());
        let outcome = Outcome::failed("", ExitCode::Usage, failure);
        assert_eq!(
            document_text(&outcome.document(0), false),
            "{\"error\":\"No such command 'valdiate'.\",\"ok\":false,\"status\":\"failed\",\
             \"message\":\"No such command 'valdiate'.\",\"schema_version\":1,\"command\":\"\",\
             \"duration_ms\":0,\"exit_code\":2,\"summary\":{},\"next_actions\":[],\
             \"failure\":{\"code\":\"usage_unknown_command\",\"message\":\"No such command 'valdiate'.\",\
             \"argument\":\"valdiate\",\"suggestion\":\"validate\",\"crash_log\":null}}\n"
        );
    }

    #[test]
    fn framework_envelope_error_follows_the_message_when_the_command_set_none() {
        let mut outcome = Outcome::failed(
            "generate exports",
            ExitCode::Failure,
            Failure::new("command_failed", "exports: broken"),
        );
        outcome.data = Object::from([("phase".to_owned(), Json::str("exports"))]);
        let text = document_text(&outcome.document(0), false);
        assert!(
            text.starts_with(
                "{\"phase\":\"exports\",\"ok\":false,\"status\":\"failed\",\
                 \"message\":\"exports: broken\",\"error\":\"exports: broken\",\"schema_version\":1,"
            ),
            "{text}"
        );
    }

    #[test]
    fn framework_envelope_a_success_has_no_error_and_a_null_failure() {
        let outcome = Outcome {
            command: "commands".into(),
            status: Status::Completed,
            message: "58 commands".into(),
            data: Object::from([("program".to_owned(), Json::str("opentide"))]),
            exit_code: ExitCode::Success,
            summary: Object::from([("commands".to_owned(), Json::Int(58))]),
            next_actions: vec![NextAction::new("opentide validate", "check")],
            failure: None,
        };
        let text = document_text(&outcome.document(3), false);
        assert_eq!(
            text,
            "{\"program\":\"opentide\",\"ok\":true,\"status\":\"completed\",\"message\":\"58 commands\",\
             \"schema_version\":1,\"command\":\"commands\",\"duration_ms\":3,\"exit_code\":0,\
             \"summary\":{\"commands\":58},\"next_actions\":[{\"command\":\"opentide --json validate\",\
             \"reason\":\"check\"}],\"failure\":null}\n"
        );
    }

    #[test]
    fn framework_envelope_a_non_zero_exit_always_carries_error() {
        let outcome = Outcome {
            command: "x".into(),
            status: Status::Issues,
            message: String::new(),
            data: Object::new(),
            exit_code: ExitCode::Failure,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: Some(Failure::new("issues_found", "found")),
        };
        let doc = outcome.document(0);
        assert_eq!(doc.get("error"), Some(&Json::str("found")));
        assert_eq!(doc.get("ok"), Some(&Json::Bool(true)));
    }

    /// A failed run never exits 0 (#2633): a result built as failed with
    /// `ExitCode::Success`, or an outcome whose status is failed with exit 0,
    /// exits 1, and its document says so, with a `failure` and an `error`.
    #[test]
    fn framework_envelope_a_failed_status_never_exits_zero() {
        let report =
            crate::commands::result::CommandResult::failed("broken", ExitCode::Success).report("x");
        let doc = report.outcome.document(0);
        assert_eq!(doc.get("ok"), Some(&Json::Bool(false)));
        assert_eq!(doc.get("exit_code"), Some(&Json::Int(1)));
        assert_eq!(doc.get("error"), Some(&Json::str("broken")));
        assert!(doc.get("failure").is_some_and(|f| !f.is_null()), "{doc:?}");

        let direct = Outcome {
            command: "x".into(),
            status: Status::Failed,
            message: "gone".into(),
            data: Object::new(),
            exit_code: ExitCode::Success,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: None,
        };
        let doc = direct.document(0);
        assert_eq!(doc.get("exit_code"), Some(&Json::Int(1)));
        assert_eq!(doc.get("error"), Some(&Json::str("gone")));
        assert!(doc.get("failure").is_some_and(|f| !f.is_null()), "{doc:?}");
    }

    /// A command's own `error` that is not a string does not stand in for
    /// the envelope's: a non-zero exit always has an `error` string (#2633).
    #[test]
    fn framework_envelope_an_own_null_error_is_replaced_on_a_non_zero_exit() {
        let mut outcome = Outcome::failed(
            "x",
            ExitCode::Failure,
            Failure::new("command_failed", "broken"),
        );
        outcome.data = Object::from([
            ("error".to_owned(), Json::Null),
            ("phase".to_owned(), Json::str("p")),
        ]);
        let doc = outcome.document(0);
        assert_eq!(doc.get("error"), Some(&Json::str("broken")));
        let text = document_text(&doc, false);
        assert!(
            text.starts_with(
                "{\"phase\":\"p\",\"ok\":false,\"status\":\"failed\",\"message\":\"broken\",\
                 \"error\":\"broken\",\"schema_version\":1,"
            ),
            "{text}"
        );
    }

    /// The envelope's fields follow the command's own keys, in the documented
    /// order, even when the command put one of them among its own (#2633).
    #[test]
    fn framework_envelope_fields_follow_the_commands_own_keys() {
        let outcome = Outcome {
            command: "x".into(),
            status: Status::Completed,
            message: "m".into(),
            data: Object::from([
                ("summary".to_owned(), Json::Int(1)),
                ("own".to_owned(), Json::Int(2)),
                ("status".to_owned(), Json::str("mine")),
            ]),
            exit_code: ExitCode::Success,
            summary: Object::new(),
            next_actions: Vec::new(),
            failure: None,
        };
        let doc = outcome.document(0);
        let keys: Vec<&str> = doc
            .as_object()
            .map(|members| members.keys().map(String::as_str).collect())
            .unwrap_or_default();
        assert_eq!(
            keys,
            [
                "own",
                "ok",
                "status",
                "message",
                "schema_version",
                "command",
                "duration_ms",
                "exit_code",
                "summary",
                "next_actions",
                "failure",
            ]
        );
        assert_eq!(doc.get("status"), Some(&Json::str("completed")));
    }

    #[test]
    fn framework_envelope_next_actions_read_as_a_json_reader_runs_them() {
        assert_eq!(
            json_command("opentide lint --fix"),
            "opentide --json lint --fix"
        );
        assert_eq!(json_command("opentide --json lint"), "opentide --json lint");
        assert_eq!(json_command("git status"), "git status");
        // A quoted path keeps its spaces.
        assert_eq!(
            json_command("opentide validate --file 'a  b.yaml'"),
            "opentide --json validate --file 'a  b.yaml'"
        );
        assert_eq!(json_command("opentide"), "opentide --json");
    }

    #[test]
    fn a_runs_warnings_join_the_commands_own() {
        let mut members = Object::new();
        members.insert("own".into(), Json::Int(1));
        members.insert(
            "warnings".into(),
            Json::Array(vec![Json::str("b"), Json::str("a")]),
        );
        members.insert("message".into(), Json::str("m"));
        members.insert("exit_code".into(), Json::Int(0));
        put_warnings(&mut members, &[]);
        assert_eq!(
            members.keys().collect::<Vec<_>>(),
            ["own", "warnings", "message", "exit_code"]
        );
        put_warnings(&mut members, &["a".to_owned(), "c".to_owned()]);
        assert_eq!(
            document_text(&Json::Object(members), false),
            "{\"own\":1,\"message\":\"m\",\"warnings\":[\"a\",\"c\",\"b\"],\"exit_code\":0}\n"
        );
        let mut plain = Object::new();
        plain.insert("message".into(), Json::str("m"));
        plain.insert("next".into(), Json::Null);
        put_warnings(&mut plain, &["w".to_owned()]);
        assert_eq!(
            plain.keys().collect::<Vec<_>>(),
            ["message", "warnings", "next"]
        );
        let mut odd = Object::new();
        odd.insert("warnings".into(), Json::str("own"));
        odd.insert("message".into(), Json::str("m"));
        put_warnings(&mut odd, &["w".to_owned()]);
        assert_eq!(
            document_text(&Json::Object(odd), false),
            "{\"message\":\"m\",\"warnings\":[\"w\",\"own\"]}\n"
        );
    }
}
