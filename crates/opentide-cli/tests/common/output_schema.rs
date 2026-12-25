//! The output schemas `opentide --json commands` publishes, against the
//! documents the tests get: a document its command's schema refuses is a
//! failed test (#4639).

#![allow(dead_code, reason = "each test binary uses part of the helpers")]

use opentide_cli::commands::Report;
use opentide_cli::commands::result::Status;
use opentide_cli::json::{Json, document_text};
use opentide_cli::schemas::Schemas;
use serde_json::Value;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

fn value(json: &Json) -> Value {
    serde_json::from_str(&document_text(json, false)).unwrap()
}

/// The validator of the documents of *command*, `None` for a command with no
/// published schema.
pub fn validator(command: &str) -> Option<jsonschema::Validator> {
    let schemas = Schemas::load();
    let mut schema = value(&schemas.output_schema(command));
    if schema.is_null() {
        return None;
    }
    schema["$defs"] = value(&schemas.defs());
    Some(jsonschema::validator_for(&schema).unwrap())
}

/// [`validator`], made once a thread for each command: making one takes far longer than using it.
fn kept_validator(command: &str) -> Option<Rc<jsonschema::Validator>> {
    thread_local! {
        static KEPT: RefCell<BTreeMap<String, Option<Rc<jsonschema::Validator>>>> =
            const { RefCell::new(BTreeMap::new()) };
    }
    KEPT.with_borrow_mut(|kept| {
        kept.entry(command.to_owned())
            .or_insert_with(|| validator(command).map(Rc::new))
            .clone()
    })
}

/// What the schema of the command that printed *document* refuses in it.
pub fn refusals(document: &Value) -> Vec<String> {
    let command = document["command"].as_str().unwrap_or_default();
    let Some(validator) = kept_validator(command) else {
        return vec![format!("`{command}` publishes no output schema")];
    };
    validator
        .iter_errors(document)
        .map(|error| format!("{}: {error:?}", error.instance_path()))
        .collect()
}

/// What a run printed, once its command's schema accepted it when it is the
/// document of `--json`.
pub fn checked_stdout(out: String) -> String {
    if let Ok(document) = serde_json::from_str::<Value>(&out)
        && document.get("command").is_some()
    {
        let refused = refusals(&document);
        assert!(refused.is_empty(), "{refused:#?}\n{out}");
    }
    out
}

/// *report*, once the schema of its command accepted the document `--json`
/// prints for it. The envelope is a stand-in: these tests call the command
/// itself, below what writes it.
pub fn checked(report: Report) -> Report {
    let outcome = &report.outcome;
    let mut document = value(&Json::Object(outcome.data.clone()));
    // `exclusions hygiene` calls a run that could not judge `error`.
    let error = outcome.status == Status::Other("error".to_owned());
    let failed = error || outcome.status == Status::Failed;
    let failure = outcome.failure.as_ref();
    let stand_in = serde_json::json!({
        "ok": !failed,
        "status": if error { "error" } else if failed { "failed" } else { "completed" },
        "message": outcome.message, "schema_version": 1, "command": outcome.command,
        "duration_ms": 0, "exit_code": i32::from(failure.is_some()), "next_actions": [],
        "summary": value(&Json::Object(outcome.summary.clone())),
        "failure": failure.map(|failure| value(&failure.to_json())),
    });
    let members = document.as_object_mut().unwrap();
    for (key, stand_in) in stand_in.as_object().unwrap() {
        members
            .entry(key.clone())
            .or_insert_with(|| stand_in.clone());
    }
    if let Some(failure) = failure.filter(|_| failed) {
        members
            .entry("error")
            .or_insert_with(|| failure.message.clone().into());
    }
    let refused = refusals(&document);
    assert!(refused.is_empty(), "{refused:#?}\n{document:#}");
    report
}
