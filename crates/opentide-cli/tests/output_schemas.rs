//! Every `--json` document the snapshots hold, against the output schema
//! `opentide --json commands` publishes for its command (#4639): 21 of them
//! were refused, and four commands published none.

#![expect(
    clippy::unwrap_used,
    reason = "a test: a snapshot or a schema that does not read is a failure"
)]

#[path = "common/output_schema.rs"]
mod output_schema;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use serde_json::Value;

/// The snapshots of the runs in json mode.
fn snapshots() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cli_snapshots");
    let mut files: Vec<PathBuf> = std::fs::read_dir(root)
        .unwrap()
        .map(|folder| folder.unwrap().path())
        .filter(|path| path.is_dir())
        .flat_map(|folder| std::fs::read_dir(folder).unwrap())
        .map(|file| file.unwrap().path())
        .filter(|path| {
            let name = path.file_name().unwrap().to_string_lossy();
            name.starts_with("json__") && name.ends_with(".snap")
        })
        .collect();
    files.sort();
    files
}

/// The documents a snapshot's standard output holds: one, or one a line
/// (`--progress json`). None for a run that printed no JSON (`--help`) and
/// for a large document, which the snapshot holds as its counts.
fn documents(snapshot: &str) -> Vec<Value> {
    let Some((_, after)) = snapshot.split_once("━━━ stdout · json") else {
        return Vec::new();
    };
    let (_, body) = after.split_once('\n').unwrap();
    let body = body.split("\n━━━").next().unwrap();
    if !body.trim_start().starts_with('{') {
        return Vec::new();
    }
    serde_json::Deserializer::from_str(body)
        .into_iter::<Value>()
        .map(Result::unwrap)
        .collect()
}

#[test]
fn every_recorded_document_is_one_its_command_publishes() {
    let mut refused = Vec::new();
    let mut commands = BTreeSet::new();
    for file in snapshots() {
        for document in documents(&std::fs::read_to_string(&file).unwrap()) {
            // An error before any command is known (`opentide valdiate`)
            // names none, so it has no schema.
            let command = document["command"].as_str().unwrap_or_default();
            if command.is_empty() {
                assert_eq!(document["ok"], false, "{}", file.display());
                continue;
            }
            commands.insert(command.to_owned());
            for why in output_schema::refusals(&document) {
                refused.push(format!("{}: {why}", file.display()));
            }
        }
    }
    assert!(refused.is_empty(), "{}", refused.join("\n"));
    // The walk found the documents: every command below ran.
    for command in ["backtest", "deploy", "drift", "drift fix", "validate"] {
        assert!(commands.contains(command), "{command}: {commands:?}");
    }
}

/// The three commands that speak JSON-RPC print no document of their own.
#[test]
fn every_other_command_publishes_a_schema() {
    let snapshot = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/cli_snapshots/commands/json__none__default.snap");
    let document = documents(&std::fs::read_to_string(snapshot).unwrap()).remove(0);
    let without: Vec<&str> = document["commands"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|command| command["output_schema"].is_null())
        .map(|command| command["path"].as_str().unwrap())
        .collect();
    assert_eq!(without, ["mcp start", "lsp start", "serve"]);
}

#[test]
fn a_document_with_a_key_of_another_type_is_refused() {
    let mut document = serde_json::json!({
        "ok": false, "status": "failed", "message": "no", "error": "no",
        "schema_version": 1, "command": "drift", "duration_ms": 0, "exit_code": 2,
        "summary": {}, "next_actions": [],
        "failure": {"code": "usage_error", "message": "no", "argument": null,
                    "suggestion": null, "crash_log": null},
    });
    assert_eq!(output_schema::refusals(&document), Vec::<String>::new());
    document["error"] = 1.into();
    assert_ne!(output_schema::refusals(&document), Vec::<String>::new());
}
