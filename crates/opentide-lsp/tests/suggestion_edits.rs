//! Every suggestion a query language gives, applied as the editor applies it
//! (#4681): the quick fix of the finding, and `source.fixAll.opentide`, are
//! asked of the server one message at a time, their edits are made, and the
//! result is analysed again. An edit must change the text, add no error, and
//! leave one finding of its code fewer. A suggestion that is a next step in
//! words offers no edit.
//!
//! The census at the end fails when a query language's code that suggests has
//! no case here: add one, or list it in `EXEMPT` with why.

#![expect(
    clippy::expect_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

use opentide_lsp::MessageSession;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// What the server does with the suggestion of a case's finding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Offer {
    /// A quick fix, whose edit is checked.
    Edit,
    /// The suggestion is words, shown with the finding: no quick fix.
    Words,
}

/// One query (or, `tide`, one `configurations` block of a rule) and the code
/// of the finding whose suggestion is applied.
struct Case {
    language: &'static str,
    code: &'static str,
    text: &'static str,
    offer: Offer,
    /// The text the quick fix gives, or how it ends for a rule's block, where the
    /// engine alone cannot tell a right edit from one that changes the match.
    fixed: Option<&'static str>,
}

/// [`edit`] whose result is `fixed`, exactly.
const fn exact(
    language: &'static str,
    code: &'static str,
    text: &'static str,
    fixed: &'static str,
) -> Case {
    Case {
        language,
        code,
        text,
        offer: Offer::Edit,
        fixed: Some(fixed),
    }
}

const fn edit(language: &'static str, code: &'static str, text: &'static str) -> Case {
    Case {
        language,
        code,
        text,
        offer: Offer::Edit,
        fixed: None,
    }
}

const fn words(language: &'static str, code: &'static str, text: &'static str) -> Case {
    Case {
        language,
        code,
        text,
        offer: Offer::Words,
        fixed: None,
    }
}

include!("suggestion_edits/cases.rs");

struct Server {
    session: MessageSession,
    id: u64,
    version: u64,
}

impl Server {
    fn start() -> Self {
        let mut server = Self {
            session: MessageSession::new(),
            id: 0,
            version: 0,
        };
        server.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": null,
                "capabilities": { "textDocument": { "codeAction": {
                    "codeActionLiteralSupport": { "codeActionKind": { "valueSet": ["quickfix"] } },
                } } },
            }),
        );
        server.send(json!({ "method": "initialized", "params": {} }));
        server
    }

    fn send(&mut self, mut message: Value) -> Vec<Value> {
        message["jsonrpc"] = json!("2.0");
        self.session
            .handle(&message.to_string())
            .iter()
            .map(|text| serde_json::from_str(text).expect("each reply is one JSON message"))
            .collect()
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.id += 1;
        let id = self.id;
        self.send(json!({ "id": id, "method": method, "params": params }))
            .into_iter()
            .find(|m| m["id"] == id && m.get("method").is_none())
            .expect("a response")["result"]
            .take()
    }

    /// The diagnostics published for `text` as the document `uri`.
    fn diagnose(&mut self, uri: &str, language: &str, text: &str) -> Vec<Value> {
        self.send(json!({
            "method": "textDocument/didClose",
            "params": { "textDocument": { "uri": uri } },
        }));
        self.version += 1;
        let replies = self.send(json!({
            "method": "textDocument/didOpen",
            "params": { "textDocument": {
                "uri": uri, "languageId": language, "version": self.version, "text": text,
            } },
        }));
        replies
            .iter()
            .rev()
            .find(|m| m["method"] == "textDocument/publishDiagnostics")
            .expect("didOpen publishes diagnostics")["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .clone()
    }

    fn actions(&mut self, uri: &str, only: &str, diagnostics: &[Value]) -> Vec<Value> {
        self.request(
            "textDocument/codeAction",
            json!({
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 1000, "character": 0 },
                },
                "context": { "diagnostics": diagnostics, "only": [only] },
            }),
        )
        .as_array()
        .cloned()
        .unwrap_or_default()
    }
}

/// `action`'s edits of `uri` made to `text`.
fn apply(text: &str, uri: &str, action: &Value) -> String {
    let offset = |position: &Value| {
        let line = position["line"].as_u64().expect("line");
        let mut units = position["character"].as_u64().expect("character");
        let start: usize = text
            .split_inclusive('\n')
            .take(usize::try_from(line).expect("a line number"))
            .map(str::len)
            .sum();
        let mut at = start;
        for c in text
            .chars()
            .skip(text.get(..start).expect("a line").chars().count())
        {
            if units == 0 || c == '\n' {
                break;
            }
            units -= c.len_utf16() as u64;
            at += c.len_utf8();
        }
        at
    };
    let mut edits: Vec<(usize, usize, &str)> = action["edit"]["changes"][uri]
        .as_array()
        .expect("edits of the document")
        .iter()
        .map(|e| {
            (
                offset(&e["range"]["start"]),
                offset(&e["range"]["end"]),
                e["newText"].as_str().expect("newText"),
            )
        })
        .collect();
    edits.sort_unstable();
    let mut out = text.to_owned();
    for (start, end, new) in edits.into_iter().rev() {
        out.replace_range(start..end, new);
    }
    out
}

fn errors(diagnostics: &[Value]) -> BTreeMap<&str, usize> {
    let mut out = BTreeMap::new();
    for d in diagnostics.iter().filter(|d| d["severity"] == 1) {
        *out.entry(d["code"].as_str().unwrap_or_default())
            .or_default() += 1;
    }
    out
}

fn count(diagnostics: &[Value], code: &str) -> usize {
    diagnostics.iter().filter(|d| d["code"] == code).count()
}

/// The errors `after` has more of than `before`.
fn new_errors(before: &[Value], after: &[Value]) -> Vec<String> {
    let before = errors(before);
    errors(after)
        .into_iter()
        .filter(|(code, n)| before.get(code).copied().unwrap_or(0) < *n)
        .map(|(code, _)| code.to_owned())
        .collect()
}

const RULE_HEAD: &str = "name: Suggestions\ndescription: A rule with one platform block.\nmetadata:\n  uuid: 00000000-0000-4000-8003-0000000005a9\n  schema: rule::1.1\n  created: 2026-01-01\n  modified: 2026-01-01\n  version: 1\n  tlp: clear\nconfigurations:\n";

fn document(case: &Case) -> (String, &'static str, String) {
    if case.language == "tide" {
        (
            "file:///w/objects/rules/suggestions.yaml".to_owned(),
            "yaml",
            format!("{RULE_HEAD}{}", case.text),
        )
    } else {
        (
            format!("file:///w/query.{}", case.language),
            case.language,
            case.text.to_owned(),
        )
    }
}

/// What is wrong with one case, a line each; and every `(code)` that carried
/// a suggestion goes into `suggested`.
fn check(server: &mut Server, case: &Case, suggested: &mut BTreeSet<String>) -> String {
    let mut wrong = String::new();
    let (uri, language, text) = document(case);
    let before = server.diagnose(&uri, language, &text);
    suggested.extend(
        before
            .iter()
            .filter(|d| d["data"]["suggestion"].is_string())
            .filter_map(|d| d["code"].as_str().map(str::to_owned)),
    );
    let found: Vec<Value> = before
        .iter()
        .filter(|d| d["code"] == case.code && d["data"]["suggestion"].is_string())
        .cloned()
        .collect();
    let name = format!("{} {} {:?}", case.language, case.code, case.text);
    let Some(finding) = found.first() else {
        if case.offer == Offer::Edit || count(&before, case.code) == 0 {
            let _ = writeln!(wrong, "{name}: no suggestion; found {before:?}");
        }
        return wrong;
    };
    let fix_all = server.actions(&uri, "source.fixAll.opentide", &[]);
    let quickfix = server.actions(&uri, "quickfix", std::slice::from_ref(finding));
    let quickfix: Vec<&Value> = quickfix
        .iter()
        .filter(|a| a["isPreferred"] == true)
        .collect();
    match (case.offer, quickfix.first()) {
        (Offer::Words, Some(action)) => {
            let _ = writeln!(
                wrong,
                "{name}: words offered as an edit: {:?}",
                apply(&text, &uri, action)
            );
        }
        (Offer::Edit, None) => {
            let _ = writeln!(wrong, "{name}: no quick fix");
        }
        (Offer::Edit, Some(action)) => {
            let fixed = apply(&text, &uri, action);
            let after = server.diagnose(&uri, language, &fixed);
            let new = new_errors(&before, &after);
            if fixed == text
                || case.fixed.is_some_and(|exact| !fixed.ends_with(exact))
                || !new.is_empty()
                || count(&after, case.code) >= count(&before, case.code)
            {
                let _ = writeln!(
                    wrong,
                    "{name}: quick fix gives {fixed:?} (new errors {new:?}, {} {} then {})",
                    case.code,
                    count(&before, case.code),
                    count(&after, case.code)
                );
            }
        }
        (Offer::Words, None) => {}
    }
    if let Some(action) = fix_all.first() {
        let fixed = apply(&text, &uri, action);
        let after = server.diagnose(&uri, language, &fixed);
        let new = new_errors(&before, &after);
        if fixed == text || !new.is_empty() {
            let _ = writeln!(
                wrong,
                "{name}: fix all gives {fixed:?} (new errors {new:?})"
            );
        }
    }
    wrong
}

#[test]
fn every_suggestion_applies() {
    let mut server = Server::start();
    let mut suggested = BTreeSet::new();
    let wrong: String = CASES
        .iter()
        .map(|case| check(&mut server, case, &mut suggested))
        .collect();
    assert!(wrong.is_empty(), "\n{wrong}");

    let covered: BTreeSet<&str> = CASES.iter().map(|c| c.code).collect();
    let exempt: BTreeSet<&str> = EXEMPT.iter().map(|(code, _)| *code).collect();
    let missing: Vec<&str> = opentide_core::codes::ALL
        .iter()
        .copied()
        .filter(|code| opentide_core::codes::suggestion_kind(code).is_some())
        .chain(suggested.iter().map(String::as_str))
        .filter(|code| !covered.contains(code) && !exempt.contains(code))
        .collect();
    assert!(
        missing.is_empty(),
        "codes that suggest and have no case: {missing:?}"
    );
    let stale: Vec<&&str> = exempt.intersection(&covered).collect();
    assert!(stale.is_empty(), "exempt and covered: {stale:?}");
}
