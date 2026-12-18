//! `mcp`: the MCP server's `Server::{call, read}` (UC-3.7, #829) over the
//! corpus workspace, for all 11 tools and every resource and template.
//!
//! Errors are data: a call answers a result (`isError` says whether it
//! failed), a read an answer, and neither is the JSON-RPC internal error
//! (`-32603`). A call that would reach a tenant (`validate_query` and
//! `run_query` with `live`, `deploy_rule` without `dry_run`) gets no
//! credentials and ends in a typed error, never in a success. The server's
//! line reader (`mcp/line.rs`) is private and is for WASI, so it stays out.

use arbitrary::Unstructured;
use opentide_cli::mcp::{Answer, Server, TOOLS};
use serde_json::{Map, Value, json};

use crate::input::rest;

/// The most operations an input holds.
const MAX_OPERATIONS: usize = 6;

/// The argument names of the tools, and one nobody reads.
const KEYS: &[&str] = &[
    "query",
    "type",
    "platform",
    "status",
    "technique",
    "actor",
    "uuid",
    "depth",
    "tactic",
    "detail",
    "file",
    "object_type",
    "queries",
    "code",
    "language",
    "stack",
    "position",
    "live",
    "tenant",
    "rule",
    "since",
    "limit",
    "index",
    "dry_run",
    "unknown",
];

/// What a string argument or a URI's variable is: the corpus' objects, the
/// platforms, query text, and what breaks a reader.
const STRINGS: &[&str] = &[
    "00000000-0000-4000-8003-000000000001",
    "00000000-0000-4000-8003-000000000002",
    "00000000-0000-4000-8003-000000000004",
    "00000000-0000-4000-8003-000000000006",
    "00000000-0000-4000-8003-000000000008",
    "00000000-0000-4000-8003-000000000009",
    "00000000-0000-4000-8001-000000000001",
    "00000000-0000-4000-8002-000000000001",
    "00000000-0000-4000-8099-000000000001",
    "00000000-0000-4000-8003-ffffffffffff",
    "not-a-uuid",
    "sentinel",
    "microsoft_defender",
    "splunk",
    "sentinel_one",
    "crowdstrike",
    "harfanglab",
    "carbon_black_cloud",
    "elastic",
    "sysdig",
    "bitdefender",
    "graylog",
    "exabeam",
    "google_secops",
    "datadog",
    "nope",
    "rule",
    "threat",
    "objective",
    "T1059",
    "T1059.001",
    "credential-access",
    "SecurityEvent | where EventID == 4688 | take 1",
    "index=main | stats count by host",
    "process where process.name == \"cmd.exe\"",
    "FROM logs | LIMIT 1",
    "((((",
    "",
    " ",
    "summary",
    "full",
    "kql",
    "spl",
    "search",
    "att&ck",
    "tactics",
    "a/b",
    "..",
    "../../etc/passwd",
    "/etc/passwd",
    "objects/rules/rule-0001-sentinel-kql.yaml",
    "100%",
    "%00",
    "%zz",
    "é😀",
    "7d",
    "2026-01-01T00:00:00Z",
    "validate_rule",
    "tide_yaml_error",
    "rule_unknown_field",
];

pub(super) fn string(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    // One in eight is text of the input's own.
    if u.ratio(1, 8)? {
        let len = u.int_in_range(0..=40)?;
        let bytes = u.bytes(len)?;
        return Ok(String::from_utf8_lossy(bytes).into_owned());
    }
    Ok((*u.choose(STRINGS)?).to_owned())
}

pub(super) fn value(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<Value> {
    let top = if depth == 0 { 7 } else { 5 };
    Ok(match u.int_in_range(0..=top)? {
        0..=2 => Value::String(string(u)?),
        3 => json!(*u.choose(&[-1_i64, 0, 1, 2, 5, 100, 1 << 40, i64::MAX])?),
        4 => Value::Bool(u.arbitrary()?),
        5 => Value::Null,
        6 => Value::Array({
            let len = u.int_in_range(0..=3)?;
            (0..len)
                .map(|_| value(u, depth + 1))
                .collect::<arbitrary::Result<_>>()?
        }),
        _ => Value::Object(arguments(u, depth + 1)?),
    })
}

pub(super) fn arguments(
    u: &mut Unstructured<'_>,
    depth: u32,
) -> arbitrary::Result<Map<String, Value>> {
    let mut map = Map::new();
    for _ in 0..u.int_in_range(0..=4)? {
        let key = (*u.choose(KEYS)?).to_owned();
        map.insert(key, value(u, depth)?);
    }
    Ok(map)
}

/// A resource URI: a fixed one, a template with a variable, or text.
pub(super) fn uri(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    const FIXED: &[&str] = &[
        "opentide://index",
        "opentide://rules",
        "opentide://threats",
        "opentide://objectives",
        "opentide://vocabularies",
        "opentide://platforms",
    ];
    const PREFIXES: &[&str] = &[
        "opentide://rules/",
        "opentide://threats/",
        "opentide://objectives/",
        "opentide://schemas/",
        "opentide://templates/",
        "opentide://vocabularies/",
        "opentide://",
        "",
    ];
    Ok(match u.int_in_range(0..=2)? {
        0 => (*u.choose(FIXED)?).to_owned(),
        1 => format!("{}{}", u.choose(PREFIXES)?, string(u)?),
        _ => string(u)?,
    })
}

/// The target: one byte (odd: the rest is a script of lines, `call <tool>
/// <JSON arguments>` and `read <uri>`; even: up to six calls and reads drawn
/// from the rest), run on a copy of the corpus workspace.
pub fn target(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let mode = u.arbitrary::<u8>()?;
    // A credential in a variable named like a secret: no answer may hold it.
    let mut credential = "mcp-planted-S3cretT0ken".to_owned();
    let mut operations: Vec<Operation> = Vec::new();
    if mode & 1 == 1 {
        let script = String::from_utf8_lossy(rest(u)).into_owned();
        for line in script.lines().take(MAX_OPERATIONS) {
            if let Some(operation) = parse_line(line) {
                operations.push(operation);
            }
        }
    } else {
        credential = super::redact::secret(u)?;
        for _ in 0..u.int_in_range(1..=MAX_OPERATIONS)? {
            if u.ratio(3, 4)? {
                let name = if u.ratio(1, 16)? {
                    string(u)?
                } else {
                    (*u.choose(TOOLS)?).to_owned()
                };
                operations.push(Operation::Call(name, arguments(u, 0)?));
            } else {
                operations.push(Operation::Read(uri(u)?));
            }
        }
    }
    exercise(&operations, &credential);
    Ok(())
}

/// One call or read.
#[derive(Debug)]
pub enum Operation {
    /// `tools/call`.
    Call(String, Map<String, Value>),
    /// `resources/read`.
    Read(String),
}

/// `call <tool> <JSON object>` or `read <uri>`; anything else is no operation.
pub fn parse_line(line: &str) -> Option<Operation> {
    if let Some(rest) = line.strip_prefix("call ") {
        let (name, json) = rest.split_once(' ').unwrap_or((rest, "{}"));
        let arguments = match serde_json::from_str::<Value>(json) {
            Ok(Value::Object(map)) => map,
            _ => Map::new(),
        };
        return Some(Operation::Call(name.to_owned(), arguments));
    }
    line.strip_prefix("read ")
        .map(|uri| Operation::Read(uri.to_owned()))
}

/// Runs `operations` on a server over a copy of the corpus workspace, and
/// checks each answer.
pub fn exercise(operations: &[Operation], credential: &str) -> usize {
    let Some((_scratch, server)) = corpus_server(credential) else {
        return 0;
    };
    for operation in operations {
        match operation {
            Operation::Call(name, arguments) => {
                let answer = server.call(name, arguments);
                check_call(name, arguments, &answer);
                no_credential(credential, &answer);
            }
            Operation::Read(uri) => {
                let answer = server.read(uri);
                check_read(uri, credential, &answer);
                no_credential(credential, &answer);
            }
        }
    }
    operations.len()
}

/// A server over a copy of the corpus workspace (kept by the returned folder),
/// given `credential` in a variable named like a secret. `None` when there is
/// no scratch folder to make it in.
pub fn corpus_server(credential: &str) -> Option<(tempfile::TempDir, Server)> {
    let scratch = tempfile::tempdir().ok()?;
    let ws = scratch.path().join("ws");
    super::copy_workspace(&ws);
    let shown = ws.to_string_lossy().into_owned();
    let env = opentide_cli::env::Env::from_pairs([
        ("OPENTIDE_REPO_ROOT", shown.clone()),
        ("OPENTIDE_TIDE_WORKSPACE", shown),
        ("OPENTIDE_API_TOKEN", credential.to_owned()),
    ]);
    let server = Server::new(env, Some(ws), None, "1.0.0", None);
    Some((scratch, server))
}

/// The credential the server was given is in no answer.
fn no_credential(credential: &str, answer: &Answer) {
    let (Answer::Result(value) | Answer::Error(value)) = answer;
    crate::oracles::no_secret(&[credential], &value.to_string());
}

/// An error is never the JSON-RPC internal one.
fn not_internal(what: &str, answer: &Answer) {
    if let Answer::Error(error) = answer {
        assert_ne!(error["code"], -32603, "{what}: an internal error: {error}");
        assert!(error["code"].is_i64(), "{what}: no code: {error}");
        assert!(error["message"].is_string(), "{what}: no message: {error}");
    }
}

fn check_call(name: &str, arguments: &Map<String, Value>, answer: &Answer) {
    let what = format!("call {name} {}", Value::Object(arguments.clone()));
    not_internal(&what, answer);
    let Answer::Result(result) = answer else {
        panic!("{what}: a call answers a result, errors are data: {answer:?}");
    };
    assert!(result["isError"].is_boolean(), "{what}: {result}");
    let content = result["content"].as_array();
    // A list answers its items in `structuredContent`: `content` may be empty.
    assert!(content.is_some(), "{what}: {result}");
    for part in content.into_iter().flatten() {
        assert_eq!(part["type"], "text", "{what}: {result}");
        assert!(part["text"].is_string(), "{what}: {result}");
    }
    // Every answer is a JSON-RPC response.
    let response = json!({"jsonrpc": "2.0", "id": 1, "result": result});
    assert!(serde_json::to_string(&response).is_ok(), "{what}");
    reaches_no_tenant(&what, name, arguments, result);
}

/// A call that asks for a tenant gets no credentials: it fails, in a typed
/// way, and does not deploy or query.
fn reaches_no_tenant(what: &str, name: &str, arguments: &Map<String, Value>, result: &Value) {
    let live = arguments.get("live") == Some(&Value::Bool(true));
    let real_deploy = arguments.get("dry_run") == Some(&Value::Bool(false));
    let asks = match name {
        "validate_query" | "run_query" => live,
        "deploy_rule" => real_deploy,
        _ => false,
    };
    if !asks || result["isError"] == true {
        return;
    }
    // Not an error: it must be an answer that did not reach the tenant, of
    // a typed shape (a platform without the check says `supported: false`;
    // a dry run says so), and never a deploy or a query result.
    let payload = result.get("structuredContent").unwrap_or(result);
    let typed = payload["supported"] == false
        || payload["dry_run"] == true
        || payload["error"].is_string()
        || payload["error"].is_object();
    assert!(
        typed,
        "{what}: reached a tenant without credentials, or answered untyped: {result}"
    );
    assert_ne!(
        payload["deployed"], true,
        "{what}: deployed without credentials: {result}"
    );
}

/// A read answers one item, of the URI read, or an error that is not the
/// internal one. A URI that holds the planted `credential` is answered with
/// it masked (#3707): its item's `uri` holds, in order, each piece of the URI
/// that no occurrence of the credential covers (#3901), and
/// [`no_credential`] holds that the credential is gone.
fn check_read(uri: &str, credential: &str, answer: &Answer) {
    let what = format!("read {uri}");
    not_internal(&what, answer);
    if let Answer::Result(result) = answer {
        let contents = result["contents"].as_array();
        assert!(contents.is_some_and(|c| c.len() == 1), "{what}: {result}");
        for item in contents.into_iter().flatten() {
            if uri.contains(credential) {
                let shown = item["uri"].as_str().unwrap_or_default();
                assert!(
                    keeps_in_order(shown, &uncovered(uri, credential)),
                    "{what}: the item's uri is not the one read, masked: {result}"
                );
            } else {
                assert_eq!(item["uri"], uri, "{what}: {result}");
            }
            let text = item["text"].as_str();
            assert!(text.is_some(), "{what}: {result}");
            if item["mimeType"] == "application/json" {
                assert!(
                    serde_json::from_str::<Value>(text.unwrap_or_default()).is_ok(),
                    "{what}: not JSON: {result}"
                );
            }
        }
    }
}

/// The pieces of `text` that no occurrence of `credential` covers, in
/// order, none empty: what masking the credential keeps. Occurrences that
/// overlap or touch (`ffffffff` twice in `ffffffffffff`) are one run, which
/// the mask writes as one `***`.
fn uncovered<'a>(text: &'a str, credential: &str) -> Vec<&'a str> {
    let mut pieces = Vec::new();
    // Where the last run of occurrences ends, and where the next search starts.
    let (mut covered_to, mut search) = (0, 0);
    while let Some(at) = text.get(search..).and_then(|rest| rest.find(credential)) {
        let start = search + at;
        if start > covered_to {
            pieces.extend(text.get(covered_to..start));
        }
        covered_to = covered_to.max(start + credential.len());
        // The next occurrence may start inside this one: one character on.
        search = start
            + text
                .get(start..)
                .and_then(|rest| rest.chars().next())
                .map_or(1, char::len_utf8);
    }
    pieces.extend(text.get(covered_to..).filter(|rest| !rest.is_empty()));
    pieces
}

/// Whether `shown` holds each of `pieces`, one after another.
fn keeps_in_order(shown: &str, pieces: &[&str]) -> bool {
    let mut rest = shown;
    for piece in pieces {
        let Some(at) = rest.find(piece) else {
            return false;
        };
        rest = rest.get(at + piece.len()..).unwrap_or_default();
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..400)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    #[test]
    fn a_uri_is_a_fixed_one_a_template_with_a_variable_or_text() {
        let (mut fixed, mut template, mut schema) = (false, false, false);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            let Ok(text) = uri(&mut u) else { continue };
            fixed |= text == "opentide://index" || text == "opentide://platforms";
            template |= text.starts_with("opentide://rules/") && text.len() > 17;
            schema |= text.starts_with("opentide://schemas/");
        }
        assert!(fixed && template && schema, "{fixed} {template} {schema}");
    }

    #[test]
    fn a_value_is_a_string_a_number_a_boolean_null_an_array_or_an_object() {
        let mut kinds = std::collections::BTreeSet::new();
        let mut numbers = std::collections::BTreeSet::new();
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            let Ok(drawn) = value(&mut u, 0) else {
                continue;
            };
            let kind = match &drawn {
                Value::String(_) => "string",
                Value::Number(n) => {
                    numbers.insert(n.to_string());
                    "number"
                }
                Value::Bool(_) => "bool",
                Value::Null => "null",
                Value::Array(_) => "array",
                Value::Object(_) => "object",
            };
            kinds.insert(kind);
        }
        assert_eq!(
            kinds.into_iter().collect::<Vec<_>>(),
            ["array", "bool", "null", "number", "object", "string"]
        );
        for number in [
            "-1",
            "0",
            "1",
            "2",
            "5",
            "100",
            "1099511627776",
            "9223372036854775807",
        ] {
            assert!(
                numbers.contains(number),
                "{number} never drawn: {numbers:?}"
            );
        }
    }

    #[test]
    fn a_script_line_is_a_call_a_read_or_nothing() {
        let Some(Operation::Call(name, arguments)) = parse_line("call list_rules {\"limit\": 2}")
        else {
            panic!("not a call");
        };
        assert_eq!(name, "list_rules");
        assert_eq!(arguments["limit"], 2);
        let Some(Operation::Call(name, arguments)) = parse_line("call list_rules") else {
            panic!("not a call");
        };
        assert_eq!((name.as_str(), arguments.len()), ("list_rules", 0));
        let Some(Operation::Call(_, arguments)) = parse_line("call x [1]") else {
            panic!("not a call");
        };
        assert!(arguments.is_empty());
        let Some(Operation::Read(uri)) = parse_line("read opentide://index") else {
            panic!("not a read");
        };
        assert_eq!(uri, "opentide://index");
        assert!(parse_line("write x").is_none());
        assert!(parse_line("").is_none());
    }

    fn fails(check: impl FnOnce() + std::panic::UnwindSafe) -> bool {
        std::panic::catch_unwind(check).is_err()
    }

    #[test]
    fn an_answer_is_held_to_what_an_answer_is() {
        let ok =
            Answer::Result(json!({"isError": false, "content": [{"type": "text", "text": "x"}]}));
        check_call("list_rules", &Map::new(), &ok);
        // An error is data, never a JSON-RPC error; none is internal.
        let error = Answer::Error(json!({"code": -32602, "message": "bad"}));
        assert!(fails(|| check_call("x", &Map::new(), &error)));
        let internal = Answer::Error(json!({"code": -32603, "message": "bad"}));
        assert!(fails(|| not_internal("x", &internal)));
        not_internal("x", &error);
        assert!(fails(|| not_internal(
            "x",
            &Answer::Error(json!({"message": "m"}))
        )));
        assert!(fails(|| not_internal(
            "x",
            &Answer::Error(json!({"code": 1}))
        )));
        for bad in [
            json!({"content": []}),
            json!({"isError": false}),
            json!({"isError": false, "content": [{"type": "image", "text": "x"}]}),
            json!({"isError": false, "content": [{"type": "text"}]}),
        ] {
            assert!(fails(|| check_call("x", &Map::new(), &Answer::Result(bad))));
        }
        check_call(
            "x",
            &Map::new(),
            &Answer::Result(json!({"isError": false, "content": []})),
        );
    }

    #[test]
    fn a_call_for_a_tenant_without_credentials_must_fail_or_say_why() {
        let live = json!({"live": true})
            .as_object()
            .cloned()
            .unwrap_or_default();
        let real = json!({"dry_run": false})
            .as_object()
            .cloned()
            .unwrap_or_default();
        let reaches = |name: &str, arguments: &Map<String, Value>, result: Value| {
            let (name, arguments) = (name.to_owned(), arguments.clone());
            fails(move || reaches_no_tenant("w", &name, &arguments, &result))
        };
        // Untyped success: reached a tenant.
        assert!(reaches("validate_query", &live, json!({"isError": false})));
        assert!(reaches("run_query", &live, json!({"isError": false})));
        assert!(reaches("deploy_rule", &real, json!({"isError": false})));
        // An error, or a typed answer, is the way it ends.
        assert!(!reaches("validate_query", &live, json!({"isError": true})));
        assert!(!reaches(
            "validate_query",
            &live,
            json!({"structuredContent": {"supported": false}})
        ));
        assert!(!reaches(
            "deploy_rule",
            &real,
            json!({"structuredContent": {"dry_run": true}})
        ));
        assert!(!reaches(
            "run_query",
            &live,
            json!({"structuredContent": {"error": "no"}})
        ));
        assert!(!reaches(
            "run_query",
            &live,
            json!({"structuredContent": {"error": {"c": 1}}})
        ));
        // Deployed, typed or not.
        assert!(reaches(
            "deploy_rule",
            &real,
            json!({"structuredContent": {"dry_run": true, "deployed": true}})
        ));
        // A call that does not ask for a tenant is not held to it.
        assert!(!reaches("list_rules", &live, json!({"isError": false})));
        assert!(!reaches(
            "validate_query",
            &Map::new(),
            json!({"isError": false})
        ));
        assert!(!reaches("deploy_rule", &live, json!({"isError": false})));
        assert!(!reaches("run_query", &real, json!({"isError": false})));
    }

    /// The credential of the reads' checks.
    const PLANTED: &str = "planted-credential-4";

    #[test]
    fn a_read_answers_one_item_of_its_own_uri_and_json_is_json() {
        let item = |uri: &str, mime: &str, text: Value| {
            Answer::Result(json!({"contents": [{"uri": uri, "mimeType": mime, "text": text}]}))
        };
        check_read(
            "u",
            PLANTED,
            &item("u", "application/json", json!("{\"a\":1}")),
        );
        check_read("u", PLANTED, &item("u", "text/plain", json!("not json")));
        check_read(
            "u",
            PLANTED,
            &Answer::Error(json!({"code": -32002, "message": "no"})),
        );
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &item("v", "text/plain", json!("x"))
        )));
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &item("u", "text/plain", json!(1))
        )));
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &item("u", "application/json", json!("{"))
        )));
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &Answer::Result(json!({"contents": []}))
        )));
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &Answer::Result(json!({"contents": [
                {"uri": "u", "mimeType": "text/plain", "text": "a"},
                {"uri": "u", "mimeType": "text/plain", "text": "b"}
            ]}))
        )));
        assert!(fails(|| check_read(
            "u",
            PLANTED,
            &Answer::Error(json!({"code": -32603, "message": "m"}))
        )));
        // A URI that holds the credential is answered masked (#3707): its
        // item's `uri` is not the one read, and `no_credential` holds it.
        let holding = format!("opentide://rules/{PLANTED}");
        check_read(
            &holding,
            PLANTED,
            &item("opentide://rules/***", "text/plain", json!("x")),
        );
        // Only then: another credential, and the item must name the URI.
        let other = holding.clone();
        assert!(fails(move || check_read(
            &other,
            "another-credential-5",
            &item("opentide://rules/***", "text/plain", json!("x"))
        )));
        // Masked, the item still names the rest of the URI, in order (#3901).
        let around = format!("opentide://rules/{PLANTED}/tail");
        check_read(
            &around,
            PLANTED,
            &item("opentide://rules/***/tail", "text/plain", json!("x")),
        );
        for shown in [
            "opentide://other/***",
            "opentide://rules/***",
            "/tail***opentide://rules/",
        ] {
            let around = around.clone();
            assert!(
                fails(move || check_read(&around, PLANTED, &item(shown, "text/plain", json!("x")))),
                "{shown}"
            );
        }
        // Occurrences that overlap are masked as one.
        check_read(
            "opentide://objectives/00000000-0000-4000-8003-ffffffffffff",
            "ffffffff",
            &item(
                "opentide://objectives/00000000-0000-4000-8003-***",
                "text/plain",
                json!("x"),
            ),
        );
    }

    #[test]
    fn what_masking_keeps_is_the_text_no_occurrence_covers() {
        assert_eq!(uncovered("a-PLANTED-b", "PLANTED"), ["a-", "-b"]);
        assert_eq!(uncovered("PLANTED", "PLANTED"), Vec::<&str>::new());
        assert_eq!(uncovered("x-ffffffffffff", "ffffffff"), ["x-"]);
        assert_eq!(uncovered("ffffffffffff-y", "ffffffff"), ["-y"]);
        // Touching occurrences are one run; one in two pieces is two.
        assert_eq!(uncovered("ababXab", "ab"), ["X"]);
        assert_eq!(uncovered("aééb", "é"), ["a", "b"]);
        assert_eq!(uncovered("éabé-ab-ü", "ab"), ["é", "é-", "-ü"]);
        assert_eq!(uncovered("none here", "PLANTED"), ["none here"]);
        assert!(keeps_in_order("a-***-b", &["a-", "-b"]));
        assert!(keeps_in_order("anything", &[]));
        assert!(!keeps_in_order("-b***a-", &["a-", "-b"]));
        // One piece is not found twice in one place.
        assert!(!keeps_in_order("ab", &["ab", "ab"]));
        assert!(keeps_in_order("ab-ab", &["ab", "ab"]));
    }

    #[test]
    fn a_planted_credential_in_an_answer_is_seen() {
        no_credential("planted-credential-1", &Answer::Result(json!({"a": "b"})));
        assert!(fails(|| no_credential(
            "planted-credential-1",
            &Answer::Result(json!({"a": "planted-credential-1"}))
        )));
        assert!(fails(|| no_credential(
            "planted-credential-1",
            &Answer::Error(json!({"message": "planted-credential-1"}))
        )));
    }

    #[test]
    fn a_server_over_the_corpus_answers_a_read_and_a_call() {
        let (_scratch, server) = corpus_server("planted-credential-2").expect("a server");
        let Answer::Result(read) = server.read("opentide://index") else {
            panic!("the index is not read");
        };
        assert_eq!(read["contents"][0]["uri"], "opentide://index");
        let Answer::Result(call) = server.call("search", &Map::new()) else {
            panic!("a call answers a result");
        };
        assert!(call["isError"].is_boolean(), "{call}");
        let Answer::Result(unknown) = server.call("no_such_tool", &Map::new()) else {
            panic!("a call answers a result");
        };
        assert_eq!(unknown["isError"], true, "{unknown}");
        // The same operations, run and checked; and the target reads its input.
        exercise(
            &[
                Operation::Read("opentide://index".to_owned()),
                Operation::Call("search".to_owned(), Map::new()),
            ],
            "planted-credential-2",
        );
        for first in [0_u8, 1, 2, 3] {
            let mut bytes = vec![first];
            bytes.extend_from_slice(b"call search {}\nread opentide://index");
            bytes.extend_from_slice(&bytes_of(u32::from(first)));
            let mut u = Unstructured::new(&bytes);
            assert!(target(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "{first}: nothing was read");
        }
    }

    #[test]
    fn a_string_is_one_of_the_tables_or_text_of_the_inputs_own() {
        let (mut table, mut own) = (0, 0);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let drawn = string(&mut Unstructured::new(&bytes)).expect("a string");
            if STRINGS.contains(&drawn.as_str()) {
                table += 1;
            } else {
                own += 1;
                assert!(drawn != "xyzzy", "{drawn}");
            }
        }
        assert!(table > 400 && own > 20, "{table} from the table, {own} own");
    }

    fn depth_of(value: &Value) -> usize {
        match value {
            Value::Array(items) => 1 + items.iter().map(depth_of).max().unwrap_or(0),
            Value::Object(map) => 1 + map.values().map(depth_of).max().unwrap_or(0),
            _ => 0,
        }
    }

    #[test]
    fn a_value_nests_at_most_a_few_levels_and_arguments_name_the_tools_keys() {
        let mut deepest = 0;
        let (mut with_keys, mut keys_seen) = (0, std::collections::BTreeSet::new());
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let drawn = value(&mut Unstructured::new(&bytes), 0).expect("a value");
            deepest = deepest.max(depth_of(&drawn));
            // Below the top a value is a scalar: one level of nesting.
            assert!(depth_of(&drawn) <= 1, "{drawn}");
            let map = arguments(&mut Unstructured::new(&bytes), 0).expect("arguments");
            with_keys += usize::from(!map.is_empty());
            assert!(map.len() <= 4);
            for key in map.keys() {
                assert!(KEYS.contains(&key.as_str()), "{key}");
                keys_seen.insert(key.clone());
            }
        }
        assert_eq!(deepest, 1);
        assert!(with_keys > 400, "{with_keys} of 800 have arguments");
        assert!(keys_seen.len() > 15, "{keys_seen:?}");
    }

    #[test]
    fn the_operations_of_a_run_are_all_made_and_checked() {
        let operations = [
            Operation::Read("opentide://index".to_owned()),
            Operation::Call("search".to_owned(), Map::new()),
            Operation::Read("opentide://nowhere".to_owned()),
        ];
        assert_eq!(exercise(&operations, "planted-credential-3"), 3);
        assert_eq!(exercise(&[], "planted-credential-3"), 0);
    }

    #[test]
    fn an_odd_first_byte_is_a_script_to_the_end_and_an_even_one_a_draw() {
        let mut odd = vec![1_u8];
        odd.extend_from_slice(b"read opentide://index\n");
        odd.extend_from_slice(&bytes_of(1));
        let mut u = Unstructured::new(&odd);
        assert!(target(&mut u).is_ok());
        assert_eq!(u.len(), 0, "a script was not read to the end");
        for even in [0_u8, 2, 254] {
            let mut bytes = vec![even];
            bytes.extend_from_slice(&bytes_of(u32::from(even)));
            let mut u = Unstructured::new(&bytes);
            assert!(target(&mut u).is_ok());
            assert!(
                !u.is_empty() || bytes.len() < 3,
                "{even}: a draw took every byte"
            );
        }
    }
}
