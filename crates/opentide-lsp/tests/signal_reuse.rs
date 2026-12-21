//! RFC 0011 "signal reuse" in the editor (opentide#587): completion of a
//! `reuse` value, hover, go to definition and find references on a signal
//! UUID, and the validation codes of an open objective, over stdio against
//! open documents (no files on disk). Columns are UTF-16 units.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    clippy::unwrap_used,
    reason = "test helpers outside #[test] functions: a panic fails the test"
)]

mod common;

use common::{Lsp, Scratch, file_uri, published_for};
use serde_json::{Value, json};

const S1: &str = "00000000-0000-4000-8004-000000000001";
const S2: &str = "00000000-0000-4000-8004-000000000002";
const S3: &str = "00000000-0000-4000-8004-000000000003";
const S4: &str = "00000000-0000-4000-8004-000000000004";
const GONE: &str = "00000000-0000-4000-8004-0000000000ff";

const OWNER: &str = "file:///w/objects/objectives/a-owner.yaml";
const OTHER: &str = "file:///w/objects/objectives/b-other.yaml";
const CONSUMER: &str = "file:///w/objects/objectives/c-consumer.yaml";
const RULE: &str = "file:///w/objects/rules/r.yaml";

fn owner() -> String {
    format!(
        "name: Credential Access\nmetadata:\n  uuid: 00000000-0000-4000-8002-00000000000a\n  schema: objective::1.0\n  tlp: amber\nobjective:\n  signals:\n    - name: LSASS read\n      uuid: {S1}\n      description: Reads LSASS memory.\n      severity: High\n    - name: Hive dump\n      uuid: {S2}\n      parent: {S1}\n"
    )
}

/// Defines S1 again (owned by `a-owner`, which sorts first) and S4 after
/// multi-byte text on its line.
fn other() -> String {
    format!(
        "name: Persistence\nmetadata:\n  uuid: 00000000-0000-4000-8002-00000000000b\n  schema: objective::1.1\n  tlp: green\nobjective:\n  signals:\n    - name: Twin of LSASS\n      uuid: {S1}\n    - {{name: \"😀 beacon\", uuid: {S4}, severity: Low}}\n"
    )
}

/// Defines S3, binds S1 in upper case, and has an entry being typed.
fn consumer() -> String {
    format!(
        "name: Consumer\nmetadata:\n  uuid: 00000000-0000-4000-8002-00000000000c\n  schema: objective::1.1\nobjective:\n  signals:\n    - name: Own\n      uuid: {S3}\n    - reuse: {}\n    - reuse: {S4}\n    - reuse: {GONE}\n    - reuse: \n",
        S1.to_uppercase()
    )
}

fn rule() -> String {
    format!(
        "name: R\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000d\n  schema: rule::1.0\ndetection_model: {S2}\n"
    )
}

fn open_all() -> Lsp {
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, text) in [
        (OWNER, owner()),
        (OTHER, other()),
        (CONSUMER, consumer()),
        (RULE, rule()),
    ] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }
    lsp
}

/// `[line, start, end]` of the `nth` (from 0) occurrence of `needle`, in
/// UTF-16 units.
fn span(text: &str, needle: &str, nth: usize) -> (u64, u64, u64) {
    let at = text.match_indices(needle).nth(nth).unwrap().0;
    let line = text[..at].matches('\n').count() as u64;
    let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
    let col = text[start..at].encode_utf16().count() as u64;
    (line, col, col + needle.encode_utf16().count() as u64)
}

fn range(span: (u64, u64, u64)) -> Value {
    json!({
        "start": { "line": span.0, "character": span.1 },
        "end": { "line": span.0, "character": span.2 }
    })
}

/// The position `inside` units into the occurrence.
fn position(uri: &str, span: (u64, u64, u64), inside: u64) -> Value {
    json!({ "textDocument": { "uri": uri }, "position": { "line": span.0, "character": span.1 + inside } })
}

#[test]
fn hover_names_the_signal_its_owner_severity_and_tlp() {
    let mut lsp = open_all();
    let consumer = consumer();
    let expected = format!(
        "**LSASS read** (signal)\n\n`{S1}`\n\nOwner: **Credential Access** · severity `High` · TLP `amber`\n\nReads LSASS memory."
    );
    // A `reuse` value, in the case it is written in.
    let upper = S1.to_uppercase();
    let at = span(&consumer, &upper, 0);
    for inside in [0, 10, 36] {
        let hover = lsp.request("textDocument/hover", position(CONSUMER, at, inside));
        assert_eq!(hover["result"]["contents"]["value"], expected, "{inside}");
    }
    // A `parent`, a definition's own `uuid`, a `detection_model`.
    let owner = owner();
    let rule = rule();
    for (uri, at) in [
        (OWNER, span(&owner, S1, 1)),
        (OWNER, span(&owner, S1, 0)),
        (RULE, span(&rule, S2, 0)),
    ] {
        let hover = lsp.request("textDocument/hover", position(uri, at, 5));
        let value = hover["result"]["contents"]["value"].as_str().unwrap();
        assert!(value.starts_with("**"), "{hover}");
        assert!(value.contains("(signal)"), "{hover}");
    }
    let hover = lsp.request("textDocument/hover", position(RULE, span(&rule, S2, 0), 5));
    assert_eq!(
        hover["result"]["contents"]["value"],
        format!("**Hive dump** (signal)\n\n`{S2}`\n\nOwner: **Credential Access** · TLP `amber`")
    );
    // The first definition owns the UUID, not the later twin.
    let other = other();
    let hover = lsp.request(
        "textDocument/hover",
        position(OTHER, span(&other, S1, 0), 5),
    );
    assert_eq!(hover["result"]["contents"]["value"], expected);
    // A UUID no objective defines: no signal hover, no panic.
    let hover = lsp.request(
        "textDocument/hover",
        position(CONSUMER, span(&consumer, GONE, 0), 5),
    );
    assert!(
        hover["result"].is_null(),
        "an unresolved UUID has no hover: {hover}"
    );
}

#[test]
fn definition_goes_to_the_uuid_line_of_the_first_definition() {
    let mut lsp = open_all();
    let (consumer, owner, other, rule) = (consumer(), owner(), other(), rule());
    let upper = S1.to_uppercase();
    let to_s1 = json!({ "uri": OWNER, "range": range(span(&owner, S1, 0)) });
    for (uri, at) in [
        // A binding written in upper case, a parent, a rule's model: all
        // resolve to the first definition, in `a-owner`.
        (CONSUMER, span(&consumer, &upper, 0)),
        (OWNER, span(&owner, S1, 1)),
        (OTHER, span(&other, S1, 0)),
    ] {
        let def = lsp.request("textDocument/definition", position(uri, at, 7));
        assert_eq!(def["result"], to_s1, "{uri}");
    }
    let def = lsp.request(
        "textDocument/definition",
        position(RULE, span(&rule, S2, 0), 7),
    );
    assert_eq!(
        def["result"],
        json!({ "uri": OWNER, "range": range(span(&owner, S2, 0)) })
    );
    // After multi-byte text on the line: the column counts UTF-16 units.
    let def = lsp.request(
        "textDocument/definition",
        position(CONSUMER, span(&consumer, S4, 0), 7),
    );
    let target = span(&other, S4, 0);
    // The emoji is four bytes and two UTF-16 units: the byte column is 34.
    assert_eq!(target.1, 32);
    assert_eq!(
        other
            .lines()
            .nth(usize::try_from(target.0).unwrap())
            .unwrap()
            .find(S4),
        Some(34)
    );
    assert_eq!(
        def["result"],
        json!({ "uri": OTHER, "range": range(target) })
    );
    // An unresolved UUID: nothing, and the server goes on.
    let def = lsp.request(
        "textDocument/definition",
        position(CONSUMER, span(&consumer, GONE, 0), 7),
    );
    assert!(def["result"].is_null(), "{def}");
    let def = lsp.request(
        "textDocument/definition",
        position(CONSUMER, span(&consumer, S3, 0), 7),
    );
    assert_eq!(def["result"]["uri"], CONSUMER);
}

#[test]
fn references_list_definitions_bindings_parents_and_models() {
    let mut lsp = open_all();
    let (consumer, owner, other, rule) = (consumer(), owner(), other(), rule());
    let upper = S1.to_uppercase();
    let ask = |lsp: &mut Lsp, uuid_at: Value, declaration: bool| {
        let mut params = uuid_at;
        params["context"] = json!({ "includeDeclaration": declaration });
        let found = lsp.request("textDocument/references", params);
        let mut found: Vec<(String, u64, u64)> = found["result"]
            .as_array()
            .unwrap()
            .iter()
            .map(|location| {
                (
                    location["uri"].as_str().unwrap().to_owned(),
                    location["range"]["start"]["line"].as_u64().unwrap(),
                    location["range"]["start"]["character"].as_u64().unwrap(),
                )
            })
            .collect();
        found.sort();
        found
    };
    let at = |text: &str, needle: &str, nth: usize| {
        let s = span(text, needle, nth);
        (s.0, s.1)
    };
    let entry = |uri: &str, (line, col): (u64, u64)| (uri.to_owned(), line, col);
    // S1: the two definitions (the twin too), the case-different binding,
    // and S2's `parent`.
    let mut all = vec![
        entry(OWNER, at(&owner, S1, 0)),
        entry(OWNER, at(&owner, S1, 1)),
        entry(OTHER, at(&other, S1, 0)),
        entry(CONSUMER, at(&consumer, &upper, 0)),
    ];
    all.sort();
    assert_eq!(all.len(), 4);
    let from_binding = position(CONSUMER, span(&consumer, &upper, 0), 3);
    assert_eq!(ask(&mut lsp, from_binding.clone(), true), all);
    // Without the declaration (the library's own definition, `a-owner`'s):
    // the twin definition is a reference, with the bindings and parents.
    let without = vec![
        entry(OWNER, at(&owner, S1, 1)),
        entry(OTHER, at(&other, S1, 0)),
        entry(CONSUMER, at(&consumer, &upper, 0)),
    ];
    let mut without = without;
    without.sort();
    assert_eq!(ask(&mut lsp, from_binding, false), without);
    // S2: its definition, and the rule's `detection_model`.
    let from_model = position(RULE, span(&rule, S2, 0), 3);
    let mut s2 = vec![
        entry(OWNER, at(&owner, S2, 0)),
        entry(RULE, at(&rule, S2, 0)),
    ];
    s2.sort();
    assert_eq!(ask(&mut lsp, from_model.clone(), true), s2);
    assert_eq!(
        ask(&mut lsp, from_model, false),
        [entry(RULE, at(&rule, S2, 0))]
    );
    // S4 after multi-byte text: the binding, and its definition's column.
    let from_s4 = position(CONSUMER, span(&consumer, S4, 0), 3);
    let mut s4 = vec![
        entry(OTHER, at(&other, S4, 0)),
        entry(CONSUMER, at(&consumer, S4, 0)),
    ];
    s4.sort();
    assert_eq!(ask(&mut lsp, from_s4, true), s4);
    // An unresolved UUID has no signal to list: references fall back to what
    // they do for a dangling object UUID (the document naming it, found by
    // its first occurrence), and nothing panics.
    let from_gone = position(CONSUMER, span(&consumer, GONE, 0), 3);
    assert_eq!(
        ask(&mut lsp, from_gone, true),
        [entry(CONSUMER, at(&consumer, GONE, 0))]
    );
}

#[test]
fn reuse_completion_lists_the_library_without_own_or_bound_signals() {
    let mut lsp = open_all();
    let consumer = consumer();
    let line = consumer.lines().count() as u64 - 1;
    let end = consumer.lines().last().unwrap().encode_utf16().count() as u64;
    let complete = |lsp: &mut Lsp| {
        let reply = lsp.request(
            "textDocument/completion",
            json!({ "textDocument": { "uri": CONSUMER }, "position": { "line": line, "character": end } }),
        );
        let items = reply["result"]
            .as_array()
            .or_else(|| reply["result"]["items"].as_array())
            .cloned()
            .unwrap_or_default();
        items
            .iter()
            .map(|item| {
                (
                    item["label"].as_str().unwrap().to_owned(),
                    item["detail"].as_str().map(str::to_owned),
                    item["insertText"].as_str().map(str::to_owned),
                )
            })
            .collect::<Vec<_>>()
    };
    // S3 is the objective's own and S1 and S4 are bound: S2 is what is left.
    assert_eq!(
        complete(&mut lsp),
        [(
            "Credential Access::Hive dump".to_owned(),
            Some("Credential Access".to_owned()),
            Some(S2.to_owned())
        )]
    );
}

#[test]
fn a_mixed_entry_shows_the_code_validate_reports() {
    let mut lsp = open_all();
    let uri = "file:///w/objects/objectives/d-mixed.yaml";
    let text = format!(
        "name: Mixed\nmetadata:\n  uuid: 00000000-0000-4000-8002-00000000000e\n  schema: objective::1.1\nobjective:\n  signals:\n    - name: Both\n      uuid: 00000000-0000-4000-8004-0000000000a1\n      reuse: {S1}\n"
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    let codes: Vec<String> = published_for(&mut lsp, uri)
        .iter()
        .filter_map(|d| d["code"].as_str().map(str::to_owned))
        .collect();
    assert!(codes.iter().any(|c| c == "signal_entry_mixed"), "{codes:?}");
}

/// A UUID goes to its first claim in index order: a threat comes before any
/// objective, so a definition whose UUID a threat uses is no signal, and its
/// definition is the threat's file (any case); a rule comes after, so its UUID
/// is the signal's.
#[test]
fn a_threat_that_has_the_uuid_first_takes_it_from_the_definition() {
    let mut lsp = open_all();
    let s5 = "00000000-0000-4000-8004-000000000005";
    let s6 = "00000000-0000-4000-8004-000000000006";
    let threat_uri = "file:///w/objects/threats/t.yaml";
    let defs_uri = "file:///w/objects/objectives/e-defs.yaml";
    let rule_uri = "file:///w/objects/rules/s.yaml";
    let threat = format!(
        "name: T\nmetadata:\n  uuid: {}\n  schema: threat::1.0\n",
        s5.to_uppercase()
    );
    let defs = format!(
        "name: Defs\nmetadata:\n  uuid: 00000000-0000-4000-8002-00000000000f\n  schema: objective::1.1\nobjective:\n  signals:\n    - name: Five\n      uuid: {s5}\n    - name: Six\n      uuid: {s6}\n"
    );
    let rule =
        format!("name: S\nmetadata:\n  uuid: {s6}\n  schema: rule::1.0\ndetection_model: {s5}\n");
    for (uri, text) in [(threat_uri, &threat), (defs_uri, &defs), (rule_uri, &rule)] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }
    // S5 names the threat, whatever the case of the text asked.
    let def = lsp.request(
        "textDocument/definition",
        position(rule_uri, span(&rule, s5, 0), 5),
    );
    assert_eq!(def["result"]["uri"], threat_uri);
    let hover = lsp.request(
        "textDocument/hover",
        position(defs_uri, span(&defs, s5, 0), 5),
    );
    let value = hover["result"]["contents"]["value"].as_str().unwrap();
    assert!(!value.contains("(signal)"), "{value}");
    // S6 is the signal's: the rule's own UUID comes after the objective.
    let def = lsp.request(
        "textDocument/definition",
        position(rule_uri, span(&rule, s6, 0), 5),
    );
    assert_eq!(def["result"]["uri"], defs_uri);
}

/// The completion items at the end of `before` in a buffer that holds
/// `before` and `after` on its last line (after a header and `lead`).
fn reuse_items(
    lsp: &mut Lsp,
    name: &str,
    lead: &str,
    before: &str,
    after: &str,
) -> (u64, Vec<Value>) {
    let uri = format!("file:///w/objects/objectives/{name}.yaml");
    let text = format!(
        "name: Shapes\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000f1\n  schema: objective::1.1\nobjective:\n  signals:\n{lead}{before}{after}\n"
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    let line = 6 + lead.matches('\n').count() as u64;
    let end = before.encode_utf16().count() as u64;
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": uri }, "position": { "line": line, "character": end } }),
    );
    let items = reply["result"]
        .as_array()
        .or_else(|| reply["result"]["items"].as_array())
        .cloned()
        .unwrap_or_default();
    (line, items)
}

/// Accepting a `reuse` completion replaces the UUID typed and nothing else:
/// not the `reuse:` key, the list marker, the flow mapping's brace or the
/// quote the value is in (the client filters its list against the same text).
#[test]
fn a_reuse_completion_replaces_the_typed_value_and_keeps_the_key_and_quote() {
    let mut lsp = open_all();
    // (lead lines, text before the caret, text after it, the value typed)
    let shapes: [(&str, &str, &str, &str); 9] = [
        ("", "    - reuse: 0000", "", "0000"),
        ("", "    - reuse: \"0000", "\"", "0000"),
        ("", "    - reuse: '0000", "'", "0000"),
        ("", "    - reuse: ", "", ""),
        ("", "    - reuse:   0000", "", "0000"),
        ("", "    - {reuse: 0000", "}", "0000"),
        ("", "    - {reuse: ", "}", ""),
        ("", "    - {name: n, reuse: \"0000", "\"}", "0000"),
        ("    - name: n\n", "      reuse: 0000", "", "0000"),
    ];
    for (n, (lead, before, after, typed)) in shapes.into_iter().enumerate() {
        let (line, items) = reuse_items(&mut lsp, &format!("shape-{n}"), lead, before, after);
        assert!(!items.is_empty(), "{before:?}");
        let kept = &before[..before.len() - typed.len()];
        let start = kept.len() as u64;
        let end = before.len() as u64;
        for item in &items {
            let edit = &item["textEdit"];
            assert_eq!(
                edit["range"],
                range((line, start, end)),
                "{before:?} {item}"
            );
            let uuid = item["insertText"].as_str().unwrap();
            assert_eq!(edit["newText"], uuid, "{before:?}");
            // The line after the edit keeps everything but the typed value.
            let accepted = format!("{kept}{uuid}{after}");
            assert!(accepted.contains("reuse:"), "{accepted:?}");
            assert!(kept.ends_with(['"', '\'', ' ']), "{accepted:?}");
        }
    }
}

/// Only the files `validate` indexes name a signal's owner: an open buffer in
/// a subfolder of the objectives folder (a `nested` file `validate` never
/// reads) claims nothing, though its path sorts before the real owner's.
#[test]
fn a_nested_open_buffer_does_not_own_a_signal() {
    let scratch = Scratch::new("signal-nested");
    let root = &scratch.0;
    let objectives = root.join("objects/objectives");
    std::fs::create_dir_all(objectives.join("archive")).unwrap();
    let owner_text = |name: &str, uuid: &str| {
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: objective::1.1\n  tlp: amber\nobjective:\n  signals:\n    - name: LSASS read\n      uuid: {S1}\n"
        )
    };
    // `archive/old.yaml` sorts before `z-owner.yaml`.
    std::fs::write(
        objectives.join("z-owner.yaml"),
        owner_text("Z Owner", "00000000-0000-4000-8002-0000000000a1"),
    )
    .unwrap();
    let old_uri = file_uri(&objectives.join("archive/old.yaml"));
    let consumer_uri = file_uri(&objectives.join("c-consumer.yaml"));
    let z_uri = file_uri(&objectives.join("z-owner.yaml"));
    let consumer = format!(
        "name: Consumer\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000a3\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: {S1}\n"
    );
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": file_uri(root), "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, text) in [
        (
            old_uri.as_str(),
            owner_text("Old Owner", "00000000-0000-4000-8002-0000000000a2"),
        ),
        (consumer_uri.as_str(), consumer.clone()),
    ] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }
    // The workspace has loaded once it has checked the buffers.
    let _ = published_for(&mut lsp, &consumer_uri);
    let at = span(&consumer, S1, 0);
    let hover = lsp.request("textDocument/hover", position(&consumer_uri, at, 5));
    let value = hover["result"]["contents"]["value"].as_str().unwrap();
    assert!(value.contains("Owner: **Z Owner**"), "{value}");
    let def = lsp.request("textDocument/definition", position(&consumer_uri, at, 5));
    assert_eq!(def["result"]["uri"], z_uri, "{def}");
    // The library offered is the one `validate` has: `Z Owner`'s signal.
    let typing_uri = file_uri(&objectives.join("d-typing.yaml"));
    let typing = "name: Typing\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000a4\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": typing_uri, "languageId": "opentide-yaml", "version": 1, "text": typing } }),
    );
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": typing_uri }, "position": { "line": 6, "character": 13 } }),
    );
    let items = reply["result"]
        .as_array()
        .or_else(|| reply["result"]["items"].as_array())
        .cloned()
        .unwrap_or_default();
    let labels: Vec<&str> = items.iter().filter_map(|i| i["label"].as_str()).collect();
    assert_eq!(labels, ["Z Owner::LSASS read"]);
}

/// RFC 0011, #4071: an object reference names its object in any case, in the editor as in
/// `validate`: a rule's `detection_model` in capitals goes to the objective's `metadata.uuid`, and
/// the objective's references list that rule.
#[test]
fn an_object_reference_in_capitals_goes_to_its_object_and_is_listed_by_it() {
    const OBJECTIVE: &str = "00000000-0000-4000-8002-00000000000a";
    const CAPS_RULE: &str = "file:///w/objects/rules/caps.yaml";
    let mut lsp = open_all();
    let caps = format!(
        "name: Caps\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000e\n  schema: rule::1.0\ndetection_model: {}\n",
        OBJECTIVE.to_uppercase()
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": CAPS_RULE, "languageId": "opentide-yaml", "version": 1, "text": caps } }),
    );
    let owner = owner();
    let at = span(&caps, &OBJECTIVE.to_uppercase(), 0);
    let def = lsp.request("textDocument/definition", position(CAPS_RULE, at, 7));
    assert_eq!(
        def["result"],
        json!({ "uri": OWNER, "range": range(span(&owner, OBJECTIVE, 0)) })
    );
    // From the objective's own UUID: the references name the rule that wrote it in capitals.
    let refs = lsp.request(
        "textDocument/references",
        json!({
            "textDocument": { "uri": OWNER },
            "position": position(OWNER, span(&owner, OBJECTIVE, 0), 7)["position"],
            "context": { "includeDeclaration": false }
        }),
    );
    let uris: Vec<&str> = refs["result"]
        .as_array()
        .unwrap()
        .iter()
        .map(|location| location["uri"].as_str().unwrap())
        .collect();
    assert!(uris.contains(&CAPS_RULE), "{refs}");
}

/// #4072: an objective that writes its UUID only at the top level is indexed
/// by `validate`, which owns its definitions to it; and a definition whose
/// `uuid` is a number is a definition there. The editor names the same
/// owner: hover, go to definition, references and completion work on both.
#[test]
fn a_top_level_only_objective_and_a_numeric_definition_are_in_the_library() {
    let mut lsp = open_all();
    let top_uri = "file:///w/objects/objectives/0-top.yaml";
    let top = format!(
        "name: Top Level\nuuid: 00000000-0000-4000-8002-0000000000c1\nmetadata:\n  schema: objective::1.1\n  tlp: red\nobjective:\n  signals:\n    - name: Only top\n      uuid: {S3}\n      severity: Low\n    - name: Number\n      uuid: 5\n"
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": top_uri, "languageId": "opentide-yaml", "version": 1, "text": top } }),
    );
    let consumer = consumer();
    // `consumer` defines S3 too, and sorts after `0-top`: the top-level
    // objective owns it.
    let at = span(&consumer, S3, 0);
    let hover = lsp.request("textDocument/hover", position(CONSUMER, at, 5));
    assert_eq!(
        hover["result"]["contents"]["value"],
        format!(
            "**Only top** (signal)\n\n`{S3}`\n\nOwner: **Top Level** · severity `Low` · TLP `red`"
        )
    );
    let def = lsp.request("textDocument/definition", position(CONSUMER, at, 5));
    assert_eq!(
        def["result"],
        json!({ "uri": top_uri, "range": range(span(&top, S3, 0)) })
    );
    let refs = lsp.request(
        "textDocument/references",
        json!({
            "textDocument": { "uri": top_uri },
            "position": { "line": 8, "character": 12 },
            "context": { "includeDeclaration": true }
        }),
    );
    let uris: Vec<&str> = refs["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|l| l["uri"].as_str())
        .collect();
    assert!(uris.contains(&top_uri), "{refs}");
    assert!(uris.contains(&CONSUMER), "{refs}");
    // Completion offers both its signals, the number as `5`.
    let typing_uri = "file:///w/objects/objectives/d-typing.yaml";
    let typing = "name: Typing\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000a4\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": typing_uri, "languageId": "opentide-yaml", "version": 1, "text": typing } }),
    );
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": typing_uri }, "position": { "line": 6, "character": 13 } }),
    );
    let items = reply["result"]
        .as_array()
        .or_else(|| reply["result"]["items"].as_array())
        .cloned()
        .unwrap_or_default();
    let offered: Vec<(&str, &str)> = items
        .iter()
        .filter(|i| {
            i["label"]
                .as_str()
                .is_some_and(|l| l.starts_with("Top Level::"))
        })
        .map(|i| {
            (
                i["label"].as_str().unwrap(),
                i["insertText"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        offered,
        [("Top Level::Only top", S3), ("Top Level::Number", "5")]
    );
}

/// The same before the root's workspace has loaded (#4072): the folders that
/// count come from the configuration, so the first request already names the
/// owner `validate` names.
#[test]
fn a_nested_open_buffer_does_not_own_a_signal_before_the_workspace_has_loaded() {
    let scratch = Scratch::new("signal-nested-early");
    let root = &scratch.0;
    let objectives = root.join("objects/objectives");
    std::fs::create_dir_all(objectives.join("archive")).unwrap();
    let owner_text = |name: &str, uuid: &str| {
        format!(
            "name: {name}\nmetadata:\n  uuid: {uuid}\n  schema: objective::1.1\n  tlp: amber\nobjective:\n  signals:\n    - name: LSASS read\n      uuid: {S1}\n"
        )
    };
    // `archive/old.yaml` sorts before `z-owner.yaml`.
    std::fs::write(
        objectives.join("z-owner.yaml"),
        owner_text("Z Owner", "00000000-0000-4000-8002-0000000000a1"),
    )
    .unwrap();
    let old_uri = file_uri(&objectives.join("archive/old.yaml"));
    let consumer_uri = file_uri(&objectives.join("c-consumer.yaml"));
    let z_uri = file_uri(&objectives.join("z-owner.yaml"));
    let consumer = format!(
        "name: Consumer\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000a3\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: {S1}\n"
    );
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": file_uri(root), "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, text) in [
        (
            old_uri.as_str(),
            owner_text("Old Owner", "00000000-0000-4000-8002-0000000000a2"),
        ),
        (consumer_uri.as_str(), consumer.clone()),
    ] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }
    // No wait: the first request is answered from the configuration, not
    // from a workspace that may still be loading on its thread.
    let at = span(&consumer, S1, 0);
    let hover = lsp.request("textDocument/hover", position(&consumer_uri, at, 5));
    let value = hover["result"]["contents"]["value"].as_str().unwrap();
    assert!(value.contains("Owner: **Z Owner**"), "{value}");
    let def = lsp.request("textDocument/definition", position(&consumer_uri, at, 5));
    assert_eq!(def["result"]["uri"], z_uri, "{def}");
    // The library offered is the one `validate` has: `Z Owner`'s signal.
    let typing_uri = file_uri(&objectives.join("d-typing.yaml"));
    let typing = "name: Typing\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000a4\n  schema: objective::1.1\nobjective:\n  signals:\n    - reuse: ";
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": typing_uri, "languageId": "opentide-yaml", "version": 1, "text": typing } }),
    );
    let reply = lsp.request(
        "textDocument/completion",
        json!({ "textDocument": { "uri": typing_uri }, "position": { "line": 6, "character": 13 } }),
    );
    let items = reply["result"]
        .as_array()
        .or_else(|| reply["result"]["items"].as_array())
        .cloned()
        .unwrap_or_default();
    let labels: Vec<&str> = items.iter().filter_map(|i| i["label"].as_str()).collect();
    assert_eq!(labels, ["Z Owner::LSASS read"]);
}

/// A file that writes a top-level `uuid` and a `metadata.uuid` is the object of its top-level
/// one to a reference, as `validate` indexes it: a reference to the top-level UUID, in any
/// case, goes to it; one to `metadata.uuid` finds no object (RFC 0011).
#[test]
fn a_reference_goes_to_the_identifier_validate_indexes_an_object_under() {
    const TOP: &str = "00000000-0000-4000-8001-0000000000a1";
    const META: &str = "00000000-0000-4000-8001-0000000000a2";
    let threat_uri = "file:///w/objects/threats/t.yaml";
    let objective_uri = "file:///w/objects/objectives/o.yaml";
    let threat =
        format!("name: T\nuuid: {TOP}\nmetadata:\n  uuid: {META}\n  schema: threat::1.0\n");
    let objective = format!(
        "name: O\nmetadata:\n  uuid: 00000000-0000-4000-8002-0000000000b1\n  schema: objective::1.1\nobjective:\n  threats:\n    - {}\n    - {META}\n",
        TOP.to_uppercase()
    );
    let mut lsp = Lsp::spawn();
    lsp.request(
        "initialize",
        json!({ "processId": null, "rootUri": null, "capabilities": {} }),
    );
    lsp.notify("initialized", json!({}));
    for (uri, text) in [(threat_uri, &threat), (objective_uri, &objective)] {
        lsp.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": "opentide-yaml", "version": 1, "text": text } }),
        );
    }
    let upper = TOP.to_uppercase();
    let def = lsp.request(
        "textDocument/definition",
        position(objective_uri, span(&objective, &upper, 0), 5),
    );
    assert_eq!(
        def["result"],
        json!({ "uri": threat_uri, "range": range(span(&threat, TOP, 0)) })
    );
    let def = lsp.request(
        "textDocument/definition",
        position(objective_uri, span(&objective, META, 0), 5),
    );
    assert!(def["result"].is_null(), "`metadata.uuid` is no key: {def}");
    let hover = lsp.request(
        "textDocument/hover",
        position(objective_uri, span(&objective, &upper, 0), 5),
    );
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(value.contains(TOP), "{hover}");
    let hover = lsp.request(
        "textDocument/hover",
        position(objective_uri, span(&objective, META, 0), 5),
    );
    // No object hover: what is left is the field's.
    let value = hover["result"]["contents"]["value"]
        .as_str()
        .unwrap_or_default();
    assert!(!value.contains(META) && !value.contains("**T**"), "{hover}");
}

/// RFC 0011 (#4071): a reference is never trimmed, so a quoted value with blanks around a UUID
/// names nothing, as `validate` has it: no hover of the signal or the object, and no jump to
/// its definition from the UUID inside it. The same value without its blanks does.
#[test]
fn a_reference_with_blanks_around_it_names_nothing_in_the_editor() {
    const OBJECTIVE: &str = "00000000-0000-4000-8002-00000000000a";
    const PADDED: &str = "file:///w/objects/rules/padded.yaml";
    let mut lsp = open_all();
    let padded = |model: &str| {
        format!(
            "name: P\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000f\n  schema: rule::1.0\ndetection_model: {model}\n"
        )
    };
    let mut version = 1;
    let mut ask = |lsp: &mut Lsp, method: &str, text: &str, uuid: &str| {
        version += 1;
        lsp.notify(
            "textDocument/didChange",
            json!({
                "textDocument": { "uri": PADDED, "version": version },
                "contentChanges": [{ "text": text }]
            }),
        );
        lsp.request(method, position(PADDED, span(text, uuid, 0), 5))
    };
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": PADDED, "languageId": "opentide-yaml", "version": 1, "text": padded(S2) } }),
    );
    let owner = owner();
    for (uuid, target) in [
        (S2, span(&owner, S2, 0)),
        (OBJECTIVE, span(&owner, OBJECTIVE, 0)),
    ] {
        let plain = padded(uuid);
        let def = ask(&mut lsp, "textDocument/definition", &plain, uuid);
        assert_eq!(
            def["result"],
            json!({ "uri": OWNER, "range": range(target) }),
            "{uuid}"
        );
        let hover = ask(&mut lsp, "textDocument/hover", &plain, uuid);
        assert!(!hover["result"]["contents"]["value"].is_null(), "{uuid}");
        // The blanks as the text spells them, and as a double-quoted value spells them with
        // an escape: the source holds none, the value parsed does (RFC 0011).
        for blanks in [
            format!("' {uuid} '"),
            format!("\"{uuid} \""),
            format!("\"\\t{uuid}\""),
            format!("\"{uuid}\\n\""),
            format!("\"\\x20{uuid}\""),
        ] {
            let text = padded(&blanks);
            let def = ask(&mut lsp, "textDocument/definition", &text, uuid);
            assert!(def["result"].is_null(), "{blanks}: {def}");
            let hover = ask(&mut lsp, "textDocument/hover", &text, uuid);
            let shown = hover["result"]["contents"]["value"].as_str().unwrap_or("");
            assert!(!shown.contains("(signal)"), "{blanks}: {shown}");
            assert!(!shown.contains(OWNER), "{blanks}: {shown}");
            assert!(
                shown.starts_with("**Detection Model**"),
                "{blanks}: {shown}"
            );
        }
    }
}

const OBJECTIVE: &str = "00000000-0000-4000-8002-00000000000a";
const PADDED: &str = "file:///w/objects/rules/padded.yaml";
/// The lines of the description and of the `detection_model` of [`padded_rule`].
const DESCRIBED: u64 = 4;
const FIELD: u64 = 5;

/// A rule that names the objective in its description and, as written, in `detection_model`.
fn padded_rule(model: &str) -> String {
    format!(
        "name: P\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000f\n  schema: rule::1.0\ndescription: see {OBJECTIVE}\ndetection_model: {model}\n"
    )
}

/// What the editor answers on the `nth` spelling of the objective's UUID in `text` (the open
/// `padded.yaml`): the highlights and references from it, the document's links and inlay hints,
/// and the references from the objective's own UUID.
struct Answers {
    highlight: Value,
    references: Value,
    links: Value,
    hints: Value,
    elsewhere: Value,
}

fn answers(lsp: &mut Lsp, text: &str, nth: usize) -> Answers {
    let at = span(text, OBJECTIVE, nth);
    let owner = owner();
    Answers {
        highlight: lsp.request("textDocument/documentHighlight", position(PADDED, at, 5)),
        references: lsp.request(
            "textDocument/references",
            json!({
                "textDocument": { "uri": PADDED },
                "position": position(PADDED, at, 5)["position"],
                "context": { "includeDeclaration": false }
            }),
        ),
        links: lsp.request(
            "textDocument/documentLink",
            json!({ "textDocument": { "uri": PADDED } }),
        ),
        hints: lsp.request(
            "textDocument/inlayHint",
            json!({
                "textDocument": { "uri": PADDED },
                "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 20, "character": 0 } }
            }),
        ),
        elsewhere: lsp.request(
            "textDocument/references",
            json!({
                "textDocument": { "uri": OWNER },
                "position": position(OWNER, span(&owner, OBJECTIVE, 0), 5)["position"],
                "context": { "includeDeclaration": false }
            }),
        ),
    }
}

/// The lines of the ranges (or, for hints, positions) of an answer.
fn lines_of(answer: &Value) -> Vec<u64> {
    answer
        .as_array()
        .unwrap()
        .iter()
        .map(|item| {
            item["range"]["start"]["line"]
                .as_u64()
                .or_else(|| item["position"]["line"].as_u64())
                .unwrap()
        })
        .collect()
}

fn change(lsp: &mut Lsp, version: usize, text: &str) {
    lsp.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": PADDED, "version": version },
            "contentChanges": [{ "text": text }]
        }),
    );
}

/// RFC 0011 (#4071): the editor's other features follow the same rule as hover and definition.
/// The reference as it is: both lines are occurrences, and the rule is listed by the objective
/// where the field is, not where the description first spells the UUID.
#[test]
fn a_whole_reference_is_an_occurrence_of_its_object_where_it_is_written() {
    let mut lsp = open_all();
    let text = padded_rule(OBJECTIVE);
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": PADDED, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    let found = answers(&mut lsp, &text, 1);
    assert_eq!(lines_of(&found.highlight["result"]), [DESCRIBED, FIELD]);
    assert_eq!(lines_of(&found.links["result"]), [DESCRIBED, FIELD]);
    assert_eq!(lines_of(&found.hints["result"]), [DESCRIBED, FIELD]);
    let listed = found.elsewhere["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|location| location["uri"] == PADDED)
        .unwrap_or_else(|| panic!("{}", found.elsewhere));
    assert_eq!(listed["range"], range(span(&text, OBJECTIVE, 1)));
}

/// A UUID inside a reference with more than the UUID in it, blanks as the text spells them or as
/// an escape does, is no occurrence of the object: it is not listed by the object's references,
/// highlighted, linked or given an inlay hint, and a request made from it finds nothing. The
/// same UUID in a description still is all of those.
#[test]
fn a_reference_with_blanks_around_it_is_no_occurrence_of_its_object() {
    let mut lsp = open_all();
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": PADDED, "languageId": "opentide-yaml", "version": 1, "text": padded_rule(OBJECTIVE) } }),
    );
    for (version, blanks) in [
        format!("' {OBJECTIVE} '"),
        format!("\"{OBJECTIVE} \""),
        format!("\"\\t{OBJECTIVE}\""),
        format!("\"{OBJECTIVE}\\n\""),
        format!("\"\\x20{OBJECTIVE}\""),
    ]
    .into_iter()
    .enumerate()
    {
        let text = padded_rule(&blanks);
        change(&mut lsp, version + 2, &text);
        // From the padded UUID: nothing is its occurrence or its reference.
        let from_field = answers(&mut lsp, &text, 1);
        assert_eq!(from_field.highlight["result"], json!([]), "{blanks}");
        assert_eq!(from_field.references["result"], json!([]), "{blanks}");
        // From the description's UUID, the padded one is not among the occurrences.
        let from_description = answers(&mut lsp, &text, 0);
        let own = [DESCRIBED];
        assert_eq!(
            lines_of(&from_description.highlight["result"]),
            own,
            "{blanks}"
        );
        assert_eq!(lines_of(&from_description.links["result"]), own, "{blanks}");
        assert_eq!(lines_of(&from_description.hints["result"]), own, "{blanks}");
        // And the objective's references do not list the rule that names it with blanks.
        let named = from_field.elsewhere["result"].as_array().unwrap();
        assert!(named.iter().all(|l| l["uri"] != PADDED), "{blanks}");
    }
}

/// A spelling of the UUID after a reference field that holds another object's UUID, outside every
/// field, is an occurrence: the field before it is not the one it sits in. The spelling starts
/// fewer bytes after that field's end (18) than a UUID is long (36), so a span whose end were
/// `start - len` would fall inside the field and hide the occurrence (#4113).
#[test]
fn a_spelling_after_a_reference_to_another_object_is_an_occurrence() {
    let mut lsp = open_all();
    let other = "00000000-0000-4000-8002-00000000000b";
    let text = format!(
        "name: P\nmetadata:\n  uuid: 00000000-0000-4000-8003-00000000000f\n  schema: rule::1.0\ndetection_model: {other}\ndescription: see {OBJECTIVE}\n"
    );
    lsp.notify(
        "textDocument/didOpen",
        json!({ "textDocument": { "uri": PADDED, "languageId": "opentide-yaml", "version": 1, "text": text } }),
    );
    let found = answers(&mut lsp, &text, 0);
    assert_eq!(
        lines_of(&found.highlight["result"]),
        [5],
        "{}",
        found.highlight
    );
    assert_eq!(
        found.highlight["result"][0]["range"],
        range(span(&text, OBJECTIVE, 0))
    );
}
