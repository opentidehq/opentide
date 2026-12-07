//! The language server's requests on one document (#2768): the host's own
//! dispatch (`crates/opentide-lsp/src/handlers.rs`) driven through a real
//! session, so that what the analysis crate does not own (document
//! highlight, selection ranges, symbols, prepare rename, code actions,
//! completion resolve, inlay hints, lenses and links) is asked of every
//! language.
//!
//! One session opens the text and asks each request at positions drawn from
//! it; a second, on a fresh server, resolves the first completion item the
//! first one offered. Every answer is held to what a client needs of it: no
//! internal error, every range and position in the text on a character
//! boundary, a selection range inside its parent, the edits of a code action,
//! a rename and a format changing only the places they name.

use std::collections::BTreeSet;

use opentide_analysis::LanguageId;
use opentide_core::{ByteSpan, Position, Range};
use serde_json::{Value, json};

use crate::oracles;

/// The `opentide-lsp` request types of the dispatch and the method each is
/// asked as, for the requests this module drives.
pub const DRIVEN: &[(&str, &str)] = &[
    ("HoverRequest", "textDocument/hover"),
    ("CompletionList", "textDocument/completion"),
    ("ResolveCompletionItem", "completionItem/resolve"),
    ("SignatureHelpRequest", "textDocument/signatureHelp"),
    ("GotoDefinition", "textDocument/definition"),
    ("References", "textDocument/references"),
    ("DocumentSymbolRequest", "textDocument/documentSymbol"),
    (
        "SemanticTokensFullRequest",
        "textDocument/semanticTokens/full",
    ),
    ("DocumentDiagnosticRequest", "textDocument/diagnostic"),
    ("CodeActionRequest", "textDocument/codeAction"),
    ("FoldingRangeRequest", "textDocument/foldingRange"),
    ("PrepareRenameRequest", "textDocument/prepareRename"),
    ("Rename", "textDocument/rename"),
    ("Formatting", "textDocument/formatting"),
    ("DocumentHighlightRequest", "textDocument/documentHighlight"),
    ("SelectionRangeRequest", "textDocument/selectionRange"),
    ("InlayHintRequest", "textDocument/inlayHint"),
    ("DocumentLinkRequest", "textDocument/documentLink"),
    ("CodeLensRequest", "textDocument/codeLens"),
];

/// The requests of the dispatch this module does not drive, and why: they are
/// not about one document, or the lifecycle's own.
pub const NOT_DRIVEN: &[(&str, &str)] = &[
    ("Initialize", "the session's first message"),
    ("Shutdown", "the session's last message"),
    (
        "WorkspaceSymbolRequest",
        "about the workspace: #2777's session target",
    ),
    (
        "WorkspaceDiagnosticRequest",
        "about the workspace: #2777's session target",
    ),
    ("Analyze", "an `opentide/*` request: #2777's session target"),
    (
        "Highlight",
        "an `opentide/*` request: #2777's session target",
    ),
    ("Catalog", "an `opentide/*` request: #2777's session target"),
    (
        "CompiledKql",
        "driven as `requests::whole` calls its function",
    ),
    (
        "CompiledSpl",
        "driven as `requests::whole` calls its function",
    ),
    ("DidOpenTextDocument", "sent first by every session here"),
    ("Initialized", "sent by every session here"),
    ("DidChangeTextDocument", "an edit: #2777's session target"),
    (
        "DidCloseTextDocument",
        "an edit of the session: #2777's session target",
    ),
    (
        "DidChangeWatchedFiles",
        "a change on disk: #2777's session target",
    ),
    (
        "DidChangeWorkspace",
        "a workspace change: #2777's session target",
    ),
    (
        "DidChangeWorkspaceFolders",
        "a workspace change: #2777's session target",
    ),
    (
        "FsRead",
        "a client's answer to the server's file request: #2777's session target",
    ),
    ("Panic", "debug-only (`cfg(fuzzing)`)"),
    ("Stats", "debug-only (`cfg(fuzzing)`)"),
    ("Hold", "debug-only (`cfg(fuzzing)`)"),
    ("Catalogs", "debug-only (`cfg(fuzzing)`)"),
    ("Sleep", "debug-only (`cfg(fuzzing)`)"),
];

const URI_STEM: &str = "file:///w/fuzz";

/// The extension the server reads a language from.
fn extension(language: LanguageId) -> &'static str {
    match language {
        LanguageId::Kql => "kql",
        LanguageId::Spl => "spl",
        LanguageId::Esql => "esql",
        LanguageId::Eql => "eql",
        LanguageId::Kuery => "kuery",
        LanguageId::Lucene => "lucene",
        LanguageId::Falco => "falco",
        LanguageId::Cql => "cql",
        LanguageId::Yara => "yar",
        LanguageId::Exabeam => "exabeam",
        LanguageId::Yaral => "yaral",
        LanguageId::Datadog => "datadog",
        _ => "txt",
    }
}

/// The LSP position of byte `offset` of `text`: the line, and the column in
/// UTF-16 units. Counted here, not by `opentide_core`, whose conversion counts
/// as a scan from the text's start.
#[must_use]
pub fn position_at(text: &str, offset: usize) -> Position {
    let before = text.get(..offset).unwrap_or(text);
    let line = before.matches('\n').count();
    let start = before.rfind('\n').map_or(0, |i| i + 1);
    let character: usize = before
        .get(start..)
        .unwrap_or_default()
        .chars()
        .map(char::len_utf16)
        .sum();
    Position {
        line: u32::try_from(line).unwrap_or(u32::MAX),
        character: u32::try_from(character).unwrap_or(u32::MAX),
    }
}

/// The byte offset of an LSP position that lies in `text`, or `None`.
fn offset_of(text: &str, position: Position) -> Option<usize> {
    let mut start = 0usize;
    for _ in 0..position.line {
        start += text.get(start..)?.find('\n')? + 1;
    }
    let line = text.get(start..)?.split('\n').next()?;
    let mut units = 0u32;
    for (at, ch) in line.char_indices() {
        if units == position.character {
            return Some(start + at);
        }
        units += u32::try_from(ch.len_utf16()).ok()?;
    }
    (units == position.character).then_some(start + line.len())
}

/// A request message.
fn request(id: u64, method: &str, params: &Value) -> String {
    json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}).to_string()
}

/// Every message the first session sends, with the method of each request.
fn messages(language: LanguageId, text: &str, offsets: &[usize]) -> Vec<(u64, String, String)> {
    let uri = format!("{URI_STEM}.{}", extension(language));
    let doc = json!({"uri": uri});
    let whole = json!({"start": {"line": 0, "character": 0}, "end": position_at(text, text.len())});
    let mut out: Vec<(u64, String, String)> = Vec::new();
    let mut id = 1u64;
    let mut ask = |method: &str, params: Value| {
        out.push((id, method.to_string(), request(id, method, &params)));
        id += 1;
    };
    for &offset in offsets {
        let position = position_at(text, offset);
        let at = json!({"textDocument": doc, "position": position});
        for method in [
            "textDocument/hover",
            "textDocument/completion",
            "textDocument/signatureHelp",
            "textDocument/definition",
            "textDocument/prepareRename",
            "textDocument/documentHighlight",
        ] {
            ask(method, at.clone());
        }
        ask(
            "textDocument/references",
            json!({"textDocument": doc, "position": position, "context": {"includeDeclaration": true}}),
        );
        ask(
            "textDocument/rename",
            json!({"textDocument": doc, "position": position, "newName": "$renamed"}),
        );
        ask(
            "textDocument/codeAction",
            json!({"textDocument": doc, "range": {"start": position, "end": position}, "context": {"diagnostics": []}}),
        );
    }
    let positions: Vec<Position> = offsets.iter().map(|&o| position_at(text, o)).collect();
    ask(
        "textDocument/selectionRange",
        json!({"textDocument": doc, "positions": positions}),
    );
    for method in [
        "textDocument/documentSymbol",
        "textDocument/semanticTokens/full",
        "textDocument/diagnostic",
        "textDocument/foldingRange",
        "textDocument/documentLink",
        "textDocument/codeLens",
    ] {
        ask(method, json!({"textDocument": doc}));
    }
    ask(
        "textDocument/inlayHint",
        json!({"textDocument": doc, "range": whole}),
    );
    ask(
        "textDocument/formatting",
        json!({"textDocument": doc, "options": {"tabSize": 4, "insertSpaces": true}}),
    );
    ask(
        "textDocument/codeAction",
        json!({"textDocument": doc, "range": whole, "context": {"diagnostics": []}}),
    );
    out
}

/// The session's messages around `requests`: the document opened first.
fn session(language: LanguageId, text: &str, requests: &[String]) -> Vec<u8> {
    let uri = format!("{URI_STEM}.{}", extension(language));
    let open =
        json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
        "uri": uri, "languageId": language.as_str(), "version": 1, "text": text}}})
        .to_string();
    let mut data: Vec<u8> = open.into_bytes();
    for body in requests {
        data.push(0);
        data.extend(body.as_bytes());
    }
    let (_, output) = crate::targets::lsp::run_session(&data);
    output
}

/// The JSON bodies of the framed messages the server wrote.
fn bodies(output: &[u8]) -> Vec<Value> {
    let text = String::from_utf8_lossy(output);
    let mut found = Vec::new();
    let mut rest: &str = &text;
    while let Some(at) = rest.find("\r\n\r\n") {
        let head = rest.get(..at).unwrap_or_default();
        let length: usize = head
            .lines()
            .find_map(|l| l.strip_prefix("Content-Length: "))
            .and_then(|n| n.trim().parse().ok())
            .unwrap_or(0);
        let body = rest.get(at + 4..at + 4 + length).unwrap_or_default();
        if let Ok(value) = serde_json::from_str::<Value>(body) {
            found.push(value);
        }
        rest = rest.get(at + 4 + length..).unwrap_or_default();
    }
    found
}

fn range_of(value: &Value) -> Option<Range> {
    serde_json::from_value(value.clone()).ok()
}

/// Every range of an answer, wherever it sits: under `range`,
/// `selectionRange`, `targetRange`, and a `position` as a point.
fn collect(value: &Value, out: &mut Vec<Range>) {
    match value {
        Value::Object(map) => {
            for (key, inner) in map {
                match key.as_str() {
                    "range" | "selectionRange" | "targetRange" | "targetSelectionRange" => {
                        if let Some(range) = range_of(inner) {
                            out.push(range);
                        }
                    }
                    "position" => {
                        if let Ok(position) = serde_json::from_value::<Position>(inner.clone()) {
                            out.push(Range {
                                start: position,
                                end: position,
                            });
                        }
                    }
                    _ => {}
                }
                collect(inner, out);
            }
        }
        Value::Array(items) => items.iter().for_each(|item| collect(item, out)),
        _ => {}
    }
}

/// The `TextEdit`s of an answer: a list of them, or a workspace edit's.
fn edits(result: &Value) -> Vec<Vec<(Range, String)>> {
    let read = |list: &Value| -> Vec<(Range, String)> {
        list.as_array()
            .into_iter()
            .flatten()
            .filter_map(|edit| {
                Some((
                    range_of(edit.get("range")?)?,
                    edit.get("newText")?.as_str()?.to_string(),
                ))
            })
            .collect()
    };
    let mut sets = Vec::new();
    if result.is_array() {
        sets.push(read(result));
    }
    if let Some(changes) = result.get("changes").and_then(Value::as_object) {
        sets.extend(changes.values().map(read));
    }
    for change in result
        .get("documentChanges")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        if let Some(list) = change.get("edits") {
            sets.push(read(list));
        }
    }
    sets
}

/// A code action's edits are in its `edit`; a list of actions is searched.
fn action_edits(result: &Value) -> Vec<Vec<(Range, String)>> {
    result
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|action| action.get("edit"))
        .flat_map(edits)
        .collect()
}

/// One set of edits changes only the places it names.
fn held_to_spans(text: &str, set: &[(Range, String)], what: &str) {
    let mut spans: Vec<(ByteSpan, &str)> = Vec::new();
    for (range, with) in set {
        let (Some(start), Some(end)) = (offset_of(text, range.start), offset_of(text, range.end))
        else {
            // A range outside the text is `ranges_valid`'s to name.
            return;
        };
        spans.push((ByteSpan::new(start, end), with));
    }
    spans.sort_by_key(|(span, _)| (span.start, span.end));
    let mut after = String::new();
    let mut at = 0usize;
    for (span, with) in &spans {
        if span.start < at {
            // Edits that overlap: `edits_in_spans` names them.
            break;
        }
        after.push_str(text.get(at..span.start).unwrap_or_default());
        after.push_str(with);
        at = span.end;
    }
    after.push_str(text.get(at..).unwrap_or_default());
    let _ = what;
    oracles::edits_in_spans(text, &spans, &after);
}

/// A selection range nests inside its parent.
fn nested(value: &Value) {
    let Some(range) = value.get("range").and_then(range_of) else {
        return;
    };
    if let Some(parent) = value.get("parent").filter(|p| !p.is_null()) {
        if let Some(outer) = parent.get("range").and_then(range_of) {
            let inside = (outer.start.line, outer.start.character)
                <= (range.start.line, range.start.character)
                && (outer.end.line, outer.end.character) >= (range.end.line, range.end.character);
            if !inside {
                crate::known::fail(
                    "selection_range",
                    &format!("selection_range: {range:?} is not inside its parent {outer:?}"),
                );
                return;
            }
        }
        nested(parent);
    }
}

/// Drives the dispatch on `text` read as `language`, at `offsets`, and holds
/// every answer to what a client needs. Returns the methods the server answered
/// without error, for the test that every driven request is asked.
pub fn drive(language: LanguageId, text: &str, offsets: &[usize]) -> BTreeSet<String> {
    let asked = messages(language, text, offsets);
    let bodies_out = bodies(&session(
        language,
        text,
        &asked
            .iter()
            .map(|(_, _, body)| body.clone())
            .collect::<Vec<_>>(),
    ));
    let mut answered = BTreeSet::new();
    let mut ranges: Vec<Range> = Vec::new();
    let mut first_completion: Option<Value> = None;
    for body in &bodies_out {
        let Some(id) = body.get("id").and_then(Value::as_u64) else {
            continue;
        };
        let Some((_, method, _)) = asked.iter().find(|(asked_id, ..)| *asked_id == id) else {
            continue;
        };
        if let Some(error) = body.get("error") {
            assert!(
                error.get("code").and_then(Value::as_i64) != Some(-32603),
                "{method}: the server answered an internal error: {error}"
            );
            continue;
        }
        answered.insert(method.clone());
        let result = body.get("result").unwrap_or(&Value::Null);
        collect(result, &mut ranges);
        match method.as_str() {
            "textDocument/selectionRange" => {
                result.as_array().into_iter().flatten().for_each(nested);
            }
            "textDocument/rename" => {
                for set in edits(result) {
                    held_to_spans(text, &set, method);
                }
            }
            "textDocument/formatting" => {
                for set in edits(result) {
                    held_to_spans(text, &set, method);
                }
            }
            "textDocument/codeAction" => {
                for set in action_edits(result) {
                    held_to_spans(text, &set, method);
                }
            }
            "textDocument/completion" if first_completion.is_none() => {
                let items = result.get("items").unwrap_or(result);
                first_completion = items.as_array().and_then(|list| list.first()).cloned();
            }
            _ => {}
        }
    }
    oracles::ranges_valid(text, &ranges);
    // A second server, which was not asked the first one's questions, resolves
    // the first completion item the first offered.
    if let Some(item) = first_completion {
        let resolve = request(1, "completionItem/resolve", &item);
        let output = bodies(&session(language, text, &[resolve]));
        for body in &output {
            if body.get("id").and_then(Value::as_u64) == Some(1) {
                if let Some(error) = body.get("error") {
                    assert!(
                        error.get("code").and_then(Value::as_i64) != Some(-32603),
                        "completionItem/resolve: the server answered an internal error: {error}"
                    );
                } else {
                    answered.insert("completionItem/resolve".to_string());
                }
            }
        }
    }
    answered
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The request types of the host's dispatch: `.on::<T>`, `.on_fallible::<T>`,
    /// `.on_retriggered::<T>` and `.on_checked::<custom::T>` in `handlers.rs`.
    fn dispatched() -> BTreeSet<String> {
        let path = crate::saved::crate_dir().join("../opentide-lsp/src/handlers.rs");
        let source = std::fs::read_to_string(&path).expect("handlers.rs");
        let mut found = BTreeSet::new();
        for line in source.lines() {
            let line = line.trim_start().trim_start_matches('.');
            for prefix in [
                "on::<",
                "on_fallible::<",
                "on_retriggered::<",
                "on_checked::<",
            ] {
                if let Some(rest) = line.strip_prefix(prefix) {
                    let name = rest.split('>').next().unwrap_or_default();
                    found.insert(name.rsplit("::").next().unwrap_or(name).to_string());
                }
            }
        }
        found
    }

    /// A request added to the host's dispatch needs a driver here, or a
    /// reason it has none: the lists are checked against the dispatch itself.
    #[test]
    fn every_dispatched_request_is_driven_or_excused() {
        let dispatch = dispatched();
        assert!(
            dispatch.len() > 20,
            "the dispatch was not read: {dispatch:?}"
        );
        let known: BTreeSet<String> = DRIVEN
            .iter()
            .chain(NOT_DRIVEN)
            .map(|(name, _)| (*name).to_string())
            .collect();
        let missing: Vec<_> = dispatch.difference(&known).collect();
        assert!(
            missing.is_empty(),
            "requests of the dispatch with no driver in `lang/server.rs` (add one to DRIVEN, or a reason to NOT_DRIVEN): {missing:?}"
        );
        let gone: Vec<_> = known.difference(&dispatch).collect();
        assert!(gone.is_empty(), "listed but not in the dispatch: {gone:?}");
    }

    /// The driver asks every request it lists, and the server answers each
    /// one on a document that gives it something to say.
    #[test]
    fn every_driven_request_is_asked_and_answered() {
        let text = "rule a { strings: $s = \"x\" condition: $s }\nrule b { condition: a }\n";
        let offsets: Vec<usize> = (0..text.len()).step_by(4).collect();
        let answered = drive(LanguageId::Yara, text, &offsets);
        let silent: Vec<_> = DRIVEN
            .iter()
            .filter(|(_, method)| !answered.contains(*method))
            .collect();
        assert!(
            silent.is_empty(),
            "driven but not answered: {silent:?}\nanswered: {answered:?}"
        );
    }

    #[test]
    fn positions_count_utf16_columns() {
        let text = "a😀b\r\nc";
        assert_eq!(
            position_at(text, 1),
            Position {
                line: 0,
                character: 1
            }
        );
        assert_eq!(
            position_at(text, 5),
            Position {
                line: 0,
                character: 3
            }
        );
        assert_eq!(
            position_at(text, text.len()),
            Position {
                line: 1,
                character: 1
            }
        );
        for offset in [0, 1, 5, 6, 7, 8, text.len()] {
            assert_eq!(offset_of(text, position_at(text, offset)), Some(offset));
        }
        assert_eq!(
            offset_of(
                text,
                Position {
                    line: 0,
                    character: 2
                }
            ),
            None
        );
    }
    /// The extension the server reads each language from.
    #[test]
    fn each_language_is_opened_under_its_own_extension() {
        let want = [
            (LanguageId::Kql, "kql"),
            (LanguageId::Spl, "spl"),
            (LanguageId::Esql, "esql"),
            (LanguageId::Eql, "eql"),
            (LanguageId::Kuery, "kuery"),
            (LanguageId::Lucene, "lucene"),
            (LanguageId::Falco, "falco"),
            (LanguageId::Cql, "cql"),
            (LanguageId::Yara, "yar"),
            (LanguageId::Exabeam, "exabeam"),
            (LanguageId::Yaral, "yaral"),
            (LanguageId::Datadog, "datadog"),
            (LanguageId::TideYaml, "txt"),
        ];
        for (language, extension_of) in want {
            assert_eq!(extension(language), extension_of, "{language:?}");
        }
    }
}
