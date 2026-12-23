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
    (
        "CompiledExclusions",
        "about a rule of the workspace: #2777's session target",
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
/// UTF-16 units, lines ended as LSP 3.17 ends them (`\n`, `\r\n`, a lone `\r`);
/// an offset between a `\r` and its `\n` reads as the start of the break.
/// Counted here, not by `opentide_core`, whose conversion counts as a scan
/// from the text's start.
#[must_use]
pub fn position_at(text: &str, offset: usize) -> Position {
    let mut end = offset.min(text.len());
    while !text.is_char_boundary(end) {
        end -= 1;
    }
    let before = text.get(..end).unwrap_or_default();
    if before.ends_with('\r') && text.get(end..).is_some_and(|rest| rest.starts_with('\n')) {
        end -= 1;
    }
    let before = text.get(..end).unwrap_or_default();
    let ranges = crate::oracles::lsp_line_ranges(before);
    let (start, last) = ranges.last().copied().unwrap_or_default();
    let character: usize = before
        .get(start..last)
        .unwrap_or_default()
        .chars()
        .map(char::len_utf16)
        .sum();
    Position {
        line: u32::try_from(ranges.len() - 1).unwrap_or(u32::MAX),
        character: u32::try_from(character).unwrap_or(u32::MAX),
    }
}

/// The byte offset of an LSP position that lies in `text`, or `None`.
fn offset_of(text: &str, position: Position) -> Option<usize> {
    let (start, end) = *crate::oracles::lsp_line_ranges(text).get(position.line as usize)?;
    let mut units = 0u32;
    for (at, ch) in text.get(start..end)?.char_indices() {
        if units == position.character {
            return Some(start + at);
        }
        units += u32::try_from(ch.len_utf16()).ok()?;
    }
    (units == position.character).then_some(end)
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
    let (mut answered, first_completion) = judge(text, &asked, &bodies_out);
    // A second server, which was not asked the first one's questions, resolves
    // the first completion item the first offered.
    if let Some(item) = first_completion {
        let resolve = request(1, "completionItem/resolve", &item);
        let output = bodies(&session(language, text, &[resolve]));
        if resolved(&output) {
            answered.insert("completionItem/resolve".to_string());
        }
    }
    answered
}

/// Holds the answers of the first session to what a client needs of them.
/// Returns the methods answered without error and the first completion item
/// the first completion answer offered.
fn judge(
    text: &str,
    asked: &[(u64, String, String)],
    bodies_out: &[Value],
) -> (BTreeSet<String>, Option<Value>) {
    let mut answered = BTreeSet::new();
    let mut ranges: Vec<Range> = Vec::new();
    let mut first_completion: Option<Value> = None;
    for body in bodies_out {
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
    (answered, first_completion)
}

/// Whether the second server answered the resolve request (id 1) without error.
fn resolved(output: &[Value]) -> bool {
    let mut answered = false;
    for body in output {
        if body.get("id").and_then(Value::as_u64) == Some(1) {
            if let Some(error) = body.get("error") {
                assert!(
                    error.get("code").and_then(Value::as_i64) != Some(-32603),
                    "completionItem/resolve: the server answered an internal error: {error}"
                );
            } else {
                answered = true;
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
        for offset in [0, 1, 5, 6, 8, text.len()] {
            assert_eq!(offset_of(text, position_at(text, offset)), Some(offset));
        }
        // Between a `\r` and its `\n` is no position: it reads as the `\r`'s.
        assert_eq!(position_at(text, 7), position_at(text, 6));
        // A lone `\r` ends a line.
        assert_eq!(
            position_at("a\rb", 3),
            Position {
                line: 1,
                character: 1
            }
        );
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

    fn pos(line: u32, character: u32) -> Position {
        Position { line, character }
    }

    fn rng(from: (u32, u32), to: (u32, u32)) -> Range {
        Range {
            start: pos(from.0, from.1),
            end: pos(to.0, to.1),
        }
    }

    /// A range as the server writes it.
    fn wire(from: (u32, u32), to: (u32, u32)) -> Value {
        json!({
            "start": {"line": from.0, "character": from.1},
            "end": {"line": to.0, "character": to.1},
        })
    }

    fn edit(line: u32, text: &str) -> Value {
        json!({"range": wire((line, 0), (line, 1)), "newText": text})
    }

    fn quad(range: &Range) -> (u32, u32, u32, u32) {
        (
            range.start.line,
            range.start.character,
            range.end.line,
            range.end.character,
        )
    }

    #[test]
    fn a_range_is_read_from_its_start_and_end() {
        assert_eq!(range_of(&wire((1, 2), (3, 4))), Some(rng((1, 2), (3, 4))));
        assert_eq!(
            range_of(&json!({"start": {"line": 1, "character": 2}})),
            None
        );
        assert_eq!(range_of(&Value::Null), None);
    }

    #[test]
    fn every_range_of_an_answer_is_collected_wherever_it_sits() {
        let answer = json!([
            {"range": wire((0, 1), (0, 2)), "children": [{"selectionRange": wire((1, 0), (1, 3))}]},
            {
                "targetRange": wire((2, 0), (2, 1)),
                "targetSelectionRange": wire((2, 2), (2, 5)),
                "at": {"position": {"line": 3, "character": 4}},
            },
            {"other": wire((9, 9), (9, 9))},
            {"range": 7},
            {"position": "nowhere"},
        ]);
        let mut found = Vec::new();
        collect(&answer, &mut found);
        let mut found: Vec<_> = found.iter().map(quad).collect();
        found.sort_unstable();
        assert_eq!(
            found,
            [
                (0, 1, 0, 2),
                (1, 0, 1, 3),
                (2, 0, 2, 1),
                (2, 2, 2, 5),
                (3, 4, 3, 4)
            ]
        );
        let mut none = Vec::new();
        collect(&json!("text"), &mut none);
        assert!(none.is_empty());
    }

    #[test]
    fn the_edits_of_an_answer_are_read_from_a_list_changes_or_document_changes() {
        let (first, second, third) = (
            rng((0, 0), (0, 1)),
            rng((1, 0), (1, 1)),
            rng((2, 0), (2, 1)),
        );
        // A list is one set; an entry without a range or without a text is no edit.
        let list =
            json!([edit(0, "a"), edit(1, "b"), {"newText": "x"}, {"range": wire((5, 0), (5, 1))}]);
        assert_eq!(
            edits(&list),
            vec![vec![(first, "a".to_string()), (second, "b".to_string())]]
        );
        assert_eq!(edits(&json!([])), vec![Vec::<(Range, String)>::new()]);
        // `changes` is one set a document.
        let changes =
            json!({"changes": {"file:///a": [edit(0, "a")], "file:///b": [edit(1, "b")]}});
        assert_eq!(
            edits(&changes),
            vec![
                vec![(first, "a".to_string())],
                vec![(second, "b".to_string())]
            ]
        );
        // `documentChanges`: the entries that carry edits.
        let document = json!({"documentChanges": [
            {"textDocument": {"uri": "file:///a"}, "edits": [edit(2, "c")]},
            {"kind": "rename"},
        ]});
        assert_eq!(edits(&document), vec![vec![(third, "c".to_string())]]);
        assert!(edits(&Value::Null).is_empty());
    }

    #[test]
    fn a_code_actions_edits_are_those_of_each_action_that_has_an_edit() {
        let (first, second) = (rng((0, 0), (0, 1)), rng((1, 0), (1, 1)));
        let actions = json!([
            {"title": "one", "edit": {"changes": {"file:///a": [edit(0, "a")]}}},
            {"title": "no edit"},
            {"title": "two", "edit": {"documentChanges": [{"edits": [edit(1, "b")]}]}},
        ]);
        assert_eq!(
            action_edits(&actions),
            vec![
                vec![(first, "a".to_string())],
                vec![(second, "b".to_string())]
            ]
        );
        assert!(action_edits(&json!({"edit": {"changes": {}}})).is_empty());
        assert!(action_edits(&json!([{"title": "none"}])).is_empty());
    }

    #[test]
    fn edits_that_keep_to_their_places_are_held() {
        // Out of order in the answer, in order in the text; one outside the text.
        let text = "abcd";
        held_to_spans(
            text,
            &[
                (rng((0, 2), (0, 3)), "y".into()),
                (rng((0, 0), (0, 1)), "x".into()),
            ],
            "rename",
        );
        held_to_spans(text, &[(rng((4, 0), (4, 1)), "z".into())], "rename");
    }

    #[test]
    #[should_panic(expected = "overlaps")]
    fn edits_that_overlap_are_reported() {
        held_to_spans(
            "abcd",
            &[
                (rng((0, 0), (0, 2)), "x".into()),
                (rng((0, 1), (0, 3)), "y".into()),
            ],
            "rename",
        );
    }

    #[test]
    fn a_selection_range_inside_its_parents_is_held() {
        let chain = json!({
            "range": wire((1, 0), (1, 5)),
            "parent": {
                "range": wire((1, 0), (1, 5)),
                "parent": {"range": wire((0, 0), (2, 0)), "parent": null},
            },
        });
        nested(&chain);
        nested(&json!({"range": wire((1, 0), (1, 5))}));
        nested(&json!({"parent": {"range": wire((0, 0), (0, 1))}}));
    }

    #[test]
    #[should_panic(expected = "is not inside its parent")]
    fn a_selection_range_that_starts_before_its_parent_is_reported() {
        // The parent's start is later; its end holds.
        nested(&json!({
            "range": wire((1, 1), (2, 0)),
            "parent": {"range": wire((1, 2), (3, 0))},
        }));
    }

    #[test]
    #[should_panic(expected = "is not inside its parent")]
    fn a_selection_range_that_ends_after_its_parent_is_reported() {
        // The parent's start holds; its end is earlier.
        nested(&json!({
            "range": wire((0, 1), (1, 4)),
            "parent": {"range": wire((0, 0), (1, 3))},
        }));
    }

    #[test]
    #[should_panic(expected = "is not inside its parent")]
    fn a_parent_that_is_outside_its_own_parent_is_reported() {
        nested(&json!({
            "range": wire((1, 0), (1, 1)),
            "parent": {
                "range": wire((1, 0), (1, 5)),
                "parent": {"range": wire((2, 0), (3, 0))},
            },
        }));
    }

    /// An answer to request `id`, as the server writes it.
    fn answer(id: u64, result: &Value) -> Value {
        json!({"jsonrpc": "2.0", "id": id, "result": result})
    }

    fn asked(methods: &[&str]) -> Vec<(u64, String, String)> {
        methods
            .iter()
            .zip(1u64..)
            .map(|(method, id)| (id, (*method).to_string(), String::new()))
            .collect()
    }

    #[test]
    fn the_methods_answered_without_error_are_those_of_the_requests_asked() {
        let sent = asked(&[
            "textDocument/hover",
            "textDocument/definition",
            "textDocument/references",
        ]);
        let output = [
            answer(1, &Value::Null),
            json!({"id": 2, "error": {"code": -32601, "message": "no"}}),
            answer(9, &Value::Null),
            json!({"method": "window/logMessage"}),
        ];
        let (answered, first) = judge("abc", &sent, &output);
        assert_eq!(answered, BTreeSet::from(["textDocument/hover".to_string()]));
        assert_eq!(first, None);
    }

    #[test]
    #[should_panic(expected = "the server answered an internal error")]
    fn an_internal_error_is_reported() {
        let sent = asked(&["textDocument/hover"]);
        judge(
            "abc",
            &sent,
            &[json!({"id": 1, "error": {"code": -32603, "message": "x"}})],
        );
    }

    #[test]
    fn the_first_completion_item_of_the_first_answer_is_kept() {
        let sent = asked(&[
            "textDocument/completion",
            "textDocument/completion",
            "textDocument/completion",
        ]);
        let output = [
            answer(1, &json!({"isIncomplete": false, "items": []})),
            answer(2, &json!({"items": [{"label": "one"}, {"label": "two"}]})),
            answer(3, &json!([{"label": "three"}])),
        ];
        // The first answer offers nothing: the second is the first to offer an item.
        let (_, first) = judge("abc", &sent, &output);
        assert_eq!(first, Some(json!({"label": "one"})));
        let output = [
            answer(2, &json!({"items": [{"label": "one"}, {"label": "two"}]})),
            answer(3, &json!([{"label": "three"}])),
        ];
        let (_, first) = judge("abc", &sent, &output);
        assert_eq!(first, Some(json!({"label": "one"})));
        // A list without `items` is the list of items.
        let (_, first) = judge("abc", &sent, &[answer(3, &json!([{"label": "three"}]))]);
        assert_eq!(first, Some(json!({"label": "three"})));
    }

    #[test]
    fn the_edits_of_a_rename_a_format_and_a_code_action_are_each_held_to_their_places() {
        let overlap = [
            edit_span((0, 0), (0, 2), "x"),
            edit_span((0, 1), (0, 3), "y"),
        ];
        let lists = [
            (
                "textDocument/rename",
                json!({"changes": {"file:///w/fuzz.kql": overlap}}),
            ),
            ("textDocument/formatting", json!(overlap)),
            (
                "textDocument/codeAction",
                json!([{"title": "fix", "edit": {"changes": {"file:///w/fuzz.kql": overlap}}}]),
            ),
        ];
        for (method, result) in lists {
            let sent = asked(&[method]);
            let caught = std::panic::catch_unwind(|| judge("abcd", &sent, &[answer(1, &result)]));
            assert!(
                caught.is_err(),
                "{method}: edits that overlap were let through"
            );
        }
    }

    fn edit_span(from: (u32, u32), to: (u32, u32), text: &str) -> Value {
        json!({"range": wire(from, to), "newText": text})
    }

    #[test]
    fn a_selection_range_outside_its_parent_is_held_in_the_answer() {
        let sent = asked(&["textDocument/selectionRange"]);
        let bad =
            json!([{"range": wire((0, 0), (0, 3)), "parent": {"range": wire((0, 1), (0, 2))}}]);
        let caught = std::panic::catch_unwind(|| judge("abcd", &sent, &[answer(1, &bad)]));
        assert!(caught.is_err());
        let good =
            json!([{"range": wire((0, 1), (0, 2)), "parent": {"range": wire((0, 0), (0, 3))}}]);
        let (answered, _) = judge("abcd", &sent, &[answer(1, &good)]);
        assert_eq!(answered.len(), 1);
    }

    #[test]
    fn the_resolve_answer_is_the_one_to_request_one() {
        assert!(resolved(&[answer(1, &json!({"label": "x"}))]));
        assert!(!resolved(&[answer(2, &json!({"label": "x"}))]));
        assert!(!resolved(&[
            json!({"id": 1, "error": {"code": -32602, "message": "bad"}})
        ]));
        assert!(!resolved(&[]));
    }

    #[test]
    #[should_panic(expected = "the server answered an internal error")]
    fn an_internal_error_of_the_resolve_is_reported() {
        resolved(&[json!({"id": 1, "error": {"code": -32603, "message": "x"}})]);
    }
}
