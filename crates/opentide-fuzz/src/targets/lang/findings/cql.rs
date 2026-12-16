//! CrowdStrike CQL: findings and tokens tied to the catalog and to the lexer
//! (#3603).
//!
//! The target's other checks hold for an event warning on a name the catalog
//! has, a suggestion that names nothing, and a function name highlighted as
//! anything: each is still a range in the text. These hold them to what the
//! catalog and the lexer say, in the direction a working engine never breaks,
//! on any input:
//!
//! - `cql_event`: a `cql_unknown_event` warning never names (the text at its
//!   range, unquoted) an event the catalog has, nor a pattern (`Process*` names
//!   no one event), and what it suggests instead is one.
//! - `cql_function`: in a query with no syntax error, each name the lexer reads
//!   as a function's (a word that touches its `(`) is highlighted as a function
//!   (`function`, or `function.builtin` for one of the catalog's).

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, Range, codes, position_to_offset};
use opentide_cql::SyntaxKind;
use opentide_cql::catalog::Catalog;

use crate::known;

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let catalog = Catalog::cached();
    let known_event = |name: &str| catalog.event(name).is_some();
    if let Some(fault) = event_fault(text, diagnostics, &known_event) {
        known::fail(
            "cql_event",
            &format!("cql_event: {fault}: `{}`", text.escape_debug()),
        );
        return;
    }
    if diagnostics.iter().any(|d| d.code == codes::CQL_PARSE_ERROR) {
        return;
    }
    let functions: Vec<(usize, usize)> = opentide_cql::lexer::lex(text)
        .iter()
        .filter(|l| l.kind == SyntaxKind::FUNCTION_NAME_TOKEN.raw())
        .map(|l| {
            let range = std::ops::Range::<usize>::from(l.range);
            (range.start, range.end)
        })
        .collect();
    if let Some(fault) = function_fault(&functions, tokens) {
        known::fail(
            "cql_function",
            &format!("cql_function: {fault}: `{}`", text.escape_debug()),
        );
    }
}

/// The name a `cql_unknown_event` warning in `text` is about: the text at its
/// range (the event's value), unquoted as the engine reads it. The message is
/// not read: a name may hold the backtick it quotes the name with.
fn named(text: &str, range: Range) -> Option<&str> {
    let start = position_to_offset(text, range.start);
    let end = position_to_offset(text, range.end);
    let value = text.get(start..end)?;
    Some(
        value
            .strip_prefix('"')
            .and_then(|v| v.strip_suffix('"'))
            .unwrap_or(value),
    )
}

/// An unknown-event warning in `text` on an event `known` says is one, or
/// whose suggestion is none.
fn event_fault(
    text: &str,
    diagnostics: &[Diagnostic],
    known: &dyn Fn(&str) -> bool,
) -> Option<String> {
    for d in diagnostics
        .iter()
        .filter(|d| d.code == codes::CQL_UNKNOWN_EVENT)
    {
        if let Some(name) = named(text, d.range) {
            if known(name) {
                return Some(format!("`{name}` is a known event, and called unknown"));
            }
            if name.contains('*') {
                return Some(format!(
                    "`{name}` is a pattern, and called an unknown event"
                ));
            }
        }
        if let Some(suggested) = &d.suggestion
            && !known(suggested)
        {
            return Some(format!("`{suggested}` is suggested, and is no event"));
        }
    }
    None
}

/// A function name (a span the lexer read as one) that is not a highlight token
/// captured `function`.
fn function_fault(functions: &[(usize, usize)], tokens: &[HighlightToken]) -> Option<String> {
    functions.iter().find_map(|&(start, end)| {
        let token = tokens
            .iter()
            .find(|t| t.span.start == start && t.span.end == end);
        match token {
            Some(t) if t.capture == "function" || t.capture.starts_with("function.") => None,
            Some(t) => Some(format!(
                "the function name at {start}..{end} is highlighted `{}`",
                t.capture
            )),
            None => Some(format!(
                "the function name at {start}..{end} is not highlighted"
            )),
        }
    })
}

#[cfg(test)]
mod tests {
    use opentide_core::{ByteSpan, span_to_range};

    use super::*;

    /// A `cql_unknown_event` warning on the last `value` of `text`. Its message
    /// names another event, as a message may (it quotes a name that holds a
    /// backtick ambiguously): the checks read the text at the range.
    fn warning(text: &str, value: &str, suggestion: Option<&str>) -> Diagnostic {
        let start = text.rfind(value).expect("the value is in the text");
        let d = Diagnostic::warning(
            codes::CQL_UNKNOWN_EVENT,
            "`ProcessRollup2` is not a Falcon event the engine knows".to_owned(),
            span_to_range(text, ByteSpan::new(start, start + value.len())),
        );
        match suggestion {
            Some(s) => d.with_suggestion(s),
            None => d,
        }
    }

    /// The real engine passes on a query with a known event, an unknown one
    /// close to a known one, and function calls.
    #[test]
    fn the_engine_s_findings_are_what_the_catalog_and_the_lexer_say() {
        let text = "#event_simpleName=ProcessRollup2 | event_simpleName=ProcessRollup | #event_simpleName=Process* | groupBy(aid, function=count())";
        let response = opentide_analysis::analyze(
            &opentide_analysis::MemoryWorkspace { files: Vec::new() },
            opentide_analysis::AnalyzeRequest {
                uri: "/w/q.cql".to_owned(),
                language: opentide_analysis::LanguageId::Cql,
                text: text.to_owned(),
            },
        );
        let unknown: Vec<&Diagnostic> = response
            .diagnostics
            .iter()
            .filter(|d| d.code == codes::CQL_UNKNOWN_EVENT)
            .collect();
        assert_eq!(unknown.len(), 1, "{:?}", response.diagnostics);
        assert_eq!(unknown[0].suggestion.as_deref(), Some("ProcessRollup2"));
        let known_event = |name: &str| Catalog::cached().event(name).is_some();
        assert_eq!(event_fault(text, &response.diagnostics, &known_event), None);
        let functions: Vec<(usize, usize)> = ["groupBy", "count"]
            .iter()
            .map(|f| {
                let at = text.find(f).unwrap();
                (at, at + f.len())
            })
            .collect();
        assert_eq!(function_fault(&functions, &response.tokens), None);
        exercise(text, &response.diagnostics, &response.tokens);
    }

    /// An unknown event whose name holds a backtick is warned about, and the
    /// warning is about the whole name, not the known event before the
    /// backtick.
    #[test]
    fn an_unknown_event_with_a_backtick_is_not_the_known_one_before_it() {
        let text = "#event_simpleName=\"ProcessRollup2`x\"";
        let response = opentide_analysis::analyze(
            &opentide_analysis::MemoryWorkspace { files: Vec::new() },
            opentide_analysis::AnalyzeRequest {
                uri: "/w/q.cql".to_owned(),
                language: opentide_analysis::LanguageId::Cql,
                text: text.to_owned(),
            },
        );
        let unknown: Vec<&Diagnostic> = response
            .diagnostics
            .iter()
            .filter(|d| d.code == codes::CQL_UNKNOWN_EVENT)
            .collect();
        assert_eq!(unknown.len(), 1, "{:?}", response.diagnostics);
        exercise(text, &response.diagnostics, &response.tokens);
    }

    /// A warning on a known event, a suggestion of no event, and a function
    /// name highlighted otherwise or not at all, are each reported.
    #[test]
    fn a_wrong_event_warning_or_function_token_is_reported() {
        let known = |name: &str| name == "ProcessRollup2";
        // After a two-byte `é`, one UTF-16 unit: the range is read as bytes.
        let fault = |value: &str, suggestion: Option<&str>| {
            let text = format!("é | #event_simpleName={value}");
            event_fault(&text, &[warning(&text, value, suggestion)], &known)
        };
        assert_eq!(fault("Other", None), None);
        assert_eq!(fault("ProcessRollup", Some("ProcessRollup2")), None);
        // A name that holds a backtick is the whole name, not the known one
        // before it.
        assert_eq!(fault("\"ProcessRollup2`x\"", None), None);
        assert_eq!(
            fault("ProcessRollup2", None).as_deref(),
            Some("`ProcessRollup2` is a known event, and called unknown")
        );
        assert_eq!(
            fault("\"ProcessRollup2\"", None).as_deref(),
            Some("`ProcessRollup2` is a known event, and called unknown")
        );
        assert_eq!(
            fault("Process*", None).as_deref(),
            Some("`Process*` is a pattern, and called an unknown event")
        );
        assert_eq!(
            fault("Other", Some("xyzzy")).as_deref(),
            Some("`xyzzy` is suggested, and is no event")
        );
        // Only an unknown-event warning is held.
        let text = "#event_simpleName=ProcessRollup2";
        let mut other = warning(text, "ProcessRollup2", None);
        other.code = codes::CQL_PARSE_ERROR.to_owned();
        assert_eq!(event_fault(text, &[other], &known), None);
        let at = |text: &'static str, start: usize, end: usize| {
            named(text, span_to_range(text, ByteSpan::new(start, end)))
        };
        assert_eq!(at("é=\"a`b\"", 3, 8), Some("a`b"));
        assert_eq!(at("é=\"ab", 3, 6), Some("\"ab"));
        assert_eq!(at("é=ab\"", 3, 6), Some("ab\""));
        assert_eq!(
            named(
                "abc",
                Range::new(
                    opentide_core::Position::new(0, 2),
                    opentide_core::Position::new(0, 1)
                )
            ),
            None
        );
        let token = |start: usize, end: usize, capture: &str| HighlightToken {
            span: ByteSpan::new(start, end),
            range: Range::point(0, 0),
            capture: capture.to_owned(),
            token_type: 0,
        };
        assert_eq!(function_fault(&[(0, 5)], &[token(0, 5, "function")]), None);
        assert_eq!(
            function_fault(&[(0, 5)], &[token(0, 5, "function.builtin")]),
            None
        );
        assert!(function_fault(&[(0, 5)], &[token(0, 5, "variable")]).is_some());
        assert!(function_fault(&[(0, 5)], &[token(0, 4, "function")]).is_some());
        assert!(function_fault(&[(0, 5)], &[]).is_some());
    }
}
