//! CrowdStrike CQL: findings and tokens tied to the catalog and to the lexer
//! (#3603).
//!
//! The target's other checks hold for an event warning on a name the catalog
//! has, a suggestion that names nothing, and a function name highlighted as
//! anything: each is still a range in the text. These hold them to what the
//! catalog and the lexer say, in the direction a working engine never breaks,
//! on any input:
//!
//! - `cql_event`: a `cql_unknown_event` warning never names an event the
//!   catalog has, nor a pattern (`Process*` names no one event), and what it
//!   suggests instead is one.
//! - `cql_function`: in a query with no syntax error, each name the lexer reads
//!   as a function's (a word that touches its `(`) is highlighted as a function
//!   (`function`, or `function.builtin` for one of the catalog's).

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, codes};
use opentide_cql::SyntaxKind;
use opentide_cql::catalog::Catalog;

use crate::known;

/// The checks of the module's header on the analysis of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    let catalog = Catalog::cached();
    let known_event = |name: &str| catalog.event(name).is_some();
    if let Some(fault) = event_fault(diagnostics, &known_event) {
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

/// The name a `cql_unknown_event` message is about: its first `` `…` ``.
fn named(message: &str) -> Option<&str> {
    let (_, rest) = message.split_once('`')?;
    rest.split_once('`').map(|(name, _)| name)
}

/// An unknown-event warning on an event `known` says is one, or whose
/// suggestion is none.
fn event_fault(diagnostics: &[Diagnostic], known: &dyn Fn(&str) -> bool) -> Option<String> {
    for d in diagnostics
        .iter()
        .filter(|d| d.code == codes::CQL_UNKNOWN_EVENT)
    {
        if let Some(name) = named(&d.message) {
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
    use opentide_core::{ByteSpan, Range};

    use super::*;

    fn warning(name: &str, suggestion: Option<&str>) -> Diagnostic {
        let d = Diagnostic::warning(
            codes::CQL_UNKNOWN_EVENT,
            format!("`{name}` is not a Falcon event the engine knows"),
            Range::point(0, 0),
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
        assert_eq!(event_fault(&response.diagnostics, &known_event), None);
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

    /// A warning on a known event, a suggestion of no event, and a function
    /// name highlighted otherwise or not at all, are each reported.
    #[test]
    fn a_wrong_event_warning_or_function_token_is_reported() {
        let known = |name: &str| name == "ProcessRollup2";
        assert_eq!(event_fault(&[warning("Other", None)], &known), None);
        assert_eq!(
            event_fault(&[warning("ProcessRollup", Some("ProcessRollup2"))], &known),
            None
        );
        assert!(event_fault(&[warning("ProcessRollup2", None)], &known).is_some());
        assert!(event_fault(&[warning("Process*", None)], &known).is_some());
        assert!(event_fault(&[warning("Other", Some("xyzzy"))], &known).is_some());
        assert_eq!(named("`a` b `c`"), Some("a"));
        assert_eq!(named("no name"), None);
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
