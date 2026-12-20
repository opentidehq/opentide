//! YARA-L: what a finding covers is tied to the text (#3604).
//!
//! - `sources`: the event sources the backtest reads (`inspect::event_sources`)
//!   are tied to the tree: a rule with an `events` section has some; each
//!   source's variable starts with `$`, its values are quoted literals the text
//!   has; and a statement of the `events` section that is `$v.metadata.event_type
//!   = "X"` (or `log_type`) is among them.
//! - `escape`: a `yaral_string_escape` finding covers a `\` and the one
//!   character after it, which is none of the escapes a double-quoted string
//!   takes (`\\`, `\"`, `\n`, `\r`, `\t`), and its message names those two.

use opentide_core::{Diagnostic, LineIndex, codes};
use opentide_yaral::SyntaxKind;
use opentide_yaral::SyntaxNode;
use opentide_yaral::inspect::{event_sources, syntax_tree};

use crate::known;

/// The checks of the module's header on the findings of `text`.
pub fn exercise(text: &str, diagnostics: &[Diagnostic]) {
    if let Some(fault) = sources_fault(text) {
        known::fail(
            "yaral_sources",
            &format!("yaral_sources: {fault}: `{}`", text.escape_debug()),
        );
        return;
    }
    let lines = LineIndex::new(text);
    for d in diagnostics {
        if d.code != codes::YARAL_STRING_ESCAPE {
            continue;
        }
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        let Some(covered) = text.get(start..end) else {
            continue;
        };
        if let Some(fault) = escape_fault(covered, &d.message) {
            known::fail(
                "yaral_escape",
                &format!(
                    "yaral_escape: {start}..{end} (`{}`) of `{}`: {fault}",
                    covered.escape_debug(),
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// What an escape finding over `covered` with `message` says wrong, if it does.
fn escape_fault(covered: &str, message: &str) -> Option<&'static str> {
    let mut chars = covered.chars();
    let (Some('\\'), Some(next), None) = (chars.next(), chars.next(), chars.next()) else {
        return Some("the range is not a `\\` and one character");
    };
    if matches!(next, '\\' | '"' | 'n' | 'r' | 't') {
        return Some("the range is an escape a string takes");
    }
    if !message.starts_with(&format!("`{covered}` is not an escape")) {
        return Some("the message does not name what the range covers");
    }
    None
}

/// The first node of `kind` under `node`, itself included.
fn find(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    node.descendants().find(|n| n.kind() == kind)
}

/// `(variable, field path, literal)` of a statement `$v.a.b = "X"` of the `events`
/// section, read off the tree; `None` for any other statement.
fn equal_to_literal(statement: &SyntaxNode) -> Option<(String, String, String)> {
    if statement.kind() != SyntaxKind::COMPARISON {
        return None;
    }
    let mut operands = statement.children();
    let (left, right) = (operands.next()?, operands.next()?);
    let equals = statement
        .children_with_tokens()
        .filter_map(|e| e.as_token().cloned())
        .any(|token| token.text() == "=");
    if !equals || left.kind() != SyntaxKind::UDM_FIELD || right.kind() != SyntaxKind::LITERAL {
        return None;
    }
    let literal = right.text().to_string();
    if !literal.starts_with('"') {
        return None;
    }
    let variable = left
        .children()
        .find(|c| c.kind() == SyntaxKind::VARIABLE)?
        .text()
        .to_string();
    let path: Vec<String> = left
        .children()
        .filter(|c| c.kind() == SyntaxKind::MEMBER)
        .filter_map(|member| {
            member
                .children_with_tokens()
                .filter_map(|e| e.as_token().cloned())
                .find(|t| t.kind() == SyntaxKind::FIELD_NAME)
                .map(|t| t.text().to_owned())
        })
        .collect();
    Some((variable, path.join("."), literal))
}

/// What the event sources of `text` say wrong, if they do (the module's header).
fn sources_fault(text: &str) -> Option<String> {
    let root = syntax_tree(text);
    let events = root
        .as_ref()
        .and_then(|root| find(root, SyntaxKind::RULE_DECLARATION))
        .and_then(|rule| find(&rule, SyntaxKind::EVENTS_SECTION));
    let found = event_sources(text);
    let Some(events) = events else {
        return found.map(|_| "a text with no `events` section has event sources".to_owned());
    };
    let Some(found) = found else {
        return Some("a rule with an `events` section has no event sources".to_owned());
    };
    for source in &found {
        if !source.variable.starts_with('$') {
            return Some(format!("the variable `{}` has no `$`", source.variable));
        }
        for value in source.event_types.iter().chain(&source.log_types) {
            let literal = value.strip_suffix(" nocase").unwrap_or(value);
            if !literal.starts_with('"') || !text.contains(literal) {
                return Some(format!(
                    "`{}` is bound to `{value}`, no literal of the text",
                    source.variable
                ));
            }
        }
    }
    for statement in events.children() {
        let Some((variable, path, literal)) = equal_to_literal(&statement) else {
            continue;
        };
        let entry = found.iter().find(|source| source.variable == variable);
        let Some(entry) = entry else {
            return Some(format!("the statement binds `{variable}`, not a source"));
        };
        let values = match path.as_str() {
            "metadata.event_type" => Some(&entry.event_types),
            "metadata.log_type" => Some(&entry.log_types),
            _ => None,
        };
        if let Some(values) = values
            && !values.iter().any(|value| value.starts_with(&literal))
        {
            return Some(format!(
                "`{variable}.{path} = {literal}` is not among {values:?}"
            ));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The check fails on each kind of wrong finding and passes the right one.
    #[test]
    fn an_escape_finding_covers_a_backslash_and_the_character_it_does_not_escape() {
        let says = |c: &str| format!("`{c}` is not an escape: a double-quoted string takes …");
        assert_eq!(escape_fault("\\q", &says("\\q")), None);
        assert_eq!(escape_fault("\\é", &says("\\é")), None);
        for (covered, message) in [
            ("", says("")),
            ("\\", says("\\")),
            ("\\qx", says("\\qx")),
            ("q\\", says("q\\")),
            ("\\n", says("\\n")),
            ("\\q", says("\\w")),
        ] {
            assert!(
                escape_fault(covered, &message).is_some(),
                "{covered:?}: {message}"
            );
        }
    }

    /// The sources check passes a rule's bindings and fails what drops them.
    #[test]
    fn the_sources_are_the_bindings_of_the_events_section() {
        let rule =
            |events: &str| format!("rule r {{\n  events:\n{events}\n  condition:\n    $e\n}}\n");
        for text in [
            rule("    $e.metadata.event_type = \"A\"\n    $e.metadata.log_type = \"b\" nocase"),
            rule("    $e.principal.hostname = \"a\""),
            rule("    ($e.metadata.event_type = \"A\" or $e.metadata.event_type = \"B\")"),
            "not a rule".to_owned(),
            String::new(),
        ] {
            assert_eq!(sources_fault(&text), None, "{text}");
        }
        let bound = rule("    $e.metadata.event_type = \"A\"");
        let tree = syntax_tree(&bound).expect("parses");
        let statement = find(&tree, SyntaxKind::COMPARISON).expect("a comparison");
        assert_eq!(
            equal_to_literal(&statement),
            Some((
                "$e".to_owned(),
                "metadata.event_type".to_owned(),
                "\"A\"".to_owned()
            ))
        );
    }

    /// The real analysis passes, on an ASCII and a multi-byte character.
    #[test]
    fn the_real_findings_pass() {
        let text = "rule r {\n  meta:\n    author = \"a\"\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n    $e.principal.hostname = \"a\\qb\\éc\"\n  condition:\n    $e\n}\n";
        let found = opentide_yaral::analyze(text).diagnostics;
        assert_eq!(
            found
                .iter()
                .filter(|d| d.code == codes::YARAL_STRING_ESCAPE)
                .count(),
            2,
            "{found:?}"
        );
        exercise(text, &found);
    }
}
