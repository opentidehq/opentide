//! The tokens of the fields of a platform block that are no query language (#1919).
//!
//! A query has an engine (`platform_field_language`), whose tokens colour it. Some fields have a
//! syntax of their own that is not a language: Graylog's aggregation condition
//! (`avg(took_ms) > 5 AND NOT count() < 2`), Datadog's case condition (`failed > 10 && ok < 3`)
//! and Datadog's `message` template (`{{severity}}`, `{{#is_match ...}}`). [`platform_field_syntax`]
//! is the hook of the platform model: the path of a field inside a block says which syntax its
//! value has, as `platform_field_language` says which language, and [`field_spans`] reads
//! every such value of a document into semantic-token spans, in host coordinates, through the
//! same YAML scalar reader the injections use. The lexers are the model's own: the condition
//! grammars of `opentide-schema` (the ones deploy compiles with) and
//! [`opentide_datadog::template`], whose vocabulary is the template-variable catalogue. A
//! platform whose block has no such field (Exabeam's strings are queries and durations) answers
//! `None`.

use crate::tide::span_map::host_escape_end;
use crate::tide::yaml_keys::keys_of;
use crate::tide::yaml_scalar::Scalar;
use opentide_core::ByteSpan;
use opentide_core::tree::Node;
use opentide_highlight::Capture;
use opentide_schema::objects::platform::{datadog, graylog};
use opentide_schema::platforms::PlatformId;

/// The syntax of a field's value, when it is no query language.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldSyntax {
    /// `configurations.graylog.aggregation.condition` (graylog-1.0, "Condition grammar").
    GraylogCondition,
    /// `configurations.datadog.cases[].condition` (the RFC's §5.8).
    DatadogCondition,
    /// `configurations.datadog.message`: Markdown with Datadog template variables.
    DatadogTemplate,
}

/// The syntax of the field at `field` (a path inside the platform's block, list items by index)
/// of a `platform` block, when the path alone says it. The counterpart of
/// [`crate::tide::platform_field_language`] for the values that are not queries; every built-in
/// platform answers, so a new one cannot be left out.
#[must_use]
pub fn platform_field_syntax(platform: PlatformId, field: &[&str]) -> Option<FieldSyntax> {
    match platform {
        PlatformId::Graylog => {
            matches!(field, ["aggregation", "condition"]).then_some(FieldSyntax::GraylogCondition)
        }
        PlatformId::Datadog => match field {
            ["message"] => Some(FieldSyntax::DatadogTemplate),
            ["cases", item, "condition"]
                if !item.is_empty() && item.bytes().all(|b| b.is_ascii_digit()) =>
            {
                Some(FieldSyntax::DatadogCondition)
            }
            _ => None,
        },
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::SentinelOne
        | PlatformId::Crowdstrike
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Rapid7 => None,
    }
}

/// Whether [`platform_field_syntax`] names a field of `platform`'s block.
const fn has_field_syntax(platform: PlatformId) -> bool {
    match platform {
        PlatformId::Graylog | PlatformId::Datadog => true,
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::SentinelOne
        | PlatformId::Crowdstrike
        | PlatformId::Harfanglab
        | PlatformId::CarbonBlackCloud
        | PlatformId::Elastic
        | PlatformId::Sysdig
        | PlatformId::Bitdefender
        | PlatformId::Exabeam
        | PlatformId::GoogleSecops
        | PlatformId::Rapid7 => false,
    }
}

/// Whether `source` names a platform whose block holds such a field: one that names none of them
/// skips the key pass.
fn may_hold_field_syntax(source: &str) -> bool {
    PlatformId::ALL
        .iter()
        .any(|&platform| has_field_syntax(platform) && source.contains(platform.as_str()))
}

/// One field's value in the document: the source span it occupies, and the semantic-token spans
/// inside it.
#[derive(Debug, Clone)]
pub(crate) struct FieldTokens {
    /// The whole value: what the generic scalar highlighting leaves alone.
    pub host: ByteSpan,
    /// The tokens, sorted and not overlapping.
    pub spans: Vec<(ByteSpan, &'static str)>,
}

/// The tokens of every field of `source`, which loads as `root`, that [`platform_field_syntax`]
/// names, in source order. A value whose place is not known has none.
pub(crate) fn field_spans(source: &str, root: Node<'_>) -> Vec<FieldTokens> {
    if !may_hold_field_syntax(source) {
        return Vec::new();
    }
    keys_of(source, Some(root))
        .iter()
        .filter_map(|key| {
            let path: Vec<&str> = key.path.iter().map(String::as_str).collect();
            let ["configurations", platform, field @ ..] = path.as_slice() else {
                return None;
            };
            let syntax = platform_field_syntax(PlatformId::parse(platform)?, field)?;
            let scalar = key.read(source).filter(Scalar::is_placed)?;
            tokens_of(&scalar, syntax)
        })
        .collect()
}

fn tokens_of(scalar: &Scalar, syntax: FieldSyntax) -> Option<FieldTokens> {
    let text = scalar.text().trim_end_matches(['\n', '\r']);
    let lead = text.len() - text.trim_start_matches(['\n', '\r']).len();
    let text = text.trim_start_matches(['\n', '\r']);
    if text.trim().is_empty() {
        return None;
    }
    let start = *scalar.map().get(lead)?;
    // The scalar ends after every byte it maps (`ScalarBuf`'s `map_ok`): the value's end is its own.
    let end = scalar.end();
    let host = |from: usize, to: usize| -> Option<ByteSpan> {
        let first = *scalar.map().get(lead + from)?;
        let last = host_escape_end(scalar.escapes(), *scalar.map().get(lead + to - 1)?);
        // With `from < to` (the filter below) the map never goes back and `host_escape_end` is past
        // its byte (both proved): `first < last`, so the span is never empty.
        Some(ByteSpan::new(first, last))
    };
    let mut tokens: Vec<(usize, usize, Capture)> = match syntax {
        FieldSyntax::GraylogCondition => graylog::condition::lex(text)
            .into_iter()
            .map(|t| (t.start, t.end, graylog_capture(t.class)))
            .collect(),
        FieldSyntax::DatadogCondition => datadog::condition::lex(text)
            .into_iter()
            .map(|t| (t.start, t.end, datadog_capture(t.class)))
            .collect(),
        FieldSyntax::DatadogTemplate => template_tokens(text),
    };
    tokens.sort_by_key(|t| (t.0, t.1));
    let spans = tokens
        .into_iter()
        .filter(|(from, to, _)| one_line_token(text, *from, *to))
        .filter_map(|(from, to, capture)| Some((host(from, to)?, capture.name())))
        .collect();
    Some(FieldTokens {
        host: ByteSpan::new(start, end),
        spans,
    })
}

/// Whether `from..to` is a token of `text` to colour: not empty, inside the text on character
/// boundaries, and on one line (a colour does not span a line break).
fn one_line_token(text: &str, from: usize, to: usize) -> bool {
    from < to && !text.get(from..to).unwrap_or("\n").contains(['\n', '\r'])
}

fn graylog_capture(class: graylog::condition::TokenClass) -> Capture {
    use graylog::condition::TokenClass as C;
    match class {
        C::Keyword => Capture::KEYWORD,
        C::Function => Capture::FUNCTION_BUILTIN,
        C::UnknownFunction => Capture::FUNCTION,
        C::Field => Capture::PROPERTY,
        C::Number => Capture::NUMBER,
        C::Operator => Capture::OPERATOR,
        C::Bracket => Capture::BRACKET,
        C::Delimiter => Capture::DELIMITER,
    }
}

fn datadog_capture(class: datadog::condition::TokenClass) -> Capture {
    use datadog::condition::TokenClass as C;
    match class {
        // A query's name, as the case refers to it.
        C::QueryName | C::BadName => Capture::VARIABLE,
        C::Number => Capture::NUMBER,
        C::Comparison | C::Logic => Capture::OPERATOR,
        C::Paren => Capture::BRACKET,
    }
}

/// A message's tokens, and its plain text as strings: the text of a message is what the generic
/// scalar highlighting coloured as a string before.
fn template_tokens(text: &str) -> Vec<(usize, usize, Capture)> {
    use opentide_datadog::template::{TemplateClass as C, tokens};
    let found = tokens(text);
    let mut out: Vec<(usize, usize, Capture)> = found
        .iter()
        .filter_map(|t| {
            let capture = match t.class {
                // No colour: the typo is the one tag that stays plain.
                C::Unknown => return None,
                C::Brace => Capture::BRACKET,
                C::Comment => Capture::COMMENT,
                C::Variable => Capture::VARIABLE,
                C::Property => Capture::PROPERTY,
                C::Keyword => Capture::KEYWORD,
                C::Function => Capture::FUNCTION_BUILTIN,
                C::String => Capture::STRING,
                C::Number => Capture::NUMBER,
            };
            Some((t.start, t.end, capture))
        })
        .collect();
    // Each word of the text between tags, and of the unread text of a raw block.
    let covered = found.iter().map(|t| (t.start, t.end));
    let mut cursor = 0;
    let gap = |from: usize, to: usize, out: &mut Vec<(usize, usize, Capture)>| {
        let mut word: Option<usize> = None;
        for (i, c) in text.get(from..to).unwrap_or("").char_indices() {
            match (c.is_whitespace(), word) {
                (false, None) => word = Some(from + i),
                (true, Some(w)) => {
                    out.push((w, from + i, Capture::STRING));
                    word = None;
                }
                _ => {}
            }
        }
        if let Some(w) = word {
            out.push((w, to, Capture::STRING));
        }
    };
    for (start, end) in covered {
        gap(cursor, start, &mut out);
        cursor = end;
    }
    gap(cursor, text.len(), &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const DATADOG: &str =
        "configurations:\n  datadog:\n    cases:\n      - condition: failed > 10 && ok < 3\n";

    fn named(source: &str) -> Vec<(&str, &'static str)> {
        let root = crate::tide::yaml::parse(source).unwrap();
        field_spans(source, root.node())
            .into_iter()
            .flat_map(|f| f.spans)
            .map(|(span, capture)| (source.get(span.start..span.end).unwrap_or(""), capture))
            .collect()
    }

    #[test]
    fn only_a_document_naming_graylog_or_datadog_is_read_for_field_syntax() {
        assert!(may_hold_field_syntax("configurations:\n  graylog:\n"));
        assert!(may_hold_field_syntax(DATADOG));
        assert!(!may_hold_field_syntax("configurations:\n  sentinel:\n"));
    }

    #[test]
    fn a_token_to_colour_is_not_empty_in_range_and_on_one_line() {
        assert!(one_line_token("ab cd", 0, 2));
        assert!(one_line_token("ab cd", 3, 5));
        // Empty, or backwards.
        assert!(!one_line_token("ab cd", 1, 1));
        assert!(!one_line_token("ab cd", 2, 1));
        // Across a line break.
        assert!(!one_line_token("ab\ncd", 0, 5));
        assert!(!one_line_token("ab\ncd", 1, 4));
        // Past the text, or inside a character.
        assert!(!one_line_token("ab", 0, 3));
        assert!(!one_line_token("é", 0, 1));
    }

    #[test]
    fn the_platform_model_names_the_fields() {
        assert_eq!(
            platform_field_syntax(PlatformId::Graylog, &["aggregation", "condition"]),
            Some(FieldSyntax::GraylogCondition)
        );
        assert_eq!(
            platform_field_syntax(PlatformId::Datadog, &["cases", "0", "condition"]),
            Some(FieldSyntax::DatadogCondition)
        );
        assert_eq!(
            platform_field_syntax(PlatformId::Datadog, &["message"]),
            Some(FieldSyntax::DatadogTemplate)
        );
        // A query is a language, not a syntax; an index is digits; Exabeam has none.
        assert_eq!(
            platform_field_syntax(PlatformId::Datadog, &["queries", "0", "query"]),
            None
        );
        assert_eq!(
            platform_field_syntax(PlatformId::Datadog, &["cases", "x", "condition"]),
            None
        );
        assert_eq!(
            platform_field_syntax(PlatformId::Exabeam, &["sequences", "0", "query"]),
            None
        );
    }

    #[test]
    fn a_case_condition_is_read_in_host_coordinates() {
        assert_eq!(
            named(DATADOG),
            [
                ("failed", "variable"),
                (">", "operator"),
                ("10", "number"),
                ("&&", "operator"),
                ("ok", "variable"),
                ("<", "operator"),
                ("3", "number"),
            ]
        );
    }

    #[test]
    fn a_message_block_scalar_keeps_its_text_as_strings() {
        let source = "configurations:\n  datadog:\n    message: |\n      Login by {{@usr.id}} ({{severity}}).\n      {{#is_match \"@a\" \"b\"}}x{{/is_match}}\n";
        let found = named(source);
        assert!(found.contains(&("@usr.id", "property")));
        assert!(found.contains(&("severity", "variable")));
        assert!(found.contains(&("#is_match", "keyword")));
        assert!(found.contains(&("Login", "string")));
        assert!(found.contains(&("(", "string")));
        assert!(found.contains(&(").", "string")));
        assert!(found.contains(&("x", "string")));
        // Nothing on the key or the block header.
        assert!(
            !found
                .iter()
                .any(|(t, _)| t.contains("message") || *t == "|")
        );
    }

    #[test]
    fn graylog_conditions_and_other_blocks() {
        let source = "configurations:\n  graylog:\n    aggregation:\n      condition: \"avg(took_ms) > 5 AND NOT count() < 2\"\n";
        let found = named(source);
        assert_eq!(found[0], ("avg", "function.builtin"));
        assert!(found.contains(&("took_ms", "property")));
        assert!(found.contains(&("AND", "keyword")));
        // A `condition` that is another platform's field, or outside a block, is not read.
        assert!(named("configurations:\n  sysdig:\n    condition: a and b\n").is_empty());
        assert!(named("condition: a and b\nmessage: hi {{x}}\n").is_empty());
    }

    /// #3378: a lone `\r` breaks a line too: a token across one is not coloured.
    #[test]
    fn a_token_across_a_lone_cr_is_not_on_one_line() {
        assert!(!one_line_token("a\rb", 0, 3));
        assert!(!one_line_token("a\r\nb", 0, 4));
        assert!(one_line_token("a\rb", 0, 1));
    }
}
