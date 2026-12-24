//! Hover, completion and signature help.

use crate::catalog::Catalog;
use crate::catalog_model::{FunctionRow, ParamRow};
use crate::syntax::SyntaxKind as K;
use crate::{MAXSPAN_UNITS, cut, nav, parse_prepared};
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};

const SYNTAX_DOCS: &str = "https://www.elastic.co/docs/reference/query-languages/eql/eql-syntax";

/// Keywords and operators with a syntax-reference anchor, for hover.
const KEYWORDS: &[(&str, &str, &str)] = &[
    (
        "sequence",
        "Matches an ordered series of events.",
        "eql-sequences",
    ),
    (
        "sample",
        "Matches events that share join keys, in any order.",
        "eql-samples",
    ),
    (
        "by",
        "Join keys: events must share these field values.",
        "eql-by-keyword",
    ),
    (
        "maxspan",
        "Time span a sequence must fit in. Units: `ms`, `s`, `m`, `h`, `d`.",
        "eql-with-maxspan-keywords",
    ),
    (
        "until",
        "Expiration event: a sequence that has not completed when it matches is discarded.",
        "eql-until-keyword",
    ),
    (
        "runs",
        "Repeat the preceding sequence query `runs` times (1 to 100).",
        "eql-with-runs-statement",
    ),
    (
        "any",
        "Matches events of any category.",
        "eql-syntax-match-any-event-category",
    ),
    ("where", "Event condition.", "eql-basic-syntax"),
    (
        ":",
        "Case-insensitive equality with `*` and `?` wildcards. Same as `like~`.",
        "eql-syntax-comparison-operators",
    ),
    (
        "like",
        "Case-sensitive wildcard match.",
        "eql-syntax-pattern-comparison-keywords",
    ),
    (
        "like~",
        "Case-insensitive wildcard match.",
        "eql-syntax-pattern-comparison-keywords",
    ),
    (
        "regex",
        "Case-sensitive regular expression match.",
        "eql-syntax-pattern-comparison-keywords",
    ),
    (
        "regex~",
        "Case-insensitive regular expression match.",
        "eql-syntax-pattern-comparison-keywords",
    ),
    (
        "in",
        "Case-sensitive membership in a list.",
        "eql-syntax-lookup-operators",
    ),
    (
        "in~",
        "Case-insensitive membership in a list.",
        "eql-syntax-lookup-operators",
    ),
    (
        "![",
        "Missing event: the sequence matches only when no such event occurs. Needs `maxspan`.",
        "eql-missing-events",
    ),
    (
        "?",
        "Optional field: a missing field reads as `null` instead of failing the query.",
        "eql-syntax-optional-fields",
    ),
];

// ---- Hover ----------------------------------------------------------------

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let (parsed, _) = parse_prepared(source)?;
    let (word, parent) = nav::element_at(&parsed.syntax, offset, source);
    let catalog = Catalog::cached();
    if parent == Some(K::FUNCTION_CALL) {
        let name = word.trim_end_matches('~');
        if let Some(row) = catalog.function(name) {
            return Some(function_hover(row));
        }
    }
    if parent == Some(K::PIPE_STAGE)
        && let Some(row) = catalog.pipe(word)
    {
        let mut md = format!(
            "**{}** (pipe)\n\n```eql\n{}\n```\n\n{}",
            row.name, row.signature, row.docs
        );
        if let Some(c) = &row.citation {
            md.push_str(&format!("\n\n[Elastic docs]({c})"));
        }
        return Some(md);
    }
    KEYWORDS
        .iter()
        .find(|(k, _, _)| *k == word)
        .map(|(k, doc, anchor)| {
            format!("**`{k}`**\n\n{doc}\n\n[Elastic docs]({SYNTAX_DOCS}#{anchor})")
        })
}

/// ` _string | null_`, or nothing when the docs list no types.
fn types_suffix(p: &ParamRow) -> String {
    if p.types.is_empty() {
        String::new()
    } else {
        format!(" _{}_", p.types.join(" | "))
    }
}

/// One parameter's description and accepted types, for signature help.
fn parameter_doc(p: &ParamRow) -> String {
    format!("{}{}", p.docs, types_suffix(p)).trim().to_string()
}

fn function_hover(row: &FunctionRow) -> String {
    let mut md = format!(
        "**{}** (function)\n\n```eql\n{}\n```",
        row.name, row.signature
    );
    if !row.docs.is_empty() {
        md.push_str(&format!("\n\n{}", row.docs));
    }
    if !row.parameters.is_empty() {
        md.push_str("\n\n**Parameters**\n");
        for p in &row.parameters {
            let optional = if p.required { "" } else { " (optional)" };
            let types = types_suffix(p);
            let docs = if p.docs.is_empty() {
                String::new()
            } else {
                format!(" — {}", p.docs)
            };
            md.push_str(&format!("\n- `{}`{optional}{types}{docs}", p.name));
        }
    }
    if !row.returns.is_empty() {
        md.push_str(&format!("\n\n**Returns** _{}_", row.returns.join(" | ")));
    }
    if row.case_insensitive {
        md.push_str(&format!("\n\nCase-insensitive form: `{}~(...)`.", row.name));
    }
    if let Some(c) = &row.citation {
        md.push_str(&format!("\n\n[Elastic docs]({c})"));
    }
    md
}

// ---- Completion -----------------------------------------------------------

/// ECS `event.category` values, the usual EQL event categories.
const EVENT_CATEGORIES: &[&str] = &[
    "any",
    "api",
    "authentication",
    "configuration",
    "database",
    "driver",
    "email",
    "file",
    "host",
    "iam",
    "intrusion_detection",
    "library",
    "malware",
    "network",
    "package",
    "process",
    "registry",
    "session",
    "threat",
    "vulnerability",
    "web",
];

pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let catalog = Catalog::cached();
    let trimmed = before.trim_end();
    if trimmed.is_empty() {
        let mut items: Vec<CompletionItem> = ["sequence", "sample"]
            .iter()
            .map(|k| CompletionItem::new(*k, CompletionKind::Keyword))
            .collect();
        items.extend(
            EVENT_CATEGORIES
                .iter()
                .map(|c| CompletionItem::new(*c, CompletionKind::Type)),
        );
        return items;
    }
    if trimmed.ends_with('|') {
        return catalog
            .pipes
            .iter()
            .map(|p| {
                CompletionItem::new(p.name.clone(), CompletionKind::Command)
                    .with_detail(p.signature.clone())
                    .with_docs(p.docs.clone())
            })
            .collect();
    }
    if trimmed.ends_with('[') {
        return EVENT_CATEGORIES
            .iter()
            .map(|c| CompletionItem::new(*c, CompletionKind::Type))
            .collect();
    }
    if trimmed.ends_with("maxspan=") {
        return MAXSPAN_UNITS
            .iter()
            .map(|(u, _)| CompletionItem::new(format!("1{u}"), CompletionKind::Enum))
            .collect();
    }
    let mut items: Vec<CompletionItem> = catalog
        .functions
        .iter()
        .map(|f| {
            CompletionItem::new(f.name.clone(), CompletionKind::Function)
                .with_detail(f.signature.clone())
                .with_docs(function_hover(f))
        })
        .collect();
    for kw in [
        "and", "or", "not", "in", "in~", "like", "like~", "regex", "regex~", "where", "by", "with",
        "until",
    ] {
        items.push(CompletionItem::new(kw, CompletionKind::Keyword));
    }
    items.extend(
        fields_in(source)
            .into_iter()
            .map(|f| CompletionItem::new(f, CompletionKind::Property)),
    );
    items
}

fn fields_in(source: &str) -> Vec<String> {
    let Some((parsed, _)) = parse_prepared(source) else {
        return Vec::new();
    };
    let names: std::collections::BTreeSet<String> = parsed
        .syntax
        .descendants()
        .filter(|node| node.kind() == K::FIELD && !parsed.broken(nav::span(node)))
        .map(|node| nav::text(&node, source).trim_start_matches('?').to_string())
        .collect();
    names.into_iter().collect()
}

// ---- Signature help -------------------------------------------------------

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    // An offset inside a character (a decoded escape) has nothing to show.
    let offset = offset.min(source.len());
    let before = source.get(..offset)?;
    let (name, active) = innermost_call(source, before)?;
    let row = Catalog::cached().function(name.trim_end_matches('~'))?;
    let parameters: Vec<ParameterInformation> = row
        .parameters
        .iter()
        .map(|p| ParameterInformation {
            label: format!("<{}>", p.name),
            documentation: Some(parameter_doc(p)),
        })
        .collect();
    let active = active.min(parameters.len().saturating_sub(1) as u32);
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label: row.signature.clone(),
            documentation: Some(row.docs.clone()),
            parameters,
        }],
        active_signature: 0,
        active_parameter: active,
    })
}

/// The innermost call still open at the end of `before`, the start of
/// `source`, and the commas of its own list. They are the source's tokens: a
/// parenthesis or a comma in a string or a comment is text (#4635), also when
/// the string or the comment closes after the cursor.
fn innermost_call(source: &str, before: &str) -> Option<(String, u32)> {
    let mut stack: Vec<(usize, u32)> = Vec::new();
    for lexeme in crate::lexer::lex(source) {
        let start = usize::from(lexeme.range.start());
        if start >= before.len() {
            break;
        }
        match <crate::syntax::Lang as rowan::Language>::kind_from_raw(lexeme.kind) {
            K::L_PAREN => stack.push((start, 0)),
            K::R_PAREN => {
                stack.pop();
            }
            K::COMMA => {
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
            }
            // A string left open holds its line: the cursor is in it, or below it.
            K::ERROR_TOKEN
                if matches!(before.as_bytes()[start], b'"' | b'\'' | b'`')
                    && before
                        .get(start..)
                        .is_some_and(|rest| !rest.contains(['\n', '\r'])) =>
            {
                break;
            }
            _ => {}
        }
    }
    let (open, commas) = *stack.last()?;
    // `open` is a `(` byte, and the word before it starts on a char.
    let head = cut(before, 0, open);
    let name_start =
        opentide_core::word_start(head, |c| c.is_ascii_alphanumeric() || c == '_' || c == '~');
    let name = cut(head, name_start, head.len()).to_string();
    (!name.is_empty()).then_some((name, commas))
}
