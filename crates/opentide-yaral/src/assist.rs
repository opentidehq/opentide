//! Editor features for YARA-L: hover with the UDM type and Google's function
//! documentation, completion of UDM paths, enum values and functions, and
//! signature help. Offsets are bytes; the host converts editor positions.

use crate::catalog::{Field, Function, Functions, Segment, TypeKind, Udm, is_keyword};
use crate::syntax::name_text;
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};

/// Outcome names Google gives a meaning (yara-l-1.0 "outcome").
const PLATFORM_OUTCOMES: &[(&str, &str)] = &[
    (
        "$risk_score",
        "The alert's risk score, stored in `security_result.risk_score`. Google defaults it to 40 on an alerting rule and 15 otherwise.",
    ),
    (
        "$risk_entity_to_score",
        "The user or asset the risk score is attributed to.",
    ),
    (
        "$suppression_key",
        "The key `options: suppression_window` suppresses on, for single-event rules.",
    ),
];

const SECTIONS: &[&str] = &[
    "meta",
    "setup",
    "events",
    "match",
    "outcome",
    "condition",
    "options",
    "export",
    "dedup",
    "order",
    "limit",
    "select",
    "unselect",
];

fn type_label(udm: &Udm, field: &Field) -> String {
    let base = match udm.kind_of(field) {
        TypeKind::Enum(name, _) => format!("enum {name}"),
        TypeKind::Message(m) => m.name.clone(),
        TypeKind::Scalar(s) => s.to_string(),
        TypeKind::Free => {
            if field.ty.is_empty() {
                "unspecified".to_string()
            } else {
                field.ty.clone()
            }
        }
    };
    if field.repeated {
        format!("repeated {base}")
    } else {
        base
    }
}

fn function_markdown(f: &Function) -> String {
    let mut out = format!("```yaral\n{}\n```\n\n", f.signature);
    if !f.summary.is_empty() {
        out.push_str(&f.summary);
        out.push_str("\n\n");
    }
    if let Some(result) = &f.result {
        out.push_str(&format!("Returns `{result}`. "));
    }
    if !f.availability.is_empty() {
        out.push_str(&format!("Available in: {}.", f.availability.join(", ")));
    }
    if !f.url.is_empty() {
        out.push_str(&format!("\n\n[Google SecOps documentation]({})", f.url));
    }
    out
}

fn field_markdown(udm: &Udm, path: &str, field: &Field) -> String {
    let mut out = format!("**{path}**: `{}`", type_label(udm, field));
    if field.deprecated {
        out.push_str(" (deprecated)");
    }
    if let Some(doc) = field.doc.as_deref().filter(|d| !d.is_empty()) {
        out.push_str("\n\n");
        out.push_str(doc);
    }
    if let TypeKind::Enum(_, values) = udm.kind_of(field) {
        let shown: Vec<String> = values.iter().take(12).map(|v| format!("`{v}`")).collect();
        let more = if values.len() > 12 {
            format!(", and {} more", values.len() - 12)
        } else {
            String::new()
        };
        out.push_str(&format!("\n\nValues: {}{more}.", shown.join(", ")));
    }
    out
}

/// The token that holds the byte at `offset`, as rowan's
/// `token_at_offset(offset).right_biased()` finds it, but in a loop: rowan
/// descends by recursion, one frame per level, and a tree at the depth limit
/// overflowed a 1 MB stack.
fn token_at(
    root: &crate::syntax::SyntaxNode,
    offset: rowan::TextSize,
) -> Option<crate::syntax::SyntaxToken> {
    let mut node = root.clone();
    loop {
        let child = node.children_with_tokens().find(|c| {
            let r = c.text_range();
            r.start() <= offset && offset < r.end()
        })?;
        match child {
            rowan::NodeOrToken::Token(token) => return Some(token),
            rowan::NodeOrToken::Node(inner) => node = inner,
        }
    }
}

/// Hover at byte `offset`.
pub fn hover(source: &str, offset: usize) -> Option<String> {
    use crate::syntax::{SyntaxKind as K, SyntaxNode};
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset.min(source.len())) || offset >= source.len() {
        return None;
    }
    let root = SyntaxNode::new_root(crate::parser::parse(source).green);
    let at = rowan::TextSize::try_from(offset).ok()?;
    let token = token_at(&root, at)?;
    let parent = token.parent()?;
    match (token.kind(), parent.kind()) {
        (K::FIELD_NAME | K::IDENT, K::MEMBER | K::BARE_FIELD) => {
            let field = if parent.kind() == K::MEMBER {
                parent.parent()?
            } else {
                parent
            };
            if !matches!(field.kind(), K::UDM_FIELD | K::BARE_FIELD) {
                return None;
            }
            let start = usize::from(token.text_range().start());
            let mut segs = Vec::new();
            for (i, s) in crate::check::field_segments(&field).into_iter().enumerate() {
                let past = match &s {
                    Segment::Name(_, at) | Segment::Key(at) | Segment::Position(at) => at.0 > start,
                };
                if past && (i > 0 || field.kind() == K::UDM_FIELD) {
                    break;
                }
                segs.push(s);
            }
            let udm = Udm::cached();
            let path: Vec<&str> = segs
                .iter()
                .filter_map(|s| match s {
                    Segment::Name(n, _) => Some(n.as_str()),
                    _ => None,
                })
                .collect();
            if path.len() == 1
                && let Some((name, doc)) = Udm::SOURCES.iter().find(|(n, _)| *n == path[0])
            {
                return Some(format!("**{name}**: {doc}"));
            }
            let resolution = udm.resolve(&segs);
            let field_row = resolution.field?;
            if resolution.unknown.is_some() {
                return None;
            }
            Some(field_markdown(udm, &path.join("."), field_row))
        }
        (K::IDENT | K::FIELD_NAME | K::ACCESS_DOT, K::FUNCTION_NAME) => {
            let name = name_text(&parent);
            Functions::cached().get(&name).map(function_markdown)
        }
        (K::VAR_TOKEN, _) => {
            let name = token.text();
            PLATFORM_OUTCOMES
                .iter()
                .find(|(n, _)| {
                    *n == name
                        || (name.starts_with("$risk_entity_to_score_")
                            && *n == "$risk_entity_to_score")
                })
                .map(|(n, doc)| format!("**{n}**: {doc}"))
        }
        (K::REF_LIST_TOKEN, _) => Some(format!(
            "**{}**: a reference list. Google retires reference lists in 2027: use a data table (`%table.column`). Its contents live in the tenant.",
            token.text()
        )),
        _ => None,
    }
}

/// The path being typed before `offset`: its root and its complete
/// segments, and the partial last segment.
struct Typed {
    root: String,
    segments: Vec<Segment>,
    partial: String,
}

fn typed_path(before: &str) -> Option<Typed> {
    let start = before
        .char_indices()
        .rev()
        .take_while(|(_, c)| {
            c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$' | '[' | ']' | '"')
        })
        .last()
        .map(|(i, _)| i)?;
    let token = crate::cut(before, start, before.len());
    if !token.contains('.') {
        return None;
    }
    let (head, partial) = token.rsplit_once('.')?;
    let mut parts = head.split('.');
    let root = parts.next()?.to_string();
    let mut segments = Vec::new();
    let push_name = |name: &str, segments: &mut Vec<Segment>| {
        let (name, rest) = name.split_once('[').map_or((name, ""), |(n, r)| (n, r));
        if !name.is_empty() {
            segments.push(Segment::Name(name.to_string(), (0, 0)));
        }
        for index in rest.split('[') {
            let index = index.trim_end_matches(']');
            if index.is_empty() {
                continue;
            }
            if index.starts_with('"') {
                segments.push(Segment::Key((0, 0)));
            } else {
                segments.push(Segment::Position((0, 0)));
            }
        }
    };
    if !root.starts_with('$') {
        push_name(&root, &mut segments);
    } else if let Some((_, rest)) = root.split_once('[') {
        push_name(&format!("[{rest}"), &mut segments);
    }
    for part in parts {
        push_name(part, &mut segments);
    }
    Some(Typed {
        root,
        segments,
        partial: partial.to_string(),
    })
}

fn field_item(udm: &Udm, field: &Field) -> CompletionItem {
    let mut item = CompletionItem::new(field.name.clone(), CompletionKind::Field)
        .with_detail(type_label(udm, field));
    if let Some(doc) = field.doc.as_deref().filter(|d| !d.is_empty()) {
        item = item.with_docs(doc.to_string());
    }
    item
}

/// Completion at byte `offset`.
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset) else {
        return Vec::new();
    };
    let line = before.rsplit('\n').next().unwrap_or(before);
    let udm = Udm::cached();
    let functions = Functions::cached();

    // An enum value after `<path> =` or `<path> !=`.
    if let Some(items) = enum_values(line) {
        return items;
    }

    if let Some(typed) = typed_path(line) {
        // A function of a namespace: `strings.`.
        if !typed.root.starts_with('$')
            && typed.segments.len() == 1
            && functions.is_namespace(&typed.root)
        {
            return functions
                .in_namespace(&typed.root)
                .map(|f| {
                    CompletionItem::new(f.short_name().to_string(), CompletionKind::Function)
                        .with_detail(f.signature.clone())
                        .with_docs(function_markdown(f))
                })
                .collect();
        }
        let mut items = Vec::new();
        if typed.segments.is_empty() {
            for (name, doc) in Udm::SOURCES {
                items.push(
                    CompletionItem::new(*name, CompletionKind::Module).with_detail(doc.to_string()),
                );
            }
        }
        if let Some(message) = udm.members(&typed.segments) {
            items.extend(message.fields.iter().map(|f| field_item(udm, f)));
        }
        let _ = &typed.partial;
        return items;
    }

    // Anything else: sections at the start of a line, keywords, functions,
    // the variables the text already uses.
    let mut items = Vec::new();
    let at_line_start = line
        .trim_start()
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_');
    if at_line_start {
        for s in SECTIONS {
            items.push(CompletionItem::new(
                format!("{s}:"),
                CompletionKind::Keyword,
            ));
        }
    }
    for kw in [
        "and", "or", "not", "nocase", "in", "regex", "cidr", "any", "all", "over", "by", "before",
        "after", "if", "of", "true", "false",
    ] {
        items.push(CompletionItem::new(kw, CompletionKind::Keyword));
    }
    let mut namespaces: Vec<&str> = functions
        .all()
        .filter_map(|f| f.namespace.as_deref())
        .collect();
    namespaces.sort_unstable();
    namespaces.dedup();
    for ns in namespaces {
        items.push(
            CompletionItem::new(ns, CompletionKind::Module)
                .with_detail("YARA-L function namespace"),
        );
    }
    for f in functions.all().filter(|f| f.namespace.is_none()) {
        items.push(
            CompletionItem::new(f.name.clone(), CompletionKind::Function)
                .with_detail(f.signature.clone())
                .with_docs(function_markdown(f)),
        );
    }
    let mut seen = std::collections::BTreeSet::new();
    for word in source.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '$')) {
        let variable = word
            .strip_prefix('$')
            .is_some_and(|name| !name.is_empty() && !is_keyword(name));
        if variable && seen.insert(word) {
            items.push(CompletionItem::new(word, CompletionKind::Variable));
        }
    }
    items
}

/// The values of the enumerated field compared on `line`, if the cursor is
/// where its value goes.
fn enum_values(line: &str) -> Option<Vec<CompletionItem>> {
    let trimmed = line.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
    let quoted = trimmed.ends_with('"');
    let trimmed = trimmed.trim_end_matches('"').trim_end();
    let trimmed = trimmed
        .strip_suffix("!=")
        .or_else(|| trimmed.strip_suffix('='))?
        .trim_end();
    let typed = typed_path(&format!("{trimmed}.x"))?;
    let mut segments = typed.segments;
    if let Some(Segment::Name(last, _)) = segments.last()
        && last == "x"
    {
        segments.pop();
    }
    let resolution = Udm::cached().resolve(&segments);
    let Some(TypeKind::Enum(name, values)) = resolution.kind else {
        return None;
    };
    Some(
        values
            .iter()
            .map(|v| {
                let label = if quoted {
                    v.clone()
                } else {
                    format!("\"{v}\"")
                };
                CompletionItem::new(label, CompletionKind::Enum).with_detail(name.to_string())
            })
            .collect(),
    )
}

#[cfg(test)]
thread_local! {
    /// The lexemes `signature_help`'s walks looked at on this thread (`walked`).
    static WALK_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts one lexeme a walk of `signature_help` looks at, for the test that holds a request to
/// work linear in the text: counted, not timed. The lex itself is proved linear (the lexer's
/// read bounds), and the cursor's line start is one `rfind`.
#[inline]
fn walked() {
    #[cfg(test)]
    WALK_STEPS.with(|n| n.set(n.get() + 1));
}

/// Whether a lexeme of `kind` is trivia.
fn is_trivia(kind: rowan::SyntaxKind) -> bool {
    use crate::syntax::SyntaxKind as K;
    matches!(K::from_raw(kind), K::WHITESPACE | K::COMMENT)
}

/// Whether a lexeme of `kind` ends an operand, as the lexer's context reads
/// it (`lexer::ends_operand`, the list `Context::after` keeps): a `/` after
/// one is a division, after any other token the start of a regular
/// expression. A closer ends one too (`Context::after` sets it apart), and so
/// does a path's field name, which the lexer read as the name or keyword it
/// was before `mark_paths` re-kinded it.
fn ends_operand(kind: rowan::SyntaxKind) -> bool {
    use crate::syntax::SyntaxKind as K;
    let kind = K::from_raw(kind);
    crate::lexer::ends_operand(kind) || matches!(kind, K::R_PAREN | K::R_BRACK | K::FIELD_NAME)
}

/// Signature help at byte `offset`: the call whose parentheses hold it.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a call has far fewer than 2^32 arguments"
)]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    // The lexer's lexemes before the cursor, walked back: a string, a regular
    // expression or a comment is one lexeme, so a quote, a `(` or a `,`
    // inside one is never read as code (a byte scan toggled at every `"`,
    // escaped ones included).
    use crate::syntax::SyntaxKind as K;
    let lexemes = crate::lexer::lex(source);
    let bounds =
        |l: &opentide_parse::Lexeme| (usize::from(l.range.start()), usize::from(l.range.end()));
    let before = lexemes.partition_point(|l| bounds(l).1 <= offset);
    if let Some(l) = lexemes.get(before)
        && bounds(l).0 < offset
        && matches!(
            K::from_raw(l.kind),
            K::STRING | K::RAW_STRING | K::REGEX_LIT | K::COMMENT
        )
    {
        // Inside a literal or a comment: no call around the cursor.
        return None;
    }
    // A line comment that ends at the cursor holds it: the cursor is at the
    // end of its line, or of the text.
    if let Some(l) = before.checked_sub(1).and_then(|k| lexemes.get(k))
        && K::from_raw(l.kind) == K::COMMENT
        && bounds(l).1 == offset
        && source.as_bytes().get(bounds(l).0 + 1) == Some(&b'/')
    {
        return None;
    }
    // A string or a regular expression being typed. The lexer makes an error
    // token of a `"` whose scan found no close, and a `/` of a regular
    // expression whose scan found none (a `/` where an operand is due, as the
    // lexer's context reads it: after no operand), and both stop at a line
    // break; so the rest of the cursor's line from the first such token is its
    // text, not code. One pass back over the cursor's line.
    let from = crate::cut(source, 0, offset)
        .rfind('\n')
        .map_or(0, |n| lexemes.partition_point(|l| bounds(l).1 <= n))
        .min(before);
    let mut operand = from
        .checked_sub(1)
        .and_then(|k| {
            lexemes[..=k].iter().rev().find(|l| {
                walked();
                !is_trivia(l.kind)
            })
        })
        .is_some_and(|l| ends_operand(l.kind));
    let mut cut = before;
    for (k, l) in lexemes[from..before].iter().enumerate() {
        walked();
        let kind = K::from_raw(l.kind);
        let unclosed = match kind {
            K::ERROR_TOKEN => source.as_bytes().get(bounds(l).0) == Some(&b'"'),
            K::SLASH => !operand,
            _ => false,
        };
        if unclosed {
            cut = from + k;
            break;
        }
        if !is_trivia(l.kind) {
            operand = ends_operand(l.kind);
        }
    }
    // A backquoted string or a block comment never closed runs to the end of
    // the text (the lexer makes an error token of its opening byte), so the
    // cursor is in it whatever line it opened on: a raw string's text is cut
    // off, and inside a comment there is no call to show.
    if let Some(k) = lexemes[..cut].iter().position(|l| {
        walked();
        let at = bounds(l).0;
        K::from_raw(l.kind) == K::ERROR_TOKEN
            && (source.as_bytes().get(at) == Some(&b'`')
                || source.as_bytes().get(at..at + 2) == Some(b"/*"))
    }) {
        if source.as_bytes().get(bounds(&lexemes[k]).0) == Some(&b'/') {
            return None;
        }
        cut = k;
    }
    let before = cut;
    let mut depth = 0usize;
    let mut commas = 0u32;
    let mut open = None;
    for l in lexemes[..before].iter().rev() {
        walked();
        match K::from_raw(l.kind) {
            K::R_PAREN | K::R_BRACK => depth += 1,
            K::L_BRACK | K::INDEX_L_BRACK | K::L_PAREN if depth > 0 => depth -= 1,
            K::L_PAREN => {
                open = Some(bounds(l).0);
                break;
            }
            K::COMMA if depth == 0 => commas += 1,
            _ => {}
        }
    }
    let i = open?;
    // `i` is the `(` byte.
    let head = crate::cut(source, 0, i).trim_end();
    let name_start = head
        .char_indices()
        .rev()
        .take_while(|(_, c)| c.is_ascii_alphanumeric() || *c == '_' || *c == '.')
        .last()
        .map(|(j, _)| j)?;
    let name = crate::cut(head, name_start, head.len());
    let function = Functions::cached().get(name)?;
    let parameters: Vec<ParameterInformation> = function
        .parameters()
        .into_iter()
        .map(|p| ParameterInformation {
            label: p,
            documentation: None,
        })
        .collect();
    let last = parameters.len().saturating_sub(1) as u32;
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label: function.signature.clone(),
            documentation: Some(function_markdown(function)),
            parameters,
        }],
        active_signature: 0,
        active_parameter: commas.min(last),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Found by review (#1398): hover found its token with rowan's
    /// `token_at_offset`, which recurses once per level, and a valid rule whose
    /// tree is near the depth limit (4,085 chained comparisons, nested to the
    /// left) aborted the process on a 1 MB stack. The chain sits just under the
    /// toolkit's budget for a tree (`TREE_BUDGET`, #1427).
    #[test]
    fn hover_in_a_deep_tree_fits_a_small_stack() {
        let chain = vec!["$e.principal.hostname"; opentide_parse::TREE_BUDGET - 50].join(" = ");
        let source = format!("rule r {{\n events:\n  {chain}\n condition:\n  $e\n}}\n");
        let deepest = source.find("hostname").unwrap_or(0);
        let middle = source.len() / 2
            + source
                .get(source.len() / 2..)
                .unwrap()
                .find("hostname")
                .unwrap_or(0);
        let hovers = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(move || {
                assert_eq!(crate::parse_facts::parse_error_count(&source), 0);
                [deepest, deepest + 1, middle].map(|at| hover(&source, at))
            })
            .unwrap()
            .join()
            .unwrap();
        for hover in hovers {
            assert!(hover.is_some_and(|h| h.contains("hostname")));
        }
    }

    #[test]
    fn hover_reads_the_token_after_a_boundary() {
        // As `token_at_offset(..).right_biased()`: where `.` ends and
        // `hostname` starts, the segment; on the dot, nothing to show.
        let source = "rule r {\n events:\n  $e.principal.hostname = \"x\"\n condition:\n  $e\n}\n";
        let segment = source.find("hostname").unwrap_or(0);
        assert_eq!(hover(source, segment - 1), None, "on the dot");
        let field = hover(source, segment).unwrap_or_default();
        assert!(field.contains("hostname"), "{field}");
    }

    fn labels(items: &[CompletionItem]) -> Vec<&str> {
        items.iter().map(|i| i.label.as_str()).collect()
    }

    #[test]
    fn udm_paths_complete_after_a_variable() {
        let source = "rule r {\n  events:\n    $e.";
        let items = completions(source, source.len());
        assert!(labels(&items).contains(&"metadata"), "{:?}", labels(&items));
        assert!(labels(&items).contains(&"graph"));
        let source = "rule r {\n  events:\n    $e.principal.process.";
        let items = completions(source, source.len());
        assert!(
            labels(&items).contains(&"command_line"),
            "{:?}",
            labels(&items)
        );
        let source = "metadata.event_type = \"USER_LOGIN\"\nprincipal.";
        assert!(labels(&completions(source, source.len())).contains(&"hostname"));
    }

    #[test]
    fn enum_values_complete_after_a_comparison() {
        let source = "rule r {\n  events:\n    $e.metadata.event_type = ";
        let items = completions(source, source.len());
        assert!(
            labels(&items).contains(&"\"PROCESS_LAUNCH\""),
            "{:?}",
            labels(&items)
        );
        let source = "rule r {\n  events:\n    $e.metadata.event_type = \"PROC";
        let items = completions(source, source.len());
        assert!(labels(&items).contains(&"PROCESS_LAUNCH"));
    }

    #[test]
    fn functions_complete_after_a_namespace() {
        let source = "rule r {\n  events:\n    $x = strings.";
        let items = completions(source, source.len());
        assert!(labels(&items).contains(&"to_lower"), "{:?}", labels(&items));
    }

    /// #5055: a comment between a name's parts is no part of it, as a blank is not.
    #[test]
    fn hover_reads_a_function_name_past_a_comment() {
        let plain = hover("strings.concat(\"a\", \"b\")", 10);
        assert!(plain.is_some());
        for text in [
            "strings. /* c */ concat(\"a\", \"b\")",
            "strings. // c\nconcat(\"a\", \"b\")",
        ] {
            let at = text.find("concat").unwrap() + 2;
            assert_eq!(hover(text, at), plain, "{text}");
        }
    }

    #[test]
    fn each_variable_of_the_query_completes_once() {
        let source = "$e.principal.hostname = $host\n$host = $e.target.hostname\n";
        let variables: Vec<String> = completions(source, source.len())
            .into_iter()
            .filter(|i| i.kind == CompletionKind::Variable)
            .map(|i| i.label)
            .collect();
        assert_eq!(variables, ["$e", "$host"]);
    }

    #[test]
    fn hover_shows_udm_types_and_function_docs() {
        let source = "rule r {\n  meta:\n    a = \"b\"\n  events:\n    $e.metadata.event_type = \"USER_LOGIN\"\n    $h = strings.to_lower($e.principal.hostname)\n  condition:\n    $e\n}\n";
        let at = source.find("event_type").unwrap() + 2;
        let h = hover(source, at).expect("hover");
        assert!(
            h.contains("metadata.event_type") && h.contains("enum"),
            "{h}"
        );
        let at = source.find("to_lower").unwrap() + 2;
        let h = hover(source, at).expect("hover");
        assert!(
            h.contains("strings.to_lower(") && h.contains("rules"),
            "{h}"
        );
    }

    #[test]
    fn signature_help_tracks_the_argument() {
        let source = "rule r {\n  events:\n    re.regex($e.principal.hostname, ";
        let help = signature_help(source, source.len()).expect("help");
        assert!(help.signatures[0].label.starts_with("re.regex("));
        assert_eq!(help.active_parameter, 1);
    }

    /// The call is found past the strings, regular expressions and comments
    /// before the cursor, as the lexer reads them (#3129): an escaped quote, a
    /// backquote in a string, and a `(` or `,` inside a string, a regular
    /// expression or a comment neither end a string nor count.
    #[test]
    fn signature_help_reads_past_strings_as_the_lexer_does() {
        let head = "rule r {\n  events:\n    ";
        for (tail, call, parameter) in [
            // #3129's rows.
            (r#"re.regex("a\"b", "#, "re.regex(", 1),
            ("re.regex(\"a`b\", ", "re.regex(", 1),
            ("re.regex($e.x, /a(b/, ", "re.regex(", 1),
            ("re.regex($e.x, // why (\n", "re.regex(", 1),
            (r#"re.replace("a,\"b,\"", "#, "re.replace(", 1),
            // More of the same.
            (r#"re.regex("a(b,c", "#, "re.regex(", 1),
            ("re.regex(`a\"b`, ", "re.regex(", 1),
            ("re.regex(/* \" ( , */ ", "re.regex(", 0),
            // A string or a regular expression being typed at the cursor: its
            // text is no code (review of #3134).
            (r#"re.replace($e.x, "a,b"#, "re.replace(", 1),
            (r#"re.replace("x", "a,b"#, "re.replace(", 1),
            (r#"re.replace($e.x, "a\",b"#, "re.replace(", 1),
            (r#"re.regex($e.x, "a(b"#, "re.regex(", 1),
            (r#"re.regex($e.x, "a)b"#, "re.regex(", 1),
            ("re.replace($e.x, /a,b", "re.replace(", 1),
            ("re.replace($e.x, /a(b", "re.replace(", 1),
            // A division stays code.
            ("re.regex($e.x / 2, ", "re.regex(", 1),
            // A backquoted string never closed runs to the end of the text,
            // whatever line the cursor is on (review of 3de239eaf).
            ("re.replace($e.x, `a,b", "re.replace(", 1),
            ("re.replace($e.x, `a,\nb,c", "re.replace(", 1),
            ("re.replace($e.x, `a(\nb", "re.replace(", 1),
        ] {
            let source = format!("{head}{tail}");
            let help = signature_help(&source, source.len())
                .unwrap_or_else(|| panic!("no help after {tail:?}"));
            assert!(help.signatures[0].label.starts_with(call), "{tail:?}");
            assert_eq!(help.active_parameter, parameter, "{tail:?}");
        }
        // A cursor inside a closed string has no call around it; one being
        // typed (unclosed, an error token and words) still has its call.
        let source = format!("{head}re.regex(\"ab\")");
        assert!(signature_help(&source, source.len() - 3).is_none());
        let source = format!("{head}re.regex(\"ab");
        assert!(signature_help(&source, source.len()).is_some());
        // A cursor inside a block comment never closed is inside it.
        for tail in ["re.replace($e.x, /* a, b", "re.replace($e.x, /* a,\n b, c"] {
            let source = format!("{head}{tail}");
            assert!(signature_help(&source, source.len()).is_none(), "{tail:?}");
        }
        // A cursor at the end of a line comment is inside it.
        let source = format!("{head}re.regex($e.x, // c");
        assert!(signature_help(&source, source.len()).is_none());
    }

    /// The call around the cursor is the one whose parentheses are still open:
    /// a closed group before the cursor (parentheses or an index) is skipped
    /// whole, with the commas and calls inside it (#3240's survivors).
    #[test]
    fn signature_help_skips_the_groups_closed_before_the_cursor() {
        let head = "rule r {\n  events:\n    ";
        for (tail, call, parameter) in [
            ("re.replace(re.regex($e.x), ", "re.replace(", 1),
            ("re.replace($e.x, re.regex($e.y, \"a\"), ", "re.replace(", 2),
            ("re.replace(re.regex($e.x, \"a\"), ", "re.replace(", 1),
            ("re.replace($e.x[0], ", "re.replace(", 1),
            ("re.replace($e.x[1, 2], ", "re.replace(", 1),
            ("re.replace($e.x[(1)], ", "re.replace(", 1),
        ] {
            let source = format!("{head}{tail}");
            let help = signature_help(&source, source.len())
                .unwrap_or_else(|| panic!("no help after {tail:?}"));
            assert!(help.signatures[0].label.starts_with(call), "{tail:?}");
            assert_eq!(help.active_parameter, parameter, "{tail:?}");
        }
    }

    /// The cursor is inside a string, a regular expression or a comment only
    /// when it is past its first byte: right before one, the call is shown.
    #[test]
    fn signature_help_right_before_a_literal_shows_the_call() {
        let head = "rule r {\n  events:\n    ";
        for literal in ["\"abc\"", "`abc`", "/abc/", "/* abc */", "// abc"] {
            let source = format!("{head}re.regex($e.x, {literal}");
            let at = source.find(literal).unwrap();
            let help = signature_help(&source, at).unwrap_or_else(|| panic!("{literal}"));
            assert!(
                help.signatures[0].label.starts_with("re.regex("),
                "{literal}"
            );
            assert_eq!(help.active_parameter, 1, "{literal}");
            // One byte in, the cursor is inside it.
            if literal != "/* abc */" && literal != "// abc" {
                assert!(signature_help(&source, at + 1).is_none(), "{literal}");
            }
        }
        for comment in ["/* abc */", "// abc"] {
            let source = format!("{head}re.regex($e.x, {comment}");
            let at = source.find(comment).unwrap();
            assert!(signature_help(&source, at + 1).is_none(), "{comment}");
        }
    }

    /// A block comment that ends at the cursor is closed: it is no line
    /// comment, and the call shows.
    #[test]
    fn signature_help_after_a_closed_block_comment_shows_the_call() {
        let source = "rule r {\n  events:\n    re.regex($e.x, /* c */";
        let help = signature_help(source, source.len()).expect("help");
        assert_eq!(help.active_parameter, 1);
    }

    /// What a line's scan starts from: the line before it ends in an operand
    /// (so a `/` that starts this line is a division), and a quote that
    /// opened on the line before is no code on this one.
    #[test]
    fn signature_help_scans_from_the_start_of_the_cursors_line() {
        let head = "rule r {\n  events:\n    ";
        for (tail, parameter) in [
            // The last operand of the line before: the `/` divides.
            ("re.replace($e.x\n/ 2, ", 1),
            ("re.replace($e.x // c\n/ 2, ", 1),
            // An unclosed quote ends at its line: the next line is code.
            ("re.replace($e.x, \"\n  b, ", 2),
            // The first lexeme of the line is on the line.
            ("re.replace($e.x,\n\"a,b", 1),
            ("re.replace($e.x,\n/a,b", 1),
        ] {
            let source = format!("{head}{tail}");
            let help = signature_help(&source, source.len())
                .unwrap_or_else(|| panic!("no help after {tail:?}"));
            assert!(
                help.signatures[0].label.starts_with("re.replace("),
                "{tail:?}"
            );
            assert_eq!(help.active_parameter, parameter, "{tail:?}");
        }
        // A line break at the very start of the text.
        let source = "\nre.regex($e.x, ";
        let help = signature_help(source, source.len()).expect("help");
        assert_eq!(help.active_parameter, 1);
    }

    /// One request costs a lex of the text and a few steps per lexeme before
    /// the cursor (#3129): a call followed by many blank lines rescanned the
    /// rest at every line break, 221 s for 80 000 of them in a debug build.
    /// Counted, not timed, so the check is deterministic (review of #3134).
    #[test]
    fn signature_help_after_many_blank_lines_is_linear() {
        // #3129's blank lines are one whitespace lexeme; a word on each line makes one lexeme a
        // line, and the walks still take a few steps each.
        for tail in [" \n".repeat(80_000), " a\n".repeat(40_000)] {
            let source = format!("rule r {{\n  events:\n    re.regex($e.x,{tail}");
            let lexemes = crate::lexer::lex(&source).len();
            WALK_STEPS.with(|n| n.set(0));
            let help = signature_help(&source, source.len()).expect("help");
            assert_eq!(help.active_parameter, 1);
            let steps = WALK_STEPS.with(std::cell::Cell::get);
            // The walk to the cut, and the walk back to the call's `(`: two steps a lexeme, and
            // a few more on the cursor's line.
            assert!(
                steps >= lexemes,
                "{steps} steps for {lexemes} lexemes: none counted"
            );
            assert!(
                steps <= 2 * lexemes + 16,
                "{steps} steps for {lexemes} lexemes"
            );
        }
    }

    #[test]
    fn an_offset_inside_a_character_is_answered_empty() {
        // A cursor inside a decoded escape (`\u00e9` in a double-quoted Tide
        // query) can reach the engine as the second byte of `\u{e9}`.
        let src = "rule r {\n  events:\n    re.regex($e.principal.hostname,\n\u{e9})\n  condition:\n    $e\n}";
        let inside = src.find('\u{e9}').unwrap() + 1;
        assert!(completions(src, inside).is_empty());
        assert_eq!(hover(src, inside), None);
        assert!(signature_help(src, inside).is_none());
    }

    /// A string left open on an earlier line ends at its line break and holds nothing on the
    /// next line: its commas and the call's are counted as code.
    #[test]
    fn an_open_string_ending_at_the_line_break_does_not_hold_the_next_line() {
        let source = "rule r {\n  events:\n    re.replace($e.x, \"a\n  b, ";
        let help = signature_help(source, source.len()).expect("help");
        assert_eq!(help.active_parameter, 2);
    }
}
