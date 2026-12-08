//! Hover, completion and signature help.

use crate::catalog::{self, Catalog, CommandRow, FunctionRow, Lifecycle};
use crate::check::gates::{self, SyntaxElement, is_named, span_of, text_of};
use crate::check::{command_name, display_name, element_text, keyword_span, named_nodes};
use crate::syntax::SyntaxKind as K;
use crate::version::{self, Availability};
use crate::{SyntaxNode, cut, tree};
use opentide_core::{CompletionItem, ParameterInformation, SignatureHelp, SignatureInformation};
use rowan::NodeOrToken;

/// `METADATA` fields an `esql` rule can request. Hover text only.
const METADATA_FIELDS: &[(&str, &str)] = &[
    (
        "_id",
        "Document id. Elastic Security de-duplicates alerts from non-aggregating rules on `_id`.",
    ),
    ("_index", "Index the row came from."),
    ("_version", "Document version."),
    ("_score", "Relevance score, when the query scores."),
    ("_source", "Original document source."),
    ("_ignored", "Fields ignored at index time."),
    ("_index_mode", "Index mode of the backing index."),
    ("_tsid", "Time series id, for time series indices."),
];

// ---- Hover ----------------------------------------------------------------

/// The smallest element of the tree-sitter tree (a node, a token, a comment)
/// that holds `offset`, with half-open spans, as tree-sitter finds it: the
/// token there (found by rowan's search, not a scan of each level's
/// children), whitespace standing for the node it is in, and the outermost
/// one-token node around it standing for its insides. At the end of the
/// query, the root.
fn element_at(root: &SyntaxNode, offset: usize) -> SyntaxElement {
    let Ok(at) = u32::try_from(offset).map(rowan::TextSize::from) else {
        return NodeOrToken::Node(root.clone());
    };
    if at >= root.text_range().end() {
        return NodeOrToken::Node(root.clone());
    }
    // Between two tokens, the one that starts here.
    let Some(token) = root.token_at_offset(at).right_biased() else {
        return NodeOrToken::Node(root.clone());
    };
    let mut element = if token.kind() == K::WHITESPACE {
        match tree::parent_of(&NodeOrToken::Token(token)) {
            Some(parent) => NodeOrToken::Node(parent),
            None => return NodeOrToken::Node(root.clone()),
        }
    } else {
        NodeOrToken::Token(token)
    };
    let start = match &element {
        NodeOrToken::Node(n) => n.parent(),
        NodeOrToken::Token(t) => t.parent(),
    };
    for ancestor in std::iter::successors(start, rowan::SyntaxNode::parent) {
        if tree::is_leaf(ancestor.kind()) {
            element = NodeOrToken::Node(ancestor);
        }
    }
    element
}

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let tree = tree::parse_tree(source)?;
    let catalog = Catalog::cached();
    let element = element_at(&tree.syntax, offset);
    let text = element_text(&element, source);
    let node = element.as_node();
    // Function name.
    if let Some(parent) = tree::parent_of(&element) {
        if parent.kind() == K::FUNCTION_CALL
            && node.is_some()
            && parent.children().next().as_ref() == node
        {
            return catalog.function(text).map(function_hover);
        }
        if parent.kind() == K::METADATA_FIELD || element.kind() == K::METADATA_FIELD {
            return METADATA_FIELDS
                .iter()
                .find(|(n, _)| *n == text)
                .map(|(n, d)| format!("**`{n}`** (METADATA field)\n\n{d}"));
        }
    }
    // Command keyword.
    let mut cur = match &element {
        NodeOrToken::Node(n) => Some(n.clone()),
        NodeOrToken::Token(_) => tree::parent_of(&element),
    };
    while let Some(n) = cur {
        if gates::is_command(n.kind()) {
            let span = keyword_span(&n);
            if offset >= span.start && offset < span.end {
                if n.kind() == K::UNKNOWN_COMMAND {
                    return None;
                }
                let name = command_name(&n, source)?;
                return catalog.command(&name).map(command_hover);
            }
            break;
        }
        cur = tree::parent_of(&NodeOrToken::Node(n));
    }
    // Operator.
    if !is_named(&element)
        && let Some(op) = catalog.operator(text)
    {
        return Some(operator_hover(op));
    }
    None
}

fn command_hover(row: &CommandRow) -> String {
    let mut md = format!("**{}** ({} command)", display_name(&row.name), row.kind);
    if !row.syntax.is_empty() {
        md.push_str(&format!("\n\n```esql\n{}\n```", row.syntax));
    }
    if !row.docs.is_empty() {
        md.push_str(&format!("\n\n{}", row.docs));
    }
    md.push_str(&lifecycle_line(row.snapshot_only, row.lifecycle()));
    md.push_str(&releases_line(row.snapshot_only, row.availability()));
    if let Some(alias) = &row.alias_of {
        md.push_str(&format!("\n\nSame as `{}`.", display_name(alias)));
    }
    if let Some(c) = &row.citation {
        md.push_str(&format!("\n\n[Elastic docs]({c})"));
    }
    md
}

fn function_hover(row: &FunctionRow) -> String {
    let mut md = format!(
        "**{}** ({} function)\n\n```esql\n{}\n```",
        row.name.to_ascii_uppercase(),
        row.kind,
        row.signature
    );
    if !row.docs.is_empty() {
        md.push_str(&format!("\n\n{}", row.docs));
    }
    if !row.parameters.is_empty() {
        md.push_str("\n\n**Parameters**\n");
        for p in &row.parameters {
            let optional = if p.required { "" } else { " (optional)" };
            md.push_str(&format!(
                "\n- `{}`{optional} _{}_",
                p.name,
                p.types.join(" | ")
            ));
        }
    }
    if !row.returns.is_empty() {
        md.push_str(&format!("\n\n**Returns** _{}_", row.returns.join(" | ")));
    }
    md.push_str(&lifecycle_line(row.snapshot_only, row.lifecycle()));
    md.push_str(&releases_line(row.snapshot_only, row.availability()));
    if let Some(license) = &row.license {
        md.push_str(&format!("\n\nLicence: {license}."));
    }
    if let Some(c) = &row.citation {
        md.push_str(&format!("\n\n[Elastic docs]({c})"));
    }
    md
}

fn operator_hover(row: &catalog::OperatorRow) -> String {
    let mut md = format!("**`{}`** (operator)\n\n{}", row.operator, row.docs);
    if let Some(c) = &row.citation {
        md.push_str(&format!("\n\n[Elastic docs]({c})"));
    }
    md
}

fn lifecycle_line(snapshot_only: bool, lifecycle: Lifecycle) -> String {
    if snapshot_only {
        return "\n\nAvailability: snapshot builds only.".into();
    }
    let described = lifecycle.describe();
    if described.is_empty() {
        String::new()
    } else {
        format!("\n\nAvailability: {described}.")
    }
}

/// "Releases: 8.19 and 9.1 to 9.6." when some supported line lacks the name.
fn releases_line(snapshot_only: bool, available: Option<Availability>) -> String {
    match available {
        Some(a) if !snapshot_only && !a.is_all() && !a.is_empty() => {
            format!("\n\nReleases: {}.", version::join_versions(&a.versions()))
        }
        _ => String::new(),
    }
}

// ---- Completion -----------------------------------------------------------

pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let catalog = Catalog::cached();
    let segment_start = last_pipe(before).map(|i| i + 1);
    // Past a `|` byte.
    let segment = cut(before, segment_start.unwrap_or(0), before.len());
    let trimmed = segment.trim_start();
    let typing_first_word = !trimmed.contains(char::is_whitespace);
    if typing_first_word {
        let source_position = segment_start.is_none();
        return catalog
            .commands
            .iter()
            .filter(|c| !c.snapshot_only && c.alias_of.is_none())
            .filter(|c| {
                if source_position {
                    c.kind == "source" || c.kind == "directive"
                } else {
                    c.kind == "processing"
                }
            })
            .map(|c| {
                CompletionItem::new(display_name(&c.name), "command")
                    .with_detail(c.syntax.lines().next().unwrap_or("").to_string())
                    .with_docs(command_hover(c))
            })
            .collect();
    }
    let command = trimmed
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_ascii_lowercase();
    let lower = trimmed.to_ascii_lowercase();
    if matches!(command.as_str(), "from" | "ts") {
        if lower.split_whitespace().any(|w| w == "metadata") {
            return METADATA_FIELDS
                .iter()
                .map(|(n, d)| CompletionItem::new(*n, "property").with_docs(*d))
                .collect();
        }
        return vec![CompletionItem::new("METADATA", "keyword").with_docs(
            "Request metadata fields. Non-aggregating Elastic Security rules need `METADATA _id`.",
        )];
    }
    let mut items: Vec<CompletionItem> = catalog
        .functions
        .iter()
        .filter(|f| !f.snapshot_only)
        .filter(|f| {
            // Aggregations belong to STATS and INLINE STATS.
            f.kind != "agg" && f.kind != "time_series_agg"
                || matches!(command.as_str(), "stats" | "inline" | "inlinestats")
        })
        .map(|f| {
            CompletionItem::new(f.name.to_ascii_uppercase(), "function")
                .with_detail(f.signature.clone())
                .with_docs(function_hover(f))
        })
        .collect();
    for kw in clause_keywords(&command) {
        items.push(CompletionItem::new(*kw, "keyword"));
    }
    for name in columns_in(source) {
        items.push(CompletionItem::new(name, "property"));
    }
    items
}

fn clause_keywords(command: &str) -> &'static [&'static str] {
    match command {
        "where" | "eval" | "row" => &[
            "AND",
            "OR",
            "NOT",
            "IN",
            "LIKE",
            "RLIKE",
            "IS NULL",
            "IS NOT NULL",
        ],
        "stats" | "inline" | "inlinestats" => &["BY", "WHERE"],
        "sort" => &["ASC", "DESC", "NULLS FIRST", "NULLS LAST"],
        "enrich" => &["ON", "WITH"],
        "rename" => &["AS"],
        "lookup" => &["JOIN", "ON"],
        _ => &[],
    }
}

/// Column names the query already references or creates.
fn columns_in(source: &str) -> Vec<String> {
    let Some(tree) = tree::parse_tree(source) else {
        return Vec::new();
    };
    let mut names = std::collections::BTreeSet::new();
    for node in named_nodes(&tree.syntax) {
        if matches!(node.kind(), K::QUALIFIED_NAME | K::NAME_PATTERN)
            && !tree.problem_in(span_of(&node))
        {
            let name = text_of(&node, source);
            if !name.contains('*') && !name.is_empty() {
                names.insert(name.to_string());
            }
        }
    }
    names.into_iter().collect()
}

/// The tokens of `before` that assistance reads, with their starts: the
/// lexer's, so strings end where the parser's do (the shared quote kernel,
/// #2918, #3187), white space and comments left out. A `"` the lexer leaves
/// unclosed on the cursor's line holds the cursor, and the tokens stop there;
/// one on an earlier line ends at its line break, as the lexer reads it.
fn code_tokens(before: &str) -> Vec<(K, usize)> {
    let line = before.rfind(['\n', '\r']).map_or(0, |i| i + 1);
    let mut out = Vec::new();
    for lexeme in crate::lexer::lex(before) {
        let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(lexeme.kind);
        let start = usize::from(lexeme.range.start());
        if kind == K::ERROR_TOKEN && before.as_bytes()[start] == b'"' && start >= line {
            break;
        }
        if !matches!(kind, K::WHITESPACE | K::COMMENT) {
            out.push((kind, start));
        }
    }
    out
}

/// The last `|` token before the cursor.
fn last_pipe(before: &str) -> Option<usize> {
    code_tokens(before)
        .into_iter()
        .rev()
        .find_map(|(kind, start)| (kind == K::PIPE).then_some(start))
}

// ---- Signature help -------------------------------------------------------

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    // An offset inside a character (a decoded escape) has nothing to show.
    let before = source.get(..offset.min(source.len()))?;
    let (name, active) = innermost_call(before)?;
    let row = Catalog::cached().function(&name)?;
    let parameters: Vec<ParameterInformation> = row
        .parameters
        .iter()
        .map(|p| ParameterInformation {
            label: p.name.clone(),
            documentation: Some(format!("_{}_", p.types.join(" | "))),
        })
        .collect();
    let active = active.min(parameters.len().saturating_sub(1) as u32);
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label: row.signature.clone(),
            documentation: row.citation.clone().map(|c| format!("[Elastic docs]({c})")),
            parameters,
        }],
        active_signature: 0,
        active_parameter: active,
    })
}

/// Innermost unclosed `name(` before the cursor and the comma count inside it.
fn innermost_call(before: &str) -> Option<(String, u32)> {
    let mut stack: Vec<(usize, u32)> = Vec::new();
    for (kind, start) in code_tokens(before) {
        match kind {
            K::L_PAREN => stack.push((start, 0)),
            K::R_PAREN => {
                stack.pop();
            }
            K::COMMA => {
                if let Some(top) = stack.last_mut() {
                    top.1 += 1;
                }
            }
            _ => {}
        }
    }
    let (open, commas) = *stack.last()?;
    // `open` is a `(` byte, and the word before it starts on a char.
    let head = cut(before, 0, open);
    let name_start = opentide_core::word_start(head, |c| c.is_ascii_alphanumeric() || c == '_');
    let name = cut(head, name_start, head.len()).to_string();
    (!name.is_empty()).then_some((name, commas))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The pipe and call scans read strings as the lexer does (#3187): a
    /// `"""` string holds `"`, a line break ends a `"` string, and a string
    /// left open on the cursor's line holds the cursor.
    #[test]
    fn the_pipe_and_call_scans_read_strings_as_the_lexer_does() {
        let call = innermost_call;
        let f = |n: u32| Some(("STARTS_WITH".to_owned(), n));
        assert_eq!(call("ROW x = STARTS_WITH(\"\"\"a\"b\"\"\", "), f(1));
        assert_eq!(call("ROW x = STARTS_WITH(\"a\\\"b\", "), f(1));
        // Open at the cursor: its commas are text.
        assert_eq!(call("ROW x = STARTS_WITH(a, \"x, y"), f(1));
        assert_eq!(call("ROW x = STARTS_WITH(a, \"\"\"x, y"), f(1));
        assert_eq!(call("ROW x = STARTS_WITH(a, \"x)"), f(1));

        let pipe = last_pipe;
        let src = "FROM a | WHERE x == \"abc\n| ";
        assert_eq!(pipe(src), src.rfind('|'));
        let src = "FROM a | WHERE x == \"\"\"a\"b\"\"\" | ";
        assert_eq!(pipe(src), src.rfind('|'));
        // Open at the cursor: the pipe in it is text.
        assert_eq!(pipe("FROM a | WHERE x == \"a | "), Some(7));
        assert_eq!(pipe("FROM a | WHERE x == \"\"\"a | "), Some(7));
    }

    /// The scans walk the lexer's tokens once: a long run of strings, calls
    /// and pipes is read in one pass (a scan from each quote would not end
    /// in minutes at this size).
    #[test]
    fn the_pipe_and_call_scans_are_linear() {
        let n: u32 = 100_000;
        let src = format!(
            "ROW x = STARTS_WITH({}",
            "\"\"\"a\"\"\", \"\\\"\", ".repeat(n as usize)
        );
        assert_eq!(
            innermost_call(&src),
            Some(("STARTS_WITH".to_owned(), 2 * n))
        );
        let src = format!("FROM a{}", " | WHERE x == \"\"\"a\"\"\"".repeat(n as usize));
        assert_eq!(last_pipe(&src), src.rfind('|'));
    }
}
