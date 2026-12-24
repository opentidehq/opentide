//! Hover, completion and signature help.

use crate::catalog::{self, Catalog, CommandRow, FunctionRow, Lifecycle};
use crate::check::gates::{self, SyntaxElement, is_named, span_of, text_of};
use crate::check::{command_name, display_name, element_text, keyword_span, named_nodes};
use crate::syntax::SyntaxKind as K;
use crate::version::{self, Availability};
use crate::{SyntaxNode, cut, tree};
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};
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
    // Inside a comment, nothing (#3203).
    let Some(tokens) = code_tokens(before) else {
        return Vec::new();
    };
    let catalog = Catalog::cached();
    let segment_start = pipe_of(&tokens).map(|i| i + 1);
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
                CompletionItem::new(display_name(&c.name), CompletionKind::Command)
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
                .map(|(n, d)| CompletionItem::new(*n, CompletionKind::Property).with_docs(*d))
                .collect();
        }
        return vec![CompletionItem::new("METADATA", CompletionKind::Keyword).with_docs(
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
            CompletionItem::new(f.name.to_ascii_uppercase(), CompletionKind::Function)
                .with_detail(f.signature.clone())
                .with_docs(function_hover(f))
        })
        .collect();
    for kw in clause_keywords(&command) {
        items.push(CompletionItem::new(*kw, CompletionKind::Keyword));
    }
    for name in columns_in(source) {
        items.push(CompletionItem::new(name, CompletionKind::Property));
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
/// one on an earlier line ends at its line break, as the lexer reads it. A
/// backtick the lexer leaves unclosed (an error token: no backtick closes a
/// name after it, on any line) holds the cursor too (#3203). `None` when the
/// cursor is inside a comment (#3203): a line comment that runs to it, or a
/// block comment the lexer would read if it were closed (unclosed, the lexer
/// reads `/*` as operators), so it lexes the text with `*/` added; a `/*`
/// past where the tokens stopped is the string's or the name's text.
fn code_tokens(before: &str) -> Option<Vec<(K, usize)>> {
    let mut out = Vec::new();
    let mut cut = before.len();
    let lexemes = crate::lexer::lex(before);
    for lexeme in &lexemes {
        let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(lexeme.kind);
        let start = usize::from(lexeme.range.start());
        let byte = before.as_bytes()[start];
        // A `"` error token holds the cursor only on the cursor's line: no line break after it.
        if kind == K::ERROR_TOKEN
            && ((byte == b'"'
                && before
                    .get(start..)
                    .is_some_and(|t| !t.contains(['\n', '\r'])))
                || byte == b'`')
        {
            cut = start;
            break;
        }
        if !matches!(kind, K::WHITESPACE | K::COMMENT) {
            out.push((kind, start));
        }
    }
    // The text the tokens cover: a comment is read only there, since one past a string or a
    // name the lexer left open is that text's.
    let head = before.get(..cut).unwrap_or(before);
    let comment_at_end = |text: &str, opener: &str| {
        crate::lexer::lex(text).last().is_some_and(|last| {
            let start = usize::from(last.range.start());
            <crate::syntax::Lang as rowan::Language>::kind_from_raw(last.kind) == K::COMMENT
                && text.get(start..).is_some_and(|t| t.starts_with(opener))
        })
    };
    if comment_at_end(head, "//") || comment_at_end(&format!("{head}*/"), "/*") {
        return None;
    }
    Some(out)
}

/// The last `|` of the tokens.
fn pipe_of(tokens: &[(K, usize)]) -> Option<usize> {
    tokens
        .iter()
        .rev()
        .find_map(|&(kind, start)| (kind == K::PIPE).then_some(start))
}

/// The last `|` token before the cursor (none inside a comment).
#[cfg(test)]
fn last_pipe(before: &str) -> Option<usize> {
    pipe_of(&code_tokens(before)?)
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
    for (kind, start) in code_tokens(before)? {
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

    /// Inside a comment the cursor gets no help (#3203), as YARA-L's
    /// assistance does (#3134): a block comment the lexer would read if it
    /// were closed (unclosed, it lexes `/*` as operators), on the cursor's
    /// line or an earlier one, and a line comment that runs to the cursor. A
    /// closed comment is still trivia.
    #[test]
    fn no_help_inside_a_comment() {
        let none = |src: &str| {
            assert!(
                completions(src, src.len()).is_empty(),
                "completions: {src:?}"
            );
            assert!(
                signature_help(src, src.len()).is_none(),
                "signature: {src:?}"
            );
        };
        none("ROW x = STARTS_WITH(a, /* b, c");
        none("ROW x = STARTS_WITH(a, /* b\n, c");
        none("FROM a | /* x\n| EVAL ");
        none("ROW x = STARTS_WITH(a, // b, c");
        none("FROM a | WHERE x // y");
        // Closed, or ended by its line break: help as before, the comment's commas not counted.
        let call = |src: &str| signature_help(src, src.len()).map(|h| h.active_parameter);
        assert_eq!(call("ROW x = STARTS_WITH(a, /* b, c */ "), Some(1));
        assert_eq!(call("ROW x = STARTS_WITH(a, // b, c\n"), Some(1));
        assert!(!completions("FROM a | WHERE x /* y */ ", 25).is_empty());
        // A `/*` inside a string the cursor is in is the string's text, not a comment.
        assert_eq!(call("ROW x = STARTS_WITH(a, \"/* b"), Some(1));
    }

    /// An unclosed backtick-quoted name holds the rest of the text (#3203): the
    /// lexer finds no closing backtick after it, on any line, so a `|`, `(` or
    /// `,` after it is the name's.
    #[test]
    fn an_unclosed_backtick_name_holds_the_cursor() {
        assert_eq!(last_pipe("FROM a | EVAL `x | "), Some(7));
        assert_eq!(last_pipe("FROM a | EVAL `x\n| "), Some(7));
        // A doubled backtick inside a name is an escaped backtick, so `` `x`` | `` is one
        // name that does not close.
        assert_eq!(last_pipe("FROM a | EVAL `x`` | "), Some(7));
        let src = "FROM a | EVAL `x` | ";
        assert_eq!(last_pipe(src), src.rfind('|'));
        let f = |n: u32| Some(("STARTS_WITH".to_owned(), n));
        assert_eq!(innermost_call("ROW x = STARTS_WITH(a, `b, c"), f(1));
        assert_eq!(innermost_call("ROW x = STARTS_WITH(a, `b`, c"), f(2));
    }

    /// A `)` closes the call it ends: the commas after it belong to the call around it, and
    /// none is left open when it was the only one.
    #[test]
    fn a_closed_call_does_not_hold_the_commas_after_it() {
        let f = |n: u32| Some(("STARTS_WITH".to_owned(), n));
        assert_eq!(innermost_call("ROW x = STARTS_WITH(ABS(a), "), f(1));
        assert_eq!(innermost_call("ROW x = STARTS_WITH(ABS(a), b, "), f(2));
        assert_eq!(innermost_call("ROW x = ABS(a) "), None);
        assert_eq!(innermost_call("ROW x = ABS(a), "), None);
    }

    /// A `"` the lexer leaves unclosed ends at its line break: a quote right before the break
    /// does not hold the cursor on the next line, whose pipe is the last one.
    #[test]
    fn a_quote_just_before_a_line_break_does_not_hold_the_next_line() {
        let src = "FROM a | WHERE x == \"\n| ";
        assert_eq!(last_pipe(src), src.rfind('|'));
        let src = "FROM a | WHERE x == \"\r| ";
        assert_eq!(last_pipe(src), src.rfind('|'));
        let src = "FROM a | WHERE x == \"\r\n| ";
        assert_eq!(last_pipe(src), src.rfind('|'));
        // On the cursor's own line it still holds the cursor.
        assert_eq!(last_pipe("FROM a | WHERE x == \"| "), Some(7));
    }

    /// A `"` on an earlier line, left open by its line break, holds nothing; the pipe after a
    /// quote on a line of its own is still found, wherever the line starts.
    #[test]
    fn an_open_quote_holds_only_the_cursors_line() {
        let src = "FROM a | WHERE x == \"b\n  | EVAL y = \"z | ";
        assert_eq!(last_pipe(src), Some(src.find("| EVAL").unwrap()));
        let src = "FROM a\n| WHERE x == \"b\n| ";
        assert_eq!(last_pipe(src), src.rfind('|'));
    }

    /// A comment holds the cursor when it runs to it, and only when it starts before a string
    /// the tokens stopped at.
    #[test]
    fn a_comment_at_the_cursor_holds_it() {
        assert_eq!(last_pipe("FROM a | // x"), None);
        assert_eq!(last_pipe("FROM a | /* x"), None);
        // A block comment closed before the cursor holds nothing, nor does a line comment
        // ended by its break.
        assert_eq!(last_pipe("FROM a | /* x */"), Some(7));
        assert_eq!(last_pipe("FROM a | // x\n"), Some(7));
        assert_eq!(last_pipe("FROM a | /* x */ b"), Some(7));
        assert_eq!(last_pipe("FROM a | \"b /* x"), Some(7));
        assert_eq!(last_pipe("FROM a | /* \"b"), None);
    }
}
