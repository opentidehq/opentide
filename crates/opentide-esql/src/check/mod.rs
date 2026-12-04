//! The one walk over an ES|QL tree (ADR 0014 §5a): the diagnostics of each
//! node, and the leaves it hands to the highlight ([`crate::highlight`]).
//! The version gates of the syntax forms only some releases accept are
//! [`gates`].

pub(crate) mod gates;

use crate::catalog::{Catalog, Lifecycle, StackVersion, TypeRow};
use crate::highlight::highlight_leaves;
use crate::syntax::SyntaxKind as K;
use crate::version::{Availability, StackTarget};
use crate::{AnalyzeResult, SyntaxNode, cut, ecs, tree};
use gates::{
    SyntaxElement, element_span, first_token, is_named, nodes_after, parts, span_of, text_of,
};
use opentide_core::{ByteSpan, Diagnostic, Range, Severity, codes, span_to_range};
use opentide_highlight::HighlightSpec;
use rowan::NodeOrToken;
use std::collections::HashMap;

#[expect(
    clippy::expect_used,
    reason = "loads the HighlightSpec compiled in (highlights/spec.toml): a bad spec fails the tests, never a user's document"
)]
pub(crate) fn analyze_with_lines(source: &str, target: Option<StackTarget>) -> AnalyzeResult {
    let spec = HighlightSpec::shared().expect("highlight spec");
    let catalog = Catalog::cached();
    let mut suggestions = Suggestions::new(catalog);
    let Some(tree) = tree::parse_tree(source) else {
        return AnalyzeResult {
            diagnostics: vec![Diagnostic::error(
                codes::ESQL_PARSE_ERROR,
                "failed to initialize the ES|QL parser",
                Range::point(0, 0),
            )],
            tokens: Vec::new(),
        };
    };
    let mut diagnostics = Vec::new();
    if let Some(d) = parse_problem(&tree, source) {
        diagnostics.push(d);
    }
    // One walk for the checks and the highlight (ADR 0014 §5a).
    let walked = walk(&tree.syntax);
    for node in walked.named {
        node_diagnostics(
            &node,
            source,
            target,
            catalog,
            &mut suggestions,
            &mut diagnostics,
        );
    }
    diagnostics.extend(depth_diagnostic(&tree.syntax, source));
    // Kibana 9.4 and later add `METADATA _id` themselves (elastic-1.0
    // Advisories), so a declared 9.4+ or Serverless target skips the advisory.
    if !target.is_some_and(|t| t.at_least(StackVersion::new(9, 4)))
        && let Some(d) = metadata_id_advisory(&tree.syntax, source)
    {
        diagnostics.push(d);
    }
    // The indices `FROM` reads: undeclared ones, and ECS field checks when
    // every one holds ECS documents.
    opentide_ecs::merge(&mut diagnostics, ecs::dataset_diagnostics(&tree, source));
    // The tree the checks read: a second parse doubled the cost of a long query.
    let tokens = highlight_leaves(spec, walked.leaves, source, catalog);
    AnalyzeResult {
        diagnostics,
        tokens,
    }
}

/// Elasticsearch caps expression depth: 400 until 8.19.16, 9.0-9.2,
/// 9.3.4, and 9.4.2; 300 from 8.19.17, 9.3.5, 9.4.3, and 9.5.
fn depth_diagnostic(root: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let (depth, deepest) = expression_depth(root);
    if depth <= 300 {
        return None;
    }
    let span = deepest.unwrap_or_else(|| span_of(root));
    let (severity, message) = if depth > 400 {
        (
            Severity::Error,
            format!(
                "expressions nest {depth} deep; every Elasticsearch release rejects more than 400 (300 on recent patches). Split the condition"
            ),
        )
    } else {
        (
            Severity::Warning,
            format!(
                "expressions nest {depth} deep; Elasticsearch 8.19.17+, 9.3.5+, 9.4.3+, and 9.5 reject more than 300 (earlier releases allow 400)"
            ),
        )
    };
    let mut d = Diagnostic::error(codes::ESQL_EXPRESSION_DEPTH, message, range(source, span));
    d.severity = severity;
    Some(d)
}

/// The checks of one named node of the walk: the version gates, then the
/// ones its kind has.
fn node_diagnostics(
    node: &SyntaxNode,
    source: &str,
    target: Option<StackTarget>,
    catalog: &Catalog,
    suggestions: &mut Suggestions,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let to_range = |span: ByteSpan| range(source, span);
    for gate in gates::syntax_gates(node, source) {
        diagnostics.extend(gate.diagnostic(target, to_range));
    }
    if let Some((spacing, span)) = gates::command_spacing(node, source) {
        let word = gates::tree_children(node)
            .next()
            .map(|k| element_text(&k, source))
            .unwrap_or_default();
        match gates::spacing_gate(word, spacing, span, to_range(span)) {
            Ok(gate) => diagnostics.extend(gate.diagnostic(target, to_range)),
            Err(d) => diagnostics.push(*d),
        }
    }
    let kind = node.kind();
    if kind == K::UNKNOWN_COMMAND {
        diagnostics.push(unknown_command(node, source, suggestions));
    } else if let Some(name) = command_name(node, source) {
        if let Some(row) = catalog.command(&name)
            && let Some(d) = availability(
                target,
                &display_name(&name),
                "command",
                row.snapshot_only,
                &row.lifecycle(),
                row.availability(),
                keyword_span(node),
                &to_range,
            )
        {
            diagnostics.push(d);
        }
    } else if kind == K::FUNCTION_CALL {
        if let Some(d) = function_diagnostic(target, node, source, catalog, suggestions) {
            diagnostics.push(d);
        }
    } else if kind == K::INLINE_CAST {
        if let Some(d) = cast_diagnostic(target, node, source, catalog, suggestions) {
            diagnostics.push(d);
        }
    } else if kind == K::QUALIFIED_NAME {
        if let Some(d) = reserved_name(node, source) {
            diagnostics.push(d);
        }
    } else if kind == K::STRING {
        if let Some(d) = string_escape(node, source) {
            diagnostics.push(d);
        }
    } else if kind == K::LIKE_EXPRESSION {
        diagnostics.extend(pattern_problems(node, source));
    } else if kind == K::SELECTOR {
        let name = text_of(node, source);
        if !matches!(name.to_ascii_lowercase().as_str(), "data" | "failures") {
            diagnostics.push(Diagnostic::error(
                codes::ESQL_PARSE_ERROR,
                format!("unknown index selector `::{name}`; Elasticsearch knows `::data` and `::failures`"),
                range(source, span_of(node)),
            ));
        }
    } else if kind == K::QUALIFIED_INTERVAL {
        // The number; the unit after it.
        let value = node
            .children()
            .find(|v| v.kind() == K::NUMBER)
            .map(|v| text_of(&v, source));
        if value.is_some_and(|v| !v.bytes().all(|b| b.is_ascii_digit())) {
            diagnostics.push(Diagnostic::error(
                codes::ESQL_PARSE_ERROR,
                "a time span needs a whole number (`90 minutes`, not `1.5 hours`)",
                range(source, span_of(node)),
            ));
        }
    }
}

/// `root` and the nodes below it in document order, but not the insides of
/// a one-token node (`IndexName`'s string): what the checks see.
pub(crate) fn named_nodes(root: &SyntaxNode) -> impl Iterator<Item = SyntaxNode> {
    let mut stack = vec![root.clone()];
    std::iter::from_fn(move || {
        let node = stack.pop()?;
        #[cfg(test)]
        NAMED_READ.set(NAMED_READ.get() + 1);
        if !tree::is_leaf(node.kind()) {
            let at = stack.len();
            stack.extend(node.children());
            stack[at..].reverse();
        }
        Some(node)
    })
}

/// Words the expression lexer always reads as keywords. A field with one of
/// these names needs backticks: `` `by` ``.
const EXPRESSION_KEYWORDS: &[&str] = &[
    "and", "asc", "by", "desc", "false", "first", "in", "is", "last", "like", "not", "null",
    "nulls", "on", "or", "rlike", "true", "where", "with",
];

fn reserved_name(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let part = node.children().find(|part| {
        matches!(part.kind(), K::IDENTIFIER | K::JOIN_QUALIFIER)
            && EXPRESSION_KEYWORDS.contains(&text_of(part, source).to_ascii_lowercase().as_str())
    })?;
    let word = text_of(&part, source);
    Some(
        Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            format!(
                "`{word}` is an ES|QL keyword here; quote a field with that name as `` `{word}` ``"
            ),
            range(source, span_of(&part)),
        )
        .with_suggestion(format!("`{word}`")),
    )
}

/// Double-quoted strings allow only `\t \n \r \" \\`; anything else, such as
/// `"C:\Windows"`, fails the lexer. Triple-quoted strings take no escapes.
fn string_escape(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let t = text_of(node, source);
    if t.starts_with("\"\"\"") {
        return None;
    }
    let bytes = t.as_bytes();
    let mut i = 1;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if !matches!(bytes[i + 1], b't' | b'n' | b'r' | b'"' | b'\\') {
                let at = span_of(node).start + i;
                // The escaped character may be several bytes (`\é`): the span and the
                // message take all of it (#2591).
                let escaped = crate::cut(t, i + 1, t.len())
                    .chars()
                    .next()
                    .unwrap_or(char::from(bytes[i + 1]));
                return Some(
                    Diagnostic::error(
                        codes::ESQL_PARSE_ERROR,
                        format!(
                            "ES|QL strings allow only the escapes \\t \\n \\r \\\" \\\\; `\\{escaped}` fails. Use `\\\\` or a triple-quoted string"
                        ),
                        range(source, ByteSpan::new(at, at + 1 + escaped.len_utf8())),
                    )
                    .with_suggestion(double_invalid_escapes(t)),
                );
            }
            i += 2;
            continue;
        }
        i += 1;
    }
    None
}

/// `t` with each backslash that starts an invalid escape doubled, so
/// `"C:\Users\n\Bob"` becomes `"C:\\Users\n\\Bob"`: the valid escapes keep
/// their meaning and every other backslash becomes a literal one.
pub(crate) fn double_invalid_escapes(t: &str) -> String {
    let mut out = String::with_capacity(t.len() + 4);
    let mut chars = t.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(c);
        if c != '\\' {
            continue;
        }
        match chars.peek() {
            Some('t' | 'n' | 'r' | '"' | '\\') => out.push(chars.next().unwrap_or_default()),
            _ => out.push('\\'),
        }
    }
    out
}

/// The value of an ES|QL string literal: `"…"` with `\t \n \r \" \\`, or a
/// raw `"""…"""`. `None` when an escape is invalid (reported elsewhere).
pub(crate) fn string_value(raw: &str) -> Option<String> {
    if let Some(body) = raw.strip_prefix("\"\"\"") {
        return body.strip_suffix("\"\"\"").map(str::to_string);
    }
    let body = raw.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = String::with_capacity(body.len());
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        out.push(match chars.next()? {
            't' => '\t',
            'n' => '\n',
            'r' => '\r',
            '"' => '"',
            '\\' => '\\',
            _ => return None,
        });
    }
    Some(out)
}

/// `LIKE` and `RLIKE` patterns Elasticsearch fails to compile, on every
/// release (crates/testdata/oracles/elasticsearch/esql-functions): a `LIKE` escape
/// that is not `\*`, `\?`, or `\\`, and an `RLIKE` body Lucene's `RegExp`
/// rejects or cannot determinize.
fn pattern_problems(node: &SyntaxNode, source: &str) -> Vec<Diagnostic> {
    // The patterns follow the operator; the parser reads the operand before
    // it (`expressions.rs`, `Infix::Like`).
    let own = parts(node);
    let op = first_token(&own, &[K::LIKE_KW, K::RLIKE_KW]);
    let rlike = op.is_some_and(|at| own[at].kind() == K::RLIKE_KW);
    let mut out = Vec::new();
    for pattern in op.map(|at| nodes_after(&own, at)).into_iter().flatten() {
        if pattern.kind() != K::STRING {
            continue;
        }
        let Some(value) = string_value(text_of(pattern, source)) else {
            continue;
        };
        let at = range(source, span_of(pattern));
        if rlike {
            for problem in opentide_lucene::regexp::elasticsearch_problems(&value) {
                let mut d = Diagnostic::error(
                    codes::ESQL_PATTERN,
                    format!("RLIKE: {}", problem.message),
                    at,
                );
                d.severity = problem.severity;
                out.push(d);
            }
            continue;
        }
        let mut chars = value.chars();
        while let Some(c) = chars.next() {
            if c != '\\' {
                continue;
            }
            match chars.next() {
                Some('*' | '?' | '\\') => {}
                other => {
                    let what =
                        other.map_or("the end of the pattern".to_string(), |c| format!("`{c}`"));
                    out.push(Diagnostic::error(
                        codes::ESQL_PATTERN,
                        format!(
                            "LIKE escapes only `*`, `?`, and `\\`; a backslash before {what} fails. Write `\\\\` for a literal backslash"
                        ),
                        at,
                    ));
                    break;
                }
            }
        }
    }
    out
}

/// Nesting depth of expressions, counted the way Elasticsearch's parser
/// limit sees a chain of `AND`/`OR` terms: each logical, comparison,
/// arithmetic, predicate, cast, call, or parenthesized node adds one. A flat
/// chain of `k` terms nests `k - 1` levels (the first two terms the deepest,
/// as in a left-leaning tree); the span reported is the innermost pair.
pub(crate) fn expression_depth(root: &SyntaxNode) -> (usize, Option<ByteSpan>) {
    const NESTING: &[K] = &[
        K::NOT_EXPRESSION,
        K::AND_EXPRESSION,
        K::OR_EXPRESSION,
        K::IN_EXPRESSION,
        K::IS_NULL_EXPRESSION,
        K::LIKE_EXPRESSION,
        K::MATCH_EXPRESSION,
        K::COMPARISON,
        K::UNARY_EXPRESSION,
        K::BINARY_EXPRESSION,
        K::PARENTHESIZED_EXPRESSION,
        K::INLINE_CAST,
        K::FUNCTION_CALL,
    ];
    // Iterative: a 10 000-term chain must not overflow the stack.
    let mut stack = vec![(root.clone(), 0usize)];
    let (mut max, mut deepest) = (0usize, None);
    while let Some((node, base)) = stack.pop() {
        let kids: Vec<SyntaxNode> = gates::tree_child_nodes(&node).collect();
        let flat = matches!(
            node.kind(),
            K::AND_EXPRESSION | K::OR_EXPRESSION | K::BINARY_EXPRESSION
        ) && kids.len() > 1;
        let nesting = NESTING.contains(&node.kind());
        let levels = if flat { kids.len() - 1 } else { 1 };
        if nesting && base + levels > max {
            max = base + levels;
            deepest = Some(if flat {
                ByteSpan::new(span_of(&node).start, span_of(&kids[1]).end)
            } else {
                span_of(&node)
            });
        }
        let count = kids.len();
        for (i, kid) in kids.into_iter().enumerate().rev() {
            let depth = if !nesting {
                base
            } else if !flat {
                base + 1
            } else if i == 0 {
                base + levels
            } else {
                base + count - i
            };
            stack.push((kid, depth));
        }
    }
    (max, deepest)
}

/// The first syntax problem as a diagnostic: where it is, the word it sits
/// on, and what the parser expected there (its message names it).
fn parse_problem(tree: &tree::Tree, source: &str) -> Option<Diagnostic> {
    let problem = tree.problems.first()?;
    let at = problem.at.min(source.len());
    let rest = if problem.at_end {
        ""
    } else {
        source.get(at..).unwrap_or("")
    };
    // A bracket, pipe or operator is quoted alone; a word with its dots
    // (`host.name`) up to the next one: a whitespace-delimited chunk ran on
    // over `("a",`, or to the end of a query written without spaces.
    let chunk = rest.split(char::is_whitespace).next().unwrap_or_default();
    let stop = |c: char| "()[]{},|;=<>!+%".contains(c);
    let word = match rest.chars().next() {
        Some(c) if stop(c) => rest.split_at_checked(c.len_utf8()).map_or(rest, |(c, _)| c),
        _ => chunk.split(stop).next().unwrap_or_default(),
    };
    let near = if word.is_empty() {
        "ES|QL syntax error at the end of the query".to_string()
    } else {
        format!("ES|QL syntax error near `{word}`")
    };
    let message = format!("{near}: {}", problem.message);
    Some(Diagnostic::error(
        codes::ESQL_PARSE_ERROR,
        message,
        range(source, ByteSpan::new(at, at + word.len())),
    ))
}

/// The line and UTF-16 column of `span` in `source`: from the line table of
/// [`with_lines`] when one is installed for this very `source`, else by
/// [`span_to_range`]'s scan from the start (one scan per finding made a
/// query with many findings quadratic).
pub(crate) fn range(source: &str, span: ByteSpan) -> Range {
    LINES.with(|lines| match &*lines.borrow() {
        Some(table) if table.source == (source.as_ptr() as usize, source.len()) => Range {
            start: table.position(source, span.start),
            end: table.position(source, span.end),
        },
        _ => span_to_range(source, span),
    })
}

/// The line starts of the source an entry point is analyzing.
pub(crate) struct Lines {
    /// The source's address and length: the table is used for it only.
    source: (usize, usize),
    starts: Vec<usize>,
    /// Lines that are pure ASCII, where a column is a byte distance.
    ascii: Vec<bool>,
}

impl Lines {
    pub(crate) fn new(source: &str) -> Self {
        let mut starts = vec![0];
        starts.extend(source.match_indices('\n').map(|(i, _)| i + 1));
        let ascii = starts
            .iter()
            .enumerate()
            .map(|(i, &start)| {
                let end = starts.get(i + 1).copied().unwrap_or(source.len());
                source.as_bytes()[start..end].is_ascii()
            })
            .collect();
        Lines {
            source: (source.as_ptr() as usize, source.len()),
            starts,
            ascii,
        }
    }

    /// What [`opentide_core::offset_to_position`] answers, by a binary search.
    pub(crate) fn position(&self, source: &str, offset: usize) -> opentide_core::Position {
        let offset = source.floor_char_boundary(offset);
        let line = self
            .starts
            .partition_point(|&s| s <= offset)
            .saturating_sub(1);
        let start = self.starts.get(line).copied().unwrap_or(0);
        let character = if self.ascii.get(line).copied().unwrap_or(false) {
            offset - start
        } else {
            // A line's start follows a `\n`; `offset` is floored to a char.
            cut(source, start, offset)
                .chars()
                .map(char::len_utf16)
                .sum()
        };
        opentide_core::Position {
            line: u32::try_from(line).unwrap_or(u32::MAX),
            character: u32::try_from(character).unwrap_or(u32::MAX),
        }
    }
}

thread_local! {
    static LINES: std::cell::RefCell<Option<Lines>> = const { std::cell::RefCell::new(None) };
}

/// Runs `run` with the line table of `source` installed for [`range`], and
/// puts back whatever was installed before, even on a panic.
pub(crate) fn with_lines<T>(source: &str, run: impl FnOnce() -> T) -> T {
    struct Restore(Option<Lines>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            LINES.with(|lines| *lines.borrow_mut() = previous);
        }
    }
    let previous = LINES.with(|lines| lines.replace(Some(Lines::new(source))));
    let _restore = Restore(previous);
    run()
}

/// The text of a node or token.
pub(crate) fn element_text<'s>(element: &SyntaxElement, source: &'s str) -> &'s str {
    let span = element_span(element);
    source.get(span.start..span.end).unwrap_or("")
}

/// A join's kind (`LOOKUP`, `LEFT`): its first child when that is a token.
fn join_kind(node: &SyntaxNode) -> Option<SyntaxElement> {
    gates::tree_children(node)
        .next()
        .filter(|first| !is_named(first))
}

/// Catalog name of a command node: `stats`, `inline stats`, `lookup join`.
pub(crate) fn command_name(node: &SyntaxNode, source: &str) -> Option<String> {
    if !gates::is_command(node.kind()) {
        return None;
    }
    let base = tree::node_name(node.kind()).strip_suffix("_command")?;
    Some(match base {
        "unknown" => return None,
        "inline_stats" => {
            let first = gates::tree_children(node)
                .next()
                .map(|c| element_text(&c, source).to_ascii_lowercase());
            if first.as_deref() == Some("inlinestats") {
                "inlinestats".into()
            } else {
                "inline stats".into()
            }
        }
        "join" => {
            let join_kind = join_kind(node)
                .map(|k| element_text(&k, source).to_ascii_lowercase())
                .unwrap_or_else(|| "lookup".into());
            format!("{join_kind} join")
        }
        "fill_null" => "fillnull".into(),
        other => other.to_string(),
    })
}

pub(crate) fn display_name(name: &str) -> String {
    name.to_ascii_uppercase()
}

/// The command's keyword (`LIMIT`), for the version gates: [`keyword_span`]
/// of a one-keyword command.
pub(crate) fn keyword_span_of(node: &SyntaxNode) -> ByteSpan {
    let start = usize::from(node.text_range().start());
    let end = node
        .children_with_tokens()
        .next()
        .filter(|first| first.as_token().is_some())
        .map_or(start, |first| usize::from(first.text_range().end()));
    ByteSpan::new(start, end.max(start + 1))
}

/// The command's leading keywords (`LOOKUP JOIN`, `INLINE STATS`).
pub(crate) fn keyword_span(node: &SyntaxNode) -> ByteSpan {
    let start = span_of(node).start;
    let mut end = start;
    let several = matches!(node.kind(), K::INLINE_STATS_COMMAND | K::JOIN_COMMAND);
    // Lazy: a command of 100,000 names is read up to its first name.
    for child in gates::tree_children(node) {
        if is_named(&child) || matches!(child.kind(), K::PIPE | K::L_PAREN) {
            break;
        }
        end = element_span(&child).end;
        if !several {
            break;
        }
    }
    // The join's kind and the child after it (`JOIN`).
    if node.kind() == K::JOIN_COMMAND && join_kind(node).is_some() {
        for kid in gates::tree_children(node).take(2) {
            end = end.max(element_span(&kid).end);
        }
    }
    ByteSpan::new(start, end.max(start + 1))
}

/// The catalog's "did you mean" answers within one analysis, by name. Each
/// is a scan of the whole catalog, and a query can repeat one unknown name
/// thousands of times (`EVAL f(x), f(x), …`): asking once per name keeps a
/// query with many findings linear with a small constant.
struct Suggestions {
    catalog: &'static Catalog,
    commands: HashMap<String, Option<String>>,
    functions: HashMap<String, Option<String>>,
    types: HashMap<String, Option<String>>,
}

impl Suggestions {
    fn new(catalog: &'static Catalog) -> Self {
        Suggestions {
            catalog,
            commands: HashMap::new(),
            functions: HashMap::new(),
            types: HashMap::new(),
        }
    }

    fn command(&mut self, name: &str) -> Option<String> {
        let catalog = self.catalog;
        Self::memo(&mut self.commands, name, |n| catalog.suggest_command(n))
    }

    fn function(&mut self, name: &str) -> Option<String> {
        let catalog = self.catalog;
        Self::memo(&mut self.functions, name, |n| catalog.suggest_function(n))
    }

    fn cast_type(&mut self, name: &str) -> Option<String> {
        let catalog = self.catalog;
        Self::memo(&mut self.types, name, |n| catalog.suggest_type(n))
    }

    fn memo(
        seen: &mut HashMap<String, Option<String>>,
        name: &str,
        suggest: impl FnOnce(&str) -> Option<String>,
    ) -> Option<String> {
        if let Some(known) = seen.get(name) {
            return known.clone();
        }
        SUGGESTION_SCANS.set(SUGGESTION_SCANS.get() + 1);
        let answer = suggest(name);
        seen.insert(name.to_string(), answer.clone());
        answer
    }
}

thread_local! {
    /// The catalog scans for a "did you mean" on this thread: [`suggestion_scans`].
    static SUGGESTION_SCANS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many times this thread has scanned the catalog for a "did you mean"
/// (an unknown command, function or type). For the tests that hold it to one
/// scan per distinct name in a query (`tests/entry_points.rs`). Not API.
#[doc(hidden)]
pub fn suggestion_scans() -> usize {
    SUGGESTION_SCANS.get()
}

fn unknown_command(node: &SyntaxNode, source: &str, suggestions: &mut Suggestions) -> Diagnostic {
    // The name: the command's first node.
    let name_node = node.children().next().unwrap_or_else(|| node.clone());
    let name = text_of(&name_node, source);
    let mut d = Diagnostic::error(
        codes::ESQL_UNKNOWN_COMMAND,
        format!(
            "unknown ES|QL command `{name}`; Elasticsearch rejects it, and Kibana 9.4 and 9.5 run a non-aggregating rule without it"
        ),
        range(source, span_of(&name_node)),
    );
    if let Some(s) = suggestions.command(name) {
        d = d.with_suggestion(display_name(&s));
    }
    d
}

fn function_diagnostic(
    target: Option<StackTarget>,
    node: &SyntaxNode,
    source: &str,
    catalog: &Catalog,
    suggestions: &mut Suggestions,
) -> Option<Diagnostic> {
    // The name: the call's first node.
    let name_node = node.children().next()?;
    if name_node.kind() == K::PARAMETER {
        return None;
    }
    let name = text_of(&name_node, source);
    let span = span_of(&name_node);
    let lower = name.to_ascii_lowercase();
    if lower != "first" && lower != "last" && EXPRESSION_KEYWORDS.contains(&lower.as_str()) {
        // `in(x)`: the expression lexer reads the name as a keyword.
        return Some(Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            format!("`{name}` is an ES|QL keyword and cannot name a function"),
            range(source, span),
        ));
    }
    match catalog.function(name) {
        Some(row) => availability(
            target,
            &format!("{}()", name.to_ascii_uppercase()),
            "function",
            row.snapshot_only,
            &row.lifecycle(),
            row.availability(),
            span,
            &|s| range(source, s),
        ),
        None => {
            let mut d = Diagnostic::error(
                codes::ESQL_UNKNOWN_FUNCTION,
                format!("unknown ES|QL function `{name}`"),
                range(source, span),
            );
            if let Some(s) = suggestions.function(name) {
                d = d.with_suggestion(s.to_ascii_uppercase());
            }
            Some(d)
        }
    }
}

/// `::type`: a name no release can cast to is an error (Elasticsearch fails
/// to parse it: "Unknown data type" or "Unsupported conversion"); a name only
/// some releases know is a version gate.
fn cast_diagnostic(
    target: Option<StackTarget>,
    node: &SyntaxNode,
    source: &str,
    catalog: &Catalog,
    suggestions: &mut Suggestions,
) -> Option<Diagnostic> {
    let type_node = node.children().find(|c| c.kind() == K::TYPE_NAME)?;
    let name = text_of(&type_node, source);
    if name.starts_with('?') || name.starts_with('`') {
        return None;
    }
    let span = span_of(&type_node);
    match catalog.cast_type(name) {
        // The gate's text is built only when it fires (ADR 0014 §4).
        Some(row) if !gates::Gate::fires(row.availability(), target) => None,
        Some(row) => {
            let mut gate = gates_for_type(row, span);
            if !row.function.is_empty() {
                gate.note = Some(format!(
                    "the cast calls `{}()`",
                    row.function.to_ascii_uppercase()
                ));
            }
            gate.diagnostic(target, |s| range(source, s))
        }
        None => {
            let mut d = Diagnostic::error(
                codes::ESQL_UNKNOWN_TYPE,
                format!(
                    "`{name}` is not an ES|QL type Elasticsearch can cast to; use a type such as `keyword`, `long`, `double`, `ip`, or `datetime`"
                ),
                range(source, span),
            );
            if let Some(s) = suggestions.cast_type(name) {
                d = d.with_suggestion(s);
            }
            Some(d)
        }
    }
}

fn gates_for_type(row: &TypeRow, span: ByteSpan) -> gates::Gate {
    gates::Gate {
        subject: format!("cast type `::{}`", row.name),
        available: row.availability(),
        note: None,
        suggestion: None,
        floor_severity: None,
        span,
    }
}

/// Snapshot-only names fail on every release. Otherwise the catalog's
/// release lines decide (see [`gates::Gate::diagnostic`]); a row without
/// them falls back to the docs lifecycle: a declared target older than the
/// first documented release is a warning, and with no target, first
/// documented at 9.2 or later is information (missing on 8.19). Preview
/// names may change.
#[expect(
    clippy::too_many_arguments,
    reason = "a private helper, called with each fact of one name"
)]
pub(crate) fn availability(
    target: Option<StackTarget>,
    name: &str,
    what: &str,
    snapshot_only: bool,
    lifecycle: &Lifecycle,
    available: Option<Availability>,
    span: ByteSpan,
    to_range: &dyn Fn(ByteSpan) -> Range,
) -> Option<Diagnostic> {
    // The line and column are found only for a finding: a scan from the start
    // of the source per command made a long pipeline quadratic.
    let range = || to_range(span);
    if snapshot_only {
        return Some(Diagnostic::error(
            codes::ESQL_UNAVAILABLE,
            format!(
                "{what} `{name}` exists only in Elasticsearch snapshot builds; release clusters reject it"
            ),
            range(),
        ));
    }
    if let Some(available) = available {
        // The gate's text is built only when it fires: most names are
        // available everywhere (ADR 0014 §4).
        if gates::Gate::fires(available, target) {
            let described = lifecycle.describe();
            let gate = gates::Gate {
                subject: format!("{what} `{name}`"),
                available,
                note: (!described.is_empty()).then_some(described),
                suggestion: None,
                floor_severity: None,
                span,
            };
            if let Some(d) = gate.diagnostic(target, to_range) {
                return Some(d);
            }
        }
        let ga_on_target = match (target, lifecycle.ga) {
            (Some(StackTarget::Serverless), _) => true,
            (Some(StackTarget::Version(v)), Some(ga)) => v >= ga,
            _ => false,
        };
        if ga_on_target {
            return None;
        }
    } else if let Some(target) = target {
        // A declared target older than the first documented release lacks it.
        if let Some(first) = lifecycle.first().filter(|v| !target.at_least(*v)) {
            return Some(Diagnostic::warning(
                codes::ESQL_UNAVAILABLE,
                format!(
                    "{what} `{name}` needs Elasticsearch {first} or later ({}); the declared stack {target} lacks it",
                    lifecycle.describe()
                ),
                range(),
            ));
        }
    } else if let Some(first) = lifecycle.after_floor() {
        let mut d = Diagnostic::warning(
            codes::ESQL_UNAVAILABLE,
            format!(
                "{what} `{name}` needs Elasticsearch {first} or later ({}); an 8.19 cluster rejects it",
                lifecycle.describe()
            ),
            range(),
        );
        d.severity = Severity::Information;
        return Some(d);
    }
    if !lifecycle.is_ga() && (lifecycle.preview.is_some() || lifecycle.preview_unversioned) {
        let mut d = Diagnostic::warning(
            codes::ESQL_UNAVAILABLE,
            format!(
                "{what} `{name}` is in technical preview ({}); Elastic may change or remove it",
                lifecycle.describe()
            ),
            range(),
        );
        d.severity = Severity::Information;
        return Some(d);
    }
    None
}

/// Non-aggregating `FROM` queries need `METADATA _id` so Elastic Security can
/// de-duplicate alerts ([elastic-1.0] Advisories).
fn metadata_id_advisory(root: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let query = root.children().find(|c| c.kind() == K::QUERY)?;
    let mut commands = parts(&query).into_iter().filter_map(NodeOrToken::into_node);
    let source_cmd = commands.next()?;
    if source_cmd.kind() != K::FROM_COMMAND {
        return None;
    }
    if commands.any(|c| c.kind() == K::STATS_COMMAND) {
        return None;
    }
    let metadata = source_cmd.children().find(|c| c.kind() == K::METADATA);
    let has_id = metadata.as_ref().is_some_and(|m| {
        m.children()
            .any(|f| f.kind() == K::METADATA_FIELD && text_of(&f, source) == "_id")
    });
    if has_id {
        return None;
    }
    let span = metadata
        .as_ref()
        .map_or_else(|| keyword_span(&source_cmd), span_of);
    Some(
        Diagnostic::warning(
            codes::ESQL_METADATA_ID,
            "non-aggregating ES|QL query lacks `METADATA _id`; before 9.4 Elastic Security cannot de-duplicate its alerts (9.4 and later add it)",
            range(source, span),
        )
        .with_suggestion("METADATA _id, _version, _index"),
    )
}

/// What [`analyze_with`](crate::analyze_with) reads of a tree, from one walk over it (ADR 0014
/// §5a).
pub(crate) struct Walked {
    /// The nodes the checks see, as [`named_nodes`] gives them.
    pub(crate) named: Vec<SyntaxNode>,
    /// The tree-sitter tree's leaves in document order, as the highlight
    /// read them ([`tree_children`](gates::tree_children) down to a node
    /// with none): tokens, comments, one-token nodes and empty nodes.
    pub(crate) leaves: Vec<SyntaxElement>,
}

#[cfg(test)]
thread_local! {
    /// Elements [`walk`] visited on this thread.
    pub(crate) static VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Nodes [`named_nodes`] gave on this thread.
    pub(crate) static NAMED_READ: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Visits each element of `root` once, in preorder. The elements below a
/// one-token node (`tree::is_leaf`) are visited but taken by neither the
/// checks nor the highlight, as neither walk it replaces read there. The
/// root is never read in place. A node is a leaf of the highlight when none of its children is
/// listed: whitespace is not, and a `WITH {…}` (`NamedParameters`) child
/// lists its own children in its place, so it is never a leaf itself.
pub(crate) fn walk(root: &SyntaxNode) -> Walked {
    /// An open node: its depth, its place among the leaves while no child is
    /// listed, and whether it is a `NamedParameters` read in place.
    struct Open {
        depth: usize,
        leaf_at: Option<usize>,
        in_place: bool,
    }
    let mut named = Vec::new();
    let mut leaves: Vec<Option<SyntaxElement>> = Vec::new();
    let mut open: Vec<Open> = Vec::new();
    // The depth of the one-token node being skipped.
    let mut skipping: Option<usize> = None;
    opentide_parse::walk_once(root, |element, depth| {
        #[cfg(test)]
        VISITS.set(VISITS.get() + 1);
        if let Some(at) = skipping {
            if depth > at {
                return;
            }
            skipping = None;
        }
        while open.last().is_some_and(|o| o.depth >= depth) {
            open.pop();
        }
        let listed = match &element {
            NodeOrToken::Token(t) => t.kind() != K::WHITESPACE,
            NodeOrToken::Node(_) => true,
        };
        // The child is listed by the nearest node not read in place: a
        // listed child makes it no leaf.
        let in_place = depth > 0
            && matches!(&element, NodeOrToken::Node(n) if n.kind() == K::NAMED_PARAMETERS)
            && !open.last().is_some_and(|o| o.in_place);
        if listed
            && !in_place
            && let Some(parent) = open.iter_mut().rev().find(|o| !o.in_place)
            && let Some(at) = parent.leaf_at.take()
        {
            leaves[at] = None;
        }
        match element {
            NodeOrToken::Token(token) => {
                if listed {
                    leaves.push(Some(NodeOrToken::Token(token)));
                }
            }
            NodeOrToken::Node(node) => {
                let one_token = tree::is_leaf(node.kind());
                let leaf_at = (!in_place).then(|| {
                    leaves.push(Some(NodeOrToken::Node(node.clone())));
                    leaves.len() - 1
                });
                if one_token {
                    skipping = Some(depth);
                } else {
                    open.push(Open {
                        depth,
                        leaf_at,
                        in_place,
                    });
                }
                named.push(node);
            }
        }
    });
    Walked {
        named,
        leaves: leaves.into_iter().flatten().collect(),
    }
}
