//! The one walk over an ES|QL tree (ADR 0014 §5a): the diagnostics of each
//! node, and the leaves it hands to the highlight ([`crate::highlight`]).
//! The version gates of the syntax forms only some releases accept are
//! [`gates`].

pub(crate) mod gates;

use crate::catalog::{Catalog, Lifecycle, StackVersion, TypeRow, unquoted};
use crate::embedded::{self, InnerTokens};
use crate::highlight::highlight_leaves;
use crate::syntax::SyntaxKind as K;
use crate::version::{Availability, StackTarget};
use crate::{AnalyzeResult, SyntaxNode, ecs, tree};
use gates::{
    SyntaxElement, element_span, first_token, is_named, nodes_after, parts, span_of, text_of,
};
use opentide_core::text::foreign_space;
use opentide_core::{ByteSpan, Diagnostic, Range, Severity, codes, span_to_range};
use opentide_highlight::HighlightSpec;
use rowan::NodeOrToken;
use std::collections::HashMap;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    decode_utf8, decode_utf8_encode_utf8, encode_utf8, encode_utf8_valid_utf8, is_char_boundary,
    length_of_first_scalar, pop_first_scalar, valid_utf8, valid_utf8_concat, valid_utf8_split,
};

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
    // The tokens of the queries inside `KQL("…")` and `QSTR("…")`.
    let mut inner = InnerTokens::new();
    let mut subqueries = Vec::new();
    for node in walked.named {
        if node.kind() == K::SOURCE_SUBQUERY {
            subqueries.push(node.clone());
        }
        node_diagnostics(
            &node,
            source,
            target,
            catalog,
            &mut suggestions,
            &mut diagnostics,
        );
        if let Some(query) = embedded::query(&node, source) {
            query.check(source, target, &mut diagnostics, &mut inner);
        }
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
    // every one holds ECS documents, for the query and each subquery.
    opentide_ecs::merge(
        &mut diagnostics,
        ecs::dataset_diagnostics(&tree, &subqueries, source),
    );
    // The tree the checks read: a second parse doubled the cost of a long query.
    let tokens = highlight_leaves(spec, walked.leaves, source, catalog, &inner);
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
// unproved(library): it hands each node of a `rowan` tree, which Verus cannot read, to the check of its kind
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
    if matches!(kind, K::QUALIFIED_NAME | K::COMMAND_OPTION) {
        diagnostics.extend(reserved_name(node, source));
    }
    if matches!(
        kind,
        K::LIMIT_COMMAND | K::SAMPLE_COMMAND | K::MMR_COMMAND | K::METADATA_FIELD | K::SET_COMMAND
    ) {
        diagnostics.extend(refused_value(node, source));
    }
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
    } else if kind == K::INDEX_PATTERN {
        diagnostics.extend(index_characters(node, source));
        diagnostics.extend(index_space(node, source));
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
    } else if kind == K::JOIN_QUALIFIER {
        diagnostics.extend(qualifier_slash(node, source));
    }
}

/// What the grammar reads and Elasticsearch refuses before it runs the query: a `LIMIT` that is no
/// whole number, a `SAMPLE` that is no probability, an `MMR` with a limit below one, a parameter in
/// `METADATA`, a sign in a setting and a setting with no query after it.
// Out of line: `node_diagnostics` runs on every node, and few are one of these.
#[inline(never)]
// unproved(library): the value is a node of a `rowan` tree, read by `str::parse`; Verus reads neither
fn refused_value(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let refused = |span: ByteSpan, message: String| {
        Some(Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            message,
            range(source, span),
        ))
    };
    let kind = node.kind();
    match kind {
        K::LIMIT_COMMAND | K::SAMPLE_COMMAND => {
            let (value, span) = first_node(node)?;
            let text = source.get(span.start..span.end)?;
            let taken = match value {
                K::NUMBER if kind == K::LIMIT_COMMAND => text.parse::<i32>().is_ok(),
                K::NUMBER => text.parse::<f64>().is_ok_and(|p| p > 0.0 && p < 1.0),
                K::UNARY_EXPRESSION => {
                    // The sign and the number, without the blanks and comments between them. A
                    // sign with no number is a syntax error already.
                    let sign = text.get(..1)?;
                    let number = node.first_child()?.first_child()?;
                    let signed = format!("{sign}{}", text_of(&number, source));
                    number.kind() == K::NUMBER
                        && if kind == K::LIMIT_COMMAND {
                            signed.parse::<i32>().is_ok_and(|n| n >= 0)
                        } else {
                            signed.parse::<f64>().is_ok_and(|p| p > 0.0 && p < 1.0)
                        }
                }
                K::STRING | K::BOOLEAN | K::NULL | K::ARRAY | K::QUALIFIED_INTERVAL => false,
                // A parameter's value is not known here, and an error is reported as one.
                _ => true,
            };
            let expected = if kind == K::LIMIT_COMMAND {
                "`LIMIT` takes a whole number"
            } else {
                "`SAMPLE` takes a number between 0 and 1, both excluded"
            };
            (!taken).then(|| refused(span, format!("{expected}, not `{text}`")))?
        }
        K::MMR_COMMAND => {
            let limit = node
                .children()
                .filter(|n| matches!(n.kind(), K::NUMBER | K::UNARY_EXPRESSION))
                .last()?;
            let text = text_of(&limit, source);
            // Below one is a negative one or a zero.
            let positive =
                !text.starts_with('-') && text.bytes().any(|b| (b'1'..=b'9').contains(&b));
            (!positive && text.ends_with(|c: char| c.is_ascii_digit())).then(|| {
                let message = format!("the `LIMIT` of `MMR` is at least 1, not `{text}`");
                refused(span_of(&limit), message)
            })?
        }
        K::METADATA_FIELD => {
            let text = text_of(node, source);
            let name = text.strip_prefix('?')?;
            let name = name.strip_prefix('?').unwrap_or(name);
            name.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                .then(|| {
                    let message = format!("`METADATA` takes the name of a field, not `{text}`");
                    refused(span_of(node), message)
                })?
        }
        K::SET_COMMAND => {
            let span = span_of(node);
            let text = text_of(node, source);
            // Most settings have neither: read the text before the tree.
            if text.contains(['+', '-'])
                && let Some(sign) = node
                    .descendants_with_tokens()
                    .filter_map(NodeOrToken::into_token)
                    .find(|t| matches!(t.kind(), K::PLUS | K::MINUS))
            {
                let at = usize::from(sign.text_range().start());
                let sign = sign.text();
                return refused(
                    ByteSpan::new(at, at + sign.len()),
                    format!(
                        "a number in a setting has no sign: Elasticsearch refuses the `{sign}`"
                    ),
                );
            }
            // Of several settings, the last one says it. Asked first: a walk of the siblings at each
            // setting would be quadratic.
            if !text.ends_with(';') || node.next_sibling().is_some() {
                return None;
            }
            let queries = node.parent()?.green().children().any(|c| {
                c.into_node()
                    .is_some_and(|n| K::from_raw(n.kind()) == K::QUERY)
            });
            (!queries).then(|| refused(span, "a query must follow the setting".to_string()))?
        }
        _ => None,
    }
}

/// The kind and the place of `node`'s first child node, read from the tree's data: a cursor on it
/// would allocate.
// unproved(library): the children and their lengths are `rowan`'s green tree, which Verus cannot read
fn first_node(node: &SyntaxNode) -> Option<(K, ByteSpan)> {
    let mut start = usize::from(node.text_range().start());
    for child in node.green().children() {
        let end = start + usize::from(child.text_len());
        if let NodeOrToken::Node(child) = child {
            return Some((K::from_raw(child.kind()), ByteSpan::new(start, end)));
        }
        start = end;
    }
    None
}

/// An index name with a character Elasticsearch refuses in one, an error when
/// it parses the query (#4329). `FROM` and `TS` names are checked in full, and
/// a quoted source may list several. A name on a remote cluster and `LOOKUP
/// JOIN`'s index are checked for `/` only (#5359).
// unproved(library): the name's parts are `rowan` nodes, its list split by `str::split`; Verus reads neither
fn index_characters(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    // Most names have none: read the text before the tree.
    if !text_of(node, source)
        .trim_matches('"')
        .contains(is_refused_in_index)
    {
        return None;
    }
    let join = match node.parent()?.kind() {
        K::FROM_COMMAND | K::TS_COMMAND => false,
        K::JOIN_COMMAND => true,
        _ => return None,
    };
    let cluster = node.children().find(|c| c.kind() == K::CLUSTER);
    if let Some(cluster) = &cluster
        && cluster_slash(text_of(cluster, source))
    {
        return Some(refused_name(Part::Cluster, '/', cluster, source));
    }
    let name = node.children().find(|c| c.kind() == K::INDEX_NAME)?;
    let raw = text_of(&name, source);
    let scope = match (join, &cluster) {
        (true, _) => Scope::Join,
        (false, Some(_)) => Scope::Remote,
        (false, None) => Scope::Source,
    };
    let (part, refused) = if raw.starts_with('"') {
        let value = string_value(raw)?;
        let mut depth = 0_usize;
        value
            // A comma in a date math format separates no names.
            .split(|c| {
                match c {
                    '{' => depth += 1,
                    '}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                c == ',' && depth == 0
            })
            .find_map(|one| refused_character(one, scope))
    } else {
        refused_character(raw, scope)
    }?;
    Some(refused_name(part, refused, &name, source))
}

/// Where an index name is read.
#[derive(Clone, Copy)]
enum Scope {
    /// `FROM` or `TS`, on this cluster.
    Source,
    /// The index after a remote cluster's `:`.
    Remote,
    /// `LOOKUP JOIN`'s index.
    Join,
}

/// The part of an index pattern a finding is about.
#[derive(Clone, Copy)]
enum Part {
    Cluster,
    Index,
}

/// The finding on `node`, a cluster's or an index's name that holds `refused`.
// unproved(no-promise): a finding's wording
fn refused_name(part: Part, refused: char, node: &SyntaxNode, source: &str) -> Diagnostic {
    let message = match part {
        Part::Cluster => format!(
            "a cluster name cannot contain `{refused}`; a remote cluster's alias holds letters, digits, `_` and `-`"
        ),
        Part::Index => format!(
            "an index name cannot contain `{refused}`; Elasticsearch refuses `\\`, `/`, `?`, `\"`, `<`, `>`, `|`, a space and a comma in one, and takes a date math name as `<logs-{{now/d}}>`"
        ),
    };
    Diagnostic::error(
        codes::ESQL_PARSE_ERROR,
        message,
        range(source, span_of(node)),
    )
}

/// A `LOOKUP JOIN` qualifier with a `/` in it, which the index pattern's scan
/// takes and Elasticsearch refuses.
// unproved(library): the text is a `rowan` node's, and vstd has no contract for `str::contains`
fn qualifier_slash(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    text_of(node, source).contains('/').then(|| {
        Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            "a `LOOKUP JOIN` qualifier cannot contain `/`",
            range(source, span_of(node)),
        )
    })
}

/// An index pattern with a no-break space or the like in it, which
/// Elasticsearch takes for a part of the name: `Unknown index [logs\u{a0}]`.
fn index_space(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let space = foreign_space(text_of(node, source))?;
    Some(Diagnostic::warning(
        codes::ESQL_PARSE_ERROR,
        format!("this index name holds {space}"),
        range(source, span_of(node)),
    ))
}

/// The first character of `name` Elasticsearch refuses in an index name (`*`
/// is a wildcard here), if it has one, and the part that holds it. `None` for a
/// date math name, `<logs-{now/d}>`, one left out, `-logs`, and for the spaces
/// around a name. Of a remote name, `cluster:logs`, and of `LOOKUP JOIN`'s
/// index, only a `/` is reported: Elasticsearch may take the others there.
// unproved(library): vstd has no contract for `str::trim`, `split_once`, `starts_with` or `chars`, which choose here
fn refused_character(name: &str, scope: Scope) -> Option<(Part, char)> {
    let name = name.trim();
    // `logs::data` reads one of the index's stores.
    let name = name.split_once("::").map_or(name, |(index, _)| index);
    if is_date_math(name) {
        return None;
    }
    // A remote name in quotes, or one a `/` took the `:` of.
    let (name, scope) = match name.split_once(':') {
        Some((cluster, _)) if cluster_slash(cluster) => return Some((Part::Cluster, '/')),
        Some((_, index)) => (index, Scope::Remote),
        None => (name, scope),
    };
    let slash = match scope {
        Scope::Source if name.starts_with('-') => return None,
        Scope::Source => {
            return name
                .chars()
                .find(|&c| is_refused_in_index(c))
                .map(|c| (Part::Index, c));
        }
        // Elasticsearch takes the wildcards off before it looks for the `-`.
        Scope::Remote => !bare(name).starts_with('-') && stray_slash(name),
        Scope::Join => stray_slash(name),
    };
    slash.then_some((Part::Index, '/'))
}

/// Whether a cluster's name holds a `/`, which no cluster's alias does. Two are
/// left alone, as Elasticsearch runs them: a pattern with a wildcard, which may
/// match no cluster, and a name that starts as date math, which it reads as an
/// index of this cluster.
// unproved(library): vstd has no contract for `str::starts_with` or `contains`
fn cluster_slash(cluster: &str) -> bool {
    let math = cluster
        .strip_prefix('-')
        .unwrap_or(cluster)
        .starts_with('<');
    !math && !cluster.contains('*') && cluster.contains('/')
}

/// Whether an index's or a cluster's name holds a `/` outside date math.
// unproved(library): vstd has no contract for `str::contains`
fn stray_slash(name: &str) -> bool {
    name.contains('/') && !is_date_math(bare(name))
}

/// `name` without the wildcards and blanks around it.
// unproved(library): vstd has no contract for `str::trim_matches`
fn bare(name: &str) -> &str {
    name.trim_matches(|c: char| c == '*' || c.is_whitespace())
}

/// Whether `name` is date math, `<logs-{now/d}>`, left out or not.
// unproved(library): vstd has no contract for `str::strip_prefix`, `starts_with` or `ends_with`
fn is_date_math(name: &str) -> bool {
    let name = name.strip_prefix('-').unwrap_or(name);
    name.starts_with('<') && name.ends_with('>')
}

/// Whether Elasticsearch refuses `c` in an index name.
fn is_refused_in_index(c: char) -> bool {
    matches!(c, '\\' | '/' | '?' | '"' | '<' | '>' | '|' | ' ' | ',')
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
    // `MV_EXPAND` reserves no word; the parser holds what `FUSE` and `MMR` reserve, and
    // `CHANGE_POINT` before its `BY`.
    let own_words = node.parent().is_some_and(|command| match command.kind() {
        K::MV_EXPAND_COMMAND | K::FUSE_COMMAND | K::MMR_COMMAND => true,
        K::CHANGE_POINT_COMMAND => !command
            .children_with_tokens()
            .take_while(|part| part.as_node() != Some(node))
            .any(|part| part.kind() == K::BY_KW),
        _ => false,
    });
    if own_words {
        return None;
    }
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
/// The first invalid escape is [`bad_escape`]'s.
fn string_escape(node: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let t = text_of(node, source);
    if t.starts_with("\"\"\"") {
        return None;
    }
    let i = bad_escape(t.as_bytes())?;
    let at = span_of(node).start + i;
    // The escaped character may be several bytes (`\é`): the span and the
    // message take all of it (#2591), and end on a char boundary (#2670).
    let end = escaped_end(t, i);
    let escaped = crate::cut(t, i + 1, end);
    Some(
        Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            format!(
                "ES|QL strings allow only the escapes \\t \\n \\r \\\" \\\\; `\\{escaped}` fails. Use `\\\\` or a triple-quoted string"
            ),
            range(source, ByteSpan::new(at, at + 1 + escaped.len())),
        )
        .with_suggestion(double_invalid_escapes(t)),
    )
}

/// `t` with each backslash that starts an invalid escape doubled, so
/// `"C:\Users\n\Bob"` becomes `"C:\\Users\n\\Bob"`: the valid escapes keep
/// their meaning and every other backslash becomes a literal one
/// ([`doubled_escapes`]).
pub(crate) fn double_invalid_escapes(t: &str) -> String {
    doubled_escapes(t)
}

/// The value of an ES|QL string literal: `"…"` with `\t \n \r \" \\`, or a
/// raw `"""…"""`. `None` when an escape is invalid (reported elsewhere):
/// [`body_value`].
pub(crate) fn string_value(raw: &str) -> Option<String> {
    if let Some(body) = raw.strip_prefix("\"\"\"") {
        return body.strip_suffix("\"\"\"").map(str::to_string);
    }
    body_value(raw.strip_prefix('"')?.strip_suffix('"')?)
}

/// Where the character the `\` at byte `i` of `t` escapes ends: past its last
/// byte, read from its lead byte; `t`'s length when byte `i` is not a `\` before
/// the last byte.
///
/// Proved (#2670): on a char boundary of `t` and inside it, past the escaped
/// character's first byte, so a span that ends there never splits a
/// character (`opentide_spec::lemma_char_end`).
#[verus_spec(r =>
    ensures
        r <= t.spec_bytes().len(),
        vstd::utf8::is_char_boundary(t.spec_bytes(), r as int),
        i + 1 < t.spec_bytes().len() && t.spec_bytes()[i as int] == 92u8 ==> i + 1 < r,
)]
pub(crate) fn escaped_end(t: &str, i: usize) -> usize {
    let b = t.as_bytes();
    proof! {
        vstd::utf8::encode_utf8_valid_utf8(t@);
        vstd::utf8::is_char_boundary_start_end_of_seq(b@);
    }
    if i >= b.len() || i + 1 >= b.len() || b[i] != b'\\' {
        return b.len();
    }
    proof! {
        // A `\` is no continuation byte: it starts a one-byte character.
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(b@, i as int);
        opentide_spec::lemma_char_end(b@, i as int);
        opentide_spec::lemma_char_end(b@, i + 1);
    }
    let lead = b[i + 1];
    let width = if lead < 0x80 {
        1
    } else if lead < 0xe0 {
        2
    } else if lead < 0xf0 {
        3
    } else {
        4
    };
    i + 1 + width
}

/// Whether `\` may escape `b`.
#[verus_spec(r => ensures r == escapable(b))]
fn is_escapable(b: u8) -> bool {
    b == b't' || b == b'n' || b == b'r' || b == b'"' || b == b'\\'
}

/// What an escape of `b` stands for.
#[verus_spec(r => ensures r == unescaped(b))]
fn unescape(b: u8) -> u8 {
    if b == b't' {
        b'\t'
    } else if b == b'n' {
        b'\n'
    } else if b == b'r' {
        b'\r'
    } else {
        b
    }
}

/// Where the first invalid escape of a `"…"` token is.
///
/// Proved (#2670): [`first_bad`] from byte 1.
#[verus_spec(r =>
    ensures
        r matches Some(i) ==> first_bad(t@, 1) == Some(i as int),
        r is None ==> first_bad(t@, 1) is None,
)]
pub(crate) fn bad_escape(t: &[u8]) -> Option<usize> {
    let len = t.len();
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == t@.len(),
            1 <= i,
            first_bad(t@, 1) == first_bad(t@, i as int),
        decreases len - i,
    ))]
    while i < len && len - i > 1 {
        if t[i] == b'\\' {
            if !is_escapable(t[i + 1]) {
                return Some(i);
            }
            i += 2;
        } else {
            i += 1;
        }
    }
    None
}

/// The value of a `"…"` string's body: `None` at an invalid escape.
///
/// Proved (#2670): the bytes of [`strict`], and `None` exactly when it is.
#[verus_spec(r =>
    ensures
        r is None <==> strict(body.spec_bytes()) is None,
        r matches Some(s) ==> strict(body.spec_bytes()) == Some(encode_utf8(s@)),
)]
pub(crate) fn body_value(body: &str) -> Option<String> {
    let bytes = body.as_bytes();
    let len = bytes.len();
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut i = 0;
    proof! {
        assert(bytes@.skip(0) =~= bytes@);
        if let Some(r) = strict(bytes@) {
            assert(out@ + r =~= r);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            bytes@ == body.spec_bytes(),
            0 <= i <= len,
            strict(bytes@) == after(out@, strict(bytes@.skip(i as int))),
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost s = bytes@.skip(i as int); }
        proof_decl! { let ghost was = out@; }
        proof! {
            assert(s[0] == bytes@[i as int]);
        }
        if bytes[i] == b'\\' {
            if i + 1 < len && is_escapable(bytes[i + 1]) {
                proof! {
                    assert(s[1] == bytes@[i + 1]);
                    assert(s.skip(2) =~= bytes@.skip(i + 2));
                }
                out.push(unescape(bytes[i + 1]));
                i += 2;
                proof! {
                    if let Some(r) = strict(bytes@.skip(i as int)) {
                        assert(was + (seq![unescaped(s[1])] + r) =~= out@ + r);
                    }
                };
            } else {
                proof! {
                    if i + 1 < len {
                        assert(s[1] == bytes@[i + 1]);
                    }
                }
                return None;
            }
        } else {
            proof! {
                assert(s.skip(1) =~= bytes@.skip(i + 1));
            }
            out.push(bytes[i]);
            i += 1;
            proof! {
                if let Some(r) = strict(bytes@.skip(i as int)) {
                    assert(was + (seq![s[0]] + r) =~= out@ + r);
                }
            };
        }
    }
    proof! {
        assert(bytes@.skip(len as int) =~= Seq::<u8>::empty());
        assert(out@ + Seq::<u8>::empty() =~= out@);
        encode_utf8_valid_utf8(body@);
        lemma_strict_valid(bytes@);
        decode_utf8_encode_utf8(out@);
    }
    String::from_utf8(out).ok()
}

/// Where each byte of a `"…"` string's value stands in the string's body, then the body's end:
/// what a place in the query inside `KQL("…")` maps by. `None` where [`body_value`] is.
///
/// Proved (#4475): [`placed`].
#[verus_spec(r =>
    ensures
        r is None <==> strict(body.spec_bytes()) is None,
        r matches Some(at) ==> placed(at@, body.spec_bytes(), strict(body.spec_bytes())->0),
)]
pub(crate) fn body_places(body: &str) -> Option<Vec<usize>> {
    let bytes = body.as_bytes();
    let len = bytes.len();
    let mut at: Vec<usize> = Vec::with_capacity(len);
    let mut i = 0;
    proof_decl! { let ghost all = strict(bytes@); }
    proof! {
        assert(bytes@.skip(0) =~= bytes@);
        if let Some(v) = all {
            assert(v.skip(0) =~= v);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            bytes@ == body.spec_bytes(),
            all == strict(bytes@),
            0 <= i <= len,
            all is None <==> strict(bytes@.skip(i as int)) is None,
            all matches Some(v) ==> {
                &&& at@.len() <= v.len()
                &&& strict(bytes@.skip(i as int)) == Some(v.skip(at@.len() as int))
                &&& forall|j: int| 0 <= j < at@.len() ==> #[trigger] at@[j] <= len && strict(
                    bytes@.skip(at@[j] as int),
                ) == Some(v.skip(j))
            },
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost s = bytes@.skip(i as int); }
        proof_decl! { let ghost n = at@.len() as int; }
        proof! {
            assert(s[0] == bytes@[i as int]);
        }
        let step = if bytes[i] == b'\\' {
            if i + 1 < len && is_escapable(bytes[i + 1]) {
                proof! {
                    assert(s[1] == bytes@[i + 1]);
                }
                2
            } else {
                proof! {
                    if i + 1 < len {
                        assert(s[1] == bytes@[i + 1]);
                    }
                }
                return None;
            }
        } else {
            1
        };
        at.push(i);
        i += step;
        proof! {
            assert(s.skip(step as int) =~= bytes@.skip(i as int));
            if let Some(v) = all {
                let rest = strict(bytes@.skip(i as int))->0;
                assert(v.skip(n).len() == 1 + rest.len());
                assert(v.skip(n + 1) =~= v.skip(n).skip(1));
                assert(v.skip(n).skip(1) =~= rest);
            }
        }
    }
    at.push(len);
    proof! {
        assert(bytes@.skip(len as int) =~= Seq::<u8>::empty());
    }
    Some(at)
}

/// The quick fix of a `"…"` token: each `\` that starts no valid escape
/// doubled.
///
/// Proved (#2670): the bytes of [`doubled`].
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Verus has no specification of `Option::unwrap_or_default`"
)]
#[verus_spec(r => ensures encode_utf8(r@) == doubled(t.spec_bytes()))]
pub(crate) fn doubled_escapes(t: &str) -> String {
    let bytes = t.as_bytes();
    let len = bytes.len();
    let mut out: Vec<u8> = Vec::with_capacity(len);
    let mut i = 0;
    proof! {
        assert(bytes@.skip(0) =~= bytes@);
        assert(out@ + doubled(bytes@) =~= doubled(bytes@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == bytes@.len(),
            bytes@ == t.spec_bytes(),
            0 <= i <= len,
            doubled(bytes@) == out@ + doubled(bytes@.skip(i as int)),
        decreases len - i,
    ))]
    while i < len {
        proof_decl! { let ghost s = bytes@.skip(i as int); }
        proof_decl! { let ghost was = out@; }
        proof! {
            assert(s[0] == bytes@[i as int]);
        }
        if bytes[i] == b'\\' {
            if i + 1 < len && is_escapable(bytes[i + 1]) {
                proof! {
                    assert(s[1] == bytes@[i + 1]);
                    assert(s.skip(2) =~= bytes@.skip(i + 2));
                }
                out.push(b'\\');
                out.push(bytes[i + 1]);
                i += 2;
                proof! {
                    assert(was + (seq![92u8, s[1]] + doubled(bytes@.skip(i as int))) =~= out@
                        + doubled(bytes@.skip(i as int)));
                };
            } else {
                proof! {
                    assert(s.skip(1) =~= bytes@.skip(i + 1));
                }
                out.push(b'\\');
                out.push(b'\\');
                i += 1;
                proof! {
                    assert(was + (seq![92u8, 92u8] + doubled(bytes@.skip(i as int))) =~= out@
                        + doubled(bytes@.skip(i as int)));
                };
            }
        } else {
            proof! {
                assert(s.skip(1) =~= bytes@.skip(i + 1));
            }
            out.push(bytes[i]);
            i += 1;
            proof! {
                assert(was + (seq![s[0]] + doubled(bytes@.skip(i as int))) =~= out@ + doubled(
                    bytes@.skip(i as int),
                ));
            };
        }
    }
    proof! {
        assert(bytes@.skip(len as int) =~= Seq::<u8>::empty());
        assert(out@ + Seq::<u8>::empty() =~= out@);
        encode_utf8_valid_utf8(t@);
        lemma_doubled_valid(bytes@);
        decode_utf8_encode_utf8(out@);
    }
    match String::from_utf8(out).ok() {
        Some(fixed) => fixed,
        None => String::new(),
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The bytes `\` may escape in a `"…"` ES|QL string: `t`, `n`, `r`, `"`
/// and `\`.
pub(crate) open spec fn escapable(b: u8) -> bool {
    b == 116u8 || b == 110u8 || b == 114u8 || b == 34u8 || b == 92u8
}

/// What an escape of `b` stands for: a tab, a line feed, a carriage
/// return, or `b` itself.
pub(crate) open spec fn unescaped(b: u8) -> u8 {
    if b == 116u8 {
        9u8
    } else if b == 110u8 {
        10u8
    } else if b == 114u8 {
        13u8
    } else {
        b
    }
}

/// The first invalid escape of a `"…"` token `t` (its quotes included),
/// read from byte `i` as the lexer reads it: a `\` takes the byte after it,
/// and the last byte, the closing quote, starts none.
pub(crate) open spec fn first_bad(t: Seq<u8>, i: int) -> Option<int>
    decreases t.len() - i,
{
    if i < 0 || i + 1 >= t.len() {
        None
    } else if t[i] == 92u8 {
        if escapable(t[i + 1]) {
            first_bad(t, i + 2)
        } else {
            Some(i)
        }
    } else {
        first_bad(t, i + 1)
    }
}

/// `o` before the bytes of `x`, or `None`.
pub(crate) open spec fn after(o: Seq<u8>, x: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match x {
        Some(r) => Some(o + r),
        None => None,
    }
}

/// The value of a string body: each valid escape for what it stands for,
/// `None` at an invalid one or a `\` at the end.
pub(crate) open spec fn strict(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s[0] == 92u8 {
        if s.len() >= 2 && escapable(s[1]) {
            after(seq![unescaped(s[1])], strict(s.skip(2)))
        } else {
            None
        }
    } else {
        after(seq![s[0]], strict(s.skip(1)))
    }
}

/// `at` places the value `v` of the string body `s`: one place per byte and one for the end, and
/// what follows byte `j` of the value is the value of what follows its place in the body.
pub(crate) open spec fn placed(at: Seq<usize>, s: Seq<u8>, v: Seq<u8>) -> bool {
    &&& at.len() == v.len() + 1
    &&& forall|j: int| 0 <= j < at.len() ==> #[trigger] at[j] <= s.len() && strict(
        s.skip(at[j] as int),
    ) == Some(v.skip(j))
}

/// The lenient reading of a string body: a `\` that starts no valid escape
/// is a `\`.
pub(crate) open spec fn lenient(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if s[0] == 92u8 && s.len() >= 2 && escapable(s[1]) {
        seq![unescaped(s[1])] + lenient(s.skip(2))
    } else {
        seq![s[0]] + lenient(s.skip(1))
    }
}

/// `s` with each `\` that starts no valid escape doubled: the quick fix.
pub(crate) open spec fn doubled(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if s[0] == 92u8 {
        if s.len() >= 2 && escapable(s[1]) {
            seq![92u8, s[1]] + doubled(s.skip(2))
        } else {
            seq![92u8, 92u8] + doubled(s.skip(1))
        }
    } else {
        seq![s[0]] + doubled(s.skip(1))
    }
}

/// Every `\` of a string body takes a byte: what the lexer accepts between
/// the quotes (a `\` before the closing quote would escape it).
pub(crate) open spec fn paired(s: Seq<u8>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == 92u8 {
        s.len() >= 2 && paired(s.skip(2))
    } else {
        paired(s.skip(1))
    }
}

/// A token: its body in double quotes.
pub(crate) open spec fn quoted(body: Seq<u8>) -> Seq<u8> {
    seq![34u8] + body + seq![34u8]
}

/// Validator and decoder agree (#2670): for a body the lexer accepts, the
/// value fails exactly when the token has an invalid escape.
pub(crate) proof fn lemma_agree(body: Seq<u8>)
    requires
        paired(body),
    ensures
        strict(body) is None <==> first_bad(quoted(body), 1) is Some,
{
    lemma_agree_from(body, 0);
    assert(body.skip(0) =~= body);
}

/// [`lemma_agree`] from byte `k` of the body.
proof fn lemma_agree_from(body: Seq<u8>, k: int)
    requires
        0 <= k <= body.len(),
        paired(body.skip(k)),
    ensures
        strict(body.skip(k)) is None <==> first_bad(quoted(body), k + 1) is Some,
    decreases body.len() - k,
{
    let t = quoted(body);
    let s = body.skip(k);
    assert(t.len() == body.len() + 2);
    if k < body.len() {
        assert(t[k + 1] == body[k] && s[0] == body[k]);
        if body[k] == 92u8 {
            assert(t[k + 2] == body[k + 1] && s[1] == body[k + 1]);
            assert(s.skip(2) =~= body.skip(k + 2));
            if escapable(body[k + 1]) {
                lemma_agree_from(body, k + 2);
            }
        } else {
            assert(s.skip(1) =~= body.skip(k + 1));
            lemma_agree_from(body, k + 1);
        }
    }
}

/// The quick fix changes nothing in a token with no invalid escape.
pub(crate) proof fn lemma_fix_keeps(t: Seq<u8>)
    requires
        t.len() >= 2,
        t[0] == 34u8,
        t.last() == 34u8,
        first_bad(t, 1) is None,
    ensures
        doubled(t) == t,
{
    lemma_fix_keeps_from(t, 1);
    assert(t.skip(1) =~= t.drop_first());
    assert(seq![t[0]] + t.skip(1) =~= t);
}

/// [`lemma_fix_keeps`] from byte `i`.
proof fn lemma_fix_keeps_from(t: Seq<u8>, i: int)
    requires
        1 <= i <= t.len(),
        t.last() == 34u8,
        first_bad(t, i) is None,
    ensures
        doubled(t.skip(i)) == t.skip(i),
    decreases t.len() - i,
{
    let s = t.skip(i);
    if i == t.len() {
        assert(s =~= Seq::<u8>::empty());
    } else if i == t.len() - 1 {
        assert(s =~= seq![34u8]);
        assert(s.skip(1) =~= Seq::<u8>::empty());
        assert(doubled(s.skip(1)) =~= Seq::<u8>::empty());
        assert(doubled(s) == seq![s[0]] + doubled(s.skip(1)));
        assert(seq![34u8] + Seq::<u8>::empty() =~= s);
    } else {
        assert(s[0] == t[i] && s[1] == t[i + 1]);
        if t[i] == 92u8 {
            assert(s.skip(2) =~= t.skip(i + 2));
            lemma_fix_keeps_from(t, i + 2);
            assert(doubled(s) == seq![92u8, s[1]] + doubled(s.skip(2)));
            assert(seq![92u8, s[1]] + s.skip(2) =~= s);
        } else {
            assert(s.skip(1) =~= t.skip(i + 1));
            lemma_fix_keeps_from(t, i + 1);
            assert(doubled(s) == seq![s[0]] + doubled(s.skip(1)));
            assert(seq![s[0]] + s.skip(1) =~= s);
        }
    }
}

/// The quick fix of a body, before more text: the fix of each.
proof fn lemma_doubled_concat(a: Seq<u8>, b: Seq<u8>)
    requires
        paired(a),
    ensures
        doubled(a + b) == doubled(a) + doubled(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(doubled(a) =~= Seq::<u8>::empty());
        assert(doubled(a) + doubled(b) =~= doubled(b));
    } else {
        let ab = a + b;
        assert(ab[0] == a[0]);
        if a[0] == 92u8 {
            assert(ab[1] == a[1]);
            assert(ab.skip(2) =~= a.skip(2) + b);
            lemma_doubled_concat(a.skip(2), b);
            if escapable(a[1]) {
                assert(doubled(ab) == seq![92u8, a[1]] + doubled(ab.skip(2)));
                assert(doubled(a) == seq![92u8, a[1]] + doubled(a.skip(2)));
                assert(seq![92u8, a[1]] + (doubled(a.skip(2)) + doubled(b)) =~= (seq![
                    92u8,
                    a[1],
                ] + doubled(a.skip(2))) + doubled(b));
            } else {
                // `a[1]` is no `\`: the fix doubles the `\` and copies `a[1]`.
                let a1 = a.skip(1);
                let ab1 = ab.skip(1);
                assert(a1[0] == a[1] && ab1[0] == a[1]);
                assert(a1.skip(1) =~= a.skip(2));
                assert(ab1.skip(1) =~= ab.skip(2));
                assert(doubled(a1) == seq![a[1]] + doubled(a.skip(2)));
                assert(doubled(ab1) == seq![a[1]] + doubled(ab.skip(2)));
                assert(doubled(ab) == seq![92u8, 92u8] + doubled(ab1));
                assert(doubled(a) == seq![92u8, 92u8] + doubled(a1));
                assert(seq![92u8, 92u8] + (seq![a[1]] + (doubled(a.skip(2)) + doubled(b))) =~= (
                seq![92u8, 92u8] + (seq![a[1]] + doubled(a.skip(2)))) + doubled(b));
            }
        } else {
            assert(ab.skip(1) =~= a.skip(1) + b);
            lemma_doubled_concat(a.skip(1), b);
            assert(doubled(ab) == seq![a[0]] + doubled(ab.skip(1)));
            assert(seq![a[0]] + (doubled(a.skip(1)) + doubled(b)) =~= (seq![a[0]] + doubled(
                a.skip(1),
            )) + doubled(b));
        }
    }
}

/// The value of a fixed body is the lenient reading of the body.
proof fn lemma_fix_reads_lenient(s: Seq<u8>)
    ensures
        strict(doubled(s)) == Some(lenient(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = doubled(s);
        if s[0] == 92u8 {
            if s.len() >= 2 && escapable(s[1]) {
                lemma_fix_reads_lenient(s.skip(2));
                assert(d.skip(2) =~= doubled(s.skip(2)));
            } else {
                lemma_fix_reads_lenient(s.skip(1));
                assert(d.skip(2) =~= doubled(s.skip(1)));
            }
        } else {
            lemma_fix_reads_lenient(s.skip(1));
            assert(d.skip(1) =~= doubled(s.skip(1)));
        }
    }
}

/// The quick fix decodes to the lenient reading (#2670): for a body the
/// lexer accepts, the fixed token is the fixed body in quotes, and its value
/// is the lenient reading of the body.
pub(crate) proof fn lemma_fix_lenient(body: Seq<u8>)
    requires
        paired(body),
    ensures
        doubled(quoted(body)) == quoted(doubled(body)),
        strict(doubled(body)) == Some(lenient(body)),
{
    let t = quoted(body);
    assert(t.skip(1) =~= body + seq![34u8]);
    lemma_doubled_concat(body, seq![34u8]);
    assert(seq![34u8].skip(1) =~= Seq::<u8>::empty());
    assert(doubled(Seq::<u8>::empty()) =~= Seq::<u8>::empty());
    assert(doubled(seq![34u8]) == seq![34u8] + doubled(seq![34u8].skip(1)));
    assert(doubled(seq![34u8]) =~= seq![34u8]);
    assert(seq![34u8] + (doubled(body) + seq![34u8]) =~= quoted(doubled(body)));
    lemma_fix_reads_lenient(body);
}

/// One ASCII byte is UTF-8.
proof fn lemma_ascii_valid(b: u8)
    requires
        b <= 0x7f,
    ensures
        valid_utf8(seq![b]),
{
    reveal_with_fuel(valid_utf8, 2);
    assert((b & 0x7f) <= 0x7f) by (bit_vector);
    assert(seq![b].subrange(1, 1) =~= Seq::<u8>::empty());
}

/// UTF-8 after a leading ASCII byte is UTF-8.
proof fn lemma_ascii_rest(s: Seq<u8>)
    requires
        valid_utf8(s),
        s.len() > 0,
        s[0] <= 0x7f,
    ensures
        valid_utf8(s.skip(1)),
{
    assert(pop_first_scalar(s) =~= s.skip(1));
}

/// The first scalar of UTF-8 that starts with a byte past ASCII: two to
/// four bytes, none of them ASCII, UTF-8 itself, and UTF-8 after it.
proof fn lemma_wide_first(s: Seq<u8>)
    requires
        valid_utf8(s),
        s.len() > 0,
        s[0] > 0x7f,
    ensures
        2 <= length_of_first_scalar(s) <= s.len(),
        forall|k: int| 0 <= k < length_of_first_scalar(s) ==> #[trigger] s[k] > 0x7f,
        valid_utf8(s.take(length_of_first_scalar(s))),
        valid_utf8(s.skip(length_of_first_scalar(s))),
{
    let w = length_of_first_scalar(s);
    assert(pop_first_scalar(s) =~= s.skip(w));
    reveal_with_fuel(is_char_boundary, 2);
    assert(is_char_boundary(s, w));
    valid_utf8_split(s, w);
}

/// Bytes with no `\` read as themselves.
proof fn lemma_strict_copy(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
        forall|m: int| 0 <= m < k ==> #[trigger] s[m] != 92u8,
    ensures
        strict(s) == after(s.take(k), strict(s.skip(k))),
        doubled(s) == s.take(k) + doubled(s.skip(k)),
    decreases k,
{
    if k == 0 {
        assert(s.skip(0) =~= s);
        assert(s.take(0) + doubled(s) =~= doubled(s));
        match strict(s) {
            Some(r) => assert(s.take(0) + r =~= r),
            None => {},
        }
    } else {
        let rest = s.skip(1);
        assert forall|m: int| 0 <= m < k - 1 implies #[trigger] rest[m] != 92u8 by {
            assert(rest[m] == s[m + 1]);
        }
        lemma_strict_copy(rest, k - 1);
        assert(rest.skip(k - 1) =~= s.skip(k));
        assert(seq![s[0]] + rest.take(k - 1) =~= s.take(k));
        assert(seq![s[0]] + (rest.take(k - 1) + doubled(s.skip(k))) =~= s.take(k) + doubled(
            s.skip(k),
        ));
        match strict(s.skip(k)) {
            Some(r) => assert(seq![s[0]] + (rest.take(k - 1) + r) =~= s.take(k) + r),
            None => {},
        }
    }
}

/// The value of UTF-8 is UTF-8.
proof fn lemma_strict_valid(s: Seq<u8>)
    requires
        valid_utf8(s),
    ensures
        strict(s) matches Some(r) ==> valid_utf8(r),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] <= 0x7f {
            lemma_ascii_rest(s);
            if s[0] == 92u8 {
                if s.len() >= 2 && escapable(s[1]) {
                    let rest = s.skip(1);
                    assert(rest[0] == s[1]);
                    lemma_ascii_rest(rest);
                    assert(rest.skip(1) =~= s.skip(2));
                    lemma_strict_valid(s.skip(2));
                    lemma_ascii_valid(unescaped(s[1]));
                    if let Some(r) = strict(s.skip(2)) {
                        valid_utf8_concat(seq![unescaped(s[1])], r);
                    }
                }
            } else {
                lemma_strict_valid(s.skip(1));
                lemma_ascii_valid(s[0]);
                if let Some(r) = strict(s.skip(1)) {
                    valid_utf8_concat(seq![s[0]], r);
                }
            }
        } else {
            lemma_wide_first(s);
            let w = length_of_first_scalar(s);
            lemma_strict_copy(s, w);
            lemma_strict_valid(s.skip(w));
            if let Some(r) = strict(s.skip(w)) {
                valid_utf8_concat(s.take(w), r);
            }
        }
    }
}

/// The quick fix of UTF-8 is UTF-8.
proof fn lemma_doubled_valid(s: Seq<u8>)
    requires
        valid_utf8(s),
    ensures
        valid_utf8(doubled(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        if s[0] <= 0x7f {
            lemma_ascii_rest(s);
            lemma_ascii_valid(92u8);
            if s[0] == 92u8 && s.len() >= 2 && escapable(s[1]) {
                let rest = s.skip(1);
                assert(rest[0] == s[1]);
                lemma_ascii_rest(rest);
                assert(rest.skip(1) =~= s.skip(2));
                lemma_doubled_valid(s.skip(2));
                lemma_ascii_valid(s[1]);
                valid_utf8_concat(seq![92u8], seq![s[1]]);
                assert(seq![92u8] + seq![s[1]] =~= seq![92u8, s[1]]);
                valid_utf8_concat(seq![92u8, s[1]], doubled(s.skip(2)));
            } else if s[0] == 92u8 {
                lemma_doubled_valid(s.skip(1));
                valid_utf8_concat(seq![92u8], seq![92u8]);
                assert(seq![92u8] + seq![92u8] =~= seq![92u8, 92u8]);
                valid_utf8_concat(seq![92u8, 92u8], doubled(s.skip(1)));
            } else {
                lemma_doubled_valid(s.skip(1));
                lemma_ascii_valid(s[0]);
                valid_utf8_concat(seq![s[0]], doubled(s.skip(1)));
            }
        } else {
            lemma_wide_first(s);
            let w = length_of_first_scalar(s);
            lemma_strict_copy(s, w);
            lemma_doubled_valid(s.skip(w));
            valid_utf8_concat(s.take(w), doubled(s.skip(w)));
        }
    }
}

} // verus!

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
    if word.is_empty()
        && let Some(c) = rest.chars().next()
        && let Some(space) = foreign_space(c.encode_utf8(&mut [0; 4]))
    {
        return Some(Diagnostic::error(
            codes::ESQL_PARSE_ERROR,
            format!("ES|QL syntax error near {space}"),
            range(source, ByteSpan::new(at, at + c.len_utf8())),
        ));
    }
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

/// The line and UTF-16 column of `span` in `source`: [`span_to_range`],
/// which searches the line table [`with_lines`] installs for this very
/// `source` instead of scanning from the start (one scan per finding made a
/// query with many findings quadratic). The table is opentide-core's
/// `LineTable`, proved with Verus to answer as the scan does (#2604).
pub(crate) fn range(source: &str, span: ByteSpan) -> Range {
    span_to_range(source, span)
}

/// The line table of a source: opentide-core's [`opentide_core::LineIndex`],
/// the one [`with_lines`] installs.
#[cfg(test)]
pub(crate) struct Lines<'s>(opentide_core::LineIndex<'s>);

#[cfg(test)]
impl<'s> Lines<'s> {
    pub(crate) fn new(source: &'s str) -> Self {
        Self(opentide_core::LineIndex::new(source))
    }

    /// What [`opentide_core::offset_to_position`] answers, by a binary
    /// search in the table of `source`, the text it was built from.
    pub(crate) fn position(&self, _source: &str, offset: usize) -> opentide_core::Position {
        self.0.position(offset)
    }
}

/// Runs `run` with the line table of `source` installed for [`range`]
/// ([`opentide_core::with_line_index`]), and puts back whatever was
/// installed before, even on a panic.
pub(crate) fn with_lines<T>(source: &str, run: impl FnOnce() -> T) -> T {
    opentide_core::with_line_index(source, run)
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
    let keywords = || gates::tree_children(node).filter(|c| c.kind() != K::COMMENT);
    for child in keywords() {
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
        for kid in keywords().take(2) {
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
    if let Some(space) = foreign_space(name) {
        return Diagnostic::error(
            codes::ESQL_UNKNOWN_COMMAND,
            format!("this ES|QL command's name holds {space}"),
            range(source, span_of(&name_node)),
        );
    }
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

// unproved(library): the name is a `rowan` node's, matched by `str::to_ascii_lowercase`; Verus reads neither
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
            &format!("{}()", unquoted(name).to_ascii_uppercase()),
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
                format!("unknown ES|QL function `{}`", unquoted(name)),
                range(source, span),
            );
            if let Some(s) = suggestions.function(&unquoted(name)) {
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
    let name = text_of(&type_node, source).trim_matches('`');
    if name.starts_with('?') {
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

/// Whether `node` is the field `_id` of a `METADATA` clause.
fn is_metadata_id(node: &SyntaxNode, source: &str) -> bool {
    node.kind() == K::METADATA_FIELD && text_of(node, source) == "_id"
}

/// Whether the query asks a source for each document's `_id`
/// (`FROM logs-* METADATA _id`), which Kibana knows an alert's document by: its
/// own source, or a subquery's (`FROM a, (FROM b METADATA _id)`). Read from the
/// tree, so a comment beside the name changes nothing, and a comment or a string
/// that says the clause is not one (#4688). A later `KEEP`, `DROP` or `STATS`
/// may still leave the column out of the result.
#[must_use]
pub fn requests_document_id(source: &str) -> bool {
    crate::syntax_tree(source)
        .descendants()
        .any(|node| is_metadata_id(&node, source))
}

/// The first `FROM` command of `query` (or a subquery) whose rows an alert
/// can't tell apart: it has no `METADATA _id`, and reads an index itself or a
/// subquery that lacks it too (`FROM (FROM a METADATA _id), (FROM b METADATA
/// _id)` has it, #4810). An aggregation's rows are no documents, and need none.
fn source_without_id(query: &SyntaxNode, source: &str) -> Option<SyntaxNode> {
    // The queries still to read, the next one last: subqueries nest as deep
    // as the parser lets them.
    let mut queries = vec![query.clone()];
    while let Some(query) = queries.pop() {
        let mut commands = parts(&query).into_iter().filter_map(NodeOrToken::into_node);
        let Some(from) = commands.next().filter(|c| c.kind() == K::FROM_COMMAND) else {
            continue;
        };
        if commands.any(|c| c.kind() == K::STATS_COMMAND)
            || from
                .children()
                .filter(|part| part.kind() == K::METADATA)
                .any(|clause| clause.children().any(|f| is_metadata_id(&f, source)))
        {
            continue;
        }
        let read: Vec<SyntaxNode> = from
            .children()
            .filter(|part| part.kind() != K::METADATA)
            .collect();
        if read.is_empty() || read.iter().any(|part| part.kind() != K::SOURCE_SUBQUERY) {
            return Some(from);
        }
        queries.extend(read.into_iter().rev());
    }
    None
}

/// Non-aggregating `FROM` queries need `METADATA _id` so Elastic Security can
/// de-duplicate alerts ([elastic-1.0] Advisories).
fn metadata_id_advisory(root: &SyntaxNode, source: &str) -> Option<Diagnostic> {
    let query = root.children().find(|c| c.kind() == K::QUERY)?;
    let source_cmd = source_without_id(&query, source)?;
    let metadata = source_cmd.children().find(|c| c.kind() == K::METADATA);
    let span = metadata
        .as_ref()
        .map_or_else(|| keyword_span(&source_cmd), span_of);
    // A clause the fix rewrites keeps the fields it names.
    let fix = metadata.as_ref().map_or_else(
        || "METADATA _id, _version, _index".to_owned(),
        |clause| {
            let written = text_of(clause, source).trim_end();
            // The bracketed form of 8.19 keeps `_id` inside its brackets.
            match written.strip_suffix(']') {
                Some(open) => format!("{open}, _id]"),
                None => format!("{written}, _id"),
            }
        },
    );
    Some(
        Diagnostic::warning(
            codes::ESQL_METADATA_ID,
            "non-aggregating ES|QL query lacks `METADATA _id`; before 9.4 Elastic Security cannot de-duplicate its alerts (9.4 and later add it)",
            range(source, span),
        )
        .with_suggestion(fix),
    )
}

/// What [`analyze_with`](crate::analyze_with) reads of a tree, from one walk over it (ADR 0014
/// §5a).
pub(crate) struct Walked {
    /// The nodes the checks see, as [`named_nodes`] gives them.
    pub(crate) named: Vec<SyntaxNode>,
    /// What the highlight reads, in document order: tokens, comments and
    /// one-token nodes. No other node has a capture ([`capture`](crate::highlight::capture)),
    /// an empty one included.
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
/// checks nor the highlight, as neither walk it replaces read there.
pub(crate) fn walk(root: &SyntaxNode) -> Walked {
    let mut named = Vec::new();
    let mut leaves: Vec<SyntaxElement> = Vec::new();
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
        match element {
            NodeOrToken::Token(token) => {
                if token.kind() != K::WHITESPACE {
                    leaves.push(NodeOrToken::Token(token));
                }
            }
            NodeOrToken::Node(node) => {
                if tree::is_leaf(node.kind()) {
                    leaves.push(NodeOrToken::Node(node.clone()));
                    skipping = Some(depth);
                }
                named.push(node);
            }
        }
    });
    Walked { named, leaves }
}
