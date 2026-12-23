//! The semantic model of a Sigma document: what the checks, the hover and the completion read
//! instead of the tree's YAML. A scalar's type and text, a field key's name and modifiers, the
//! search identifiers of a document and the references its conditions make.
//!
//! The walk of [`crate::check`] fills a document's tables as it enters the nodes (it keeps
//! the nodes it needs, never the tokens, ADR 0014 §5a); the checks then read those nodes' direct
//! children through the typed AST.
//!
//! Verus: out of scope (rule 5): PyYAML's reading of a scalar, which the loader pySigma uses defines

use crate::ast;
use crate::lexer::EscapeFault;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode as _;
use rowan::TextRange;
use std::borrow::Cow;

/// The bytes of `range`.
pub(crate) fn span(range: TextRange) -> ByteSpan {
    ByteSpan::new(usize::from(range.start()), usize::from(range.end()))
}

/// The text of a quoted scalar token without its quotes, escapes read: `''` is a quote in a
/// single-quoted string; a double-quoted one reads every escape of YAML 1.1's (one YAML refuses, a
/// syntax error, is kept as written). An unquoted token is its own text.
pub(crate) fn unquote(kind: K, text: &str) -> Cow<'_, str> {
    match kind {
        K::SQUOTED | K::UNCLOSED_QUOTED if text.starts_with('\'') => {
            let body = text.strip_prefix('\'').unwrap_or(text);
            let body = if kind == K::SQUOTED {
                body.strip_suffix('\'').unwrap_or(body)
            } else {
                body
            };
            if body.contains("''") {
                Cow::Owned(body.replace("''", "'"))
            } else {
                Cow::Borrowed(body)
            }
        }
        // An unclosed quote starts with its quote mark: a single one took the arm above.
        K::DQUOTED | K::UNCLOSED_QUOTED => {
            let body = text.strip_prefix('"').unwrap_or(text);
            let body = if kind == K::DQUOTED {
                body.strip_suffix('"').unwrap_or(body)
            } else {
                body
            };
            if body.contains('\\') {
                Cow::Owned(read_escapes(body))
            } else {
                Cow::Borrowed(body)
            }
        }
        _ => Cow::Borrowed(text),
    }
}

/// A double-quoted scalar's body with its escapes read.
fn read_escapes(body: &str) -> String {
    crate::lexer::read_escapes(body, None)
}

/// A condition word's text as the grammar reads it: a word cut out of a double-quoted condition
/// may hold escapes (`"sel and \x41"`), and its text is the characters they stand for. A word of
/// any other condition holds no backslash.
pub(crate) fn word(raw: &str) -> Cow<'_, str> {
    if raw.contains('\\') {
        Cow::Owned(read_escapes(raw))
    } else {
        Cow::Borrowed(raw)
    }
}

/// The first escape YAML refuses in the double-quoted scalar `text`, its quotes included: where it
/// is in `text`, and why.
pub(crate) fn bad_escape(text: &str) -> Option<(std::ops::Range<usize>, EscapeFault)> {
    let body = text.strip_prefix('"')?.strip_suffix('"')?;
    let (at, fault) = crate::lexer::bad_escape(body)?;
    Some((at.start + 1..at.end + 1, fault))
}

/// A key's text with its quotes removed: what two keys are compared by.
pub(crate) fn key_text(text: &str) -> String {
    let kind = match text.as_bytes().first() {
        Some(b'\'') => K::SQUOTED,
        Some(b'"') => K::DQUOTED,
        _ => K::PLAIN,
    };
    unquote(kind, text).into_owned()
}

/// What a scalar is, as PyYAML's `safe_load` gives it. A quoted scalar is always a string.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Type {
    /// `null`, `~` or no value.
    Null,
    /// A boolean, in any of YAML 1.1's spellings.
    Bool,
    /// An integer.
    Int,
    /// A float.
    Float,
    /// A date or timestamp.
    Timestamp,
    /// Text (a plain, quoted or block scalar).
    Str,
    /// A correlation `timespan` (`15m`).
    Duration,
}

impl Type {
    /// Whether the value is a number.
    pub(crate) fn is_number(self) -> bool {
        matches!(self, Type::Int | Type::Float)
    }

    /// How a message names the type.
    pub(crate) fn name(self) -> &'static str {
        match self {
            Type::Null => "null",
            Type::Bool => "a boolean",
            Type::Int => "an integer",
            Type::Float => "a number",
            Type::Timestamp => "a date",
            Type::Str => "a string",
            Type::Duration => "a duration",
        }
    }
}

/// A scalar value: its type, its text (quotes removed, escapes read), where it is.
#[derive(Debug, Clone)]
pub(crate) struct Scalar {
    pub(crate) ty: Type,
    pub(crate) text: String,
    pub(crate) span: ByteSpan,
}

impl Scalar {
    /// Whether the value is a float that is no number to compare: `.inf`, `-.inf`, `.nan`, or a
    /// decimal past what a float holds (`1.0e+999`), which PyYAML reads as an infinity.
    pub(crate) fn is_not_finite(&self) -> bool {
        if self.ty != Type::Float {
            return false;
        }
        let digits = self.text.trim_start_matches(['+', '-']);
        // A sexagesimal (`1:30.5`) is no Rust float, and no infinity.
        digits
            .strip_prefix('.')
            .is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_alphabetic()))
            || digits
                .replace('_', "")
                .parse::<f64>()
                .is_ok_and(f64::is_infinite)
    }
}

/// What a value is, shallowly: the shape the checks ask about.
#[derive(Debug, Clone)]
pub(crate) enum Shape {
    /// No value (`key:` and nothing after it).
    Missing,
    /// A scalar.
    Scalar(Scalar),
    /// An alias (`*a`): it has no known type, and no check looks through it.
    Alias(ByteSpan),
    /// A block or flow mapping.
    Map(SyntaxNode),
    /// A block or flow sequence.
    Seq(SyntaxNode),
    /// A condition.
    Condition(SyntaxNode),
}

impl Shape {
    /// The shape of a value node.
    pub(crate) fn of(value: Option<ast::Value>) -> Shape {
        let Some(value) = value else {
            return Shape::Missing;
        };
        match value {
            ast::Value::Scalar(s) => {
                scalar_of_node(s.syntax()).map_or(Shape::Missing, Shape::Scalar)
            }
            ast::Value::BlockScalar(b) => Shape::Scalar(Scalar {
                ty: Type::Str,
                text: b
                    .block_body_token()
                    .map(|t| t.text().to_owned())
                    .unwrap_or_default(),
                span: span(b.syntax().text_range()),
            }),
            ast::Value::AliasRef(a) => Shape::Alias(span(a.syntax().text_range())),
            ast::Value::BlockSequence(n) => Shape::Seq(n.syntax().clone()),
            ast::Value::FlowSequence(n) => Shape::Seq(n.syntax().clone()),
            ast::Value::BlockMapping(n) => Shape::Map(n.syntax().clone()),
            ast::Value::FlowMapping(n) => Shape::Map(n.syntax().clone()),
            ast::Value::Condition(c) => Shape::Condition(c.syntax().clone()),
            // The structural wrappers hold one value: the mapping, the sequence or the scalar.
            ast::Value::Logsource(n) => Shape::of(n.value()),
            ast::Value::Detection(n) => Shape::of(n.value()),
            ast::Value::SearchIdentifier(n) => Shape::of(n.value()),
            ast::Value::Correlation(n) => Shape::of(n.value()),
            ast::Value::CorrelationCondition(n) => Shape::of(n.value()),
            ast::Value::Filter(n) => Shape::of(n.value()),
        }
    }

    /// The span of the value, if it has one.
    pub(crate) fn span(&self) -> Option<ByteSpan> {
        match self {
            Shape::Missing => None,
            Shape::Scalar(s) => Some(s.span),
            Shape::Alias(s) => Some(*s),
            Shape::Map(n) | Shape::Seq(n) | Shape::Condition(n) => Some(span(n.text_range())),
        }
    }
}

/// The scalar a `SCALAR` node holds; `None` for one that holds no token (an empty value). One
/// tagged `!!str` is a string however it is written.
fn scalar_of_node(node: &SyntaxNode) -> Option<Scalar> {
    let mut string = false;
    for token in node
        .children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
    {
        if is_scalar_token(token.kind()) {
            let mut scalar = scalar_of(&token);
            if string {
                scalar.ty = Type::Str;
            }
            return Some(scalar);
        }
        string |= token.kind() == K::TAG && token.text() == "!!str";
    }
    None
}

/// Whether a token is the body of a scalar (not an anchor, a tag or trivia).
fn is_scalar_token(kind: K) -> bool {
    matches!(
        kind,
        K::PLAIN
            | K::NULL
            | K::BOOL
            | K::INT
            | K::FLOAT
            | K::TIMESTAMP
            | K::DURATION
            | K::SQUOTED
            | K::DQUOTED
            | K::UNCLOSED_QUOTED
    )
}

/// The scalar a token is.
pub(crate) fn scalar_of(token: &SyntaxToken) -> Scalar {
    let kind = token.kind();
    let ty = match kind {
        K::NULL => Type::Null,
        K::BOOL => Type::Bool,
        K::INT => Type::Int,
        K::FLOAT => Type::Float,
        K::TIMESTAMP => Type::Timestamp,
        K::DURATION => Type::Duration,
        _ => Type::Str,
    };
    Scalar {
        ty,
        text: unquote(kind, token.text()).into_owned(),
        span: span(token.text_range()),
    }
}

// ---------------------------------------------------------------------------------------------
// Mappings and sequences, read through the typed AST
// ---------------------------------------------------------------------------------------------

/// The entries of a mapping node (a block or flow mapping, or one `key: value` entry written
/// as a flow sequence item).
pub(crate) fn entries(node: &SyntaxNode) -> Vec<ast::MappingEntry> {
    if let Some(m) = ast::BlockMapping::cast(node.clone()) {
        m.mapping_entries().collect()
    } else if let Some(m) = ast::FlowMapping::cast(node.clone()) {
        m.mapping_entries().collect()
    } else {
        ast::MappingEntry::cast(node.clone()).into_iter().collect()
    }
}

/// The items of a sequence node, each as its shape.
pub(crate) fn items(node: &SyntaxNode) -> Vec<Shape> {
    items_at(node).into_iter().map(|(item, _)| item).collect()
}

/// The items of a sequence node, each as its shape and where all of it is, its dash included.
pub(crate) fn items_at(node: &SyntaxNode) -> Vec<(Shape, ByteSpan)> {
    if let Some(s) = ast::BlockSequence::cast(node.clone()) {
        s.sequence_entries()
            .map(|e| (Shape::of(e.value()), span(e.syntax().text_range())))
            .collect()
    } else if let Some(s) = ast::FlowSequence::cast(node.clone()) {
        s.flow_items()
            .map(|item| {
                let whole = span(item.syntax().text_range());
                (Shape::of_item(item), whole)
            })
            .collect()
    } else {
        Vec::new()
    }
}

impl Shape {
    /// The shape of an item of a flow sequence.
    fn of_item(item: ast::FlowItem) -> Shape {
        match item {
            ast::FlowItem::MappingEntry(e) => Shape::Map(e.syntax().clone()),
            ast::FlowItem::FlowMapping(m) => Shape::Map(m.syntax().clone()),
            ast::FlowItem::FlowSequence(s) => Shape::Seq(s.syntax().clone()),
            ast::FlowItem::Scalar(s) => Shape::of(Some(ast::Value::Scalar(s))),
            ast::FlowItem::AliasRef(a) => Shape::Alias(span(a.syntax().text_range())),
            ast::FlowItem::Condition(c) => Shape::Condition(c.syntax().clone()),
        }
    }
}

/// A mapping entry's key: its text (quotes removed; a field key's name and modifiers as
/// written) and where it is. `None` for a key with no text (an alias, an empty key).
pub(crate) fn key_of(entry: &ast::MappingEntry) -> Option<(String, ByteSpan)> {
    match entry.key()? {
        ast::EntryKey::Key(k) => {
            let token = k
                .plain_token()
                .or_else(|| k.squoted_token())
                .or_else(|| k.dquoted_token())
                .or_else(|| k.unclosed_quoted_token())?;
            Some((
                unquote(token.kind(), token.text()).into_owned(),
                span(token.text_range()),
            ))
        }
        ast::EntryKey::FieldKey(k) => {
            let parts = FieldKey::of(&k);
            if parts.name.is_none() && parts.modifiers.is_empty() {
                return None;
            }
            Some((parts.text(), span(k.syntax().text_range())))
        }
    }
}

/// Whether the mapping `node` gives `name` a value: an entry that is not null, or a merge key
/// (`<<: *base`), which may bring it from an alias no check looks through.
pub(crate) fn has_value(node: &SyntaxNode, name: &str) -> bool {
    match get(node, name).map(|e| Shape::of(e.value())) {
        Some(Shape::Missing) => false,
        Some(Shape::Scalar(s)) => s.ty != Type::Null,
        Some(_) => true,
        None => get(node, "<<").is_some(),
    }
}

/// The value of the entry `name` of the mapping `node`: the last one, as PyYAML keeps it.
pub(crate) fn get(node: &SyntaxNode, name: &str) -> Option<ast::MappingEntry> {
    entries(node)
        .into_iter()
        .rev()
        .find(|e| key_of(e).is_some_and(|(k, _)| k == name))
}

/// The text of a piece of a field key (a `FIELD_NAME` or a `MODIFIER`) as YAML reads it: a piece
/// cut from a double-quoted key reads its escapes (`"Image|\x65ndswith"`), one cut from a
/// single-quoted key its doubled quotes. Any other piece is its own text.
pub(crate) fn piece(token: &SyntaxToken) -> Cow<'_, str> {
    let text = token.text();
    if !text.contains(['\\', '\'']) {
        return Cow::Borrowed(text);
    }
    // The key's opening quote, after any properties.
    let quote = token.parent().and_then(|key| {
        key.children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
            .find(|t| t.kind() == K::QUOTE)
            .map(|t| t.text().to_owned())
    });
    match quote.as_deref() {
        Some("\"") => Cow::Owned(read_escapes(text)),
        Some("'") => Cow::Owned(crate::lexer::read_quotes(text, None)),
        _ => Cow::Borrowed(text),
    }
}

/// A field key, cut into its name and its modifiers.
#[derive(Debug, Clone)]
pub(crate) struct FieldKey {
    /// The field name, if the key has one (`'|all'` has none).
    pub(crate) name: Option<(String, ByteSpan)>,
    /// The modifiers, in order, each with its span.
    pub(crate) modifiers: Vec<(String, ByteSpan)>,
    /// The span of the whole key.
    pub(crate) span: ByteSpan,
}

impl FieldKey {
    /// The pieces of `key`.
    pub(crate) fn of(key: &ast::FieldKey) -> FieldKey {
        let mut name = None;
        let mut modifiers = Vec::new();
        for token in key
            .syntax()
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
        {
            match token.kind() {
                K::FIELD_NAME => {
                    name = Some((piece(&token).into_owned(), span(token.text_range())));
                }
                K::MODIFIER => {
                    modifiers.push((piece(&token).into_owned(), span(token.text_range())));
                }
                _ => {}
            }
        }
        FieldKey {
            name,
            modifiers,
            span: span(key.syntax().text_range()),
        }
    }

    /// The key as written without its quotes: `Image|endswith|windash`.
    pub(crate) fn text(&self) -> String {
        let mut out = self
            .name
            .as_ref()
            .map(|(n, _)| n.clone())
            .unwrap_or_default();
        for (m, _) in &self.modifiers {
            out.push('|');
            out.push_str(m);
        }
        out
    }
}

// ---------------------------------------------------------------------------------------------
// A document's tables
// ---------------------------------------------------------------------------------------------

/// What the walk keeps of one document: the nodes its checks read, in document order. Nodes, not
/// tokens (ADR 0014 §5a): a kept token's cursor stays alive with the tree.
#[derive(Default)]
pub(crate) struct Doc {
    /// The `DOCUMENT` node.
    pub(crate) node: Option<SyntaxNode>,
    /// The entries of the top-level mapping.
    pub(crate) top: Vec<ast::MappingEntry>,
    /// The entries of a search identifier whose key is a field key, and not inside another such
    /// entry's value (a field whose value is a mapping has its own, reported once).
    pub(crate) fields: Vec<ast::MappingEntry>,
    /// The conditions of `detection` or `filter`.
    pub(crate) conditions: Vec<ast::Condition>,
    /// The references a condition makes outside a Sigma 1 aggregation: a search identifier
    /// (`NAME_REF`) or a selector (`OF_EXPR`).
    pub(crate) refs: Vec<ast::CondExpr>,
    /// The Sigma 1 aggregations after a condition.
    pub(crate) aggregations: Vec<ast::Aggregation>,
}

#[cfg(test)]
mod tests {
    use super::{Type, key_text, unquote};
    use crate::syntax::SyntaxKind as K;

    #[test]
    fn an_unclosed_quote_is_read_by_its_own_quote_mark() {
        assert_eq!(unquote(K::UNCLOSED_QUOTED, "\"a\\x41"), "aA");
        assert_eq!(unquote(K::UNCLOSED_QUOTED, "'it''s"), "it's");
        assert_eq!(unquote(K::DQUOTED, "\"a\\x41\""), "aA");
        assert_eq!(unquote(K::SQUOTED, "'it''s'"), "it's");
        assert_eq!(unquote(K::PLAIN, "a''b"), "a''b");
    }

    #[test]
    fn a_key_is_compared_without_its_quotes() {
        assert_eq!(key_text("'a b'"), "a b");
        assert_eq!(key_text("'it''s'"), "it's");
        assert_eq!(key_text("\"a\\x41\""), "aA");
        assert_eq!(key_text("a'b"), "a'b");
        assert_eq!(key_text(""), "");
    }

    #[test]
    fn a_message_names_each_type() {
        for (ty, name) in [
            (Type::Null, "null"),
            (Type::Bool, "a boolean"),
            (Type::Int, "an integer"),
            (Type::Float, "a number"),
            (Type::Timestamp, "a date"),
            (Type::Str, "a string"),
            (Type::Duration, "a duration"),
        ] {
            assert_eq!(ty.name(), name);
        }
    }
}
