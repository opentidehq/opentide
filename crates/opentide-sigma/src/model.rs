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
use crate::resolve::{self, Number, Tag};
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
    /// Bytes: a scalar tagged `!!binary`.
    Binary,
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
            Type::Binary => "binary data",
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
    /// Whether the value is a number Sigma cannot compare: `.inf`, `-.inf`, `.nan`, or a number
    /// past what a float holds (`1.0e+999`, an integer of 310 digits).
    pub(crate) fn is_not_finite(&self) -> bool {
        let number = match self.ty {
            Type::Int => resolve::int(&self.text),
            Type::Float => resolve::float(&self.text),
            _ => return false,
        };
        number == Number::NotFinite
    }
}

/// What a value is, shallowly: the shape the checks ask about.
#[derive(Debug, Clone)]
pub(crate) enum Shape {
    /// No value (`key:` and nothing after it).
    Missing,
    /// A scalar.
    Scalar(Scalar),
    /// An alias (`*a`): it has no known type, and no check looks through it. So has a scalar YAML
    /// cannot load (`!foo x`, `2024-13-45`), which the walk reports ([`load_fault`]).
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
            ast::Value::Scalar(s) => Shape::of_scalar(s.syntax()),
            ast::Value::BlockScalar(b) => Shape::of_scalar(b.syntax()),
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

    /// Whether there is a value: not nothing, and not a null.
    pub(crate) fn is_set(&self) -> bool {
        match self {
            Shape::Missing => false,
            Shape::Scalar(s) => s.ty != Type::Null,
            _ => true,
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

impl Shape {
    /// The shape of a `SCALAR` or a `BLOCK_SCALAR` node: the scalar as its tag types it (`!!str`
    /// with nothing after it is the empty string), `Missing` when it holds no value and no tag
    /// that makes one, `Alias` when YAML cannot load it ([`load_fault`] reports it).
    fn of_scalar(node: &SyntaxNode) -> Shape {
        let mut tag = None;
        let mut body = None;
        for token in node
            .children_with_tokens()
            .filter_map(rowan::NodeOrToken::into_token)
        {
            if is_scalar_token(token.kind()) {
                body = Some(token);
                break;
            }
            if token.kind() == K::TAG {
                tag = Some(resolve::tag(token.text()));
            }
        }
        // A block scalar is reported whole, its text as written.
        let block = node.kind() == K::BLOCK_SCALAR;
        let (kind, text, at) = match &body {
            Some(t) if !block => (
                t.kind(),
                unquote(t.kind(), t.text()).into_owned(),
                span(t.text_range()),
            ),
            // The number, the date or the word a tag makes of it, without the blanks around it.
            Some(t) if tag.is_some_and(|t| t != Tag::Str) => (
                t.kind(),
                t.text().trim().to_owned(),
                span(node.text_range()),
            ),
            Some(t) => (t.kind(), t.text().to_owned(), span(node.text_range())),
            None if block => (K::BLOCK_BODY, String::new(), span(node.text_range())),
            None if matches!(tag, None | Some(Tag::NonSpecific | Tag::Null)) => {
                return Shape::Missing;
            }
            None => (K::PLAIN, String::new(), span(node.text_range())),
        };
        match typed(tag, kind, &text) {
            Some(ty) => Shape::Scalar(Scalar { ty, text, span: at }),
            None => Shape::Alias(at),
        }
    }
}

/// Whether a token is the body of a scalar (not an anchor, a tag, a block scalar's header or
/// trivia).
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
            | K::BLOCK_BODY
    )
}

/// The type of the scalar `text`, written as a `kind` token after `tag`, as PyYAML constructs it;
/// `None` when it cannot, which stops the load.
fn typed(tag: Option<Tag>, kind: K, text: &str) -> Option<Type> {
    let number = |read: Number, ty| (read != Number::Unreadable).then_some(ty);
    let kind = match tag {
        None => kind,
        Some(Tag::NonSpecific) => resolve::resolve(text),
        Some(Tag::Null) => K::NULL,
        Some(Tag::Bool) => return resolve::is_bool(text).then_some(Type::Bool),
        Some(Tag::Int) => K::INT,
        Some(Tag::Float) => K::FLOAT,
        Some(Tag::Timestamp) => K::TIMESTAMP,
        Some(Tag::Binary) => return Some(Type::Binary),
        Some(Tag::Str) => return Some(Type::Str),
        Some(Tag::Seq | Tag::Pairs | Tag::Map | Tag::Set | Tag::Key | Tag::Unknown) => return None,
    };
    match kind {
        K::NULL => Some(Type::Null),
        K::BOOL => Some(Type::Bool),
        K::INT => number(resolve::int(text), Type::Int),
        // A plain float is always one.
        K::FLOAT if tag.is_none() => Some(Type::Float),
        K::FLOAT => number(resolve::float(text), Type::Float),
        K::TIMESTAMP => resolve::timestamp(text.as_bytes())
            .is_some_and(|stamp| stamp.exists)
            .then_some(Type::Timestamp),
        K::DURATION => Some(Type::Duration),
        _ => Some(Type::Str),
    }
}

/// Why YAML cannot load the value or the key that `token` (a `TAG`, an `INT` or a `TIMESTAMP`)
/// is part of, wherever it stands in the document: a tag PyYAML's safe loader has no constructor
/// for or that does not fit what follows it, a date the calendar does not have. pySigma stops at
/// the first. `search` is whether it is in a `detection` or a `filter`, where Sigma takes no
/// `!!set`, `!!omap` or `!!pairs`.
pub(crate) fn load_fault(token: &SyntaxToken, search: bool) -> Option<String> {
    let node = token.parent()?;
    if token.kind() != K::TAG {
        let tagged =
            std::iter::successors(token.prev_sibling_or_token(), |e| e.prev_sibling_or_token())
                .any(|e| e.kind() == K::TAG);
        // The tag's own token answers for a tagged value.
        if tagged || typed(None, token.kind(), token.text()).is_some() {
            return None;
        }
        return Some(if token.kind() == K::TIMESTAMP {
            format!(
                "`{}` is not a calendar date, so YAML cannot load the file: correct it, or quote it if it is text",
                token.text()
            )
        } else {
            format!(
                "`{}` is a number without digits, so YAML cannot load the file: quote it if it is text",
                token.text()
            )
        });
    }
    // What the tag is on: nothing (an empty value), or a scalar's body.
    let mut body = None;
    for next in std::iter::successors(token.next_sibling_or_token(), |e| e.next_sibling_or_token())
    {
        match next.kind() {
            // The last tag is the value's.
            K::TAG => return None,
            kind if is_scalar_token(kind) => {
                body = next.into_token();
                break;
            }
            K::ANCHOR | K::BLOCK_HEADER | K::WHITESPACE | K::NEWLINE | K::COMMENT => {}
            _ => break,
        }
    }
    let tag = resolve::tag(token.text());
    let loads = match node.kind() {
        // Text cut into its pieces: Sigma reads a string (and a null key as no field's name).
        K::CONDITION => matches!(tag, Tag::NonSpecific | Tag::Str),
        K::FIELD_KEY => matches!(tag, Tag::NonSpecific | Tag::Str | Tag::Null | Tag::Key),
        K::BLOCK_SEQUENCE | K::FLOW_SEQUENCE => {
            matches!(tag, Tag::NonSpecific | Tag::Seq) || (tag == Tag::Pairs && !search)
        }
        K::BLOCK_MAPPING | K::FLOW_MAPPING => {
            matches!(tag, Tag::NonSpecific | Tag::Map) || (tag == Tag::Set && !search)
        }
        K::KEY if tag == Tag::Key => true,
        _ => match body {
            Some(t) if t.kind() == K::BLOCK_BODY => {
                typed(Some(tag), t.kind(), t.text().trim()).is_some()
            }
            Some(t) => typed(Some(tag), t.kind(), &unquote(t.kind(), t.text())).is_some(),
            None => tag == Tag::NonSpecific || typed(Some(tag), K::PLAIN, "").is_some(),
        },
    };
    (!loads).then(|| {
        if tag == Tag::Unknown {
            format!(
                "YAML has no tag `{:.60}`, so it cannot load the file: remove the tag",
                token.text()
            )
        } else {
            format!(
                "`{}` does not fit the value it is on, so the rule does not load: remove the tag, or correct the value",
                token.text()
            )
        }
    })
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
    items_at(node, |item, _| item)
}

/// What `with` makes of each item of a sequence node: its shape, and the node of all of it, its
/// dash included.
pub(crate) fn items_at<T>(node: &SyntaxNode, with: impl Fn(Shape, &SyntaxNode) -> T) -> Vec<T> {
    if let Some(s) = ast::BlockSequence::cast(node.clone()) {
        s.sequence_entries()
            .map(|e| with(Shape::of(e.value()), e.syntax()))
            .collect()
    } else if let Some(s) = ast::FlowSequence::cast(node.clone()) {
        s.flow_items()
            .map(|item| {
                let node = item.syntax().clone();
                with(Shape::of_item(item), &node)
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
            (Type::Binary, "binary data"),
            (Type::Str, "a string"),
            (Type::Duration, "a duration"),
        ] {
            assert_eq!(ty.name(), name);
        }
    }
}
