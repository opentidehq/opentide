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

/// What a scalar is, as PyYAML's `safe_load` gives it. A quoted scalar is a string,
/// unless a tag makes another type of it.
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
    /// Whether a tag gives it its type: quotes do not make it text.
    pub(crate) tagged: bool,
}

/// `text`, which a message quotes, on one line: a plain scalar's line breaks are blanks.
pub(crate) fn one_line(text: &str) -> Cow<'_, str> {
    if text.contains(['\n', '\r']) {
        Cow::Owned(text.split_whitespace().collect::<Vec<_>>().join(" "))
    } else {
        Cow::Borrowed(text)
    }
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
    /// An alias (`*a`): it has no known type, and no check looks through it. So has a value YAML
    /// cannot load (`!foo x`, `2024-13-45`, `!!int [a]`), which the walk reports
    /// ([`load_fault`]).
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
            ast::Value::BlockSequence(n) => Shape::of_node(n.syntax(), Shape::Seq),
            ast::Value::FlowSequence(n) => Shape::of_node(n.syntax(), Shape::Seq),
            ast::Value::BlockMapping(n) => Shape::of_node(n.syntax(), Shape::Map),
            ast::Value::FlowMapping(n) => Shape::of_node(n.syntax(), Shape::Map),
            ast::Value::Condition(c) => Shape::of_node(c.syntax(), Shape::Condition),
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
    /// The shape of a collection or a condition, `Alias` when YAML cannot load it for its tag.
    fn of_node(node: &SyntaxNode, shape: impl FnOnce(SyntaxNode) -> Shape) -> Shape {
        if is_unloadable(node) {
            Shape::Alias(span(node.text_range()))
        } else {
            shape(node.clone())
        }
    }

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
        // A block scalar is reported whole.
        let block = node.kind() == K::BLOCK_SCALAR;
        let at = match &body {
            Some(t) if !block => span(t.text_range()),
            _ => span(node.text_range()),
        };
        let (kind, text) = match &body {
            Some(t) if block && matches!(tag, None | Some(Tag::Str)) => {
                (t.kind(), Cow::Borrowed(t.text()))
            }
            Some(t) => (t.kind(), loaded(t, tag)),
            None if block => (K::BLOCK_BODY, Cow::Borrowed("")),
            None if matches!(tag, None | Some(Tag::NonSpecific | Tag::Null)) => {
                return Shape::Missing;
            }
            None => (K::PLAIN, Cow::Borrowed("")),
        };
        let Some(ty) = typed(tag, kind, &text) else {
            return Shape::Alias(at);
        };
        Shape::Scalar(Scalar {
            ty,
            text: text.into_owned(),
            span: at,
            tagged: tag.is_some(),
        })
    }
}

/// The text YAML loads from a scalar's token: its quotes and escapes read, or a block scalar's
/// indentation, folding and last line breaks.
fn loaded(token: &SyntaxToken, tag: Option<Tag>) -> Cow<'_, str> {
    if token.kind() == K::BLOCK_BODY {
        Cow::Owned(block_text(token, tag))
    } else {
        unquote(token.kind(), token.text())
    }
}

/// The text of the block scalar whose body `token` is. Where its header gives the
/// indentation in digits, the blanks past it are text: which they are is not worked out, so `!`,
/// which types the text, finds them all in it (a string), and any other tag none.
fn block_text(token: &SyntaxToken, tag: Option<Tag>) -> String {
    let header = std::iter::successors(token.prev_token(), SyntaxToken::prev_token)
        .find(|t| t.kind() == K::BLOCK_HEADER);
    let header = header.as_ref().map_or("", |t| t.text());
    let body = token.text().replace("\r\n", "\n").replace('\r', "\n");
    let indent = |line: &str| line.len() - line.trim_start_matches(' ').len();
    // The first line that holds text gives the indentation.
    let digits = header.contains(|c: char| c.is_ascii_digit());
    let base = body
        .lines()
        .filter(|_| !(digits && tag == Some(Tag::NonSpecific)))
        .find(|line| !line.trim_start_matches(' ').is_empty())
        .map_or(0, indent);
    let lines: Vec<&str> = body
        .lines()
        .map(|line| line.get(base..).unwrap_or(""))
        .collect();
    // Folding joins the lines of one paragraph; a blank or an indented line keeps its breaks.
    let folds = header.starts_with('>')
        && !lines
            .iter()
            .any(|line| line.is_empty() || line.starts_with([' ', '\t']));
    let mut text = lines.join(if folds { " " } else { "\n" });
    // The line breaks after it: none kept (`-`), one, or all (`+`: two stand for any number).
    let kept = match header {
        h if h.contains('-') => 0,
        h if h.contains('+') => 2,
        _ => 1,
    };
    let breaks = std::iter::successors(token.next_token(), SyntaxToken::next_token)
        .take_while(|t| matches!(t.kind(), K::NEWLINE | K::WHITESPACE))
        .filter(|t| t.kind() == K::NEWLINE)
        .take(kept)
        .count();
    text.extend(std::iter::repeat_n('\n', breaks));
    text
}

/// Whether YAML cannot load a collection or a condition for the tag on it ([`load_fault`]
/// reports it).
pub(crate) fn is_unloadable(node: &SyntaxNode) -> bool {
    // Nearly none has a tag or an anchor, which come first: the green tree says so without a cursor.
    let first = node.green().children().next().map(|child| child.kind());
    if !first.is_some_and(|raw| raw == K::TAG.raw() || raw == K::ANCHOR.raw()) {
        return false;
    }
    let tag = node
        .children_with_tokens()
        .map_while(rowan::NodeOrToken::into_token)
        .take_while(|t| {
            matches!(
                t.kind(),
                K::TAG | K::ANCHOR | K::WHITESPACE | K::NEWLINE | K::COMMENT
            )
        })
        .filter(|t| t.kind() == K::TAG)
        .last();
    tag.is_some_and(|tag| load_fault(&tag).is_some())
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
    let raw = !matches!(
        kind,
        K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED | K::BLOCK_BODY
    );
    // PyYAML's patterns let one line break end a text, and its table of booleans does not.
    // (No plain scalar ends in one.)
    let line = text.strip_suffix('\n').unwrap_or(text);
    let kind = match tag {
        None => kind,
        Some(Tag::NonSpecific) if raw => resolve::resolve(text),
        Some(Tag::NonSpecific) => resolve::resolve_text(line),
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
        K::BOOL => (line.len() == text.len()).then_some(Type::Bool),
        K::INT => number(resolve::int(text), Type::Int),
        K::FLOAT => number(resolve::float(text), Type::Float),
        K::TIMESTAMP if !raw && line.contains(['\n', '\r']) => None,
        K::TIMESTAMP => resolve::timestamp(line.as_bytes())
            .is_some_and(|stamp| stamp.exists)
            .then_some(Type::Timestamp),
        K::DURATION => Some(Type::Duration),
        _ => Some(Type::Str),
    }
}

/// Why YAML cannot load the value or the key that `token` (a `TAG`, an `INT` or a `TIMESTAMP`)
/// is part of, wherever it stands in the document: a tag PyYAML's safe loader has no constructor
/// for or that does not fit what follows it, a date the calendar does not have. pySigma stops at
/// the first.
pub(crate) fn load_fault(token: &SyntaxToken) -> Option<String> {
    if token.kind() != K::TAG {
        if typed(None, token.kind(), token.text()).is_some() {
            return None;
        }
        let tagged =
            std::iter::successors(token.prev_sibling_or_token(), |e| e.prev_sibling_or_token())
                .any(|e| e.kind() == K::TAG);
        // The tag's own token answers for a tagged value.
        if tagged {
            return None;
        }
        return Some(if token.kind() == K::TIMESTAMP {
            format!(
                "`{}` is not a calendar date, so YAML cannot load the file: correct it, or quote it if it is text",
                one_line(token.text())
            )
        } else {
            format!(
                "`{}` is a number without digits, so YAML cannot load the file: quote it if it is text",
                token.text()
            )
        });
    }
    let node = token.parent()?;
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
    // Sigma takes no set and no pairs in a `detection` or a `filter`.
    let search = || {
        node.ancestors()
            .any(|n| matches!(n.kind(), K::DETECTION | K::FILTER))
    };
    let loads = match node.kind() {
        // Text cut into its pieces: Sigma reads a string (and a null key as no field's name).
        K::CONDITION => matches!(tag, Tag::NonSpecific | Tag::Str),
        K::FIELD_KEY => matches!(tag, Tag::NonSpecific | Tag::Str | Tag::Null | Tag::Key),
        K::BLOCK_SEQUENCE | K::FLOW_SEQUENCE => {
            matches!(tag, Tag::NonSpecific | Tag::Seq)
                || (tag == Tag::Pairs && (node.first_child().is_none() || !search()))
        }
        K::BLOCK_MAPPING | K::FLOW_MAPPING => {
            matches!(tag, Tag::NonSpecific | Tag::Map) || (tag == Tag::Set && !search())
        }
        K::KEY if tag == Tag::Key => true,
        _ => match body {
            Some(t) => typed(Some(tag), t.kind(), &loaded(&t, Some(tag))).is_some(),
            None => tag == Tag::NonSpecific || typed(Some(tag), K::PLAIN, "").is_some(),
        },
    };
    (!loads).then(|| {
        if tag == Tag::Unknown {
            format!(
                "Sigma's YAML loader does not know the tag `{:.60}`, so it cannot load the file: remove the tag",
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
            ast::FlowItem::FlowMapping(m) => Shape::of_node(m.syntax(), Shape::Map),
            ast::FlowItem::FlowSequence(s) => Shape::of_node(s.syntax(), Shape::Seq),
            ast::FlowItem::Scalar(s) => Shape::of(Some(ast::Value::Scalar(s))),
            ast::FlowItem::AliasRef(a) => Shape::Alias(span(a.syntax().text_range())),
            ast::FlowItem::Condition(c) => Shape::of_node(c.syntax(), Shape::Condition),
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
    use super::{Type, key_text, typed, unquote};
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
    fn a_timespan_is_a_duration() {
        assert_eq!(typed(None, K::DURATION, "5m"), Some(Type::Duration));
        assert_eq!(typed(None, K::PLAIN, "5m"), Some(Type::Str));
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
