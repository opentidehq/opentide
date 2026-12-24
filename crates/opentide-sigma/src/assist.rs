//! Hover and completion over the catalogues (sigma-1.0, "Catalogues"). Sigma has no function
//! calls, so there is no signature help.
//!
//! Hover reads the tree: the token under the offset and the kinds of the nodes that hold it say
//! what it is (an attribute key, a value of an enumeration, a field name, a modifier, a search
//! identifier, a condition keyword). Completion reads the line, because a rule being typed is
//! seldom a tree: the keys above the cursor, by indentation, give its path, and the document
//! around it (parsed once) gives the kind of the document, its log source and its search
//! identifiers. Neither rebuilds a catalogue: both read the cached ones.
//!
//! Verus: out of scope (rule 2): hover and completion are read by a person, and a wrong hint costs a click

use crate::Dialect;
use crate::ast;
use crate::attributes::{Ctx, Top, classify, is_reserved};
use crate::catalog::{Attribute, AttributeType, Document, ModifierClass};
use crate::logsource;
use crate::model::{self, Shape, key_of, key_text};
use crate::parser;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use opentide_core::{CompletionItem, CompletionKind};
use opentide_parse::ast::AstNode as _;
use rowan::{NodeOrToken, TextSize};

/// The most fields a search identifier's hover lists.
const LISTED: usize = 8;

// ---------------------------------------------------------------------------------------------
// The tree around an offset
// ---------------------------------------------------------------------------------------------

/// The token at byte `offset`: the one that holds the byte. One descent, a scan of the children
/// per level; no recursion, so a deep tree costs nothing a flat one does not.
fn token_at(root: &SyntaxNode, offset: usize) -> Option<SyntaxToken> {
    let at = TextSize::try_from(offset).ok()?;
    let mut node = root.clone();
    loop {
        let hit = node.children_with_tokens().find(|child| {
            let range = child.text_range();
            range.start() <= at && at < range.end()
        })?;
        match hit {
            NodeOrToken::Token(token) => return Some(token),
            NodeOrToken::Node(inner) => node = inner,
        }
    }
}

/// The document the offset is in: the last one that starts at or before it.
fn document_at(root: &SyntaxNode, offset: usize) -> Option<SyntaxNode> {
    let at = TextSize::try_from(offset).ok()?;
    let mut documents = root.children().filter(|n| n.kind() == K::DOCUMENT);
    let first = documents.next()?;
    Some(
        documents
            .take_while(|d| d.text_range().start() <= at)
            .last()
            .unwrap_or(first),
    )
}

/// The top-level entries of a document.
fn tops(document: &SyntaxNode) -> Vec<Top> {
    let Some(value) = ast::Document::cast(document.clone()).and_then(|d| d.value()) else {
        return Vec::new();
    };
    let mapping = match value {
        ast::Value::BlockMapping(m) => m.syntax().clone(),
        ast::Value::FlowMapping(m) => m.syntax().clone(),
        _ => return Vec::new(),
    };
    model::entries(&mapping)
        .into_iter()
        .filter_map(|entry| {
            let (name, span) = key_of(&entry)?;
            Some(Top { name, span, entry })
        })
        .collect()
}

/// The search identifiers a document defines, in order, each with its entry.
fn identifiers(top: &[Top], kind: Document) -> Vec<(String, ast::MappingEntry)> {
    let section = match kind {
        Document::Detection => "detection",
        Document::Filter => "filter",
        Document::Correlation => return Vec::new(),
    };
    let Some(Shape::Map(map)) = crate::attributes::find(top, section).map(Top::shape) else {
        return Vec::new();
    };
    model::entries(&map)
        .into_iter()
        .filter_map(|entry| {
            let (name, _) = key_of(&entry)?;
            (!is_reserved(kind, &name)).then_some((name, entry))
        })
        .collect()
}

/// The path of an entry from its document, as the attribute catalogue writes it:
/// `logsource.product`, `related[].type`.
fn path_of(entry: &SyntaxNode) -> String {
    let mut parts: Vec<String> = Vec::new();
    for node in entry.ancestors() {
        match node.kind() {
            K::MAPPING_ENTRY => {
                if let Some(name) = ast::MappingEntry::cast(node).and_then(|e| key_of(&e)) {
                    parts.push(name.0);
                }
            }
            K::SEQUENCE_ENTRY => parts.push("[]".to_owned()),
            _ => {}
        }
    }
    let mut path = String::new();
    for part in parts.iter().rev() {
        if part != "[]" && !path.is_empty() {
            path.push('.');
        }
        path.push_str(part);
    }
    path
}

// ---------------------------------------------------------------------------------------------
// Hover
// ---------------------------------------------------------------------------------------------

/// The hover at byte `offset` of `source`, in Markdown.
#[must_use]
pub fn hover(source: &str, offset: usize, dialect: Dialect) -> Option<String> {
    let (root, _) = parser::parse(source);
    let token = token_at(&root, offset.min(source.len()))?;
    let ctx = Ctx::new(dialect);
    let parent = token.parent()?;
    match (token.kind(), parent.kind()) {
        (K::FIELD_NAME, _) => hover_field(&ctx, &token),
        (K::MODIFIER, _) => hover_modifier(&ctx, &model::piece(&token)),
        (K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED, K::KEY) => {
            hover_key(&ctx, &token, &parent)
        }
        (K::PLAIN | K::SQUOTED | K::DQUOTED | K::UNCLOSED_QUOTED, K::SCALAR) => {
            hover_value(&ctx, &token, &parent)
        }
        (K::NAME, K::NAME_REF) => hover_identifier(&ctx, &token),
        (K::NAME, K::OF_EXPR) => hover_pattern(&ctx, &token),
        (K::AND_KW | K::OR_KW | K::NOT_KW | K::OF_KW | K::THEM_KW | K::ALL_KW | K::ANY_KW, _)
        | (K::NUMBER, K::OF_EXPR) => Some(keyword_doc(&token)),
        _ => None,
    }
}

/// The document a token is in and its top-level entries.
fn document_of(token: &SyntaxToken) -> Option<(Document, Vec<Top>)> {
    let document = token.parent_ancestors().find(|n| n.kind() == K::DOCUMENT)?;
    let top = tops(&document);
    Some((classify(&top), top))
}

fn hover_field(ctx: &Ctx, token: &SyntaxToken) -> Option<String> {
    let (kind, top) = document_of(token)?;
    let name = &*model::piece(token);
    let source = logsource::selection(kind, &top).map(|named| {
        logsource::fields(
            ctx,
            named.product.as_ref(),
            named.category.as_ref(),
            named.service.as_ref(),
        )
    });
    let summary = source
        .as_ref()
        .and_then(|s| s.fields)
        .and_then(|set| set.get(name))
        .and_then(|f| f.summary.as_deref())
        .or_else(|| ctx.catalog.field_summary(name));
    let known = source
        .as_ref()
        .and_then(|s| s.fields)
        .is_some_and(|set| set.contains(name));
    if summary.is_none() && !known {
        return None;
    }
    let mut out = format!("**`{name}`** · field");
    if let Some(s) = source.as_ref().filter(|s| !s.name.is_empty()) {
        out.push_str(&format!(" of `{}`", s.name));
    }
    if let Some(summary) = summary {
        out.push_str("\n\n");
        out.push_str(summary);
    }
    Some(out)
}

fn hover_modifier(ctx: &Ctx, name: &str) -> Option<String> {
    let Some(modifier) = ctx.catalog.modifier(name) else {
        // A modifier of the dialect's own (HarfangLab's `version`).
        let own = ctx
            .catalog
            .dialect_only_modifiers()
            .find(|m| m.name == name)?;
        return Some(format!(
            "**`{name}`** · HarfangLab modifier\n\n{}\n\nNot a modifier of the Sigma specification: other engines refuse it.",
            own.summary
        ));
    };
    let mut out = format!(
        "**`{name}`** · {} modifier\n\n{}",
        class_name(modifier.class),
        modifier.summary
    );
    if let Some(of) = &modifier.alias_of {
        out.push_str(&format!("\n\nThe same as `{of}`."));
    }
    if !modifier.requires.is_empty() {
        out.push_str(&format!(
            "\n\nComes after: {}.",
            list(modifier.requires.iter().map(String::as_str))
        ));
    }
    if ctx.dialect == Dialect::HarfangLab {
        match ctx.catalog.modifier_note(name) {
            Some(note) => out.push_str(&format!("\n\nHarfangLab: {note}")),
            None => out.push_str("\n\nHarfangLab's Sigma does not list this modifier."),
        }
    }
    Some(out)
}

fn class_name(class: ModifierClass) -> &'static str {
    match class {
        ModifierClass::Generic => "generic",
        ModifierClass::String => "string",
        ModifierClass::Regex => "regular expression",
        ModifierClass::RegexFlag => "regular expression flag",
        ModifierClass::Encoding => "encoding",
        ModifierClass::Numeric => "numeric",
        ModifierClass::Time => "time",
        ModifierClass::Ip => "network",
        ModifierClass::Specific => "specific",
    }
}

fn type_name(kind: AttributeType) -> &'static str {
    match kind {
        AttributeType::String => "string",
        AttributeType::StringOrList => "string or list",
        AttributeType::Uuid => "UUID",
        AttributeType::Date => "date",
        AttributeType::Timespan => "timespan",
        AttributeType::Integer => "integer",
        AttributeType::Boolean => "boolean",
        AttributeType::List => "list",
        AttributeType::Map => "map",
    }
}

fn list<'a>(names: impl Iterator<Item = &'a str>) -> String {
    names
        .map(|n| format!("`{n}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A key: an attribute of the document, or a search identifier's name.
fn hover_key(ctx: &Ctx, token: &SyntaxToken, key: &SyntaxNode) -> Option<String> {
    let entry = key.parent().filter(|n| n.kind() == K::MAPPING_ENTRY)?;
    let (kind, top) = document_of(token)?;
    let name = key_text(token.text());
    if let Some((_, definition)) = identifiers(&top, kind)
        .into_iter()
        .find(|(n, e)| *n == name && e.syntax() == &entry)
    {
        return Some(describe_identifier(&name, &definition));
    }
    let path = path_of(&entry);
    let attribute = ctx.spec.attribute(kind, &path)?;
    Some(describe_attribute(ctx, kind, attribute))
}

fn describe_attribute(ctx: &Ctx, kind: Document, attribute: &Attribute) -> String {
    let mut out = format!(
        "**`{}`** · {} · {}\n\n{}",
        attribute.path,
        if attribute.required {
            "required"
        } else {
            "optional"
        },
        type_name(attribute.kind),
        attribute.summary
    );
    let values: Vec<&str> = ctx
        .spec
        .allowed_values(kind, &attribute.path)
        .map(|v| v.value.as_str())
        .collect();
    if !values.is_empty() {
        out.push_str(&format!("\n\nValues: {}.", list(values.into_iter())));
    }
    if attribute.path == "correlation.type" {
        let types = ctx.spec.correlation_types();
        out.push_str(&format!(
            "\n\nValues: {}.",
            list(types.iter().map(|t| t.name.as_str()))
        ));
    }
    out
}

/// A scalar value: an enumerated value, a product, category or service, a correlation type.
fn hover_value(ctx: &Ctx, token: &SyntaxToken, scalar: &SyntaxNode) -> Option<String> {
    let entry = scalar.parent().filter(|n| n.kind() == K::MAPPING_ENTRY)?;
    let (kind, top) = document_of(token)?;
    let path = path_of(&entry);
    let value = crate::model::unquote(token.kind(), token.text()).into_owned();
    if let Some(allowed) = ctx.spec.allowed_value(kind, &path, &value) {
        return Some(format!(
            "**`{value}`** · value of `{path}`\n\n{}",
            allowed.summary
        ));
    }
    if path == "correlation.type" {
        let t = ctx.spec.correlation_type(&value)?;
        let mut out = format!("**`{value}`** · correlation type");
        if !t.requires.is_empty() {
            out.push_str(&format!(
                "\n\nNeeds: {}.",
                list(t.requires.iter().map(String::as_str))
            ));
        }
        if t.condition_field {
            out.push_str("\n\nIts `condition` names a `field`.");
        }
        return Some(out);
    }
    let named = logsource::selection(kind, &top);
    let product = named
        .as_ref()
        .and_then(|n| n.product.as_ref())
        .map(|p| p.text.as_str());
    let (what, summary) = match path.as_str() {
        "logsource.product" => ("product", ctx.catalog.product_summary(&value)),
        "logsource.category" => ("category", ctx.catalog.category_summary(product, &value)),
        "logsource.service" if ctx.dialect == Dialect::HarfangLab => (
            "service",
            logsource::HARFANGLAB_SERVICES
                .contains(&value.as_str())
                .then_some(HARFANGLAB_SERVICE),
        ),
        "logsource.service" => ("service", ctx.catalog.service_summary(product, &value)),
        _ => return None,
    };
    Some(format!("**`{value}`** · {what}\n\n{}", summary?))
}

/// What a HarfangLab service is: the catalogue transcribes no service, and HarfangLab
/// documents none one by one, so every listed service says the same.
const HARFANGLAB_SERVICE: &str = "A Windows event log service HarfangLab's Sigma takes, under `product: windows`. With no `category`, the rule's fields are those of `eventlog`, with `event_data.` and `user_data.` members.";

fn describe_identifier(name: &str, definition: &ast::MappingEntry) -> String {
    let mut out = format!("**`{name}`** · search identifier");
    match Shape::of(definition.value()) {
        Shape::Map(map) => {
            let keys: Vec<String> = model::entries(&map)
                .iter()
                .filter_map(key_of)
                .map(|(k, _)| k)
                .collect();
            out.push_str(&format!(
                "\n\nAll of {} field{} must match: {}{}.",
                keys.len(),
                plural(keys.len()),
                list(keys.iter().take(LISTED).map(String::as_str)),
                more(keys.len())
            ));
        }
        Shape::Seq(items) => {
            let n = model::items(&items).len();
            out.push_str(&format!("\n\nAny of {n} item{} matches.", plural(n)));
        }
        _ => {}
    }
    out
}

fn plural(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}

fn more(n: usize) -> String {
    if n > LISTED {
        format!(" and {} more", n - LISTED)
    } else {
        String::new()
    }
}

/// A search identifier named in a condition.
fn hover_identifier(_ctx: &Ctx, token: &SyntaxToken) -> Option<String> {
    let (kind, top) = document_of(token)?;
    let name = &*crate::model::word(token.text());
    identifiers(&top, kind)
        .into_iter()
        .rfind(|(n, _)| n == name)
        .map(|(n, definition)| describe_identifier(&n, &definition))
}

/// A pattern of `1 of selection_*`: the identifiers it selects.
fn hover_pattern(_ctx: &Ctx, token: &SyntaxToken) -> Option<String> {
    let (kind, top) = document_of(token)?;
    let pattern = &*crate::model::word(token.text());
    let names: Vec<String> = identifiers(&top, kind)
        .into_iter()
        .map(|(n, _)| n)
        .filter(|n| {
            crate::condition::glob(pattern, n) && (pattern.starts_with('_') || !n.starts_with('_'))
        })
        .collect();
    Some(if names.is_empty() {
        format!("**`{pattern}`** · pattern\n\nIt matches no search identifier.")
    } else {
        format!(
            "**`{pattern}`** · pattern\n\nIt selects {} search identifier{}: {}{}.",
            names.len(),
            plural(names.len()),
            list(names.iter().take(LISTED).map(String::as_str)),
            more(names.len())
        )
    })
}

fn keyword_doc(token: &SyntaxToken) -> String {
    let (word, text) = match token.kind() {
        K::AND_KW => ("and", "Both sides match."),
        K::OR_KW => ("or", "Either side matches."),
        K::NOT_KW => ("not", "The operand does not match."),
        K::OF_KW | K::NUMBER => (
            "N of",
            "Selects search identifiers: `1 of selection_*` needs one of those the pattern matches, `all of` needs every one.",
        ),
        K::THEM_KW => (
            "them",
            "Every search identifier of the detection, but the ones whose name starts with `_`.",
        ),
        K::ALL_KW => (
            "all of",
            "Every search identifier the pattern (or `them`) selects has to match. Sigma discourages `all of them`: it stops a filter from being added later.",
        ),
        _ => (
            "any of",
            "At least one search identifier the pattern (or `them`) selects has to match; the same as `1 of`.",
        ),
    };
    format!("**`{word}`** · condition keyword\n\n{text}")
}

// ---------------------------------------------------------------------------------------------
// Completion
// ---------------------------------------------------------------------------------------------

/// The completions at byte `offset` of `source`.
#[must_use]
pub fn completions(source: &str, offset: usize, dialect: Dialect) -> Vec<CompletionItem> {
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let ctx = Ctx::new(dialect);
    let (root, _) = parser::parse(source);
    let document = document_at(&root, before.len());
    let top = document.as_ref().map(tops).unwrap_or_default();
    let kind = classify(&top);
    let here = Here::of(before);
    if here.body.starts_with('#') {
        return Vec::new();
    }
    let path = path_above(before, &here);
    let site = Site {
        ctx: &ctx,
        kind,
        top: &top,
    };
    match here.colon {
        Some(colon) => site.values(&path, head(here.body, colon), tail(here.body, colon + 1)),
        None => site.keys(&path, here.body, here.dash),
    }
}

/// The line the cursor is on, up to the cursor.
struct Here<'a> {
    /// The indentation, in columns, of the key's own text (past any `- `).
    indent: usize,
    /// Whether the line is a sequence item.
    dash: bool,
    /// The text from the key's start to the cursor.
    body: &'a str,
    /// Where the key ends in `body`, when a `key:` is already written.
    colon: Option<usize>,
}

/// Cuts a line into its indentation, its dashes and its body.
fn cut(line: &str) -> (usize, bool, &str) {
    let mut indent = 0;
    let mut dash = false;
    let mut rest = line;
    loop {
        let trimmed = rest.trim_start_matches(' ');
        indent += rest.len() - trimmed.len();
        rest = trimmed;
        if rest == "-" {
            return (indent + 1, true, "");
        }
        match rest.strip_prefix("- ") {
            Some(after) => {
                indent += 2;
                dash = true;
                rest = after;
            }
            None => return (indent, dash, rest),
        }
    }
}

/// The text of `s` before byte `at` (all of it when `at` is not a boundary).
fn head(s: &str, at: usize) -> &str {
    s.get(..at).unwrap_or(s)
}

/// The text of `s` from byte `at` on (none of it when `at` is not a boundary).
fn tail(s: &str, at: usize) -> &str {
    s.get(at..).unwrap_or_default()
}

/// The first `:` of a body that ends a key (followed by a space or the end), outside quotes.
fn key_colon(body: &str) -> Option<usize> {
    let mut quote: Option<char> = None;
    let mut chars = body.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') if i == 0 || head(body, i).ends_with('|') => quote = Some(c),
            (None, ':') if chars.peek().is_none_or(|(_, n)| *n == ' ') => return Some(i),
            (None, _) => {}
        }
    }
    None
}

impl<'a> Here<'a> {
    fn of(before: &'a str) -> Here<'a> {
        let line = before.rsplit('\n').next().unwrap_or(before);
        let (indent, dash, body) = cut(line);
        Here {
            indent,
            dash,
            body,
            colon: key_colon(body),
        }
    }
}

/// The keys above the cursor that hold it, outermost first, found by indentation.
fn path_above(before: &str, here: &Here<'_>) -> Vec<String> {
    let mut path = Vec::new();
    let mut limit = here.indent;
    let lines: Vec<&str> = before.split('\n').collect();
    for line in lines.iter().rev().skip(1) {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with("---") || trimmed.starts_with("...") {
            break;
        }
        let (indent, _, body) = cut(line);
        if indent >= limit {
            continue;
        }
        let Some(colon) = key_colon(body) else {
            continue;
        };
        let name = key_text(head(body, colon).trim());
        limit = indent;
        path.push(name);
        if limit == 0 {
            break;
        }
    }
    path.reverse();
    path
}

/// What completion knows of the document the cursor is in.
struct Site<'a> {
    ctx: &'a Ctx,
    kind: Document,
    top: &'a [Top],
}

fn item(
    label: impl Into<String>,
    kind: CompletionKind,
    documentation: Option<&str>,
) -> CompletionItem {
    let mut item = CompletionItem::new(label, kind);
    item.documentation = documentation.map(str::to_owned);
    item
}

impl Site<'_> {
    /// Where a key is being written.
    fn keys(&self, path: &[String], body: &str, dash: bool) -> Vec<CompletionItem> {
        let section = match self.kind {
            Document::Detection => "detection",
            Document::Filter => "filter",
            Document::Correlation => "correlation",
        };
        match path {
            [] if !dash => self.attribute_keys("", &[]),
            [] => Vec::new(),
            [only, ..] if only == "condition" => self.condition(body),
            [first, second] if first == section && second == "condition" => self.condition(body),
            [first, identifier, ..]
                if first == section
                    && self.kind != Document::Correlation
                    && !is_reserved(self.kind, identifier) =>
            {
                self.field_keys(body)
            }
            parent => {
                let joined = parent.join(".");
                let mut items = self.attribute_keys(&format!("{joined}."), &[]);
                if items.is_empty() {
                    items = self.attribute_keys(&format!("{joined}[]."), &[]);
                }
                items
            }
        }
    }

    /// The attributes whose path is `prefix` and one more segment; at the top level, the ones
    /// the document does not have yet.
    fn attribute_keys(&self, prefix: &str, _: &[&str]) -> Vec<CompletionItem> {
        let spec = self.ctx.spec;
        let present: Vec<&str> = self.top.iter().map(|t| t.name.as_str()).collect();
        let mut items = Vec::new();
        let candidates: Vec<&Attribute> = if prefix.is_empty() {
            spec.top_level(self.kind).collect()
        } else {
            spec.attributes(self.kind)
                .filter(|a| {
                    a.path
                        .strip_prefix(prefix)
                        .is_some_and(|rest| !rest.contains(['.', '[']))
                })
                .collect()
        };
        for a in candidates {
            let label = a.path.strip_prefix(prefix).unwrap_or(&a.path);
            if prefix.is_empty() && present.contains(&label) {
                continue;
            }
            let mut completion = item(label, CompletionKind::Property, Some(&a.summary));
            completion.detail = Some(format!(
                "{} · {}",
                if a.required { "required" } else { "optional" },
                type_name(a.kind)
            ));
            items.push(completion);
        }
        items
    }

    /// A field key: its name, or, after a pipe, a modifier.
    fn field_keys(&self, body: &str) -> Vec<CompletionItem> {
        if body.contains('|') {
            return self.modifiers(body);
        }
        let Some(named) = logsource::selection(self.kind, self.top) else {
            return Vec::new();
        };
        let source = logsource::fields(
            self.ctx,
            named.product.as_ref(),
            named.category.as_ref(),
            named.service.as_ref(),
        );
        let Some(fields) = source.fields else {
            return Vec::new();
        };
        fields
            .iter()
            .map(|f| {
                let mut completion = item(
                    f.name.clone(),
                    CompletionKind::Variable,
                    f.summary
                        .as_deref()
                        .or_else(|| self.ctx.catalog.field_summary(&f.name)),
                );
                completion.detail = Some(format!("field of {}", source.name));
                completion
            })
            .collect()
    }

    /// The modifiers the dialect accepts, but the ones the key already has.
    fn modifiers(&self, body: &str) -> Vec<CompletionItem> {
        let written: Vec<&str> = body.split('|').skip(1).collect();
        // The last piece is the one being typed.
        let used = written.split_last().map_or(&[][..], |(_, rest)| rest);
        self.ctx
            .catalog
            .accepted_modifiers()
            .filter(|m| !used.contains(&m.name.as_str()))
            .map(|m| {
                let mut completion =
                    item(m.name.clone(), CompletionKind::Function, Some(&m.summary));
                completion.detail = Some(format!("{} modifier", class_name(m.class)));
                if let Some(note) = self.ctx.catalog.modifier_note(&m.name) {
                    completion.documentation = Some(format!("{}\n\nHarfangLab: {note}", m.summary));
                }
                completion
            })
            .chain(
                self.ctx
                    .catalog
                    .dialect_only_modifiers()
                    .filter(|m| !used.contains(&m.name.as_str()))
                    .map(|m| {
                        let mut completion =
                            item(m.name.clone(), CompletionKind::Function, Some(&m.summary));
                        completion.detail = Some("HarfangLab modifier".to_owned());
                        completion
                    }),
            )
            .collect()
    }

    /// Where a value is being written, after `key:`.
    fn values(&self, path: &[String], key: &str, value: &str) -> Vec<CompletionItem> {
        let key = key_text(key.trim());
        let section = match self.kind {
            Document::Detection => "detection",
            Document::Filter => "filter",
            Document::Correlation => "correlation",
        };
        if key == "condition" && path.first().is_some_and(|p| p == section) && path.len() == 1 {
            return self.condition(value.trim_start());
        }
        if let Some(first) = path.first()
            && first == section
            && self.kind != Document::Correlation
            && path.len() >= 2
            && !is_reserved(self.kind, &path[1])
        {
            return if key.split('|').any(|m| m == "exists") {
                vec![
                    item("true", CompletionKind::Keyword, None),
                    item("false", CompletionKind::Keyword, None),
                ]
            } else {
                Vec::new()
            };
        }
        let parent = path.join(".");
        let full = if parent.is_empty() {
            key.clone()
        } else {
            format!("{parent}.{key}")
        };
        match full.as_str() {
            "logsource.product" => self.products(),
            "logsource.category" => self.categories(),
            "logsource.service" => self.services(),
            "correlation.type" => self
                .ctx
                .spec
                .correlation_types()
                .iter()
                .map(|t| item(t.name.clone(), CompletionKind::Enum, None))
                .collect(),
            _ => {
                let mut items = self.enumeration(&full);
                if items.is_empty() {
                    items = self.enumeration(&format!("{parent}[].{key}"));
                }
                items
            }
        }
    }

    fn enumeration(&self, path: &str) -> Vec<CompletionItem> {
        self.ctx
            .spec
            .allowed_values(self.kind, path)
            .map(|v| item(v.value.clone(), CompletionKind::Enum, Some(&v.summary)))
            .collect()
    }

    /// The `logsource` the document names so far.
    fn named(&self) -> Option<logsource::Selection> {
        let top = self.top.iter().find(|t| t.name == "logsource")?;
        let Shape::Map(map) = top.shape() else {
            return None;
        };
        let text = |key: &str| match model::get(&map, key).map(|e| Shape::of(e.value())) {
            Some(Shape::Scalar(s)) => Some(s),
            _ => None,
        };
        Some(logsource::Selection {
            span: top.span,
            product: text("product"),
            category: text("category"),
            service: text("service"),
        })
    }

    fn products(&self) -> Vec<CompletionItem> {
        self.ctx
            .catalog
            .products()
            .iter()
            .map(|p| item(p.name.clone(), CompletionKind::Enum, Some(&p.summary)))
            .collect()
    }

    /// The products whose categories or services are offered: the one the rule names, else
    /// every product and the log sources that name none.
    fn scope(&self) -> Vec<Option<String>> {
        match self.named().and_then(|n| n.product) {
            Some(product) => vec![Some(product.text)],
            None => std::iter::once(None)
                .chain(
                    self.ctx
                        .catalog
                        .products()
                        .iter()
                        .map(|p| Some(p.name.clone())),
                )
                .collect(),
        }
    }

    fn categories(&self) -> Vec<CompletionItem> {
        let mut seen = foldhash::HashSet::default();
        let mut items = Vec::new();
        for product in self.scope() {
            for name in self.ctx.catalog.categories(product.as_deref()) {
                if seen.insert(name) {
                    items.push(item(
                        name,
                        CompletionKind::Enum,
                        self.ctx.catalog.category_summary(product.as_deref(), name),
                    ));
                }
            }
        }
        items
    }

    fn services(&self) -> Vec<CompletionItem> {
        if self.ctx.dialect == Dialect::HarfangLab {
            return logsource::HARFANGLAB_SERVICES
                .iter()
                .map(|s| item(*s, CompletionKind::Enum, Some(HARFANGLAB_SERVICE)))
                .collect();
        }
        let mut seen = foldhash::HashSet::default();
        let mut items = Vec::new();
        for product in self.scope() {
            for name in self.ctx.catalog.services(product.as_deref()) {
                if seen.insert(name) {
                    items.push(item(
                        name,
                        CompletionKind::Enum,
                        self.ctx.catalog.service_summary(product.as_deref(), name),
                    ));
                }
            }
        }
        items
    }

    /// A condition: after `of`, `them` and the patterns; after an operand, `and` and `or`;
    /// otherwise the identifiers and the ways to start an operand.
    fn condition(&self, written: &str) -> Vec<CompletionItem> {
        let names: Vec<String> = identifiers(self.top, self.kind)
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        // What came before the word being typed.
        let head =
            written.trim_end_matches(|c: char| c.is_alphanumeric() || matches!(c, '_' | '*'));
        let last = head.split_whitespace().next_back().unwrap_or("");
        let keyword = |word: &str, text: &str| item(word, CompletionKind::Keyword, Some(text));
        let identifier = |n: &String| {
            item(
                n.clone(),
                CompletionKind::Constant,
                Some("search identifier"),
            )
        };
        if last == "of" {
            let mut items = vec![keyword(
                "them",
                "Every search identifier but the ones whose name starts with `_`.",
            )];
            items.extend(patterns(&names).into_iter().map(|p| {
                item(
                    p,
                    CompletionKind::Constant,
                    Some("pattern over the search identifiers"),
                )
            }));
            items.extend(names.iter().map(identifier));
            return items;
        }
        let operand_done = last.ends_with(')')
            || last == "them"
            || (!last.is_empty() && !matches!(last, "and" | "or" | "not" | "(" | "|"));
        if operand_done && !head.is_empty() && !head.trim().is_empty() {
            return vec![
                keyword("and", "Both sides match."),
                keyword("or", "Either side matches."),
            ];
        }
        let mut items: Vec<CompletionItem> = names.iter().map(identifier).collect();
        items.push(keyword("not", "The operand does not match."));
        items.push(keyword(
            "1 of",
            "One of the search identifiers a pattern selects matches.",
        ));
        items.push(keyword(
            "all of",
            "Every search identifier a pattern selects matches.",
        ));
        items.push(keyword(
            "any of",
            "At least one search identifier a pattern selects matches.",
        ));
        items
    }
}

/// The patterns that group the identifiers by the prefix before their last `_`:
/// `selection_a`, `selection_b` give `selection_*`.
fn patterns(names: &[String]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for name in names {
        if let Some(i) = name.rfind('_') {
            let pattern = format!("{}*", name.get(..=i).unwrap_or(name));
            if !out.contains(&pattern) {
                out.push(pattern);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, completions, hover};

    const RULE: &str = "title: t\nstatus: test\nlogsource:\n  product: windows\n  service: security\ndetection:\n  sel1:\n    a: 1\n  sel2:\n    - a\n    - b\n  one:\n    - a\n  condition: sel1 or 1 of sel* or one\n";

    fn hover_on(source: &str, needle: &str) -> Option<String> {
        let at = source.find(needle)?;
        hover(source, at + 1, Dialect::Standard)
    }

    fn labels(source: &str) -> Vec<String> {
        completions(source, source.len(), Dialect::Standard)
            .into_iter()
            .map(|c| c.label)
            .collect()
    }

    fn hovered(needle: &str) -> Option<String> {
        hover_on(RULE, needle)
    }

    #[test]
    fn a_rule_written_as_a_flow_mapping_has_its_search_identifiers() {
        // The identifiers come from the document's top-level entries, block or flow: the one in
        // the condition is described as in the block form.
        let block = "title: t\ndetection:\n  sel: {a: 1}\n  condition: sel\n";
        let flow = "{title: t, detection: {sel: {a: 1}, condition: sel}}\n";
        let on = |source: &str| {
            let at = source.rfind("sel")?;
            hover(source, at + 1, Dialect::Standard)
        };
        let described = on(block);
        assert!(
            described
                .as_deref()
                .is_some_and(|text| text.contains("`a`")),
            "{described:?}"
        );
        assert_eq!(on(flow), described);
    }

    #[test]
    fn an_attribute_lists_its_values_only_when_it_has_some() {
        assert_eq!(
            hovered("title").as_deref(),
            Some(
                "**`title`** · required · string\n\nA brief title that says what the rule detects (at most 256 characters)."
            )
        );
        assert_eq!(
            hovered("status").as_deref(),
            Some(
                "**`status`** · optional · string\n\nHow far the rule has been tested and trusted.\n\nValues: `stable`, `test`, `experimental`, `deprecated`, `unsupported`."
            )
        );
        assert_eq!(
            hovered("condition").as_deref(),
            Some(
                "**`detection.condition`** · required · string or list\n\nHow the search identifiers combine; a list is a set of conditions joined with OR."
            )
        );
    }

    #[test]
    fn a_service_value_says_what_it_is() {
        assert_eq!(
            hovered("security").as_deref(),
            Some(
                "**`security`** · service\n\nThe security log of windows, from the event log channel Security."
            )
        );
    }

    #[test]
    fn counts_are_singular_for_one() {
        assert_eq!(
            hovered("sel2:").as_deref(),
            Some("**`sel2`** · search identifier\n\nAny of 2 items matches.")
        );
        assert_eq!(
            hovered("one:").as_deref(),
            Some("**`one`** · search identifier\n\nAny of 1 item matches.")
        );
        assert_eq!(
            hovered("sel*").as_deref(),
            Some("**`sel*`** · pattern\n\nIt selects 2 search identifiers: `sel1`, `sel2`.")
        );
    }

    #[test]
    fn or_and_of_are_explained() {
        assert_eq!(
            hovered(" or ").as_deref(),
            Some("**`or`** · condition keyword\n\nEither side matches.")
        );
        assert_eq!(
            hovered(" of ").as_deref(),
            Some(
                "**`N of`** · condition keyword\n\nSelects search identifiers: `1 of selection_*` needs one of those the pattern matches, `all of` needs every one."
            )
        );
    }

    #[test]
    fn harfanglab_offers_and_explains_its_services() {
        let source = "title: t\nlogsource:\n  product: windows\n  service: ";
        let offered = completions(source, source.len(), Dialect::HarfangLab);
        assert_eq!(
            offered.iter().map(|c| c.label.as_str()).collect::<Vec<_>>(),
            [
                "application",
                "security",
                "system",
                "powershell",
                "powershell-classic",
                "defender",
                "terminalservices-remoteconnectionmanager",
                "terminalservices-localsessionmanager",
            ]
        );
        assert!(!offered.iter().any(|c| c.label == "windefend"));
        assert!(
            offered
                .iter()
                .all(|c| c.documentation.as_deref() == Some(super::HARFANGLAB_SERVICE))
        );
        let on =
            |rule: &str, needle: &str| hover(rule, rule.find(needle)? + 1, Dialect::HarfangLab);
        assert_eq!(
            on(RULE, "security").as_deref(),
            Some(
                "**`security`** · service\n\nA Windows event log service HarfangLab's Sigma takes, under `product: windows`. With no `category`, the rule's fields are those of `eventlog`, with `event_data.` and `user_data.` members."
            )
        );
        // A service HarfangLab's Sigma is not known to take says nothing.
        let other = RULE.replace("service: security", "service: sysmon");
        assert_eq!(on(&other, "sysmon"), None);
        // The standard dialect keeps the taxonomy's services.
        let standard = labels(source);
        assert!(standard.contains(&"sysmon".to_owned()));
        assert!(standard.contains(&"windefend".to_owned()));
        // HarfangLab offers its eight alone.
        assert!(!offered.iter().any(|c| c.label == "sysmon"));
    }

    #[test]
    fn harfanglab_offers_the_event_log_fields_under_a_service_alone() {
        let source =
            "title: t\nlogsource:\n  product: windows\n  service: security\ndetection:\n  s:\n    ";
        let offered = completions(source, source.len(), Dialect::HarfangLab);
        let names: Vec<&str> = offered.iter().map(|c| c.label.as_str()).collect();
        // The `eventlog` family the tenant accepts (#4197), with none it refuses (#4199).
        for field in [
            "EventID",
            "LogName",
            "TargetUserName",
            "LogonType",
            "Channel",
        ] {
            assert!(names.contains(&field), "{field}: {names:?}");
        }
        for field in ["Computer", "Message", "Provider", "CommandLine"] {
            assert!(!names.contains(&field), "{field}");
        }
        let logon = offered.iter().find(|c| c.label == "LogonType");
        assert_eq!(
            logon.and_then(|c| c.detail.as_deref()),
            Some("field of windows security")
        );
        // Under another product, a listed service offers no field.
        let linux = source.replace("windows", "linux");
        assert!(completions(&linux, linux.len(), Dialect::HarfangLab).is_empty());
    }

    const PROCESS: &str =
        "title: t\nlogsource:\n  category: process_creation\n  product: windows\n";

    #[test]
    fn only_a_search_identifier_offers_fields() {
        let fields = labels(&format!("{PROCESS}detection:\n  s:\n    "));
        assert!(fields.iter().any(|f| f == "CommandLine"), "{fields:?}");
        assert_eq!(
            labels(&format!("{PROCESS}custom:\n  sub:\n    ")),
            Vec::<String>::new()
        );
    }

    #[test]
    fn only_exists_offers_a_boolean() {
        let search = format!("{PROCESS}detection:\n  s:\n");
        assert_eq!(labels(&format!("{search}    a: ")), Vec::<String>::new());
        assert_eq!(
            labels(&format!("{search}    a|exists: ")),
            ["true", "false"]
        );
    }

    #[test]
    fn a_line_is_cut_into_its_indentation_dashes_and_body() {
        assert_eq!(super::cut("-"), (1, true, ""));
        assert_eq!(super::cut("  -"), (3, true, ""));
        assert_eq!(super::cut("  - - a"), (6, true, "a"));
        assert_eq!(super::cut("    key: v"), (4, false, "key: v"));
    }

    #[test]
    fn a_field_is_described_when_the_catalogue_knows_it_or_its_summary() {
        let rule = "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  sel:\n    Image: x\n    NotAField: y\n    QueryName: q\n  condition: sel\n";
        // In the log source's fields, with a summary.
        assert_eq!(
            hover_on(rule, "Image").as_deref(),
            Some(
                "**`Image`** · field of `windows process_creation`\n\nFull path of the process image."
            )
        );
        // Not the log source's, but the catalogue has a summary for it.
        assert_eq!(
            hover_on(rule, "QueryName").as_deref(),
            Some("**`QueryName`** · field of `windows process_creation`\n\nThe DNS name queried.")
        );
        // Neither known nor summarised: nothing to say.
        assert_eq!(hover_on(rule, "NotAField"), None);
    }

    #[test]
    fn a_modifier_names_its_class_and_what_it_comes_after() {
        let on = |modifier: &str| {
            let rule = format!("detection:\n  sel:\n    a|{modifier}: x\n  condition: sel\n");
            hover_on(&rule, &format!("|{modifier}"))
        };
        assert_eq!(
            on("endswith").as_deref(),
            Some("**`endswith`** · generic modifier\n\nThe value is at the end of the field.")
        );
        assert_eq!(
            on("windash").as_deref(),
            Some(
                "**`windash`** · string modifier\n\nMatches every permutation of the dash characters - / – — ― in the value."
            )
        );
        assert_eq!(
            hover_on(
                "detection:\n  sel:\n    a|re|i: x\n  condition: sel\n",
                "|i"
            )
            .as_deref(),
            Some(
                "**`i`** · regular expression flag modifier\n\nRegular expression flag: case-insensitive matching.\n\nComes after: `re`."
            )
        );
    }

    #[test]
    fn an_escaped_field_and_modifier_are_described_by_what_they_spell() {
        let rule = "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  sel:\n    \"\\x49mage|\\x65ndswith\": x\n  condition: sel\n";
        assert_eq!(
            hover_on(rule, "x49mage").as_deref(),
            Some(
                "**`Image`** · field of `windows process_creation`\n\nFull path of the process image."
            )
        );
        assert_eq!(
            hover_on(rule, "x65ndswith").as_deref(),
            Some("**`endswith`** · generic modifier\n\nThe value is at the end of the field.")
        );
    }

    #[test]
    fn a_key_named_like_a_search_identifier_elsewhere_is_not_one() {
        let rule = "title: t\ndetection:\n  sel:\n    a: 1\n  condition: sel\ncustom:\n  sel: 1\n";
        let at = rule.rfind("sel: 1").map_or(0, |i| i + 1);
        assert_eq!(hover(rule, at, Dialect::Standard), None);
        assert_eq!(
            hover_on(rule, "sel:").as_deref(),
            Some("**`sel`** · search identifier\n\nAll of 1 field must match: `a`.")
        );
    }

    #[test]
    fn a_long_search_identifier_lists_eight_fields_and_counts_the_rest() {
        let mut rule = String::from("detection:\n  sel:\n");
        for i in 0..10 {
            rule.push_str("    f");
            rule.push_str(&i.to_string());
            rule.push_str(": x\n");
        }
        rule.push_str("  condition: sel\n");
        assert_eq!(
            hover_on(&rule, "sel:").as_deref(),
            Some(
                "**`sel`** · search identifier\n\nAll of 10 fields must match: `f0`, `f1`, `f2`, `f3`, `f4`, `f5`, `f6`, `f7` and 2 more."
            )
        );
        assert_eq!(super::more(8), "");
        assert_eq!(super::more(9), " and 1 more");
    }

    #[test]
    fn all_of_is_explained_as_itself() {
        let rule = "detection:\n  sel:\n    a: 1\n  condition: all of them\n";
        assert_eq!(
            hover_on(rule, "all of").as_deref(),
            Some(
                "**`all of`** · condition keyword\n\nEvery search identifier the pattern (or `them`) selects has to match. Sigma discourages `all of them`: it stops a filter from being added later."
            )
        );
    }

    #[test]
    fn a_quote_opens_only_at_the_start_of_a_key_or_after_a_pipe() {
        use super::key_colon;
        assert_eq!(key_colon("a: b"), Some(1));
        // A quote inside a word is a character of it.
        assert_eq!(key_colon("a'b: c"), Some(3));
        // A quoted key's colon is past its closing quote.
        assert_eq!(key_colon("'a: b': c"), Some(6));
        assert_eq!(key_colon("a|'b: c': d"), Some(8));
        assert_eq!(key_colon("'a: b"), None);
        // A colon before a character other than a blank is a character of the key.
        assert_eq!(key_colon("a:b: c"), Some(3));
        assert_eq!(key_colon("a:b"), None);
    }

    #[test]
    fn a_document_marker_ends_the_path_above_and_a_comment_is_skipped() {
        use super::{Here, path_above};
        let path = |before: &str| path_above(before, &Here::of(before));
        assert_eq!(path("detection:\n  sel:\n    "), ["detection", "sel"]);
        // A comment is no key, wherever it is indented.
        assert_eq!(
            path("detection:\n  sel:\n# a: b\n\n    "),
            ["detection", "sel"]
        );
        assert_eq!(path("detection:\n---\n  "), Vec::<String>::new());
        assert_eq!(path("detection:\n...\n  "), Vec::<String>::new());
    }

    #[test]
    fn a_list_under_detections_condition_offers_the_condition() {
        assert_eq!(
            labels("title: t\ndetection:\n  sel:\n    a: 1\n  condition:\n    - "),
            ["sel", "not", "1 of", "all of", "any of"]
        );
        assert_eq!(
            labels("title: t\ndetection:\n  sel:\n    a: 1\n  condition:\n    "),
            ["sel", "not", "1 of", "all of", "any of"]
        );
    }

    #[test]
    fn a_key_in_a_sequence_is_described_at_its_list_path() {
        let rule =
            "title: t\nrelated:\n  - id: 929a690e-bef0-4204-a928-ef5e620d6fcc\n    type: derived\n";
        let text = hover_on(rule, "type:");
        assert!(
            text.as_deref()
                .is_some_and(|t| t.starts_with("**`related[].type`** · ")),
            "{text:?}"
        );
    }
}
