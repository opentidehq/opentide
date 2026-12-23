//! The checks of a document's own keys (sigma-1.0, "Detection rules", "Correlation rules",
//! "Filters"): the required keys, the type of each attribute, the unknown ones, the log source,
//! and the search identifiers' shape.
//!
//! Each reads the document's top-level entries through the typed AST and the shape of their
//! values: the attributes are small and flat, so this is a read of a few direct children, never
//! a second walk.
//!
//! Verus: out of scope (rule 5): the attribute tables mirror sigma-1.0's, which moves with the specification

use crate::Dialect;
use crate::ast;
use crate::catalog::{Catalog, CatalogKind, Document, Spec};
use crate::check::Sink;
use crate::model::{self, Scalar, Shape, Type, key_of};
use crate::resolve;
use opentide_core::{ByteSpan, Severity, codes};

/// What a document's checks share.
pub(crate) struct Ctx {
    pub(crate) dialect: Dialect,
    pub(crate) catalog: &'static Catalog,
    pub(crate) spec: &'static Spec,
}

impl Ctx {
    /// The checks of `dialect`.
    pub(crate) fn new(dialect: Dialect) -> Ctx {
        let kind = match dialect {
            Dialect::Standard => CatalogKind::Taxonomy,
            Dialect::HarfangLab => CatalogKind::HarfangLab,
        };
        let catalog = Catalog::cached(kind);
        Ctx {
            dialect,
            catalog,
            spec: catalog.spec(),
        }
    }
}

/// A top-level key of a document.
pub(crate) struct Top {
    pub(crate) name: String,
    pub(crate) span: ByteSpan,
    pub(crate) entry: ast::MappingEntry,
}

impl Top {
    pub(crate) fn shape(&self) -> Shape {
        Shape::of(self.entry.value())
    }
}

/// The kind of a document: a correlation rule when its top level has a `correlation` key, else
/// a filter when it has a `filter` key, else a detection rule.
pub(crate) fn classify(top: &[Top]) -> Document {
    if top.iter().any(|t| t.name == "correlation") {
        Document::Correlation
    } else if top.iter().any(|t| t.name == "filter") {
        Document::Filter
    } else {
        Document::Detection
    }
}

/// The last entry named `name`, as PyYAML keeps a repeated key.
pub(crate) fn find<'a>(top: &'a [Top], name: &str) -> Option<&'a Top> {
    top.iter().rev().find(|t| t.name == name)
}

/// The attributes of one document: the checks of every key but the search identifiers'.
pub(crate) fn document(ctx: &Ctx, kind: Document, top: &[Top], anchor: ByteSpan, sink: &mut Sink) {
    // The required keys.
    let required: &[&str] = match kind {
        Document::Detection => &["title", "logsource", "detection"],
        Document::Correlation => &["title", "correlation"],
        Document::Filter => &["title", "logsource", "filter"],
    };
    for key in required {
        if find(top, key).is_none() {
            sink.error(
                codes::SIGMA_MISSING_ATTRIBUTE,
                anchor,
                format!(
                    "the {} has no `{key}`, which the specification requires",
                    noun(kind)
                ),
            );
        }
    }
    for t in top {
        if !ctx.spec.top_level(kind).any(|a| a.path == t.name) {
            let finding = sink.hint(
                codes::SIGMA_UNKNOWN_ATTRIBUTE,
                t.span,
                format!(
                    "`{}` is not an attribute of the Sigma specification; custom attributes are allowed",
                    t.name
                ),
            );
            if let Some(near) = ctx.spec.suggest_top_level(kind, &t.name) {
                finding.suggestion = Some(near.path.clone());
            }
            continue;
        }
        attribute(ctx, kind, t, sink);
    }
    match kind {
        Document::Correlation => {
            if let Some(c) = find(top, "correlation") {
                correlation(ctx, c, sink);
            }
        }
        Document::Detection | Document::Filter => {}
    }
}

fn noun(kind: Document) -> &'static str {
    match kind {
        Document::Detection => "rule",
        Document::Correlation => "correlation rule",
        Document::Filter => "filter",
    }
}

/// What a value is, for a message.
pub(crate) fn what(shape: &Shape) -> &'static str {
    match shape {
        Shape::Missing => "empty",
        Shape::Scalar(s) => s.ty.name(),
        Shape::Alias(_) => "an alias",
        Shape::Map(_) => "a mapping",
        Shape::Seq(_) => "a list",
        Shape::Condition(_) => "a condition",
    }
}

/// The span to report a value at: the value's own, else the key's.
fn at(shape: &Shape, key: &Top) -> ByteSpan {
    shape.span().unwrap_or(key.span)
}

/// A scalar string, or `None` after reporting what the value is instead. An alias has no known
/// type and a null is an unset optional attribute: neither is reported.
fn string<'a>(top: &Top, shape: &'a Shape, sink: &mut Sink) -> Option<&'a Scalar> {
    match shape {
        Shape::Scalar(s) if s.ty == Type::Str => Some(s),
        Shape::Alias(_) | Shape::Missing => None,
        Shape::Scalar(s) if s.ty == Type::Null => None,
        other => {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(other, top),
                format!("`{}` must be a string, not {}", top.name, what(other)),
            );
            None
        }
    }
}

/// A list of strings (the elements of a mapping's list attribute): reports each element that is
/// not one. `one` accepts a single string as a list of one.
fn strings(top: &Top, shape: &Shape, one: bool, sink: &mut Sink) -> Vec<Scalar> {
    match shape {
        Shape::Seq(node) => {
            let mut out = Vec::new();
            for item in model::items(node) {
                match item {
                    Shape::Scalar(s) if s.ty == Type::Str => out.push(s),
                    Shape::Alias(_) => {}
                    other => sink.error(
                        codes::SIGMA_ATTRIBUTE_TYPE,
                        at(&other, top),
                        format!(
                            "`{}` is a list of strings, not of {}",
                            top.name,
                            what(&other)
                        ),
                    ),
                }
            }
            out
        }
        Shape::Scalar(s) if one && s.ty == Type::Str => vec![s.clone()],
        Shape::Alias(_) | Shape::Missing => Vec::new(),
        Shape::Scalar(s) if s.ty == Type::Null => Vec::new(),
        other => {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(other, top),
                format!(
                    "`{}` must be a list of strings, not {}",
                    top.name,
                    what(other)
                ),
            );
            Vec::new()
        }
    }
}

/// One attribute of the specification, by the key and the value it has.
fn attribute(ctx: &Ctx, kind: Document, top: &Top, sink: &mut Sink) {
    let shape = top.shape();
    match top.name.as_str() {
        "title" => {
            if matches!(&shape, Shape::Scalar(s) if s.ty == Type::Null)
                || matches!(shape, Shape::Missing)
            {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    top.span,
                    "`title` must be a string, not empty".to_owned(),
                );
            } else if let Some(s) = string(top, &shape, sink)
                && s.text.chars().count() > 256
            {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    "`title` is longer than 256 characters".to_owned(),
                );
            }
        }
        "id" => {
            if let Some(s) = string(top, &shape, sink)
                && !is_uuid(&s.text)
            {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!("`id` must be a UUID, not `{}`", s.text),
                );
            }
        }
        "name" | "taxonomy" => {
            if let Some(s) = string(top, &shape, sink)
                && s.text.trim().is_empty()
            {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!("`{}` must not be empty", top.name),
                );
            }
        }
        "status" | "level" => enumerated(ctx, kind, top, &shape, sink),
        "description" => {
            if let Some(s) = string(top, &shape, sink)
                && s.text.chars().count() > 65_535
            {
                sink.warning(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    "`description` is longer than 65535 characters".to_owned(),
                );
            }
        }
        "license" | "author" => {
            let _ = string(top, &shape, sink);
        }
        "references" | "fields" | "falsepositives" | "scope" => {
            let _ = strings(top, &shape, false, sink);
        }
        "tags" => {
            for tag in strings(top, &shape, false, sink) {
                if !has_namespace(&tag.text) {
                    let message =
                        format!("the tag `{}` has no namespace (`namespace.name`)", tag.text);
                    // pySigma refuses such a tag; HarfangLab's model takes free-form
                    // tags (`ransomware`) and its own loader is not public, so under
                    // its dialect the departure is a warning (sigma-1.0, diagnostics).
                    if ctx.dialect == Dialect::HarfangLab {
                        sink.warning(codes::SIGMA_ATTRIBUTE_TYPE, tag.span, message);
                    } else {
                        sink.error(codes::SIGMA_ATTRIBUTE_TYPE, tag.span, message);
                    }
                }
            }
        }
        "date" | "modified" => date(top, &shape, sink),
        "related" => related(ctx, kind, top, &shape, sink),
        "logsource" => logsource_type(top, &shape, sink),
        "generate" => boolean(top, &shape, sink),
        _ => {}
    }
}

/// An attribute whose value is one of the specification's enumerated ones.
fn enumerated(ctx: &Ctx, kind: Document, top: &Top, shape: &Shape, sink: &mut Sink) {
    let Some(s) = string(top, shape, sink) else {
        return;
    };
    if ctx.spec.allowed_value(kind, &top.name, &s.text).is_none() {
        let allowed: Vec<&str> = ctx
            .spec
            .allowed_values(kind, &top.name)
            .map(|v| v.value.as_str())
            .collect();
        sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            s.span,
            format!(
                "`{}` is `{}`, which is not one of {}",
                top.name,
                s.text,
                allowed.join(", ")
            ),
        );
    }
}

fn boolean(top: &Top, shape: &Shape, sink: &mut Sink) {
    match shape {
        Shape::Scalar(s) if s.ty == Type::Bool => {}
        Shape::Alias(_) | Shape::Missing => {}
        Shape::Scalar(s) if s.ty == Type::Null => {}
        other => sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            at(other, top),
            format!("`{}` must be true or false, not {}", top.name, what(other)),
        ),
    }
}

/// A `date` or `modified`: `YYYY-MM-DD`. YAML's own date is read as it is (pySigma loads any); the
/// text `YYYY/M/D`, which pySigma also accepts, is a warning.
fn date(top: &Top, shape: &Shape, sink: &mut Sink) {
    match shape {
        Shape::Scalar(s) if s.ty == Type::Timestamp => {
            if !valid_calendar_date(&s.text) {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!("`{}` is not a calendar date: `{}`", top.name, s.text),
                );
            }
        }
        Shape::Scalar(s) if s.ty == Type::Str => {
            if iso_date(&s.text) {
                return;
            }
            if slash_date(&s.text) {
                sink.warning(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!(
                        "`{}` is `{}`: the specification's form is YYYY-MM-DD",
                        top.name, s.text
                    ),
                );
            } else {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!(
                        "`{}` must be a date, YYYY-MM-DD, not `{}`",
                        top.name, s.text
                    ),
                );
            }
        }
        Shape::Alias(_) | Shape::Missing => {}
        Shape::Scalar(s) if s.ty == Type::Null => {}
        other => sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            at(other, top),
            format!(
                "`{}` must be a date, YYYY-MM-DD, not {}",
                top.name,
                what(other)
            ),
        ),
    }
}

/// `YYYY-MM-DD` with a month and a day that exist.
fn iso_date(text: &str) -> bool {
    let b = text.as_bytes();
    b.len() == 10 && valid_calendar_date(text) && b.get(4) == Some(&b'-') && b.get(7) == Some(&b'-')
}

/// The year, month and day of `YYYY-M-D` (YAML's timestamp, a time after it ignored) exist.
fn valid_calendar_date(text: &str) -> bool {
    let date = text.split([' ', 'T']).next().unwrap_or("");
    let mut parts = date.split('-');
    let (Some(y), Some(m), Some(d), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    let (Ok(y), Ok(m), Ok(d)) = (y.parse::<u32>(), m.parse::<u32>(), d.parse::<u32>()) else {
        return false;
    };
    let leap = (y % 4 == 0 && y % 100 != 0) || y % 400 == 0;
    let days = match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    (1..=days).contains(&d)
}

/// `YYYY/M/D`.
fn slash_date(text: &str) -> bool {
    let mut parts = text.split('/');
    let (Some(y), Some(m), Some(d), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return false;
    };
    y.len() == 4
        && (1..=2).contains(&m.len())
        && (1..=2).contains(&d.len())
        && [y, m, d]
            .iter()
            .all(|p| p.bytes().all(|c| c.is_ascii_digit()))
        && valid_calendar_date(&format!("{y}-{m}-{d}"))
}

/// `8-4-4-4-12` hexadecimal digits.
fn is_uuid(text: &str) -> bool {
    let groups: Vec<&str> = text.split('-').collect();
    groups.len() == 5
        && groups
            .iter()
            .zip([8, 4, 4, 4, 12])
            .all(|(g, n)| g.len() == n && g.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// `namespace.name`: a dot with text on both sides.
fn has_namespace(tag: &str) -> bool {
    tag.split_once('.')
        .is_some_and(|(ns, name)| !ns.is_empty() && !name.is_empty())
}

/// `related`: a list of mappings with an `id` (a UUID) and a `type` of the enumeration.
fn related(ctx: &Ctx, kind: Document, top: &Top, shape: &Shape, sink: &mut Sink) {
    let Shape::Seq(node) = shape else {
        if !matches!(shape, Shape::Missing | Shape::Alias(_))
            && !matches!(shape, Shape::Scalar(s) if s.ty == Type::Null)
        {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(shape, top),
                format!("`related` must be a list, not {}", what(shape)),
            );
        }
        return;
    };
    for item in model::items(node) {
        let Shape::Map(map) = item else {
            if !matches!(item, Shape::Alias(_)) {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    at(&item, top),
                    "`related` is a list of mappings with an `id` and a `type`".to_owned(),
                );
            }
            continue;
        };
        // A merge key (`<<: *base`) may bring either, from an alias no check looks through.
        let (mut has_id, mut has_type) = (false, false);
        for entry in model::entries(&map) {
            let Some((name, key_span)) = key_of(&entry) else {
                continue;
            };
            let value = Shape::of(entry.value());
            has_id |= name == "<<" || (name == "id" && value.is_set());
            has_type |= name == "<<" || (name == "type" && value.is_set());
            let inner = Top {
                name: format!("related[].{name}"),
                span: key_span,
                entry,
            };
            match name.as_str() {
                "id" => {
                    if let Some(s) = string(&inner, &value, sink)
                        && !is_uuid(&s.text)
                    {
                        sink.error(
                            codes::SIGMA_ATTRIBUTE_TYPE,
                            s.span,
                            format!("a related `id` must be a UUID, not `{}`", s.text),
                        );
                    }
                }
                "type" => {
                    if let Some(s) = string(&inner, &value, sink)
                        && ctx
                            .spec
                            .allowed_value(kind, "related[].type", &s.text)
                            .is_none()
                    {
                        sink.error(
                            codes::SIGMA_ATTRIBUTE_TYPE,
                            s.span,
                            format!(
                                "a related `type` is derived, obsolete, merged, renamed or similar, not `{}`",
                                s.text
                            ),
                        );
                    }
                }
                _ => {}
            }
        }
        for (key, has) in [("id", has_id), ("type", has_type)] {
            if !has {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    model::span(map.text_range()),
                    format!("a `related` entry has an `id` and a `type`: this one has no `{key}`"),
                );
            }
        }
    }
}

/// `logsource` is a mapping of strings, and names a `category`, a `product` or a `service`.
fn logsource_type(top: &Top, shape: &Shape, sink: &mut Sink) {
    match shape {
        Shape::Map(map) => {
            // A merge key (`<<: *base`) may bring a name, from an alias no check looks through.
            let mut named = false;
            for entry in model::entries(map) {
                let Some((name, key_span)) = key_of(&entry) else {
                    continue;
                };
                named |= name == "<<";
                if matches!(
                    name.as_str(),
                    "category" | "product" | "service" | "definition"
                ) {
                    let value = Shape::of(entry.value());
                    named |= name != "definition" && value.is_set();
                    let inner = Top {
                        name: format!("logsource.{name}"),
                        span: key_span,
                        entry,
                    };
                    let _ = string(&inner, &value, sink);
                }
            }
            if !named {
                sink.error(
                    codes::SIGMA_MISSING_ATTRIBUTE,
                    top.span,
                    "`logsource` has none of `category`, `product` and `service`: it names no log source"
                        .to_owned(),
                );
            }
        }
        Shape::Alias(_) => {}
        other => sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            at(other, top),
            format!("`logsource` must be a mapping, not {}", what(other)),
        ),
    }
}

// ---------------------------------------------------------------------------------------------
// Correlation rules
// ---------------------------------------------------------------------------------------------

/// The comparison keys of a correlation condition.
const COMPARISONS: [&str; 6] = ["gt", "gte", "lt", "lte", "eq", "neq"];

/// The correlation types pySigma reads beyond the specification's.
const EXTRA_TYPES: [&str; 1] = ["value_median"];

/// The `correlation` map.
#[expect(
    clippy::too_many_lines,
    reason = "one attribute per block, in the spec's order"
)]
fn correlation(ctx: &Ctx, top: &Top, sink: &mut Sink) {
    let shape = top.shape();
    let map = match &shape {
        Shape::Map(map) => map,
        Shape::Alias(_) => return,
        other => {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(other, top),
                format!("`correlation` must be a mapping, not {}", what(other)),
            );
            return;
        }
    };
    let entries: Vec<Top> = model::entries(map)
        .into_iter()
        .filter_map(|entry| {
            let (name, span) = key_of(&entry)?;
            Some(Top { name, span, entry })
        })
        .collect();
    let missing = |sink: &mut Sink, severity: Severity, what: &str| {
        let message = format!("the correlation rule has no `correlation.{what}`");
        let finding = sink.add(codes::SIGMA_MISSING_ATTRIBUTE, severity, top.span, message);
        let _ = finding;
    };
    // The type, and what it needs.
    let kind_name = find(&entries, "type").and_then(|t| match t.shape() {
        Shape::Scalar(s) if s.ty == Type::Str => {
            let known = ctx.spec.correlation_type(&s.text).is_some()
                || EXTRA_TYPES.contains(&s.text.as_str());
            if !known {
                let allowed: Vec<&str> = ctx
                    .spec
                    .correlation_types()
                    .iter()
                    .map(|c| c.name.as_str())
                    .collect();
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    s.span,
                    format!(
                        "the correlation `type` `{}` is not one of {}",
                        s.text,
                        allowed.join(", ")
                    ),
                );
            }
            Some(s.text)
        }
        Shape::Alias(_) => None,
        other => {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(&other, t),
                format!(
                    "the correlation `type` must be a string, not {}",
                    what(&other)
                ),
            );
            None
        }
    });
    if find(&entries, "type").is_none() {
        missing(sink, Severity::Error, "type");
    }
    let needs = kind_name.as_deref().map(|name| {
        ctx.spec.correlation_type(name).map_or_else(
            // `value_median` reads as the other `value_*` types do.
            || (true, name.starts_with("value_")),
            |c| {
                (
                    c.requires.iter().any(|r| r == "condition"),
                    c.condition_field,
                )
            },
        )
    });
    // `rules`.
    match find(&entries, "rules") {
        Some(rules) => {
            let _ = strings(rules, &rules.shape(), true, sink);
        }
        None => missing(sink, Severity::Error, "rules"),
    }
    // `timespan`.
    match find(&entries, "timespan") {
        Some(t) => timespan(t, sink),
        None => missing(sink, Severity::Error, "timespan"),
    }
    // `group-by`: the specification requires it, pySigma loads without.
    match find(&entries, "group-by") {
        Some(g) => {
            let _ = strings(g, &g.shape(), true, sink);
        }
        None => missing(sink, Severity::Warning, "group-by"),
    }
    if let Some(a) = find(&entries, "aliases") {
        aliases(a, sink);
    }
    if let Some(g) = find(&entries, "generate") {
        boolean(g, &g.shape(), sink);
    }
    // `condition`.
    match find(&entries, "condition") {
        Some(c) => condition(c, needs.is_some_and(|(_, field)| field), sink),
        None => {
            if needs.is_some_and(|(condition, _)| condition) {
                missing(sink, Severity::Error, "condition");
            }
        }
    }
}

/// `timespan`: a number above zero and a unit (`s`, `m`, `h`, `d`, `w`, `M`, `y`).
fn timespan(top: &Top, sink: &mut Sink) {
    let shape = top.shape();
    match &shape {
        // The parser types a plain one; a quoted or `!!str` one is the same text to pySigma.
        Shape::Scalar(s)
            if s.ty == Type::Duration
                || (s.ty == Type::Str && resolve::is_duration(&s.text)) =>
        {
            let digits = s.text.trim_end_matches(|c: char| !c.is_ascii_digit());
            if digits.parse::<u64>().is_ok_and(|n| n > 0) {
                return;
            }
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                s.span,
                format!("the correlation `timespan` is above zero: `{}`", s.text),
            );
        }
        Shape::Alias(_) => {}
        other => sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            at(other, top),
            "the correlation `timespan` is a number and a unit, such as `15m` (s, m, h, d, w, M or y)"
                .to_owned(),
        ),
    }
}

/// `aliases`: a mapping of alias names to mappings of rule names to field names.
fn aliases(top: &Top, sink: &mut Sink) {
    let shape = top.shape();
    let Shape::Map(map) = &shape else {
        if !matches!(shape, Shape::Alias(_)) {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(&shape, top),
                format!("`aliases` must be a mapping, not {}", what(&shape)),
            );
        }
        return;
    };
    for entry in model::entries(map) {
        let value = Shape::of(entry.value());
        if !matches!(value, Shape::Map(_) | Shape::Alias(_)) {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                value
                    .span()
                    .or_else(|| key_of(&entry).map(|(_, s)| s))
                    .unwrap_or(top.span),
                "an alias maps rule names to field names".to_owned(),
            );
        }
    }
}

/// The condition of a correlation: one comparison with a number, the `field` its type counts
/// and a `percentile`.
fn condition(top: &Top, needs_field: bool, sink: &mut Sink) {
    let shape = top.shape();
    let Shape::Map(map) = &shape else {
        if !matches!(shape, Shape::Alias(_)) {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(&shape, top),
                format!(
                    "the correlation `condition` is a mapping of one comparison, such as `gte: 10`, not {}",
                    what(&shape)
                ),
            );
        }
        return;
    };
    let mut comparisons = 0;
    let mut has_field = false;
    for entry in model::entries(map) {
        let Some((name, key_span)) = key_of(&entry) else {
            continue;
        };
        let value = Shape::of(entry.value());
        let inner = Top {
            name: name.clone(),
            span: key_span,
            entry,
        };
        match name.as_str() {
            n if COMPARISONS.contains(&n) => {
                comparisons += 1;
                match &value {
                    Shape::Scalar(s) if s.is_not_finite() => sink.error(
                        codes::SIGMA_ATTRIBUTE_TYPE,
                        s.span,
                        format!("`{n}` compares with a finite number, not `{}`", s.text),
                    ),
                    Shape::Scalar(s) if s.ty.is_number() => {}
                    Shape::Alias(_) => {}
                    other => sink.error(
                        codes::SIGMA_ATTRIBUTE_TYPE,
                        at(other, &inner),
                        format!("`{n}` compares with a number, not {}", what(other)),
                    ),
                }
            }
            "field" => {
                has_field = true;
                let _ = strings(&inner, &value, true, sink);
            }
            "percentile" => match &value {
                Shape::Scalar(s) if s.ty == Type::Int => {}
                Shape::Alias(_) => {}
                other => sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    at(other, &inner),
                    format!("`percentile` is an integer, not {}", what(other)),
                ),
            },
            other => sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                key_span,
                format!(
                    "`{other}` is not a key of a correlation condition (gt, gte, lt, lte, eq, neq, field, percentile)"
                ),
            ),
        }
    }
    if comparisons != 1 {
        sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            top.span,
            format!(
                "the correlation `condition` has exactly one comparison (gt, gte, lt, lte, eq or neq), not {comparisons}"
            ),
        );
    }
    if needs_field && !has_field {
        sink.error(
            codes::SIGMA_MISSING_ATTRIBUTE,
            top.span,
            "the correlation `condition` has no `field`, which its type counts".to_owned(),
        );
    }
}

// ---------------------------------------------------------------------------------------------
// Filters
// ---------------------------------------------------------------------------------------------

/// The `filter` map's own keys: `rules` and `condition` (the rest are search identifiers).
pub(crate) fn filter(top: &Top, sink: &mut Sink) {
    let shape = top.shape();
    let Shape::Map(map) = &shape else {
        if !matches!(shape, Shape::Alias(_)) {
            sink.error(
                codes::SIGMA_ATTRIBUTE_TYPE,
                at(&shape, top),
                format!("`filter` must be a mapping, not {}", what(&shape)),
            );
        }
        return;
    };
    match model::get(map, "rules") {
        None => sink.error(
            codes::SIGMA_MISSING_ATTRIBUTE,
            top.span,
            "the filter has no `filter.rules`".to_owned(),
        ),
        Some(entry) => {
            let (name, span) = key_of(&entry).unwrap_or_else(|| (String::new(), top.span));
            let rules = Top { name, span, entry };
            let _ = strings(&rules, &rules.shape(), true, sink);
        }
    }
    if model::get(map, "condition").is_none() {
        sink.error(
            codes::SIGMA_MISSING_ATTRIBUTE,
            top.span,
            "the filter has no `filter.condition`".to_owned(),
        );
    }
}

/// Whether a key of a `detection` or `filter` mapping is not a search identifier.
pub(crate) fn is_reserved(kind: Document, name: &str) -> bool {
    match kind {
        Document::Detection => matches!(name, "condition" | "timeframe"),
        Document::Filter => matches!(name, "condition" | "rules"),
        Document::Correlation => false,
    }
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, findings};
    use opentide_core::codes;

    /// The findings of `source`: each its code, message and the text it is at.
    fn found(source: &str) -> Vec<(&'static str, String, &str)> {
        findings(source, Dialect::Standard)
            .into_iter()
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.code, f.message, at)
            })
            .collect()
    }

    const RULE: &str = "title: t\nlogsource:\n  category: process_creation\ndetection:\n  selection:\n    a: b\n  condition: selection\n";

    /// The findings of `code` in `source`, each its message and the text it is at.
    fn coded<'s>(source: &'s str, code: &str) -> Vec<(String, &'s str)> {
        found(source)
            .into_iter()
            .filter(|(c, _, _)| *c == code)
            .map(|(_, message, at)| (message, at))
            .collect()
    }

    /// The type findings of the rule with `extra` as its last line.
    fn typed(extra: &str) -> Vec<(String, String)> {
        let source = format!("{RULE}{extra}\n");
        coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
            .into_iter()
            .map(|(m, at)| (m, at.to_owned()))
            .collect()
    }

    fn one(message: &str, at: &str) -> Vec<(String, String)> {
        vec![(message.to_owned(), at.to_owned())]
    }

    #[test]
    fn a_related_item_is_a_mapping_and_an_alias_is_not_judged() {
        let item = "`related` is a list of mappings with an `id` and a `type`";
        assert_eq!(typed("related:\n  - x"), one(item, "x"));
        assert_eq!(
            typed(
                "related:\n  - &r {id: 929a690e-bef0-4204-a928-ef5e620d6fcc, type: derived}\n  - *r"
            ),
            []
        );
    }

    #[test]
    fn a_filter_is_a_mapping_and_an_alias_is_not_judged() {
        let source = "title: f\nlogsource:\n  product: windows\nfilter: x\n";
        let found = coded(source, codes::SIGMA_ATTRIBUTE_TYPE);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0].0.starts_with("`filter` must be a mapping, not "),
            "{found:?}"
        );
        assert_eq!(found[0].1, "x");
        let aliased = "title: f\nlogsource: &l\n  product: windows\nfilter: *l\n";
        assert_eq!(coded(aliased, codes::SIGMA_ATTRIBUTE_TYPE), []);
    }

    #[test]
    fn a_string_attribute_names_what_it_got_at_the_value() {
        assert_eq!(
            typed("author: [a]"),
            one("`author` must be a string, not a list", "[a]")
        );
        assert_eq!(
            typed("author: {a: b}"),
            one("`author` must be a string, not a mapping", "{a: b}")
        );
        assert_eq!(
            typed("license: 1.5"),
            one("`license` must be a string, not a number", "1.5")
        );
        assert_eq!(
            typed("license: 2023-01-01"),
            one("`license` must be a string, not a date", "2023-01-01")
        );
        assert_eq!(
            typed("license: yes"),
            one("`license` must be a string, not a boolean", "yes")
        );
        // Null is an unset attribute, and an alias has no known type.
        assert_eq!(typed("author: null"), []);
        assert_eq!(typed("author: ~"), []);
        assert_eq!(typed("author: *x"), []);
        assert_eq!(typed("author: a"), []);
    }

    #[test]
    fn an_empty_title_is_reported_at_its_key() {
        for title in ["title: ~", "title:", "title: null"] {
            let source = format!(
                "{title}\nlogsource:\n  product: windows\ndetection:\n  s:\n    a: b\n  condition: s\n"
            );
            assert_eq!(
                coded(&source, codes::SIGMA_ATTRIBUTE_TYPE),
                [("`title` must be a string, not empty".to_owned(), "title")],
                "{title}"
            );
        }
    }

    #[test]
    fn a_list_attribute_takes_a_list_or_null() {
        assert_eq!(
            typed("references: 5"),
            one(
                "`references` must be a list of strings, not an integer",
                "5"
            )
        );
        assert_eq!(
            typed("references: [1]"),
            one("`references` is a list of strings, not of an integer", "1")
        );
        assert_eq!(typed("references: null"), []);
        assert_eq!(typed("references: [a]"), []);
    }

    #[test]
    fn a_date_is_a_calendar_date() {
        assert_eq!(
            typed("date: 5"),
            one("`date` must be a date, YYYY-MM-DD, not an integer", "5")
        );
        assert_eq!(typed("date: null"), []);
        // A string must be YYYY-MM-DD, each part as long as it is, the day one that exists.
        for text in [
            "2023-01-1",
            "2023-02-30",
            "2023-1-031",
            "2023x01-31",
            "2023-01x31",
        ] {
            assert_eq!(
                typed(&format!("date: '{text}'")),
                one(
                    &format!("`date` must be a date, YYYY-MM-DD, not `{text}`"),
                    &format!("'{text}'")
                ),
                "{text}"
            );
        }
        assert_eq!(typed("date: '2023-01-31'"), []);
        assert_eq!(
            typed("date: '2023/1/31'"),
            one(
                "`date` is `2023/1/31`: the specification's form is YYYY-MM-DD",
                "'2023/1/31'"
            )
        );
        // YAML's own date.
        assert_eq!(typed("date: 2024-02-29"), []);
        assert_eq!(typed("date: 2000-02-29"), []);
        for text in ["1900-02-29", "2023-02-29"] {
            assert_eq!(
                typed(&format!("date: {text}")),
                one(&format!("`date` is not a calendar date: `{text}`"), text),
                "{text}"
            );
        }
    }

    #[test]
    fn a_leap_year_is_one_of_four_but_not_of_a_hundred_unless_of_four_hundred() {
        for (date, valid) in [
            ("2024-02-29", true),
            ("2023-02-29", false),
            ("2023-02-28", true),
            ("1900-02-29", false),
            ("2000-02-29", true),
            ("2023-04-30", true),
            ("2023-04-31", false),
            ("2023-06-30", true),
            ("2023-06-31", false),
            ("2023-09-30", true),
            ("2023-09-31", false),
            ("2023-11-30", true),
            ("2023-11-31", false),
            ("2023-13-01", false),
            ("2023-01-00", false),
        ] {
            assert_eq!(super::valid_calendar_date(date), valid, "{date}");
        }
    }

    #[test]
    fn related_is_a_list() {
        assert_eq!(
            typed("related: 5"),
            one("`related` must be a list, not an integer", "5")
        );
        assert_eq!(typed("related: null"), []);
    }

    #[test]
    fn a_missing_attribute_names_the_kind_of_document() {
        for (source, message) in [
            (
                "title: c\n",
                "the rule has no `logsource`, which the specification requires",
            ),
            (
                "title: f\nfilter:\n  rules: [a]\n  condition: x\n",
                "the filter has no `logsource`, which the specification requires",
            ),
            (
                "correlation:\n  type: event_count\n  rules: [r]\n  timespan: 5m\n  group-by: [a]\n  condition:\n    gte: 1\n",
                "the correlation rule has no `title`, which the specification requires",
            ),
        ] {
            let missing = coded(source, codes::SIGMA_MISSING_ATTRIBUTE);
            assert_eq!(
                missing.first().map(|(m, _)| m.as_str()),
                Some(message),
                "{source:?}"
            );
        }
    }

    const CORRELATION: &str = "title: c\ncorrelation:\n  type: event_count\n  rules: [r]\n  timespan: 5m\n  group-by: [a]\n";

    #[test]
    fn a_correlation_condition_is_one_comparison_with_a_number() {
        let typed = |condition: &str| {
            let source = format!("{CORRELATION}  condition:{condition}\n");
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
                .into_iter()
                .map(|(m, at)| (m, at.to_owned()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            typed("\n    gte: x"),
            one("`gte` compares with a number, not a string", "x")
        );
        assert_eq!(
            typed(" 5"),
            one(
                "the correlation `condition` is a mapping of one comparison, such as `gte: 10`, not an integer",
                "5"
            )
        );
        assert_eq!(typed("\n    gte: 1"), []);
    }

    #[test]
    fn generate_is_a_boolean() {
        let typed = |value: &str| {
            let source = format!("{CORRELATION}  condition:\n    gte: 1\n  generate: {value}\n");
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
                .into_iter()
                .map(|(m, at)| (m, at.to_owned()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            typed("5"),
            one("`generate` must be true or false, not an integer", "5")
        );
        assert_eq!(
            typed("x"),
            one("`generate` must be true or false, not a string", "x")
        );
        assert_eq!(typed("true"), []);
        assert_eq!(typed("off"), []);
        assert_eq!(typed("null"), []);
    }

    #[test]
    fn a_title_of_256_characters_is_the_longest() {
        assert_eq!(typed(&format!("title: {}", "é".repeat(256))), []);
        let long = "é".repeat(257);
        let source = format!("{RULE}title: {long}\n");
        assert_eq!(
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE),
            [(
                "`title` is longer than 256 characters".to_owned(),
                long.as_str()
            )]
        );
    }

    #[test]
    fn a_description_of_65535_characters_is_the_longest() {
        assert_eq!(typed(&format!("description: {}", "é".repeat(65_535))), []);
        let long = "é".repeat(65_536);
        let source = format!("{RULE}description: {long}\n");
        assert_eq!(
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE),
            [(
                "`description` is longer than 65535 characters".to_owned(),
                long.as_str()
            )]
        );
    }

    #[test]
    fn an_id_is_a_uuid() {
        assert_eq!(
            typed("id: 929a690e-bef0-4204-a928-ef5e620d6fcz"),
            one(
                "`id` must be a UUID, not `929a690e-bef0-4204-a928-ef5e620d6fcz`",
                "929a690e-bef0-4204-a928-ef5e620d6fcz"
            )
        );
        assert_eq!(typed("id: 929a690e-bef0-4204-a928-ef5e620d6fc0"), []);
    }

    #[test]
    fn a_uuid_is_five_hexadecimal_groups_of_8_4_4_4_12() {
        assert!(super::is_uuid("929a690e-bef0-4204-a928-ef5e620d6fc0"));
        assert!(super::is_uuid("929A690E-BEF0-4204-A928-EF5E620D6FC0"));
        // A group of the right length that is not hexadecimal.
        assert!(!super::is_uuid("929a690g-bef0-4204-a928-ef5e620d6fc0"));
        // A group too long or too short, and a sixth group.
        assert!(!super::is_uuid("929a690e0-bef0-4204-a928-ef5e620d6fc0"));
        assert!(!super::is_uuid("929a690e-bef0-4204-a928-ef5e620d6fc"));
        assert!(!super::is_uuid("929a690e-bef0-4204-a928-ef5e620d6fc0-00"));
        assert!(!super::is_uuid("929a690e-bef0-4204-a928"));
    }

    #[test]
    fn a_tag_has_text_on_both_sides_of_a_dot() {
        assert!(super::has_namespace("attack.t1059"));
        assert!(super::has_namespace("a.b.c"));
        assert!(!super::has_namespace(".t1059"));
        assert!(!super::has_namespace("attack."));
        assert!(!super::has_namespace("ransomware"));
        assert_eq!(typed("tags: [attack.t1059, cve.2021-1]"), []);
        assert_eq!(
            typed("tags: [attack.t1059, ransomware]"),
            one(
                "the tag `ransomware` has no namespace (`namespace.name`)",
                "ransomware"
            )
        );
    }

    #[test]
    fn a_slash_date_is_four_digits_and_one_or_two_and_one_or_two() {
        assert!(super::slash_date("2023/1/31"));
        assert!(super::slash_date("2023/01/31"));
        // Each part that fails alone, the others and the calendar date holding.
        for text in [
            "202/1/31",
            "20230/1/31",
            "2023/001/31",
            "2023/1/031",
            "2023/+1/31",
            "2023/2/30",
            "2023/1/31/1",
            "2023/1",
        ] {
            assert!(!super::slash_date(text), "{text}");
        }
    }

    #[test]
    fn a_related_type_is_one_of_the_enumeration() {
        let related = |entry: &str| {
            typed(&format!(
                "related:\n  - id: 929a690e-bef0-4204-a928-ef5e620d6fc0\n    {entry}"
            ))
        };
        assert_eq!(related("type: derived"), []);
        assert_eq!(
            related("type: cousin"),
            one(
                "a related `type` is derived, obsolete, merged, renamed or similar, not `cousin`",
                "cousin"
            )
        );
        assert_eq!(
            related("type: [derived]"),
            one("`related[].type` must be a string, not a list", "[derived]")
        );
    }

    #[test]
    fn logsource_is_a_mapping_of_strings() {
        let typed = |logsource: &str| {
            let source = format!(
                "title: t\nlogsource:{logsource}\ndetection:\n  s:\n    a: b\n  condition: s\n"
            );
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
                .into_iter()
                .map(|(m, at)| (m, at.to_owned()))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            typed(" 5"),
            one("`logsource` must be a mapping, not an integer", "5")
        );
        assert_eq!(
            typed("\n  product: [windows]"),
            one(
                "`logsource.product` must be a string, not a list",
                "[windows]"
            )
        );
        assert_eq!(typed("\n  product: windows"), []);
    }

    #[test]
    fn a_list_attribute_is_never_one_string() {
        assert_eq!(
            typed("references: a"),
            one("`references` must be a list of strings, not a string", "a")
        );
    }

    #[test]
    fn a_top_level_generate_is_a_boolean() {
        let source = format!("{CORRELATION}  condition:\n    gte: 1\ngenerate: 5\n");
        assert_eq!(
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE),
            [(
                "`generate` must be true or false, not an integer".to_owned(),
                "5"
            )]
        );
    }

    /// The type findings of the correlation `CORRELATION` with `rest` in its mapping.
    fn correlated(kind: &str, rest: &str) -> Vec<(&'static str, String, String)> {
        let source = CORRELATION.replace("event_count", kind) + rest;
        found(&source)
            .into_iter()
            .filter(|(c, _, _)| {
                [codes::SIGMA_ATTRIBUTE_TYPE, codes::SIGMA_MISSING_ATTRIBUTE].contains(c)
            })
            .map(|(c, m, at)| (c, m, at.to_owned()))
            .collect()
    }

    #[test]
    fn aliases_map_names_to_mappings() {
        let aliases = |text: &str| {
            let source = format!("{CORRELATION}  condition:\n    gte: 1\n  aliases: {text}\n");
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
                .into_iter()
                .map(|(m, at)| (m, at.to_owned()))
                .collect::<Vec<_>>()
        };
        assert_eq!(aliases("{user: {r: User}}"), []);
        assert_eq!(
            aliases("5"),
            one("`aliases` must be a mapping, not an integer", "5")
        );
        assert_eq!(
            aliases("{user: {r: User}, ip: x}"),
            one("an alias maps rule names to field names", "x")
        );
        // A YAML alias is not judged, for the mapping and for one of its values.
        assert_eq!(aliases("{user: &u {r: User}, ip: *u}"), []);
        let anchored = format!(
            "custom: &m {{user: {{r: User}}}}\n{CORRELATION}  condition:\n    gte: 1\n  aliases: *m\n"
        );
        assert_eq!(coded(&anchored, codes::SIGMA_ATTRIBUTE_TYPE), []);
    }

    #[test]
    fn a_timespan_is_a_number_above_zero_and_a_unit() {
        let timespan = |value: &str| {
            let source = CORRELATION.replace("5m", value) + "  condition:\n    gte: 1\n";
            coded(&source, codes::SIGMA_ATTRIBUTE_TYPE)
                .into_iter()
                .map(|(m, at)| (m, at.to_owned()))
                .collect::<Vec<_>>()
        };
        assert_eq!(timespan("1s"), []);
        assert_eq!(
            timespan("0m"),
            one("the correlation `timespan` is above zero: `0m`", "0m")
        );
        assert_eq!(
            timespan("x"),
            one(
                "the correlation `timespan` is a number and a unit, such as `15m` (s, m, h, d, w, M or y)",
                "x"
            )
        );
    }

    #[test]
    fn a_correlation_condition_counts_its_comparisons_alone() {
        // `field` and `percentile` are no comparison.
        assert_eq!(
            correlated(
                "value_count",
                "  condition:\n    gte: 1\n    field: a\n    percentile: 5\n"
            ),
            []
        );
        assert_eq!(
            correlated("event_count", "  condition:\n    gte: 1\n    lt: 5\n"),
            [(
                codes::SIGMA_ATTRIBUTE_TYPE,
                "the correlation `condition` has exactly one comparison (gt, gte, lt, lte, eq or neq), not 2".to_owned(),
                "condition".to_owned()
            )]
        );
        assert_eq!(
            correlated(
                "event_count",
                "  condition:\n    gte: 1\n    percentile: x\n"
            ),
            [(
                codes::SIGMA_ATTRIBUTE_TYPE,
                "`percentile` is an integer, not a string".to_owned(),
                "x".to_owned()
            )]
        );
    }

    #[test]
    fn a_value_count_condition_needs_its_field() {
        assert_eq!(
            correlated("value_count", "  condition:\n    gte: 1\n"),
            [(
                codes::SIGMA_MISSING_ATTRIBUTE,
                "the correlation `condition` has no `field`, which its type counts".to_owned(),
                "condition".to_owned()
            )]
        );
        assert_eq!(correlated("event_count", "  condition:\n    gte: 1\n"), []);
    }
}
