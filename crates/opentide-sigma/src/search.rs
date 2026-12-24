//! The search identifiers of `detection` and `filter` (sigma-1.0, "Search identifiers and field
//! keys", "Value modifiers"): the shape of each identifier's value, each field key's modifiers
//! against the values they apply to, the regular expressions and networks, and the field names
//! against the log source's fields.
//!
//! The field entries are the ones the walk kept; the checks read each entry's key and the shape of
//! its value, never the tree below.
//!
//! Verus: out of scope (rule 5): the modifier combinations of sigma-1.0; `network` is `std::net`'s parse and a mask (rule 4); the wildcard reading is `wildcard`'s, proved

use crate::ast;
use crate::attributes::{Ctx, Top, find, is_reserved, what};
use crate::catalog::Document;
use crate::check::Sink;
use crate::logsource::{Logsource, Refused};
use crate::model::{self, FieldKey, Scalar, Shape, Type, key_of};
use crate::wildcard::has_wildcard;
use crate::{Dialect, SyntaxNode};
use foldhash::HashMap;
use opentide_core::{ByteSpan, Severity, codes};
use std::net::{IpAddr, Ipv6Addr};

/// A search identifier of a document: its name, where it is defined, and its entry.
pub(crate) struct Id {
    pub(crate) name: String,
    pub(crate) span: ByteSpan,
    pub(crate) entry: ast::MappingEntry,
}

/// The mapping of the search section (`detection` or `filter`) of a document, and its top-level
/// key.
pub(crate) fn section_of(kind: Document, top: &[Top]) -> Option<(&Top, SyntaxNode)> {
    let name = match kind {
        Document::Detection => "detection",
        Document::Filter => "filter",
        Document::Correlation => return None,
    };
    let section = find(top, name)?;
    match section.shape() {
        Shape::Map(map) => Some((section, map)),
        _ => None,
    }
}

/// The search identifiers of the section's mapping: every key but the ones Sigma reads itself.
pub(crate) fn identifiers(kind: Document, map: &SyntaxNode) -> Vec<Id> {
    model::entries(map)
        .into_iter()
        .filter_map(|entry| {
            let (name, span) = key_of(&entry)?;
            (!is_reserved(kind, &name)).then_some(Id { name, span, entry })
        })
        .collect()
}

/// The checks of the search section: its shape, its identifiers, the field keys the walk kept.
pub(crate) fn section(
    ctx: &Ctx,
    kind: Document,
    top: &[Top],
    ls: &Logsource,
    doc: &model::Doc,
    sink: &mut Sink,
) {
    let name = if kind == Document::Filter {
        "filter"
    } else {
        "detection"
    };
    match find(top, name).map(|t| (t, t.shape())) {
        Some((t, shape)) if !matches!(shape, Shape::Map(_) | Shape::Alias(_)) => {
            if kind == Document::Detection {
                sink.error(
                    codes::SIGMA_ATTRIBUTE_TYPE,
                    shape.span().unwrap_or(t.span),
                    format!("`detection` must be a mapping, not {}", what(&shape)),
                );
            }
        }
        Some((t, Shape::Map(map))) if kind == Document::Detection => {
            let ids = identifiers(kind, &map);
            if model::get(&map, "condition").is_none() {
                sink.error(
                    codes::SIGMA_MISSING_ATTRIBUTE,
                    t.span,
                    "the rule has no `detection.condition`".to_owned(),
                );
            }
            if ids.is_empty() {
                sink.error(
                    codes::SIGMA_MISSING_ATTRIBUTE,
                    t.span,
                    "`detection` has no search identifier".to_owned(),
                );
            }
        }
        _ => {}
    }
    if let Some((_, map)) = section_of(kind, top) {
        for id in identifiers(kind, &map) {
            identifier(&id, sink);
        }
    }
    for entry in &doc.fields {
        field(ctx, ls, entry, sink);
    }
}

/// The shape of a search identifier's value: a mapping (an AND of its entries), a list of
/// mappings (an OR), or a list of scalars (keywords); a lone scalar is a keyword list of one.
fn identifier(id: &Id, sink: &mut Sink) {
    let code = codes::SIGMA_ATTRIBUTE_TYPE;
    let name = &id.name;
    match Shape::of(id.entry.value()) {
        Shape::Missing => sink.error(
            code,
            id.span,
            format!("the search identifier `{name}` has no value"),
        ),
        Shape::Scalar(s) if s.ty == Type::Null => {
            sink.error(
                code,
                id.span,
                format!("the search identifier `{name}` has no value"),
            );
        }
        Shape::Scalar(s) => {
            incomparable(&s, sink);
        }
        Shape::Alias(_) | Shape::Condition(_) => {}
        Shape::Map(map) => {
            if model::entries(&map).is_empty() {
                sink.error(
                    code,
                    id.span,
                    format!("the search identifier `{name}` is an empty mapping"),
                );
            }
        }
        Shape::Seq(seq) => {
            let items = model::items(&seq);
            if items.is_empty() {
                sink.error(
                    code,
                    id.span,
                    format!("the search identifier `{name}` is an empty list"),
                );
                return;
            }
            let maps = items.iter().filter(|i| matches!(i, Shape::Map(_))).count();
            let scalars = items
                .iter()
                .filter(|i| matches!(i, Shape::Scalar(_)))
                .count();
            for item in &items {
                match item {
                    Shape::Scalar(s) => incomparable(s, sink),
                    Shape::Seq(_) => sink.error(
                        code,
                        item.span().unwrap_or(id.span),
                        format!("the search identifier `{name}` holds a list in a list"),
                    ),
                    Shape::Map(m) if model::entries(m).is_empty() => sink.error(
                        code,
                        item.span().unwrap_or(id.span),
                        format!("the search identifier `{name}` holds an empty mapping"),
                    ),
                    _ => {}
                }
            }
            if maps > 0 && scalars > 0 {
                sink.error(
                    code,
                    id.span,
                    format!(
                        "the search identifier `{name}` mixes mappings and plain values in one list"
                    ),
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Field keys
// ---------------------------------------------------------------------------------------------

/// A value a field key applies to.
enum Val {
    Scalar(Scalar),
    /// An alias: its type is unknown and no check looks through it.
    Alias,
}

/// Whether a value is one Sigma has no type for, under any modifier: a number past what a float
/// holds, an infinity, not a number, binary data. A date is one too, which some modifiers refuse in
/// their own words ([`refuses_dates`]).
fn is_incomparable(value: &Scalar) -> bool {
    value.ty == Type::Binary || value.is_not_finite()
}

/// Reports a value Sigma has no type for, or a date.
fn incomparable(value: &Scalar, sink: &mut Sink) {
    if value.ty != Type::Timestamp && !is_incomparable(value) {
        return;
    }
    let text = model::one_line(value.text.trim());
    let fix = if value.tagged {
        "remove the tag"
    } else {
        "quote it"
    };
    let message = match value.ty {
        Type::Timestamp => format!(
            "`{text}` is a date to YAML, and Sigma compares no date: {fix} to match the text"
        ),
        Type::Binary => {
            "`!!binary` data is not a value Sigma compares: write the text itself, without the tag"
                .to_owned()
        }
        // Hundreds of digits: the number is not worth repeating.
        _ if text.len() > 40 => {
            format!(
                "a number this large is not a value Sigma compares: keep it within 1.8e308 of zero, or {fix} to match the text"
            )
        }
        _ => format!(
            "`{text}` is not a value Sigma compares: write a finite number, or {fix} to match the text"
        ),
    };
    sink.error(codes::SIGMA_ATTRIBUTE_TYPE, value.span, message);
}

/// Whether a chain of modifiers reports a date itself: `exists` and a number's modifier take
/// another type, HarfangLab's `version` has a warning for it, and `re` and `fieldref` take a string.
fn refuses_dates(mods: &[(&str, ByteSpan)]) -> bool {
    mods.iter()
        .any(|(m, _)| matches!(*m, "exists" | "version") || reads_number(m))
        || mods
            .iter()
            .find(|(m, _)| reads_text(m))
            .is_some_and(|(m, _)| !takes_text(m, Type::Timestamp))
}

/// The pySigma long names of the regular expression flags.
fn canonical(modifier: &str) -> &str {
    match modifier {
        "ignorecase" => "i",
        "multiline" => "m",
        "dotall" => "s",
        other => other,
    }
}

/// The values of a field entry: a scalar, or the scalars of a list. A mapping, or a list in a
/// list, is the error `sigma_attribute_type` (reported once) and has no values.
fn values(entry_key: ByteSpan, shape: &Shape, sink: &mut Sink) -> Vec<Val> {
    let bad = |sink: &mut Sink, span: ByteSpan, what: &str| {
        sink.error(
            codes::SIGMA_ATTRIBUTE_TYPE,
            span,
            format!("a field value is a plain value or a list of them, not {what}"),
        );
    };
    match shape {
        Shape::Missing => vec![Val::Scalar(Scalar {
            ty: Type::Null,
            text: String::new(),
            span: entry_key,
            tagged: false,
        })],
        Shape::Scalar(s) => vec![Val::Scalar(s.clone())],
        Shape::Alias(_) | Shape::Condition(_) => vec![Val::Alias],
        Shape::Map(m) => {
            bad(sink, shape.span().unwrap_or(entry_key), "a mapping");
            let _ = m;
            Vec::new()
        }
        Shape::Seq(seq) => {
            let mut out = Vec::new();
            for item in model::items(seq) {
                match item {
                    Shape::Scalar(s) => out.push(Val::Scalar(s)),
                    Shape::Alias(_) | Shape::Condition(_) => out.push(Val::Alias),
                    Shape::Missing => out.push(Val::Scalar(Scalar {
                        ty: Type::Null,
                        text: String::new(),
                        span: entry_key,
                        tagged: false,
                    })),
                    Shape::Map(_) => bad(sink, item.span().unwrap_or(entry_key), "a mapping"),
                    Shape::Seq(_) => {
                        bad(sink, item.span().unwrap_or(entry_key), "a list in a list");
                    }
                }
            }
            out
        }
    }
}

/// One field entry of a search identifier: its modifiers, its values, its name.
fn field(ctx: &Ctx, ls: &Logsource, entry: &ast::MappingEntry, sink: &mut Sink) {
    let Some(ast::EntryKey::FieldKey(key)) = entry.key() else {
        return;
    };
    let key = FieldKey::of(&key);
    let shape = Shape::of(entry.value());
    let vals = values(key.span, &shape, sink);
    // The modifiers, each as the specification names it.
    let mods: Vec<(&str, ByteSpan)> = key
        .modifiers
        .iter()
        .map(|(m, s)| (canonical(m), *s))
        .collect();
    let mut unknown = false;
    for ((written, _), (name, span)) in key.modifiers.iter().zip(&mods) {
        if ctx.spec.modifier(name).is_none() {
            // A dialect's own modifier (HarfangLab's `version`) is not the specification's.
            if ctx.dialect == Dialect::HarfangLab && ctx.catalog.accepts_modifier(name) {
                continue;
            }
            unknown = true;
            sink.suggest(
                codes::SIGMA_UNKNOWN_MODIFIER,
                Severity::Error,
                *span,
                format!("`{written}` is not a Sigma modifier"),
                ctx.spec.suggest_modifier(written).map(|m| m.name.as_str()),
            );
        } else if ctx.dialect == Dialect::HarfangLab && !ctx.catalog.accepts_modifier(name) {
            // A HarfangLab tenant refuses a rule with a modifier outside its list (#4196).
            sink.error(
                codes::SIGMA_MODIFIER_UNSUPPORTED,
                *span,
                format!(
                    "HarfangLab's Sigma engine does not accept the modifier `{written}`: the tenant refuses the rule"
                ),
            );
        }
    }
    for value in &vals {
        let Val::Scalar(s) = value else { continue };
        if s.ty == Type::Timestamp {
            // An unknown modifier's combinations are not checked.
            if unknown || !refuses_dates(&mods) {
                incomparable(s, sink);
            }
        } else if s.ty == Type::Float
            && ctx.dialect == Dialect::HarfangLab
            && comparison(&mods).is_some()
            && !mods.iter().any(|(m, _)| *m == "version")
            && s.is_not_finite()
        {
            // One finding each: HarfangLab's own code where its tenant refuses any decimal.
            comparison_decimal(&mods, s, sink);
        } else {
            incomparable(s, sink);
        }
    }
    if !unknown {
        combinations(ctx, &mods, &vals, sink);
    }
    unknown_field(ctx, ls, &key, sink);
}

/// The first comparison modifier of a chain.
fn comparison<'a>(mods: &[(&'a str, ByteSpan)]) -> Option<&'a str> {
    mods.iter()
        .map(|(m, _)| *m)
        .find(|m| matches!(*m, "gt" | "gte" | "lt" | "lte"))
}

/// A decimal compared with `gt`, `gte`, `lt` or `lte`: HarfangLab's tenant refuses it (#4220).
/// Whether it takes an integer the issue does not say, so an integer is left alone.
fn comparison_decimal(mods: &[(&str, ByteSpan)], value: &Scalar, sink: &mut Sink) {
    if let Some(name) = comparison(mods) {
        sink.error(
            codes::SIGMA_COMPARISON_DECIMAL,
            value.span,
            format!(
                "HarfangLab's tenant refuses a decimal with `{name}`: `{}`",
                value.shown()
            ),
        );
    }
}

/// A field name outside the log source's fields.
fn unknown_field(ctx: &Ctx, ls: &Logsource, key: &FieldKey, sink: &mut Sink) {
    let (Some((name, span)), Some(fields)) = (&key.name, ls.fields) else {
        return;
    };
    if fields.contains(name) {
        return;
    }
    // A Windows event log member: a field of a service or of `eventlog`, and refused elsewhere
    // (harfanglab-1.0 1.32, "Event data fields").
    let member = ctx.dialect == Dialect::HarfangLab && crate::logsource::is_event_log_member(name);
    if member && ls.event_log {
        return;
    }
    let severity = match ctx.dialect {
        Dialect::Standard => Severity::Hint,
        Dialect::HarfangLab => {
            let refused = member
                || match ls.refused {
                    Refused::Every => true,
                    Refused::Tried => ctx.catalog.harfanglab_tried(name),
                    Refused::Unknown => false,
                };
            if refused {
                Severity::Error
            } else {
                Severity::Warning
            }
        }
    };
    sink.suggest(
        codes::SIGMA_UNKNOWN_FIELD,
        severity,
        *span,
        format!("`{name}` is not a field of the {} log source", ls.name),
        fields.suggest(name).map(|f| f.name.as_str()),
    );
}

/// Where each modifier of a chain first and last stands. A short chain (nearly every one) is
/// scanned; a long one is indexed once, so a lookup is not a scan of the chain.
enum Positions<'a> {
    Short(&'a [(&'a str, ByteSpan)]),
    Long {
        first: HashMap<&'a str, usize>,
        last: HashMap<&'a str, usize>,
    },
}

impl<'a> Positions<'a> {
    /// Chains up to this long are scanned.
    const SHORT: usize = 16;

    fn of(mods: &'a [(&'a str, ByteSpan)]) -> Self {
        if mods.len() <= Self::SHORT {
            return Self::Short(mods);
        }
        let mut first: HashMap<&str, usize> = HashMap::default();
        let mut last: HashMap<&str, usize> = HashMap::default();
        for (i, (name, _)) in mods.iter().enumerate() {
            first.entry(*name).or_insert(i);
            last.insert(*name, i);
        }
        Self::Long { first, last }
    }

    fn first(&self, name: &str) -> Option<usize> {
        match self {
            Self::Short(mods) => mods.iter().position(|(m, _)| *m == name),
            Self::Long { first, .. } => first.get(name).copied(),
        }
    }

    fn last(&self, name: &str) -> Option<usize> {
        match self {
            Self::Short(mods) => mods.iter().rposition(|(m, _)| *m == name),
            Self::Long { last, .. } => last.get(name).copied(),
        }
    }
}

/// The modifiers of one key against each other and against its values.
#[expect(
    clippy::too_many_lines,
    reason = "one rule per combination, in the spec's order"
)]
fn combinations(ctx: &Ctx, mods: &[(&str, ByteSpan)], vals: &[Val], sink: &mut Sink) {
    let code = codes::SIGMA_MODIFIER_COMBINATION;
    // Where each modifier first and last stands, so that "before" and "after" are one lookup each
    // however long the chain is (a scan of the chain per modifier is quadratic).
    let positions = Positions::of(mods);
    let first = |name: &str| positions.first(name);
    let has = |name: &str| first(name).is_some();
    let any_of = |names: &[&str]| names.iter().any(|n| has(n));
    let scalars = || {
        vals.iter().filter_map(|v| match v {
            // `.inf` and the like have their finding already (`field`).
            Val::Scalar(s) if !is_incomparable(s) => Some(s),
            Val::Scalar(_) | Val::Alias => None,
        })
    };
    for (i, (name, span)) in mods.iter().enumerate() {
        // `re` and `cidr` start the chain.
        if i > 0 && matches!(*name, "re" | "cidr") {
            sink.error(code, *span, format!("`{name}` must be the first modifier"));
        }
        if let Some(modifier) = ctx.spec.modifier(name) {
            for required in &modifier.requires {
                if first(required).is_none_or(|at| at >= i) {
                    sink.error(
                        code,
                        *span,
                        format!("`{name}` is a flag of `{required}`, which has to come before it"),
                    );
                }
            }
            if !modifier.requires_any.is_empty()
                && !modifier
                    .requires_any
                    .iter()
                    .any(|r| positions.last(r).is_some_and(|at| at > i))
            {
                sink.warning(
                    code,
                    *span,
                    format!("`{name}` is followed by `base64` or `base64offset`: alone it encodes nothing a log holds"),
                );
            }
        }
    }
    // Two comparisons.
    let comparisons: Vec<&(&str, ByteSpan)> = mods
        .iter()
        .filter(|(m, _)| matches!(*m, "lt" | "lte" | "gt" | "gte"))
        .collect();
    if let Some((name, span)) = comparisons.get(1) {
        sink.error(
            code,
            *span,
            format!("`{name}` is a second comparison on one field"),
        );
    }
    // A base64 after a modifier that adds wildcards.
    let wildcards = ["contains", "startswith", "endswith"]
        .iter()
        .filter_map(|m| first(m))
        .min();
    if let Some(wild) = wildcards {
        for (name, span) in mods.iter().skip(wild + 1) {
            if matches!(*name, "base64" | "base64offset") {
                sink.error(
                    code,
                    *span,
                    format!(
                        "`{name}` after a modifier that adds wildcards matches nothing: put it first"
                    ),
                );
            }
        }
    }
    // `all` over one value.
    if let Some((_, span)) = mods.iter().find(|(m, _)| *m == "all")
        && vals.len() == 1
    {
        sink.warning(
            code,
            *span,
            "`all` joins two or more values: this field has one".to_owned(),
        );
    }
    // HarfangLab's `version` compares: `lt`, `lte`, `gt` or `gte` goes with it, and nothing else
    // does (#4303). A 6.3.25 tenant refuses `version` alone (#4196), so that is an error; the
    // other misuses were not recorded and stay warnings.
    let version = (ctx.dialect == Dialect::HarfangLab)
        .then(|| first("version"))
        .flatten();
    if let Some(at) = version {
        if comparisons.is_empty() {
            let message =
                "`version` compares versions: put `lt`, `lte`, `gt` or `gte` with it".to_owned();
            if mods.len() == 1 {
                sink.error(code, mods[at].1, message);
            } else {
                sink.warning(code, mods[at].1, message);
            }
        }
        for (name, span) in mods
            .iter()
            .filter(|(m, _)| !matches!(*m, "version" | "lt" | "lte" | "gt" | "gte"))
        {
            sink.warning(
                code,
                *span,
                format!("`{name}` beside `version`, which compares versions: only `lt`, `lte`, `gt` or `gte` goes with it"),
            );
        }
    }
    let compares_versions = version.is_some() && !comparisons.is_empty();
    // The values.
    // HarfangLab's `version` compares version strings (`3.2.1`), not numbers (#4201).
    let numeric = mods.iter().any(|(m, _)| reads_number(m)) && !has("version");
    // The modifier that reads its value as text; a chain's first is the one a finding names.
    let text = mods.iter().find(|(m, _)| reads_text(m));
    // Beside `exists` or a number's modifier no value suits both: one finding says so, not one a
    // value that asks for what the other refuses.
    if let Some((name, span)) = text
        && let Some((other, _)) = mods
            .iter()
            .find(|(m, _)| *m == "exists" || (numeric && reads_number(m)))
    {
        let takes = if *other == "exists" {
            "true or false"
        } else {
            "a number"
        };
        sink.error(
            code,
            *span,
            format!("`{name}` takes a string and `{other}` {takes}: keep one of them"),
        );
        return;
    }
    let text = text.map(|(m, _)| *m);
    for s in scalars() {
        if has("exists") && s.ty != Type::Bool {
            sink.error(
                code,
                s.span,
                format!("`exists` takes true or false, not {}", s.ty.name()),
            );
        }
        if numeric && !s.ty.is_number() {
            sink.error(
                code,
                s.span,
                format!(
                    "a comparison takes a number (unquoted), not {}",
                    s.ty.name()
                ),
            );
        }
        if compares_versions && !is_version(s) {
            let message = if s.ty == Type::Str {
                format!(
                    "`version` compares versions, digits separated by dots such as `'3.2.1'`: `{}` is not one",
                    s.shown()
                )
            } else {
                format!(
                    "`version` compares version strings, not {}: quote the version (YAML reads an unquoted `3.10` as `3.1`)",
                    s.ty.name()
                )
            };
            sink.warning(code, s.span, message);
        }
        // `3.2` beside `version` is a version, not a decimal.
        if ctx.dialect == Dialect::HarfangLab && s.ty == Type::Float && !has("version") {
            comparison_decimal(mods, s, sink);
        }
        if let Some(name) = text
            && !takes_text(name, s.ty)
        {
            sink.error(code, s.span, not_text(name, s.ty));
        }
        if any_of(&["base64", "base64offset"]) && s.ty == Type::Str && has_wildcard(&s.text) {
            sink.error(code, s.span, "a base64 value has no wildcard".to_owned());
        }
        if s.ty == Type::Str {
            if has("re") {
                regex(ctx.dialect, s, sink);
            }
            if has("cidr")
                && let Err(fault) = network(&s.text)
            {
                let text = s.shown();
                let message = match fault {
                    NotNetwork::Form => format!("`{text}` is not an IPv4 or IPv6 network"),
                    NotNetwork::Zone => format!(
                        "`{text}` has a zone (`%`), which names an interface of one host: a network has none"
                    ),
                    NotNetwork::HostBits(network) => format!(
                        "`{text}` is an address in a network, not a network: write `{network}`"
                    ),
                };
                sink.error(codes::SIGMA_INVALID_CIDR, s.span, message);
            }
        }
    }
}

/// Whether a modifier takes a number: a comparison, or a part of a date.
fn reads_number(modifier: &str) -> bool {
    matches!(
        modifier,
        "lt" | "lte" | "gt" | "gte" | "minute" | "hour" | "day" | "week" | "month" | "year"
    )
}

/// Whether a modifier takes a string (sigma-1.0, "Value modifiers"): pySigma refuses the rule on
/// any other value.
fn reads_text(modifier: &str) -> bool {
    matches!(
        modifier,
        "contains"
            | "startswith"
            | "endswith"
            | "windash"
            | "cased"
            | "expand"
            | "base64"
            | "base64offset"
            | "utf16"
            | "utf16le"
            | "utf16be"
            | "wide"
            | "cidr"
            | "re"
            | "fieldref"
    )
}

/// Whether a modifier that reads text takes a value of this type. A date is let through but for
/// `re` and `fieldref`: it is refused as any field value, with or without a modifier, which is a
/// check of its own ([`incomparable`]).
fn takes_text(modifier: &str, ty: Type) -> bool {
    match ty {
        Type::Str => true,
        Type::Timestamp => !matches!(modifier, "re" | "fieldref"),
        _ => false,
    }
}

/// The message for a value a text modifier does not take, and what to write in its place.
fn not_text(modifier: &str, ty: Type) -> String {
    let advice = match ty {
        Type::Null => ": to match an empty field, write the field without a modifier",
        // A quoted number is text, and still no network.
        _ if modifier == "cidr" => ": write a network, such as `10.0.0.0/8`",
        _ => ": quote the value",
    };
    format!("`{modifier}` takes a string, not {}{advice}", ty.name())
}

/// Whether a value beside HarfangLab's `version` is a version: a string of digits separated by
/// dots (`'3.2.1'`). A number is not one: YAML reads an unquoted `3.10` as the float `3.1`, which
/// a deploy sends, widening the rule. Whether the tenant takes a suffix (`3.2.1-rc1`) is not
/// documented, so one is not a version here (#4303).
fn is_version(value: &Scalar) -> bool {
    value.ty == Type::Str
        && value
            .text
            .split('.')
            .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
}

// ---------------------------------------------------------------------------------------------
// Regular expressions and networks
// ---------------------------------------------------------------------------------------------

/// The longest regular expression the engine compiles to check it.
const MAX_REGEX: usize = 64 * 1024;

/// A `re` value: it has to be a regular expression the dialect's engine takes. Under the
/// standard dialect that is RE2 (`re2`, which reads it as RE2 does and hands `regex` the
/// normalised pattern to build), and an inline flag group and a lazy quantifier load but are not
/// in the appendix's list. HarfangLab's engine is the `regex` crate's (#4202): its syntax is
/// `regex-syntax`'s, RE2's reader is never asked, and an inline flag group draws no advice: the
/// tenant takes `(?i)` and refuses `re|i` (#4203).
fn regex(dialect: Dialect, value: &Scalar, sink: &mut Sink) {
    let pattern = value.text.as_str();
    if pattern.len() > MAX_REGEX {
        return;
    }
    let error = match dialect {
        Dialect::Standard => regex_error(pattern),
        Dialect::HarfangLab => rust_regex_error(pattern),
    };
    if let Some(message) = error {
        sink.error(
            codes::SIGMA_INVALID_REGEX,
            value.span,
            format!("not a regular expression: {message}"),
        );
        return;
    }
    if dialect == Dialect::Standard && has_inline_flags(pattern) {
        sink.warning(
            codes::SIGMA_INVALID_REGEX,
            value.span,
            "an inline flag group such as `(?i)` is not in the appendix: use the `i`, `m` and `s` modifiers".to_owned(),
        );
    }
    if has_lazy_quantifier(pattern) {
        sink.warning(
            codes::SIGMA_INVALID_REGEX,
            value.span,
            "a lazy quantifier (`.*?`) is not in the appendix's list of regular expression constructs".to_owned(),
        );
    }
}

/// Why RE2 refuses `pattern`, or `None` when it takes it (or when it is too big to build, or
/// nests deeper than `regex` reads: neither is a fault of the pattern).
pub(crate) fn regex_error(pattern: &str) -> Option<String> {
    let normalised = match crate::re2::translate(pattern) {
        Ok(normalised) => normalised,
        Err(message) => return Some(message),
    };
    let built = regex::RegexBuilder::new(&normalised)
        .size_limit(1 << 20)
        .nest_limit(128)
        .build();
    match built {
        Err(regex::Error::Syntax(message)) if !message.contains("nested parentheses") => {
            Some(message.lines().last().unwrap_or("").trim().to_owned())
        }
        _ => None,
    }
}

/// Why the `regex` crate refuses `pattern`, or `None` when it takes it: HarfangLab's engine
/// (#4202). `regex-syntax`'s parser with its defaults is what `regex::Regex::new` parses with
/// (Unicode, UTF-8 only, octal off, 250 levels of nesting), and it parses without compiling, so
/// a pattern too big for `regex`'s compiled-size limit is not judged.
pub(crate) fn rust_regex_error(pattern: &str) -> Option<String> {
    let error = regex_syntax::Parser::new().parse(pattern).err()?;
    let text = error.to_string();
    Some(
        text.lines()
            .last()
            .unwrap_or("")
            .trim()
            .trim_start_matches("error: ")
            .to_owned(),
    )
}

/// Whether the pattern has a group that sets flags: `(?i)`, `(?s:`, `(?-i)`.
fn has_inline_flags(pattern: &str) -> bool {
    let mut escaped = false;
    let mut in_class = false;
    let bytes = pattern.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if escaped {
            escaped = false;
            continue;
        }
        match b {
            b'\\' => escaped = true,
            b'[' => in_class = true,
            b']' => in_class = false,
            b'(' if !in_class && bytes.get(i + 1) == Some(&b'?') => {
                let rest = bytes.get(i + 2..).unwrap_or_default();
                let flags = rest
                    .iter()
                    .take_while(|c| matches!(c, b'i' | b'm' | b's' | b'x' | b'U' | b'u' | b'-'))
                    .count();
                if flags > 0 && matches!(rest.get(flags), Some(b')' | b':')) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Whether the pattern has a quantifier made lazy by a `?` after it: `*?`, `+?`, `??`, `}?`.
fn has_lazy_quantifier(pattern: &str) -> bool {
    let mut escaped = false;
    let mut in_class = false;
    let mut previous = 0u8;
    for &b in pattern.as_bytes() {
        if escaped {
            escaped = false;
            previous = b'a';
            continue;
        }
        match b {
            b'\\' => escaped = true,
            // A `[` in a class or a `]` outside one leaves `in_class` as it is.
            b'[' => in_class = true,
            b']' => in_class = false,
            b'?' if !in_class && matches!(previous, b'*' | b'+' | b'?' | b'}') => return true,
            _ => {}
        }
        // A `(?` is a group, not a quantifier: the `?` after it changes nothing.
        previous = if b == b'?' && previous == b'(' {
            b'a'
        } else {
            b
        };
    }
    false
}

/// Why a `cidr` value is no network.
#[derive(Debug, PartialEq, Eq)]
enum NotNetwork {
    /// It is no address, or its prefix length is none.
    Form,
    /// It is an IPv6 address with a zone id (`fe80::1%eth0`), with or without a prefix length.
    Zone,
    /// The address has bits set after the prefix (`10.0.0.1/8`): the network it is in.
    HostBits(String),
}

/// Whether `text` is an IPv4 or IPv6 network (`10.0.0.0/8`, `fc00::/7`), with no host bits set,
/// or a single address.
fn network(text: &str) -> Result<(), NotNetwork> {
    let (address, length) = match text.split_once('/') {
        Some((a, l)) => (a, Some(l)),
        None => (text, None),
    };
    let ip: IpAddr = address.parse().map_err(|_| match address.split_once('%') {
        Some((before, _)) if before.parse::<Ipv6Addr>().is_ok() => NotNetwork::Zone,
        _ => NotNetwork::Form,
    })?;
    let Some(length) = length else {
        return Ok(());
    };
    if !length.bytes().all(|c| c.is_ascii_digit()) {
        return Err(NotNetwork::Form);
    }
    let length: u32 = length.parse().map_err(|_| NotNetwork::Form)?;
    // The network's address: the bits after the prefix cleared (a shift by the whole width, for
    // a prefix of 0, clears them all).
    let base = match ip {
        IpAddr::V4(v4) => {
            let host = 32u32.checked_sub(length).ok_or(NotNetwork::Form)?;
            let mask = u32::MAX.checked_shl(host).unwrap_or(0);
            IpAddr::from((v4.to_bits() & mask).to_be_bytes())
        }
        IpAddr::V6(v6) => {
            let host = 128u32.checked_sub(length).ok_or(NotNetwork::Form)?;
            let mask = u128::MAX.checked_shl(host).unwrap_or(0);
            IpAddr::from((v6.to_bits() & mask).to_be_bytes())
        }
    };
    if base == ip {
        Ok(())
    } else {
        Err(NotNetwork::HostBits(format!("{base}/{length}")))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        MAX_REGEX, NotNetwork, has_inline_flags, has_lazy_quantifier, network, regex,
        rust_regex_error,
    };
    use crate::check::Sink;
    use crate::model::{Scalar, Type};
    use crate::{Dialect, findings};
    use opentide_core::{ByteSpan, Severity, codes};

    /// The findings of `code` in a rule whose one search identifier is `search`.
    fn coded(search: &str, code: &str) -> Vec<(String, String)> {
        let source = format!(
            "title: t\nlogsource:\n  product: linux\ndetection:\n  s:{search}\n  condition: s\n"
        );
        findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| f.code == code)
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.message, at.to_owned())
            })
            .collect()
    }

    fn one(message: &str, at: &str) -> Vec<(String, String)> {
        vec![(message.to_owned(), at.to_owned())]
    }

    #[test]
    fn a_search_list_holds_mappings_or_values_not_lists_or_both() {
        let code = codes::SIGMA_ATTRIBUTE_TYPE;
        assert_eq!(
            coded(" [[a]]", code),
            one("the search identifier `s` holds a list in a list", "[a]")
        );
        assert_eq!(coded(" [a, b]", code), []);
        assert_eq!(coded(" [{a: b}]", code), []);
        assert_eq!(coded(" [{a: b}, {c: d}]", code), []);
        assert_eq!(
            coded(" [{a: b}, c]", code),
            one(
                "the search identifier `s` mixes mappings and plain values in one list",
                "s"
            )
        );
    }

    #[test]
    fn an_encoding_needs_a_base64_after_it() {
        let code = codes::SIGMA_MODIFIER_COMBINATION;
        let alone = "`wide` is followed by `base64` or `base64offset`: alone it encodes nothing a log holds";
        assert_eq!(coded("\n    a|wide: x", code), one(alone, "wide"));
        // Another modifier after it is no base64.
        assert_eq!(coded("\n    a|wide|contains: x", code), one(alone, "wide"));
        assert_eq!(coded("\n    a|base64|wide: x", code), one(alone, "wide"));
        assert_eq!(coded("\n    a|wide|base64: x", code), []);
        assert_eq!(coded("\n    a|wide|base64offset|contains: x", code), []);
    }

    #[test]
    fn a_lazy_quantifier_is_a_question_mark_after_a_quantifier() {
        for (pattern, lazy) in [
            ("a*?", true),
            ("a+?", true),
            ("a??", true),
            ("a{2}?", true),
            ("[a]*?", true),
            ("a?", false),
            (r"a\*?", false),
            (r"\\*?", true),
            ("[*?]", false),
            ("(?:a)", false),
            ("(??)", false),
            ("(*?", true),
        ] {
            assert_eq!(has_lazy_quantifier(pattern), lazy, "{pattern}");
        }
    }

    #[test]
    fn an_inline_flag_group_has_a_flag() {
        for (pattern, flags) in [
            ("(?i)a", true),
            ("(?i:a)", true),
            ("(?:a)", false),
            ("(?)a", false),
        ] {
            assert_eq!(has_inline_flags(pattern), flags, "{pattern}");
        }
    }

    /// Every finding of a process-creation rule, under `dialect`, whose one field is
    /// `CommandLine|<modifiers>` with `pattern` as its single-quoted value: the code, the
    /// severity, the message and the text it is at.
    fn regex_rule(
        dialect: Dialect,
        modifiers: &str,
        pattern: &str,
    ) -> Vec<(&'static str, Severity, String, String)> {
        let quoted = pattern.replace('\'', "''");
        let source = format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    CommandLine|{modifiers}: '{quoted}'\n  condition: selection\n"
        );
        findings(&source, dialect)
            .into_iter()
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.code, f.severity, f.message, at.to_owned())
            })
            .collect()
    }

    fn harfanglab(pattern: &str) -> Vec<(&'static str, Severity, String, String)> {
        regex_rule(Dialect::HarfangLab, "re", pattern)
    }

    fn invalid(message: &str, pattern: &str) -> Vec<(&'static str, Severity, String, String)> {
        vec![(
            codes::SIGMA_INVALID_REGEX,
            Severity::Error,
            format!("not a regular expression: {message}"),
            format!("'{pattern}'"),
        )]
    }

    /// #4202: what the `regex` crate takes and RE2 refuses is clean under HarfangLab, and is
    /// still refused under the standard dialect (pySigma's RE2).
    #[test]
    fn harfanglab_takes_what_the_regex_crate_takes() {
        for pattern in [
            r"(?x)a b # c",
            "(?i-u)abc",
            r"\u2800",
            "a{1,1001}",
            "a{1001}",
        ] {
            assert_eq!(harfanglab(pattern), [], "{pattern}");
            assert_eq!(
                regex_rule(Dialect::Standard, "re", pattern)
                    .into_iter()
                    .map(|(code, severity, ..)| (code, severity))
                    .collect::<Vec<_>>(),
                [(codes::SIGMA_INVALID_REGEX, Severity::Error)],
                "{pattern}"
            );
        }
    }

    /// #4202: what RE2 takes and the `regex` crate refuses is an error under HarfangLab, with
    /// `regex-syntax`'s words, and is clean under the standard dialect.
    #[test]
    fn harfanglab_refuses_what_the_regex_crate_refuses() {
        for (pattern, message) in [
            (r"\Q.*\E", "unrecognized escape sequence"),
            (r"\101", "backreferences are not supported"),
            ("a{", "unclosed counted repetition"),
            (
                "(?=a)",
                "look-around, including look-ahead and look-behind, is not supported",
            ),
            ("(a", "unclosed group"),
        ] {
            assert_eq!(harfanglab(pattern), invalid(message, pattern), "{pattern}");
        }
        for pattern in [r"\Q.*\E", r"\101", "a{"] {
            assert_eq!(
                regex_rule(Dialect::Standard, "re", pattern),
                [],
                "{pattern}"
            );
        }
    }

    /// `regex-syntax`'s nesting limit is `regex`'s own (250): past it the tenant's engine refuses.
    #[test]
    fn harfanglab_nests_as_deep_as_the_regex_crate() {
        let nested = |depth: usize| format!("{}a{}", "(".repeat(depth), ")".repeat(depth));
        assert_eq!(rust_regex_error(&nested(250)), None);
        let refused = Some("exceed the maximum number of nested parentheses/brackets (250)");
        assert_eq!(rust_regex_error(&nested(251)).as_deref(), refused);
        // Thousands deep is the same refusal, not an overflow.
        assert_eq!(rust_regex_error(&nested(5000)).as_deref(), refused);
    }

    /// #4202: RE2's reader (`opentide_core::re2`, proved for the standard dialect) is never
    /// handed a HarfangLab pattern, whichever it is: the count is kept at the reader's one entry,
    /// `re2::translate`. The patterns include ones both engines take (`a`, `[a-z]+\d`), so a
    /// HarfangLab arm that asked RE2 after `regex-syntax` would be counted; the standard dialect
    /// hands the reader each one.
    #[test]
    fn harfanglab_never_reaches_the_re2_reader() {
        let reads = || crate::re2::READS.with(std::cell::Cell::get);
        let patterns = [
            "a",
            r"[a-z]+\d",
            "(?i)a",
            "(?x)a",
            r"\Q.*\E",
            "a{1,1001}",
            "(a",
        ];
        let before = reads();
        for pattern in patterns {
            let _ = harfanglab(pattern);
            let _ = regex_rule(Dialect::HarfangLab, "re|contains", pattern);
            let _ = rust_regex_error(pattern);
        }
        assert_eq!(reads(), before);
        for pattern in patterns {
            let _ = regex_rule(Dialect::Standard, "re", pattern);
        }
        assert_eq!(reads(), before + patterns.len());
    }

    /// #4203: under HarfangLab an inline flag group is how a flag is written, so it draws no
    /// advice; the standard dialect still points to the modifiers.
    #[test]
    fn an_inline_flag_group_is_advice_under_the_standard_dialect_alone() {
        for pattern in ["(?i)whoami", "(?s:a.b)", "(?-i)a"] {
            assert_eq!(harfanglab(pattern), [], "{pattern}");
            assert_eq!(
                regex_rule(Dialect::Standard, "re", pattern),
                [(
                    codes::SIGMA_INVALID_REGEX,
                    Severity::Warning,
                    "an inline flag group such as `(?i)` is not in the appendix: use the `i`, `m` and `s` modifiers".to_owned(),
                    format!("'{pattern}'"),
                )],
                "{pattern}"
            );
        }
        // The lazy-quantifier advice is the appendix's, under both dialects.
        let lazy = "a lazy quantifier (`.*?`) is not in the appendix's list of regular expression constructs";
        for dialect in [Dialect::Standard, Dialect::HarfangLab] {
            assert_eq!(
                regex_rule(dialect, "re", "a.*?b"),
                [(
                    codes::SIGMA_INVALID_REGEX,
                    Severity::Warning,
                    lazy.to_owned(),
                    "'a.*?b'".to_owned()
                )],
                "{dialect:?}"
            );
        }
    }

    /// The `sigma_comparison_decimal` findings, message and text, of a process-creation rule
    /// under `dialect` whose one field is `ProcessId|<modifiers>: <value>`.
    fn decimal(dialect: Dialect, modifiers: &str, value: &str) -> Vec<(String, String)> {
        let source = format!(
            "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    ProcessId|{modifiers}: {value}\n  condition: selection\n"
        );
        findings(&source, dialect)
            .into_iter()
            .filter(|f| f.code == codes::SIGMA_COMPARISON_DECIMAL)
            .map(|f| {
                assert_eq!(f.severity, Severity::Error);
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.message, at.to_owned())
            })
            .collect()
    }

    /// #4220: HarfangLab's tenant refuses a decimal with a comparison modifier; an integer, and
    /// the standard dialect, are left as they were.
    #[test]
    fn harfanglab_refuses_a_decimal_in_a_comparison() {
        for modifier in ["gt", "gte", "lt", "lte"] {
            for value in [
                "1.5", "-1.5", "+1.5", "0.0", "2.", "1.5e+3", ".inf", "-.inf", ".nan",
            ] {
                assert_eq!(
                    decimal(Dialect::HarfangLab, modifier, value),
                    one(
                        &format!(
                            "HarfangLab's tenant refuses a decimal with `{modifier}`: `{value}`"
                        ),
                        value
                    ),
                    "{modifier} {value}"
                );
                assert_eq!(
                    decimal(Dialect::Standard, modifier, value),
                    [],
                    "{modifier} {value}"
                );
            }
            for value in ["1", "-1", "0", "4294967295"] {
                assert_eq!(
                    decimal(Dialect::HarfangLab, modifier, value),
                    [],
                    "{modifier} {value}"
                );
                assert_eq!(
                    decimal(Dialect::Standard, modifier, value),
                    [],
                    "{modifier} {value}"
                );
            }
        }
        // Each decimal of a list, once each.
        assert_eq!(
            decimal(Dialect::HarfangLab, "gt", "[1, 2.5, -3.25]"),
            [
                (
                    "HarfangLab's tenant refuses a decimal with `gt`: `2.5`".to_owned(),
                    "2.5".to_owned()
                ),
                (
                    "HarfangLab's tenant refuses a decimal with `gt`: `-3.25`".to_owned(),
                    "-3.25".to_owned()
                ),
            ]
        );
        // A decimal without a comparison is not this finding; a quoted one is a string.
        assert_eq!(decimal(Dialect::HarfangLab, "contains", "'1.5'"), []);
        assert_eq!(decimal(Dialect::HarfangLab, "gt", "'1.5'"), []);
        // An unquoted `3.2` beside `version` is not this finding; it is a misused `version` (#4303).
        assert_eq!(decimal(Dialect::HarfangLab, "gte|version", "3.2"), []);
        assert_eq!(
            decimal(Dialect::HarfangLab, "version|lt", "[3.2, 4.10]"),
            []
        );
        // The other numeric modifiers are not the issue's.
        assert_eq!(decimal(Dialect::HarfangLab, "minute", "1.5"), []);
        // PyYAML reads an exponent without a sign (`1e3`, `1.0e3`) as a string: a comparison of a
        // string, never a decimal.
        for dialect in [Dialect::Standard, Dialect::HarfangLab] {
            for value in ["1e3", "1.0e3"] {
                let source = format!(
                    "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    ProcessId|gt: {value}\n  condition: selection\n"
                );
                let codes_found: Vec<_> = findings(&source, dialect)
                    .into_iter()
                    .map(|f| f.code)
                    .collect();
                assert!(
                    codes_found.contains(&codes::SIGMA_MODIFIER_COMBINATION),
                    "{value}: {codes_found:?}"
                );
                assert!(
                    !codes_found.contains(&codes::SIGMA_COMPARISON_DECIMAL),
                    "{value}: {codes_found:?}"
                );
            }
        }
    }

    /// HarfangLab's `version` with a comparison and a version passes; alone it is an error, which
    /// the tenant refuses (#4196); beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a
    /// value that is not a quoted version, it is a warning (#4303).
    #[test]
    #[expect(clippy::too_many_lines, reason = "one table per form of the warning")]
    fn harfanglab_warns_on_a_misused_version() {
        let combination = |dialect: Dialect, chain: &str, value: &str| -> Vec<(Severity, String)> {
            let source = format!(
                "title: t\nlogsource:\n  category: process_creation\n  product: windows\ndetection:\n  selection:\n    AgentVersion|{chain}: {value}\n  condition: selection\n"
            );
            findings(&source, dialect)
                .into_iter()
                .filter(|f| f.code == codes::SIGMA_MODIFIER_COMBINATION)
                .map(|f| (f.severity, f.message))
                .collect()
        };
        let warning = |message: &str| (Severity::Warning, message.to_owned());
        // A comparison and a version: digits separated by dots, as a string.
        for comparison in ["lt", "lte", "gt", "gte"] {
            for chain in [
                format!("{comparison}|version"),
                format!("version|{comparison}"),
            ] {
                for value in [
                    "'3'",
                    "'3.10'",
                    "'010.2'",
                    "3.2.1",
                    "'3.2.1'",
                    "\"10.0.19045\"",
                    "['3', '4.1.2']",
                ] {
                    assert_eq!(
                        combination(Dialect::HarfangLab, &chain, value),
                        [],
                        "{chain}: {value}"
                    );
                }
            }
        }
        // A string that is not a version.
        for (value, what) in [
            ("latest", "`latest`"),
            ("''", "``"),
            ("3.2.1-rc1", "`3.2.1-rc1`"),
            ("'3..2'", "`3..2`"),
            ("'.3'", "`.3`"),
            ("'3.'", "`3.`"),
            ("'v3.2'", "`v3.2`"),
            ("' 3.2'", "` 3.2`"),
            ("'٣.٢'", "`٣.٢`"),
        ] {
            assert_eq!(
                combination(Dialect::HarfangLab, "gte|version", value),
                [warning(&format!(
                    "`version` compares versions, digits separated by dots such as `'3.2.1'`: {what} is not one"
                ))],
                "{value}"
            );
        }
        // A value that is not a string: quote the version. YAML reads `3.10` as `3.1`, which a
        // deploy would send.
        for (value, what) in [
            ("3", "an integer"),
            ("-3", "an integer"),
            ("0x1F", "an integer"),
            ("1_000", "an integer"),
            ("3.10", "a number"),
            ("3.2", "a number"),
            ("3.2e+5", "a number"),
            ("true", "a boolean"),
            ("null", "null"),
            ("2024-01-01", "a date"),
        ] {
            assert_eq!(
                combination(Dialect::HarfangLab, "gte|version", value),
                [warning(&format!(
                    "`version` compares version strings, not {what}: quote the version (YAML reads an unquoted `3.10` as `3.1`)"
                ))],
                "{value}"
            );
        }
        // Each item of a list.
        assert_eq!(
            combination(Dialect::HarfangLab, "gte|version", "['3.2', 3.10, latest]").len(),
            2
        );
        // `version` alone is refused by a 6.3.25 tenant (#4196): an error. Beside a modifier that
        // is not a comparison it was not recorded and warns; the value of such a key is not
        // checked as a version.
        let alone = "`version` compares versions: put `lt`, `lte`, `gt` or `gte` with it";
        let error = |message: &str| (Severity::Error, message.to_owned());
        for value in ["3.2", "'3.2'", "latest"] {
            assert_eq!(
                combination(Dialect::HarfangLab, "version", value),
                [error(alone)],
                "{value}"
            );
        }
        for (chain, value, other) in [
            ("contains|version", "'abc'", "contains"),
            ("version|startswith", "'3.'", "startswith"),
            ("re|version", "'3\\.2'", "re"),
            ("exists|version", "true", "exists"),
        ] {
            assert_eq!(
                combination(Dialect::HarfangLab, chain, value),
                [
                    warning(alone),
                    warning(&format!(
                        "`{other}` beside `version`, which compares versions: only `lt`, `lte`, `gt` or `gte` goes with it"
                    )),
                ],
                "{chain}"
            );
        }
        // The standard dialect has no `version`: it is an unknown modifier there, nothing more.
        for chain in ["version", "gte|version", "contains|version"] {
            assert_eq!(
                combination(Dialect::Standard, chain, "latest"),
                [],
                "{chain}"
            );
        }
    }

    #[test]
    fn a_regular_expression_longer_than_the_limit_is_not_compiled() {
        let check = |pattern: String| {
            let mut sink = Sink::default();
            let value = Scalar {
                ty: Type::Str,
                text: pattern,
                span: ByteSpan::new(0, 1),
                tagged: false,
            };
            regex(Dialect::Standard, &value, &mut sink);
            sink.findings
                .into_iter()
                .map(|f| f.code)
                .collect::<Vec<_>>()
        };
        let unclosed = |len: usize| format!("({}", "a".repeat(len - 1));
        assert_eq!(check(unclosed(MAX_REGEX)), [codes::SIGMA_INVALID_REGEX]);
        assert_eq!(check(unclosed(MAX_REGEX + 1)), Vec::<&str>::new());
    }

    /// The findings of a whole Sigma file, as `(code, message)`.
    fn all_of(source: &str) -> Vec<(&'static str, String)> {
        findings(source, Dialect::Standard)
            .into_iter()
            .map(|f| (f.code, f.message))
            .collect()
    }

    #[test]
    fn a_rule_reads_its_detection_section() {
        let missing = "the rule has no `detection.condition`";
        let source = "title: t\nlogsource:\n  product: linux\ndetection:\n  s: x\n";
        assert_eq!(
            all_of(source),
            [(codes::SIGMA_MISSING_ATTRIBUTE, missing.to_owned())]
        );
        let scalar = "title: t\nlogsource:\n  product: linux\ndetection: x\n";
        let found = all_of(scalar);
        assert_eq!(found.len(), 1, "{found:?}");
        assert_eq!(found[0].0, codes::SIGMA_ATTRIBUTE_TYPE);
        assert!(
            found[0]
                .1
                .starts_with("`detection` must be a mapping, not "),
            "{found:?}"
        );
    }

    #[test]
    fn a_null_search_identifier_has_no_value_and_a_string_is_a_keyword() {
        let code = codes::SIGMA_ATTRIBUTE_TYPE;
        assert_eq!(
            coded(" null", code),
            one("the search identifier `s` has no value", "s")
        );
        assert_eq!(coded(" x", code), []);
        assert_eq!(coded(" 5", code), []);
    }

    #[test]
    fn a_search_list_holding_an_empty_mapping_is_reported_at_it() {
        let code = codes::SIGMA_ATTRIBUTE_TYPE;
        assert_eq!(
            coded(" [{}]", code),
            one("the search identifier `s` holds an empty mapping", "{}")
        );
        assert_eq!(coded(" [{a: b}]", code), []);
    }

    #[test]
    fn a_base64_value_with_a_wildcard_is_reported() {
        let code = codes::SIGMA_MODIFIER_COMBINATION;
        assert_eq!(
            coded("\n    a|base64: x*", code),
            one("a base64 value has no wildcard", "x*")
        );
        assert_eq!(coded("\n    a|base64: x", code), []);
    }

    #[test]
    fn a_regular_expression_of_a_few_kilobytes_is_still_checked() {
        let code = codes::SIGMA_INVALID_REGEX;
        let pattern = format!("({}", "a".repeat(4_000));
        let found = coded(&format!("\n    a|re: '{pattern}'"), code);
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(
            found[0]
                .0
                .starts_with("not a regular expression: missing )"),
            "{found:?}"
        );
    }

    #[test]
    fn a_pattern_the_reader_passes_and_regex_refuses_is_refused_in_regex_s_words() {
        // RE2's reader hands `(?i-i)` on; `regex` refuses a flag set twice in one group.
        assert_eq!(
            super::regex_error("(?i-i)a").as_deref(),
            Some("error: duplicate flag")
        );
        assert_eq!(super::regex_error("(?i)a"), None);
    }

    #[test]
    fn an_inline_flag_group_is_outside_a_class_and_unescaped() {
        for (pattern, flags) in [
            (r"\(?i)", false),
            ("[(?i)]", false),
            ("[a](?i)", true),
            ("(xi)", false),
            ("(?i)", true),
        ] {
            assert_eq!(has_inline_flags(pattern), flags, "{pattern}");
        }
    }

    #[test]
    fn a_network_length_is_digits_up_to_the_family_s_width() {
        for (text, is_one) in [
            ("10.0.0.0/8", true),
            ("10.0.0.0/32", true),
            ("10.0.0.0/33", false),
            ("10.0.0.0/+8", false),
            ("10.0.0.0/", false),
            ("fc00::/128", true),
            ("fc00::/129", false),
            ("10.0.0.1", true),
        ] {
            assert_eq!(network(text).is_ok(), is_one, "{text}");
        }
    }

    /// An IPv6 zone names an interface of one host, so no network has one. pySigma loads some of
    /// these and drops the zone (sigma-1.0, "The pySigma oracle").
    #[test]
    fn a_network_has_no_zone() {
        for text in [
            "fe80::1%eth0",
            "fe80::%eth0",
            "fe80::%eth0/64",
            "fe80::1%eth0/64",
            "fe80::1%eth0/128",
            "fe80::1%1",
            "fe80::%25eth0/64",
            "::%eth0/0",
            "::ffff:1.2.3.4%eth0",
            "fe80::1%",
            "fe80::%a%b/64",
        ] {
            assert_eq!(
                coded(
                    &format!("\n    a|cidr: '{text}'"),
                    codes::SIGMA_INVALID_CIDR
                ),
                one(
                    &format!(
                        "`{text}` has a zone (`%`), which names an interface of one host: a network has none"
                    ),
                    &format!("'{text}'")
                )
            );
        }
        // Not an address before the `%`, or no zone of one.
        for text in ["fe80::/64%eth0", "%eth0", "10.0.0.0%eth0/8", "x%y"] {
            assert_eq!(
                coded(
                    &format!("\n    a|cidr: '{text}'"),
                    codes::SIGMA_INVALID_CIDR
                ),
                one(
                    &format!("`{text}` is not an IPv4 or IPv6 network"),
                    &format!("'{text}'")
                )
            );
        }
    }

    /// pySigma's verdicts, which refuse host bits.
    #[test]
    fn a_network_has_no_host_bits_set() {
        for text in [
            "10.0.0.1/32",
            "0.0.0.0/0",
            "10.128.0.0/9",
            "10.0.0.0/08",
            "fc00::/7",
            "::1/128",
            "::/0",
            "::ffff:10.0.0.0/104",
        ] {
            assert_eq!(network(text), Ok(()), "{text}");
        }
        for (text, inside) in [
            ("10.0.0.1/8", "10.0.0.0/8"),
            ("10.128.0.0/8", "10.0.0.0/8"),
            ("192.168.1.130/25", "192.168.1.128/25"),
            ("10.0.0.1/31", "10.0.0.0/31"),
            ("1.0.0.0/0", "0.0.0.0/0"),
            ("fc00::1/7", "fc00::/7"),
            ("fe00::/6", "fc00::/6"),
            ("::1/0", "::/0"),
            ("::3/127", "::2/127"),
        ] {
            assert_eq!(
                network(text),
                Err(NotNetwork::HostBits(inside.to_owned())),
                "{text}"
            );
        }
        // A netmask is no length (sigma-1.0's exception to pySigma).
        for text in ["10.0.0.0/255.0.0.0", "10.0.0.300/8", "::/129", "a/8"] {
            assert_eq!(network(text), Err(NotNetwork::Form), "{text}");
        }
        assert_eq!(
            coded("\n    a|cidr: 10.0.0.1/8", codes::SIGMA_INVALID_CIDR),
            one(
                "`10.0.0.1/8` is an address in a network, not a network: write `10.0.0.0/8`",
                "10.0.0.1/8"
            )
        );
        assert_eq!(
            coded("\n    a|cidr: 10.0.0.300/8", codes::SIGMA_INVALID_CIDR),
            one(
                "`10.0.0.300/8` is not an IPv4 or IPv6 network",
                "10.0.0.300/8"
            )
        );
    }
}
