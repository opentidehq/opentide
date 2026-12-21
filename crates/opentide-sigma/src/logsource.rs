//! The log source of a document (sigma-1.0, "Catalogues"): what `logsource` names, whether the
//! dialect's catalogue knows it (`sigma_unknown_logsource`), and the fields it has, which the
//! field keys are checked against (`sigma_unknown_field`).
//!
//! Under the standard dialect the taxonomy advises (a hint) and a log source it does not list
//! is the team's own. Under `harfanglab` the catalogue is closed (a warning), and it needs a
//! `product` and a `category`.
//!
//! Verus: out of scope (rule 5): the log sources mirror the dialect's catalogue

use crate::Dialect;
use crate::attributes::{Ctx, Top, find};
use crate::catalog::{Document, FieldSet};
use crate::check::Sink;
use crate::model::{self, Scalar, Shape, Type};
use opentide_core::{ByteSpan, Severity, codes};

/// A document's log source, as the checks of its fields need it.
pub(crate) struct Logsource {
    /// The fields a search of this document is checked against; `None` where the catalogue lists
    /// none (the log source is unchecked: no field is reported).
    pub(crate) fields: Option<&'static FieldSet>,
    /// How a message names the log source.
    pub(crate) name: String,
}

impl Logsource {
    fn open() -> Logsource {
        Logsource {
            fields: None,
            name: String::new(),
        }
    }
}

/// A string value of `logsource`.
fn text(map: &crate::SyntaxNode, key: &str) -> Option<Scalar> {
    let entry = model::get(map, key)?;
    match Shape::of(entry.value()) {
        Shape::Scalar(s) if s.ty == Type::Str => Some(s),
        _ => None,
    }
}

/// What a document's `logsource` names.
pub(crate) struct Selection {
    /// Where the `logsource` entry is.
    pub(crate) span: ByteSpan,
    pub(crate) product: Option<Scalar>,
    pub(crate) category: Option<Scalar>,
    pub(crate) service: Option<Scalar>,
}

/// The log source a document names, when its names are the catalogue's to judge: none for a
/// correlation rule, a rule whose `taxonomy` names another than `sigma`, or no `logsource` map.
pub(crate) fn selection(kind: Document, top: &[Top]) -> Option<Selection> {
    if kind == Document::Correlation {
        return None;
    }
    if let Some(t) = find(top, "taxonomy")
        && matches!(t.shape(), Shape::Scalar(s) if s.text != "sigma")
    {
        return None;
    }
    let source = find(top, "logsource")?;
    let Shape::Map(map) = source.shape() else {
        return None;
    };
    Some(Selection {
        span: source.span,
        product: text(&map, "product"),
        category: text(&map, "category"),
        service: text(&map, "service"),
    })
}

/// Checks the log source of the document and returns it for the fields' checks.
///
/// A rule whose `taxonomy` names another than `sigma` gets neither finding: the log sources and
/// field names are that taxonomy's.
pub(crate) fn check(ctx: &Ctx, kind: Document, top: &[Top], sink: &mut Sink) -> Logsource {
    let Some(named) = selection(kind, top) else {
        return Logsource::open();
    };
    let (product, category, service) = (
        named.product.as_ref(),
        named.category.as_ref(),
        named.service.as_ref(),
    );
    match ctx.dialect {
        Dialect::Standard => standard(ctx, named.span, product, category, service, sink),
        Dialect::HarfangLab => harfanglab(ctx, named.span, product, category, sink),
    }
    fields(ctx, product, category, service)
}

/// The fields the catalogue lists for the log source.
pub(crate) fn fields(
    ctx: &Ctx,
    product: Option<&Scalar>,
    category: Option<&Scalar>,
    service: Option<&Scalar>,
) -> Logsource {
    let name = |p: Option<&str>, c: Option<&str>, s: Option<&str>| {
        [p, c, s]
            .into_iter()
            .flatten()
            .collect::<Vec<_>>()
            .join(" ")
    };
    let product = product.map(|s| s.text.as_str());
    let category = category.map(|s| s.text.as_str());
    let service = service.map(|s| s.text.as_str());
    match ctx.dialect {
        // A rule with no product, or a product outside the taxonomy, uses the lists of the
        // empty product.
        Dialect::Standard => {
            let product = product.filter(|p| ctx.catalog.has_product(p));
            Logsource {
                fields: ctx.catalog.fields(product, category, service),
                name: name(product, category, service),
            }
        }
        Dialect::HarfangLab => match (product, category) {
            (Some(p), Some(c)) => Logsource {
                fields: ctx.catalog.fields(Some(p), Some(c), None),
                name: name(Some(p), Some(c), None),
            },
            _ => Logsource::open(),
        },
    }
}

fn standard(
    ctx: &Ctx,
    _at: ByteSpan,
    product: Option<&Scalar>,
    category: Option<&Scalar>,
    service: Option<&Scalar>,
    sink: &mut Sink,
) {
    let catalog = ctx.catalog;
    let code = codes::SIGMA_UNKNOWN_LOGSOURCE;
    if let Some(p) = product
        && !catalog.has_product(&p.text)
    {
        sink.suggest(
            code,
            Severity::Hint,
            p.span,
            format!("`{}` is not a product of the SigmaHQ taxonomy", p.text),
            catalog.suggest_product(&p.text),
        );
        return;
    }
    let product = product.as_ref().map(|p| p.text.as_str());
    let category_known = category
        .as_ref()
        .is_some_and(|c| catalog.has_category(product, &c.text));
    let service_known = service
        .as_ref()
        .is_some_and(|s| catalog.has_service(product, &s.text));
    let shown = product.unwrap_or("the log sources with no product");
    if let Some(c) = category
        && !category_known
        && !service_known
    {
        sink.suggest(
            code,
            Severity::Hint,
            c.span,
            format!(
                "`{}` is not a category of {shown} in the SigmaHQ taxonomy",
                c.text
            ),
            catalog.suggest_category(product, &c.text),
        );
    }
    if let Some(s) = service
        && !service_known
        && !category_known
    {
        sink.suggest(
            code,
            Severity::Hint,
            s.span,
            format!(
                "`{}` is not a service of {shown} in the SigmaHQ taxonomy",
                s.text
            ),
            catalog.suggest_service(product, &s.text),
        );
    }
}

fn harfanglab(
    ctx: &Ctx,
    at: ByteSpan,
    product: Option<&Scalar>,
    category: Option<&Scalar>,
    sink: &mut Sink,
) {
    let catalog = ctx.catalog;
    let code = codes::SIGMA_UNKNOWN_LOGSOURCE;
    let products = || {
        catalog
            .products()
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let Some(p) = product else {
        sink.warning(
            code,
            at,
            format!(
                "HarfangLab's Sigma needs a `product` in `logsource` ({})",
                products()
            ),
        );
        if category.is_none() {
            sink.warning(
                code,
                at,
                "HarfangLab's Sigma needs a `category` in `logsource`".to_owned(),
            );
        }
        return;
    };
    if !catalog.has_product(&p.text) {
        sink.suggest(
            code,
            Severity::Warning,
            p.span,
            format!("`{}` is not a HarfangLab product ({})", p.text, products()),
            catalog.suggest_product(&p.text),
        );
        return;
    }
    match category {
        None => sink.warning(
            code,
            at,
            format!(
                "HarfangLab's Sigma needs a `category` in `logsource` for {}",
                p.text
            ),
        ),
        Some(c) if !catalog.has_category(Some(&p.text), &c.text) => sink.suggest(
            code,
            Severity::Warning,
            c.span,
            format!(
                "`{}` is not a category of the HarfangLab product {}",
                c.text, p.text
            ),
            catalog.suggest_category(Some(&p.text), &c.text),
        ),
        Some(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, findings};
    use opentide_core::codes;

    /// The unknown log source hints of a rule whose `logsource` is `logsource`: each its message,
    /// its text and its suggestion.
    fn unknown(logsource: &str) -> Vec<(String, String, Option<String>)> {
        let source = format!(
            "title: t\nlogsource: {logsource}\ndetection:\n  s:\n    a: 1\n  condition: s\n"
        );
        findings(&source, Dialect::Standard)
            .into_iter()
            .filter(|f| f.code == codes::SIGMA_UNKNOWN_LOGSOURCE)
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.message, at.to_owned(), f.suggestion)
            })
            .collect()
    }

    #[test]
    fn an_unknown_category_or_service_is_a_hint_unless_the_other_is_known() {
        assert_eq!(
            unknown("{product: windows, category: proces_creation}"),
            [(
                "`proces_creation` is not a category of windows in the SigmaHQ taxonomy".to_owned(),
                "proces_creation".to_owned(),
                Some("process_creation".to_owned())
            )]
        );
        assert_eq!(
            unknown("{product: windows, service: securty}"),
            [(
                "`securty` is not a service of windows in the SigmaHQ taxonomy".to_owned(),
                "securty".to_owned(),
                Some("security".to_owned())
            )]
        );
        // One known is enough: the other is the log source's own.
        assert_eq!(
            unknown("{product: windows, category: proces_creation, service: security}"),
            []
        );
        assert_eq!(
            unknown("{product: windows, category: process_creation, service: securty}"),
            []
        );
        assert_eq!(
            unknown("{product: windos}"),
            [(
                "`windos` is not a product of the SigmaHQ taxonomy".to_owned(),
                "windos".to_owned(),
                Some("windows".to_owned())
            )]
        );
    }
}
