//! The log source of a document (sigma-1.0, "Catalogues"): what `logsource` names, whether the
//! dialect's catalogue knows it (`sigma_unknown_logsource`), and the fields it has, which the
//! field keys are checked against (`sigma_unknown_field`).
//!
//! Under the standard dialect the taxonomy advises (a hint) and a log source it does not list
//! is the team's own. Under `harfanglab` the catalogue is closed (a warning), and it needs a
//! `product` and a `category` or a `service` (one of [`HARFANGLAB_SERVICES`]).
//!
//! Verus: out of scope (rule 5): the log sources mirror the dialect's catalogue

use crate::Dialect;
use crate::attributes::{Ctx, Top, find};
use crate::catalog::{Document, FieldSet};
use crate::check::Sink;
use crate::model::{self, Scalar, Shape, Type};
use opentide_core::{ByteSpan, Severity, codes};

/// The Windows event log services HarfangLab's Sigma is known to take (harfanglab-1.0 1.12,
/// "Services", opentide#4205): four of the eight its 6.3 documentation lists, in the Sigma
/// specification's spelling. Another is a warning, never an error, until the other four are
/// transcribed.
pub(crate) const HARFANGLAB_SERVICES: [&str; 4] = ["security", "system", "powershell", "windefend"];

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
        Dialect::HarfangLab => harfanglab(ctx, named.span, product, category, service, sink),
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
            format!("`{}` is not a product of the SigmaHQ taxonomy", p.shown()),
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
                c.shown()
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
                s.shown()
            ),
            catalog.suggest_service(product, &s.text),
        );
    }
}

/// A `service` with no `category` is a log source of its own: no (product, category) pair
/// applies, so its fields are not checked ([`fields`]).
fn harfanglab(
    ctx: &Ctx,
    at: ByteSpan,
    product: Option<&Scalar>,
    category: Option<&Scalar>,
    service: Option<&Scalar>,
    sink: &mut Sink,
) {
    // An empty service names no event log: the rule has none (the block refuses it,
    // `harfanglab_sigma_empty`).
    let service = service.filter(|s| !s.text.is_empty());
    if let Some(s) = service {
        harfanglab_service(s, sink);
    }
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
        if category.is_none() && service.is_none() {
            sink.warning(
                code,
                at,
                "HarfangLab's Sigma needs a `category` or a `service` in `logsource`".to_owned(),
            );
        }
        return;
    };
    if !catalog.has_product(&p.text) {
        sink.suggest(
            code,
            Severity::Warning,
            p.span,
            format!(
                "`{}` is not a HarfangLab product ({})",
                p.shown(),
                products()
            ),
            catalog.suggest_product(&p.text),
        );
        return;
    }
    match category {
        None if service.is_none() => sink.warning(
            code,
            at,
            format!(
                "HarfangLab's Sigma needs a `category` or a `service` in `logsource` for {}",
                p.text
            ),
        ),
        None => {}
        Some(c) if !catalog.has_category(Some(&p.text), &c.text) => sink.suggest(
            code,
            Severity::Warning,
            c.span,
            format!(
                "`{}` is not a category of the HarfangLab product {}",
                c.shown(),
                p.text
            ),
            catalog.suggest_category(Some(&p.text), &c.text),
        ),
        Some(_) => {}
    }
}

/// A `service` outside [`HARFANGLAB_SERVICES`]: a warning, as the other documented services
/// are not transcribed yet.
fn harfanglab_service(service: &Scalar, sink: &mut Sink) {
    if HARFANGLAB_SERVICES.contains(&service.text.as_str()) {
        return;
    }
    sink.suggest(
        codes::SIGMA_UNKNOWN_LOGSOURCE,
        Severity::Warning,
        service.span,
        format!(
            "`{}` is not a service HarfangLab's Sigma is known to take ({})",
            service.shown(),
            HARFANGLAB_SERVICES.join(", ")
        ),
        opentide_core::suggest::closest(&service.text, HARFANGLAB_SERVICES),
    );
}

#[cfg(test)]
mod tests {
    use crate::{Dialect, findings};
    use opentide_core::{Severity, codes};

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

    /// The `sigma_unknown_logsource` findings of a HarfangLab rule whose `logsource` is
    /// `logsource`: each its severity, message, text and suggestion.
    fn harfanglab(logsource: &str) -> Vec<(Severity, String, String, Option<String>)> {
        let source = format!(
            "title: t\nlogsource: {logsource}\ndetection:\n  s:\n    a: 1\n  condition: s\n"
        );
        findings(&source, Dialect::HarfangLab)
            .into_iter()
            .filter(|f| f.code == codes::SIGMA_UNKNOWN_LOGSOURCE)
            .map(|f| {
                let at = source.get(f.span.start..f.span.end).unwrap_or("<no text>");
                (f.severity, f.message, at.to_owned(), f.suggestion)
            })
            .collect()
    }

    /// #4205: under `harfanglab` a listed `service` stands without a `category`.
    #[test]
    fn harfanglab_takes_a_listed_service_without_a_category() {
        for service in super::HARFANGLAB_SERVICES {
            assert_eq!(
                harfanglab(&format!("{{product: windows, service: {service}}}")),
                [],
                "{service}"
            );
            assert_eq!(
                harfanglab(&format!(
                    "{{product: windows, category: process_creation, service: {service}}}"
                )),
                [],
                "{service}"
            );
        }
        assert_eq!(
            super::HARFANGLAB_SERVICES,
            ["security", "system", "powershell", "windefend"]
        );
    }

    /// Neither a `category` nor a `service`: the warning names both.
    #[test]
    fn harfanglab_needs_a_category_or_a_service() {
        let needs = |message: &str, at: &str| {
            vec![(Severity::Warning, message.to_owned(), at.to_owned(), None)]
        };
        assert_eq!(
            harfanglab("{product: windows}"),
            needs(
                "HarfangLab's Sigma needs a `category` or a `service` in `logsource` for windows",
                "logsource"
            )
        );
        // An empty service is none.
        assert_eq!(
            harfanglab("{product: windows, service: ''}"),
            needs(
                "HarfangLab's Sigma needs a `category` or a `service` in `logsource` for windows",
                "logsource"
            )
        );
        let no_product = harfanglab("{service: security}");
        assert_eq!(no_product.len(), 1, "{no_product:?}");
        assert!(
            no_product[0].1.contains("needs a `product`"),
            "{no_product:?}"
        );
        let nothing = harfanglab("{}");
        assert_eq!(
            nothing.iter().map(|f| f.1.as_str()).collect::<Vec<_>>(),
            [
                "HarfangLab's Sigma needs a `product` in `logsource` (windows, linux, macos)",
                "HarfangLab's Sigma needs a `category` or a `service` in `logsource`",
            ]
        );
    }

    /// A `service` outside the four listed is a warning at the service, never an error, with
    /// or without a category, and with the nearest listed one.
    #[test]
    fn harfanglab_warns_on_a_service_it_does_not_list() {
        let warning = |service: &str, suggestion: Option<&str>| {
            vec![(
                Severity::Warning,
                format!(
                    "`{service}` is not a service HarfangLab's Sigma is known to take (security, system, powershell, windefend)"
                ),
                service.to_owned(),
                suggestion.map(str::to_owned),
            )]
        };
        assert_eq!(
            harfanglab("{product: windows, service: sysmon}"),
            warning("sysmon", None)
        );
        assert_eq!(
            harfanglab("{product: windows, service: securty}"),
            warning("securty", Some("security"))
        );
        assert_eq!(
            harfanglab("{product: windows, category: process_creation, service: Security}"),
            warning("Security", Some("security"))
        );
        // Even under a product HarfangLab does not have, the service is still read.
        let unknown = harfanglab("{product: plan9, service: sysmon}");
        assert_eq!(unknown.len(), 2, "{unknown:?}");
        // The standard dialect is unchanged: `sysmon` is in the SigmaHQ taxonomy.
        let source = "title: t\nlogsource: {product: windows, service: sysmon}\ndetection:\n  s:\n    a: 1\n  condition: s\n";
        assert!(
            findings(source, Dialect::Standard)
                .iter()
                .all(|f| f.code != codes::SIGMA_UNKNOWN_LOGSOURCE)
        );
    }

    /// The fields of a HarfangLab rule: `event_data.` and `user_data.` members are never
    /// unknown, and a `service` with no `category` checks no field.
    #[test]
    fn harfanglab_takes_event_log_members_and_checks_no_field_under_a_service_alone() {
        let unknown_fields = |logsource: &str, field: &str, dialect: Dialect| {
            let source = format!(
                "title: t\nlogsource: {logsource}\ndetection:\n  s:\n    {field}: a\n  condition: s\n"
            );
            findings(&source, dialect)
                .into_iter()
                .filter(|f| f.code == codes::SIGMA_UNKNOWN_FIELD)
                .count()
        };
        let pair = "{product: windows, category: process_creation}";
        for field in ["event_data.TargetUserName", "user_data.Param1"] {
            assert_eq!(
                unknown_fields(pair, field, Dialect::HarfangLab),
                0,
                "{field}"
            );
            assert_eq!(
                unknown_fields(
                    "{product: windows, service: security}",
                    field,
                    Dialect::HarfangLab
                ),
                0,
                "{field}"
            );
        }
        // Only the prefix with its dot, and only under `harfanglab`.
        for field in [
            "event_dataTargetUserName",
            "Event_data.X",
            "data.event_data.X",
            "NoSuchField",
        ] {
            assert_eq!(
                unknown_fields(pair, field, Dialect::HarfangLab),
                1,
                "{field}"
            );
        }
        assert_eq!(
            unknown_fields(
                "{product: windows, service: security}",
                "NoSuchField",
                Dialect::HarfangLab
            ),
            0
        );
        assert_eq!(
            unknown_fields(pair, "event_data.TargetUserName", Dialect::Standard),
            1
        );
    }
}
