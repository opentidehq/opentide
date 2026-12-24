//! The log source of a document (sigma-1.0, "Catalogues"): what `logsource` names, whether the
//! dialect's catalogue knows it (`sigma_unknown_logsource`), and the fields it has, which the
//! field keys are checked against (`sigma_unknown_field`).
//!
//! Under the standard dialect the taxonomy advises (a hint) and a log source it does not list
//! is the team's own. Under `harfanglab` the catalogue is closed, and it needs a `product` and a
//! `category` or a `service` (one of [`HARFANGLAB_SERVICES`]): a name the tenant is known to refuse
//! is an error, another outside the catalogue a warning (harfanglab-1.0 1.40, "Unknown log sources
//! and fields").
//!
//! Verus: out of scope (rule 5): the log sources mirror the dialect's catalogue

use crate::Dialect;
use crate::attributes::{Ctx, Top, find};
use crate::catalog::{Document, FieldSet};
use crate::check::Sink;
use crate::model::{self, Scalar, Shape, Type};
use opentide_core::{ByteSpan, Severity, codes};

/// The Windows event log services HarfangLab's Sigma takes, all under `product: windows`
/// (harfanglab-1.0 1.32, "Services"): the eight of its 6.3 documentation, spelled as a
/// HarfangLab 6.3.25 tenant accepts them (opentide#4205). Another service is the error
/// `sigma_unknown_logsource`: the tenant refuses it ("Does not match any known logsource", as it
/// does `windefend`), except those of [`HARFANGLAB_UNDOCUMENTED_SERVICES`].
pub(crate) const HARFANGLAB_SERVICES: [&str; 8] = [
    "application",
    "security",
    "system",
    "powershell",
    "powershell-classic",
    "defender",
    "terminalservices-remoteconnectionmanager",
    "terminalservices-localsessionmanager",
];

/// Services the tenant's API lists and HarfangLab's documentation does not (linux `auditd`, a
/// `sysmon` with no product): a warning, since whether a rule on them deploys is unverified.
const HARFANGLAB_UNDOCUMENTED_SERVICES: [&str; 2] = ["auditd", "sysmon"];

/// The product the services are Windows event logs of.
const HARFANGLAB_SERVICE_PRODUCT: &str = "windows";

/// The category whose fields a service has: a service accepts the same fields as `eventlog`.
const HARFANGLAB_EVENT_LOG: &str = "eventlog";

/// The categories the tenant takes with no `product` (#4197): under a product whose catalogue
/// lacks one, nobody tried it.
const HARFANGLAB_PRODUCTLESS: [&str; 9] = [
    "file_download",
    "file_read",
    "file_remove",
    "file_rename",
    "file_shadowcopy",
    "file_write",
    "file_written_antivirus",
    "file_written_executable",
    "file_written_pdf",
];

/// Which fields outside a log source's own HarfangLab's tenant is known to refuse, an error.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Refused {
    /// None: the field gets the dialect's usual severity.
    Unknown,
    /// The names that were tried on every category ([`Catalog::harfanglab_tried`]).
    Tried,
    /// Every field: a `service` with no `category`.
    Every,
}

/// A document's log source, as the checks of its fields need it.
pub(crate) struct Logsource {
    /// The fields a search of this document is checked against; `None` where the catalogue lists
    /// none (the log source is unchecked: no field is reported).
    pub(crate) fields: Option<&'static FieldSet>,
    /// How a message names the log source.
    pub(crate) name: String,
    /// Whether a field that starts with `event_data.` or `user_data.` (a Windows event log
    /// member) is one of the log source's fields: under `harfanglab`, with a `service` or the
    /// category `eventlog` (harfanglab-1.0 1.32, "Event data fields").
    pub(crate) event_log: bool,
    /// The fields outside [`Self::fields`] that are an error, since the tenant refuses them.
    pub(crate) refused: Refused,
}

impl Logsource {
    fn open() -> Logsource {
        Logsource {
            fields: None,
            name: String::new(),
            event_log: false,
            refused: Refused::Unknown,
        }
    }
}

/// Whether `name` is a Windows event log member: it starts with `event_data.` or `user_data.`.
pub(crate) fn is_event_log_member(name: &str) -> bool {
    name.starts_with("event_data.") || name.starts_with("user_data.")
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
                event_log: false,
                refused: Refused::Unknown,
            }
        }
        Dialect::HarfangLab => {
            // An empty service names no event log (`harfanglab_sigma_empty`).
            let service = service.filter(|s| !s.is_empty());
            // Event log members are Windows fields: a service's or `eventlog`'s, on `windows`.
            let event_log = product == Some(HARFANGLAB_SERVICE_PRODUCT)
                && (service.is_some() || category == Some(HARFANGLAB_EVENT_LOG));
            match (product, category, service) {
                (Some(p), Some(c), _) => Logsource {
                    fields: ctx.catalog.fields(Some(p), Some(c), None),
                    name: name(Some(p), Some(c), service),
                    event_log,
                    // A category beside a service was not tried field by field.
                    refused: if service.is_none() {
                        Refused::Tried
                    } else {
                        Refused::Unknown
                    },
                },
                // A Windows service has the `eventlog` family, and the tenant refuses another field.
                (Some(p), None, Some(s))
                    if p == HARFANGLAB_SERVICE_PRODUCT && HARFANGLAB_SERVICES.contains(&s) =>
                {
                    Logsource {
                        fields: ctx.catalog.harfanglab_service_fields(),
                        name: name(Some(p), None, Some(s)),
                        event_log,
                        refused: Refused::Every,
                    }
                }
                _ => Logsource {
                    event_log,
                    ..Logsource::open()
                },
            }
        }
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

/// A `service` with no `category` is a log source of its own, with the `eventlog` field family
/// ([`fields`]).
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
        harfanglab_service(product, s, sink);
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
    // The tenant's list of log sources is closed, but a category beside a service was not tried.
    let refused = if service.is_none() {
        Severity::Error
    } else {
        Severity::Warning
    };
    let severity = match category {
        Some(c) if HARFANGLAB_PRODUCTLESS.contains(&c.text.as_str()) => Severity::Warning,
        _ => refused,
    };
    if !catalog.has_product(&p.text) {
        sink.suggest(
            code,
            severity,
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
        None if service.is_none() => sink.error(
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
            severity,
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

/// A `service` outside [`HARFANGLAB_SERVICES`] is an error, since the tenant refuses it, unless
/// the tenant's API lists it ([`HARFANGLAB_UNDOCUMENTED_SERVICES`], a warning). A service of the
/// list under a product other than `windows` is a warning: whether the tenant takes it there is
/// unverified.
fn harfanglab_service(product: Option<&Scalar>, service: &Scalar, sink: &mut Sink) {
    let name = service.text.as_str();
    let code = codes::SIGMA_UNKNOWN_LOGSOURCE;
    if HARFANGLAB_SERVICES.contains(&name) {
        if let Some(p) = product
            && p.text != HARFANGLAB_SERVICE_PRODUCT
        {
            sink.warning(
                code,
                service.span,
                format!(
                    "`{}` is a service of `product: windows`, not of `{}`",
                    service.shown(),
                    p.shown()
                ),
            );
        }
        return;
    }
    let (severity, message) = if HARFANGLAB_UNDOCUMENTED_SERVICES.contains(&name) {
        (
            Severity::Warning,
            format!(
                "`{}` is a service HarfangLab's API lists and its documentation does not ({})",
                service.shown(),
                HARFANGLAB_SERVICES.join(", ")
            ),
        )
    } else {
        (
            Severity::Error,
            format!(
                "HarfangLab's tenant refuses the service `{}` ({})",
                service.shown(),
                HARFANGLAB_SERVICES.join(", ")
            ),
        )
    };
    sink.suggest(
        code,
        severity,
        service.span,
        message,
        opentide_core::suggest::closest(name, HARFANGLAB_SERVICES),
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
        // #4205: the eight a HarfangLab 6.3.25 tenant accepts, `defender` and not `windefend`.
        assert_eq!(
            super::HARFANGLAB_SERVICES,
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
    }

    /// Neither a `category` nor a `service`: the error names both.
    #[test]
    fn harfanglab_needs_a_category_or_a_service() {
        let needs = |message: &str, at: &str| {
            vec![(Severity::Error, message.to_owned(), at.to_owned(), None)]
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

    /// #4196: a product or category outside the catalogue is an error, since the tenant's list of
    /// log sources is closed; a warning where nobody tried it: a category the tenant takes with no
    /// product, and any beside a service.
    #[test]
    fn harfanglab_refuses_a_log_source_outside_its_catalogue() {
        let severities = |logsource: &str| {
            harfanglab(logsource)
                .into_iter()
                .map(|f| f.0)
                .collect::<Vec<_>>()
        };
        for refused in [
            "{product: windows, category: dns}",
            "{product: linux, category: filesystem_create}",
            "{product: plan9, category: process_creation}",
            "{product: plan9}",
        ] {
            assert_eq!(severities(refused), [Severity::Error], "{refused}");
        }
        for untried in [
            "{product: windows, category: file_written_antivirus}",
            "{product: linux, category: file_read}",
            "{product: windows, category: dns, service: security}",
            "{product: plan9, service: auditd}",
            "{category: file_read}",
            "{category: process_creation}",
        ] {
            let found = severities(untried);
            assert!(!found.is_empty(), "{untried}");
            assert!(found.iter().all(|s| *s == Severity::Warning), "{untried}");
        }
        assert_eq!(severities("{product: windows, category: file_read}"), []);
    }

    /// #4205: a `service` outside the eight is an error at the service, which the tenant refuses
    /// ("Does not match any known logsource"), with or without a category and with the nearest
    /// listed one; one the tenant's API lists and the documentation does not is a warning, and so
    /// is a listed service under another product than `windows`.
    #[test]
    fn harfanglab_refuses_a_service_it_does_not_list() {
        let list = super::HARFANGLAB_SERVICES.join(", ");
        let refused = |service: &str, suggestion: Option<&str>| {
            vec![(
                Severity::Error,
                format!("HarfangLab's tenant refuses the service `{service}` ({list})"),
                service.to_owned(),
                suggestion.map(str::to_owned),
            )]
        };
        assert_eq!(
            harfanglab("{product: windows, service: windefend}"),
            refused("windefend", None)
        );
        assert_eq!(
            harfanglab("{product: windows, service: securty}"),
            refused("securty", Some("security"))
        );
        assert_eq!(
            harfanglab("{product: windows, category: process_creation, service: Security}"),
            refused("Security", Some("security"))
        );
        for service in ["auditd", "sysmon"] {
            let found = harfanglab(&format!("{{product: windows, service: {service}}}"));
            assert_eq!(found.len(), 1, "{found:?}");
            assert_eq!(found[0].0, Severity::Warning, "{found:?}");
            assert_eq!(
                found[0].1,
                format!(
                    "`{service}` is a service HarfangLab's API lists and its documentation does not ({list})"
                )
            );
        }
        assert_eq!(
            harfanglab("{product: linux, service: security}"),
            [(
                Severity::Warning,
                "`security` is a service of `product: windows`, not of `linux`".to_owned(),
                "security".to_owned(),
                None
            )]
        );
        // Even under a product HarfangLab does not have, the service is still read.
        let unknown = harfanglab("{product: plan9, service: windefend}");
        assert_eq!(unknown.len(), 2, "{unknown:?}");
        // The standard dialect is unchanged: `windefend` is in the SigmaHQ taxonomy.
        let source = "title: t\nlogsource: {product: windows, service: windefend}\ndetection:\n  s:\n    a: 1\n  condition: s\n";
        assert!(
            findings(source, Dialect::Standard)
                .iter()
                .all(|f| f.code != codes::SIGMA_UNKNOWN_LOGSOURCE)
        );
    }

    /// #4205, the fields of a HarfangLab rule. `event_data.` and `user_data.` members are fields
    /// of a Windows service or of `eventlog`, and an error elsewhere (refused on linux and on
    /// `process_creation`). A service with no `category` has the `eventlog` family, and the
    /// tenant refuses another (an error).
    #[test]
    fn harfanglab_scopes_event_log_members_to_a_service_or_eventlog() {
        let unknown_fields = |logsource: &str, field: &str, dialect: Dialect| {
            let source = format!(
                "title: t\nlogsource: {logsource}\ndetection:\n  s:\n    {field}: a\n  condition: s\n"
            );
            findings(&source, dialect)
                .into_iter()
                .filter(|f| f.code == codes::SIGMA_UNKNOWN_FIELD)
                .map(|f| f.severity)
                .collect::<Vec<_>>()
        };
        let pair = "{product: windows, category: process_creation}";
        let service = "{product: windows, service: security}";
        for field in ["event_data.TargetUserName", "user_data.Param1"] {
            for at in [
                service,
                "{product: windows, service: powershell-classic}",
                "{product: windows, category: eventlog}",
                "{product: windows, category: process_creation, service: security}",
            ] {
                assert_eq!(
                    unknown_fields(at, field, Dialect::HarfangLab),
                    [],
                    "{at} {field}"
                );
            }
            for at in [pair, "{product: linux, category: process_creation}"] {
                assert_eq!(
                    unknown_fields(at, field, Dialect::HarfangLab),
                    [Severity::Error],
                    "{at} {field}"
                );
            }
        }
        // Under a category the catalogue's departures stay warnings, and only the prefix with
        // its dot is a member.
        for field in [
            "event_dataTargetUserName",
            "Event_data.X",
            "data.event_data.X",
            "NoSuchField",
        ] {
            assert_eq!(
                unknown_fields(pair, field, Dialect::HarfangLab),
                [Severity::Warning],
                "{field}"
            );
        }
        // A service that is not listed, or under another product, checks no field.
        for at in [
            "{product: windows, service: windefend}",
            "{product: linux, service: security}",
            "{product: linux, service: auditd}",
        ] {
            assert_eq!(unknown_fields(at, "NoSuchField", Dialect::HarfangLab), []);
        }
        // Event log members are Windows fields: a service under another product does not make
        // them fields of a category it lists.
        for at in [
            "{product: linux, category: process_creation, service: auditd}",
            "{product: linux, category: process_creation, service: security}",
        ] {
            assert_eq!(
                unknown_fields(at, "event_data.TargetUserName", Dialect::HarfangLab),
                [Severity::Error],
                "{at}"
            );
        }
        assert_eq!(
            unknown_fields(pair, "event_data.TargetUserName", Dialect::Standard),
            [Severity::Hint]
        );
    }

    /// #4205, #4197, #4199: a Windows service with no `category` has the `eventlog` family the
    /// tenant accepts and the shared families; the tenant refuses any other field (an error).
    #[test]
    fn harfanglab_gives_a_service_alone_the_eventlog_family() {
        let unknown_fields = |logsource: &str, field: &str, dialect: Dialect| {
            let source = format!(
                "title: t\nlogsource: {logsource}\ndetection:\n  s:\n    {field}: a\n  condition: s\n"
            );
            findings(&source, dialect)
                .into_iter()
                .filter(|f| f.code == codes::SIGMA_UNKNOWN_FIELD)
                .map(|f| f.severity)
                .collect::<Vec<_>>()
        };
        let service = "{product: windows, service: security}";
        // Under a service alone: the `eventlog` family the tenant accepts (#4197's recording),
        // the families of `windows/eventlog`, and no other.
        for field in [
            "EventID",
            "LogName",
            "TargetUserName",
            "LogonType",
            "Channel",
            "SubjectUserName",
            "ServiceName",
            "ProcessImage",
            "AgentVersion",
        ] {
            assert_eq!(
                unknown_fields(service, field, Dialect::HarfangLab),
                [],
                "{field}"
            );
        }
        // The seven the tenant refuses on `eventlog` (#4199) are not members.
        for field in [
            "NoSuchField",
            "CommandLine",
            "event_dataTargetUserName",
            "Computer",
            "Keywords",
            "Level",
            "Message",
            "Opcode",
            "Provider",
            "Task",
        ] {
            assert_eq!(
                unknown_fields(service, field, Dialect::HarfangLab),
                [Severity::Error],
                "{field}"
            );
        }
    }
}
