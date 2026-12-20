//! Field-name checks for the two kinds of data a CQL query reads: third-party
//! data parsed to the CrowdStrike Parsing Standard (CPS), and Falcon sensor
//! events.
//!
//! LogScale is schemaless: a field is never *unknown*, so neither check says
//! a name does not exist. Both report a **near miss** of a name the standard
//! or the catalog knows, and nothing else (precision over recall).
//!
//! # When a query reads CPS data
//!
//! CPS (<https://developer.crowdstrike.com/ngsiem/cps/overview/>) is ECS at the
//! root of the event, vendor-only fields under `Vendor.`, and the tags
//! `#Vendor`, `#event.module`, `#event.kind`, `#event.outcome` and
//! `#observer.type`. A query is in **CPS scope** when
//!
//! 1. it pins `#Vendor` or `#event.module` (a positive `=` filter, not under
//!    `not`), or pins `#repo` to a literal repository the catalog does not list
//!    as CrowdStrike-managed (`#repo`'s `values`; a view such as `search-all`
//!    spans several and pins nothing), and
//! 2. it does not mention `#event_simpleName` or `event_simpleName` anywhere
//!    (a pinned Falcon event is sensor data, not CPS).
//!
//! In scope, a field at the ECS root that is a near miss of an ECS field
//! ([`opentide_ecs::unknown_field`], which applies ECS's own precision rules:
//! only under an ECS field set, never under an object or a custom-allowed
//! field) is `cql_unknown_field`, a warning with the field it likely meant. CPS
//! extends ECS with names that carry a capital letter from the point they
//! differ (`observer.Fictional_field`, `Parser.version`): those, `Vendor.*`,
//! `@*` and `#*` names, and any name the catalog lists, are never reported.
//!
//! CPS's `observer.type` list is not checked: CrowdStrike publishes it as "a
//! non-exhaustive list of values" (`/ngsiem/cps/observer-type/`), so no value
//! is wrong.
//!
//! # When a query reads Falcon events
//!
//! When every `#event_simpleName=` the query pins is an event the catalog has,
//! a field that is a near miss ([`opentide_core::suggest::closest`], the house
//! threshold: a third of the length) of the fields seen with those events or of
//! `common_fields`, and is not itself one of them nor a field of any other
//! catalogued event or of the field catalog, is `cql_event_field_near_miss`: a
//! hint, never a warning, since the lists are what public queries read and
//! not the event schema.
//!
//! # Which names are read
//!
//! A name is read where the query uses it as a field: the left of a filter
//! (`process.nmae = x`), and an argument a parameter of type `field` or
//! `array<field>` takes (`groupBy(field=[process.nmae])`). Anything else, a
//! free-text word or a value, is not a field.
//!
//! # Names the query makes
//!
//! A name the query itself assigns is never reported: `x := ...` (also inside
//! `[...]` and `case`/`match`), `as=x`, the names an `eval(x = ...)` or any
//! unknown named argument gives, and the named groups of a regex
//! (`(?<x>...)`, in a regex literal or a string). Data-dependent names come
//! from a function that parses text into fields (the `parsing` category, or a
//! `prefix` parameter) or joins another source (`join`, `match`, ...), or from
//! a saved search: no name after the first such step is read, because it may
//! be one of the fields the step made.

use crate::ast;
use crate::catalog::Catalog;
use crate::check::{call_arguments, name_text, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::{range, text};
use opentide_core::{Diagnostic, Severity, codes, suggest};
use opentide_parse::ast::AstNode;
use std::collections::HashSet;
use std::sync::OnceLock;

/// The repository views that span several repositories: pinning one says
/// nothing about the data.
const VIEWS: &[&str] = &["search-all"];

/// Functions that bring in fields whose names the query does not spell, besides
/// the `parsing` category and the functions with a `prefix` parameter.
const DYNAMIC_FUNCTIONS: &[&str] = &[
    "join",
    "selfjoin",
    "selfjoinfilter",
    "match",
    "correlate",
    "definetable",
    "readfile",
];

/// The shortest field name the Falcon near-miss hint reads: a three-letter name
/// is a near miss of too many others.
const MIN_EVENT_FIELD_LEN: usize = 4;

/// A name the query reads as a field.
struct Reference {
    name: String,
    node: SyntaxNode,
    /// Where it stands in the text.
    offset: u32,
}

/// What the walk gathers; [`Schema::report`] judges it once the query is read.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per kind of pin the scope rule reads, set by the walk"
)]
pub(crate) struct Schema {
    references: Vec<Reference>,
    assigned: HashSet<String>,
    /// The start of the first step that brings in fields of names the query
    /// does not spell.
    dynamic_from: Option<u32>,
    vendor_pin: bool,
    module_pin: bool,
    foreign_repo_pin: bool,
    /// The query names `#event_simpleName` or `event_simpleName` somewhere.
    falcon_event: bool,
    /// The values of the positive `#event_simpleName=` filters.
    pinned_events: Vec<String>,
}

impl Schema {
    /// Whether [`Schema::see`] reads a node of this kind.
    pub(crate) fn reads(kind: K) -> bool {
        matches!(
            kind,
            K::FIELD_FILTER
                | K::FUNCTION_CALL
                | K::ASSIGNMENT
                | K::REGEX
                | K::STRING
                | K::TAG
                | K::FIELD_NAME
                | K::SAVED_QUERY
        )
    }

    /// Reads one node of the walk; `negated` when a `not` filter or a negated
    /// call stands above it (the walk's summary, so no node scans its ancestors).
    pub(crate) fn see(
        &mut self,
        node: &SyntaxNode,
        negated: bool,
        source: &str,
        catalog: &Catalog,
    ) {
        match node.kind() {
            K::FIELD_FILTER => {
                if let Some(filter) = ast::FieldFilter::cast(node.clone()) {
                    self.filter(&filter, negated, source, catalog);
                }
            }
            K::FUNCTION_CALL => {
                if let Some(call) = ast::FunctionCall::cast(node.clone()) {
                    self.call(&call, source, catalog);
                }
            }
            K::ASSIGNMENT => {
                if let Some(assignment) = ast::Assignment::cast(node.clone())
                    && let Some(field) = assignment.field()
                {
                    self.assigned
                        .insert(unquote(text(field.syntax(), source)).to_owned());
                }
            }
            K::REGEX => self.named_groups(text(node, source)),
            K::STRING => {
                let t = text(node, source);
                self.named_groups(t);
                self.mention(unquote(t));
            }
            K::TAG | K::FIELD_NAME => self.mention(text(node, source)),
            K::SAVED_QUERY => self.dynamic(node),
            _ => {}
        }
    }

    fn mention(&mut self, name: &str) {
        if is_event_name_field(name) {
            self.falcon_event = true;
        }
    }

    fn dynamic(&mut self, node: &SyntaxNode) {
        let at = u32::from(node.text_range().start());
        self.dynamic_from = Some(self.dynamic_from.map_or(at, |d| d.min(at)));
    }

    /// `(?<name>` groups: the fields a regex extracts.
    fn named_groups(&mut self, t: &str) {
        let mut rest = t;
        while let Some((_, after)) = rest.split_once("(?<") {
            let end = after
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(after.len());
            // The name is ASCII, so `end` is a boundary. A look-behind (`(?<=`, `(?<!`)
            // has no name.
            let (name, tail) = after.split_at_checked(end).unwrap_or_default();
            if !name.is_empty() && tail.starts_with('>') {
                self.assigned.insert(name.to_owned());
            }
            rest = after;
        }
    }

    fn filter(
        &mut self,
        filter: &ast::FieldFilter,
        negated: bool,
        source: &str,
        catalog: &Catalog,
    ) {
        let Some(field) = filter.field() else {
            return;
        };
        let node = field.syntax();
        let name = unquote(text(node, source));
        let equals = filter.operator().is_some_and(|t| t.kind() == K::EQ);
        match field {
            ast::FilterOperand::Tag(_) | ast::FilterOperand::String(_) if name.starts_with('#') => {
                if equals && !negated {
                    self.pin(name, filter, source, catalog);
                }
            }
            ast::FilterOperand::FieldName(_) | ast::FilterOperand::String(_) => {
                if is_event_name_field(name) {
                    // `event_simpleName=X`: the FDR field, the same data.
                    self.falcon_event = true;
                } else {
                    self.refer(name, node);
                }
            }
            _ => {}
        }
    }

    fn pin(&mut self, tag: &str, filter: &ast::FieldFilter, source: &str, catalog: &Catalog) {
        let value = filter.value().map(|v| unquote(text(v.syntax(), source)));
        match tag {
            "#Vendor" => self.vendor_pin = true,
            "#event.module" => self.module_pin = true,
            "#repo" => {
                let managed = catalog
                    .field("#repo")
                    .is_some_and(|f| value.is_some_and(|v| f.values.iter().any(|m| m == v)));
                if let Some(v) = value
                    && !v.is_empty()
                    && !v.contains('*')
                    && !managed
                    && !VIEWS.contains(&v)
                {
                    self.foreign_repo_pin = true;
                }
            }
            "#event_simpleName" => {
                self.falcon_event = true;
                if let Some(v) = value {
                    self.pinned_events.push(v.to_owned());
                }
            }
            _ => {}
        }
    }

    fn refer(&mut self, name: &str, node: &SyntaxNode) {
        // An array element (`CommandLine[0]`, `related.user[1]`) is read
        // through a name that is not the field's own.
        if name.is_empty() || name.starts_with(['#', '@', '$', '?']) || name.contains('[') {
            return;
        }
        self.references.push(Reference {
            name: name.to_owned(),
            node: node.clone(),
            offset: u32::from(node.text_range().start()),
        });
    }

    fn call(&mut self, call: &ast::FunctionCall, source: &str, catalog: &Catalog) {
        let name = crate::check::call_name(call, source);
        let function = catalog.function(name);
        if let Some(f) = function
            && (f.category.iter().any(|c| c == "parsing")
                || f.parameters.iter().any(|p| p.name == "prefix")
                || DYNAMIC_FUNCTIONS.contains(&f.name.to_ascii_lowercase().as_str()))
        {
            self.dynamic(call.syntax());
        }
        let mut unnamed_taken = false;
        for (arg_name, value) in call_arguments(call) {
            let parameter = match &arg_name {
                Some(n) => {
                    let n = name_text(n, source);
                    let known = function.and_then(|f| f.parameter(n));
                    if known.is_none() {
                        // `eval(x = ...)`, or a name the catalog lacks: the query makes it.
                        self.assigned.insert(n.to_owned());
                    } else if n.eq_ignore_ascii_case("as")
                        && let Some(v) = &value
                    {
                        self.assigned.insert(unquote(text(v, source)).to_owned());
                    }
                    known
                }
                None => {
                    let p = function.and_then(|f| f.unnamed_parameter());
                    let take = p.filter(|p| p.multi || !unnamed_taken);
                    unnamed_taken = true;
                    take
                }
            };
            let (Some(parameter), Some(value)) = (parameter, value) else {
                continue;
            };
            if parameter.name.eq_ignore_ascii_case("as") {
                self.assigned
                    .insert(unquote(text(&value, source)).to_owned());
            }
            if matches!(parameter.ty.as_str(), "field" | "array<field>") {
                self.field_argument(&value, source);
            }
        }
    }

    /// The names a `field` parameter's value holds: a bare name, a string, or
    /// an array of them. A pair inside the array (`rename(field=[[old, new]])`)
    /// reads its first name and makes the second.
    fn field_argument(&mut self, value: &SyntaxNode, source: &str) {
        let is_name =
            |n: &SyntaxNode| matches!(n.kind(), K::FIELD_NAME | K::ARGUMENT_NAME | K::STRING);
        match value.kind() {
            K::FIELD_NAME | K::ARGUMENT_NAME | K::STRING => {
                self.refer(unquote(text(value, source)), value);
            }
            K::ARRAY => {
                for element in value.children() {
                    if is_name(&element) {
                        self.refer(unquote(text(&element, source)), &element);
                    } else if element.kind() == K::ARRAY {
                        let mut names = element.children().filter(is_name);
                        if let Some(read) = names.next() {
                            self.refer(unquote(text(&read, source)), &read);
                        }
                        for made in names {
                            self.assigned
                                .insert(unquote(text(&made, source)).to_owned());
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Whether the query reads CPS data (see the module documentation).
    fn cps_scope(&self) -> bool {
        (self.vendor_pin || self.module_pin || self.foreign_repo_pin) && !self.falcon_event
    }

    /// The findings, once the whole query is read.
    pub(crate) fn report(self, source: &str, catalog: &Catalog, out: &mut Vec<Diagnostic>) {
        let cps = self.cps_scope();
        let events = self.pinned_catalogued_events(catalog);
        if !cps && events.is_empty() {
            return;
        }
        let fields: Vec<&str> = events
            .iter()
            .flat_map(|e| e.fields.iter())
            .chain(&catalog.common_fields)
            .map(String::as_str)
            .collect();
        for reference in &self.references {
            let name = reference.name.as_str();
            if reference.offset >= self.dynamic_from.unwrap_or(u32::MAX)
                || name.starts_with("Vendor.")
                || self.assigned.contains(name)
            {
                continue;
            }
            if cps {
                if let Some(d) = cps_finding(reference, source, catalog) {
                    out.push(d);
                }
            } else if let Some(d) = event_finding(reference, &fields, source, catalog) {
                out.push(d);
            }
        }
    }

    /// The catalogued events every pinned `#event_simpleName=` names: none when
    /// the query pins no event, or one the catalog lacks (its fields are unknown).
    fn pinned_catalogued_events<'c>(&self, catalog: &'c Catalog) -> Vec<&'c crate::catalog::Event> {
        let events: Option<Vec<_>> = self
            .pinned_events
            .iter()
            .map(|name| (!name.contains('*')).then(|| catalog.event(name)).flatten())
            .collect();
        events.unwrap_or_default()
    }
}

fn is_event_name_field(name: &str) -> bool {
    name == "#event_simpleName" || name == "event_simpleName"
}

/// `cql_unknown_field`: `name` at the root of CPS data is a near miss of an ECS field.
fn cps_finding(reference: &Reference, source: &str, catalog: &Catalog) -> Option<Diagnostic> {
    let name = reference.name.as_str();
    // CPS's own extension of ECS: a capital letter where the name leaves the schema.
    let custom = name
        .split('.')
        .skip(1)
        .any(|segment| segment.starts_with(|c: char| c.is_ascii_uppercase()));
    if custom || catalog.field(name).is_some() {
        return None;
    }
    let suggestion = opentide_ecs::unknown_field(name)?;
    Some(
        Diagnostic::warning(
            codes::CQL_UNKNOWN_FIELD,
            format!(
                "`{name}` is not an ECS {} field, which the CrowdStrike Parsing Standard keeps at the root of the event; did you mean `{suggestion}`? (vendor fields live under `Vendor.`; LogScale accepts any name, so this is a warning)",
                opentide_ecs::version()
            ),
            range(source, &reference.node),
        )
        .with_suggestion(suggestion),
    )
}

/// `cql_event_field_near_miss`: `name` is a near miss of a field seen with the pinned events.
fn event_finding(
    reference: &Reference,
    seen: &[&str],
    source: &str,
    catalog: &Catalog,
) -> Option<Diagnostic> {
    let name = reference.name.as_str();
    // Falcon sensor fields are flat; a dotted name (`parent.FileName`,
    // `RemoteAddressIP4.org`) is one a function made: `correlate()`'s query
    // names, `ipLocation()`, a `prefix=`.
    if name.contains('.')
        || name.chars().count() < MIN_EVENT_FIELD_LEN
        || seen.contains(&name)
        || catalog.field(name).is_some()
        || event_field_names().contains(name)
    {
        return None;
    }
    let suggestion = suggest::closest(name, seen.iter().copied())?;
    Some(
        Diagnostic::warning(
            codes::CQL_EVENT_FIELD_NEAR_MISS,
            format!(
                "`{name}` is not a field seen with the pinned #event_simpleName; did you mean `{suggestion}`? (the catalog lists the fields public queries read, not the event schema)"
            ),
            range(source, &reference.node),
        )
        .with_severity(Severity::Hint)
        .with_suggestion(suggestion),
    )
}

/// Every field any catalogued event is seen with, and the common fields.
fn event_field_names() -> &'static HashSet<&'static str> {
    static NAMES: OnceLock<HashSet<&'static str>> = OnceLock::new();
    NAMES.get_or_init(|| {
        let catalog = Catalog::cached();
        catalog
            .events
            .iter()
            .flat_map(|e| e.fields.iter())
            .chain(&catalog.common_fields)
            .map(String::as_str)
            .collect()
    })
}
