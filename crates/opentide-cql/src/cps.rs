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
//! # Subqueries
//!
//! A subquery that `join`, `defineTable` or `correlate` runs reads its own
//! data ([`READS_ITS_OWN`]): its pins say what that data is, and nothing of
//! the query around it, whose pins say nothing of it. Any other subquery
//! (`selfJoin(where=[{...}])`, an aggregate's `function={...}`) reads the
//! rows of the query it is in. Each is read up to its own first step that
//! brings in fields: the call it is an argument of changes the fields after
//! the call, not the ones inside it, nor the ones its `field=` reads (#4775).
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
//!
//! Verus: out of scope (rule 1): a near-miss heuristic over the vendor's field catalogue: no exact spec ("a good suggestion"), held by unit tests and the public corpus.

use crate::ast;
use crate::catalog::Catalog;
use crate::check::{name_text, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::{bounds, text};
use opentide_core::suggest::Candidates;
use opentide_core::{Diagnostic, Severity, codes, span_to_range};
use opentide_parse::ast::AstNode;
use rowan::TextRange;
use std::collections::HashSet;
use std::sync::OnceLock;

/// The repository views that span several repositories: pinning one says
/// nothing about the data.
const VIEWS: &[&str] = &["search-all"];

/// The shortest field name the Falcon near-miss hint reads: a three-letter name
/// is a near miss of too many others.
const MIN_EVENT_FIELD_LEN: usize = 4;

/// The tags whose pin lets a query fall in a scope this module checks: the CPS tags and
/// `#repo` (CPS scope), and `#event_simpleName` (Falcon events). A query whose text holds none
/// of them is in no scope, whatever else it says, so [`Schema::new`] reads nothing of it.
const SCOPE_TAGS: &[&str] = &["#Vendor", "#event.module", "#repo", "#event_simpleName"];

/// Whether `source` spells one of [`SCOPE_TAGS`]: the pins that [`Schema::pin`] reads are those
/// names exactly (a quoted one included, the quotes only wrapping it), so a text without them
/// pins nothing. One scan for `#`, no allocation.
fn spells_scope_tag(source: &str) -> bool {
    source.match_indices('#').any(|(at, _)| {
        source
            .get(at..)
            .is_some_and(|rest| SCOPE_TAGS.iter().any(|tag| rest.starts_with(tag)))
    })
}

/// The functions whose subquery reads its own data, not the rows of the query it is in.
const READS_ITS_OWN: &[&str] = &["join", "defineTable", "correlate"];

/// How many names the query makes before [`Schema::report`] indexes them instead of searching a list.
const MAX_LISTED: usize = 8;

/// A name the query reads as a field, borrowed from the source.
struct Reference<'s> {
    name: &'s str,
    /// The [`Frame`] it is read in.
    frame: usize,
    /// Where it stands in the text.
    range: TextRange,
    /// The steps that start before this one read the rows first: the name's own place, or the
    /// start of the call that brings in fields and reads the name from the rows it is given
    /// (`join({...}, field=aid)`).
    until: u32,
}

/// What the walk leaves for [`Schema::report`] to read, in the order it met it: whether a name
/// is read as a field, and what a call makes of its arguments, only matters once the pins say
/// the query is in a scope, so the walk keeps the node and no more.
enum Read<'s> {
    /// A name a filter reads, and where it stands.
    Name {
        name: &'s str,
        range: TextRange,
        frame: usize,
    },
    /// A function call, and the [`Frame`] it is in.
    Call(SyntaxNode, usize),
    /// An assignment (`x := ...`).
    Assignment(SyntaxNode),
}

/// What the query, or a subquery that is an argument of a call that brings in fields, says of
/// the data it reads. The query's is the first.
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per kind of pin the scope rule reads, set by the walk"
)]
#[derive(Default)]
struct Frame<'s> {
    /// The frame around this one, and where the call it is an argument of starts: a subquery
    /// that reads the rows of that frame. None for the query, and for one that reads its own.
    outer: Option<(usize, u32)>,
    /// Where the subquery ends.
    end: u32,
    /// The `not`s above the subquery, which negate what the call says and no pin inside it.
    negations: usize,
    /// The start of the first step that brings in fields of names the query
    /// does not spell.
    dynamic_from: Option<u32>,
    vendor_pin: bool,
    module_pin: bool,
    foreign_repo_pin: bool,
    /// It names `#event_simpleName` or `event_simpleName` somewhere.
    falcon_event: bool,
    /// The values of the positive `#event_simpleName=` filters.
    pinned_events: Vec<&'s str>,
}

/// What a name read in a [`Frame`] is checked against.
enum Scope<'c> {
    /// CPS data: the ECS fields.
    Cps,
    /// Falcon events: the fields seen with the pinned ones, prepared for the first name that
    /// needs a near miss, and used for every one after it.
    Events {
        fields: Vec<&'c str>,
        prepared: Option<Candidates>,
    },
    /// Data nothing is known of.
    Unknown,
}

/// What the walk gathers; [`Schema::report`] judges it once the query is read.
pub(crate) struct Schema<'s> {
    /// Whether the query can fall in a scope at all ([`spells_scope_tag`]): when it cannot,
    /// the walk gathers nothing and [`Schema::report`] has nothing to judge.
    enabled: bool,
    /// What the walk met and has not read yet, which [`Schema::report`] reads only when the
    /// pins put the query in a scope.
    pending: Vec<Read<'s>>,
    references: Vec<Reference<'s>>,
    /// The names the query makes; few, so a list, indexed only when [`Schema::report`] judges.
    assigned: Vec<&'s str>,
    /// What the query itself says, by far the most often all there is.
    query: Frame<'s>,
    /// The subqueries with a [`Frame`] of their own, in the order of the walk: frame `i + 1`.
    subqueries: Vec<Frame<'s>>,
    /// The frames of the subqueries the walk is in, the innermost last.
    open: Vec<usize>,
}

impl<'s> Schema<'s> {
    /// The reader of the query `source`, which reads nothing unless the text spells a tag a
    /// scope pins.
    pub(crate) fn new(source: &str) -> Self {
        Self {
            enabled: spells_scope_tag(source),
            pending: Vec::new(),
            references: Vec::new(),
            assigned: Vec::new(),
            query: Frame::default(),
            subqueries: Vec::new(),
            open: Vec::new(),
        }
    }

    fn frame(&self, frame: usize) -> &Frame<'s> {
        frame
            .checked_sub(1)
            .and_then(|i| self.subqueries.get(i))
            .unwrap_or(&self.query)
    }

    fn frame_mut(&mut self, frame: usize) -> &mut Frame<'s> {
        match frame.checked_sub(1) {
            Some(i) if i < self.subqueries.len() => &mut self.subqueries[i],
            _ => &mut self.query,
        }
    }

    /// The frame of `node`, which the walk just entered: the innermost subquery it is in.
    fn enter(&mut self, node: &SyntaxNode) -> usize {
        if self.open.is_empty() {
            return 0;
        }
        let start = u32::from(node.text_range().start());
        while let Some(&last) = self.open.last()
            && self.frame(last).end <= start
        {
            self.open.pop();
        }
        self.open.last().copied().unwrap_or(0)
    }

    /// Opens a [`Frame`] for a subquery that is an argument of a call that brings in fields.
    /// Any other one (an aggregate's) is read as part of the query it is in.
    fn subquery(
        &mut self,
        node: &SyntaxNode,
        ancestors: &[SyntaxNode],
        negations: usize,
        around: usize,
        source: &'s str,
        catalog: &Catalog,
    ) {
        let Some(call) = ancestors
            .iter()
            .rev()
            .take_while(|a| a.kind() != K::SUBQUERY)
            .find_map(|a| ast::FunctionCall::cast(a.clone()))
        else {
            return;
        };
        let name = crate::check::call_name(&call, source);
        if !catalog.function_and_dynamic(name).1 {
            return;
        }
        let own = READS_ITS_OWN.iter().any(|f| f.eq_ignore_ascii_case(name));
        self.subqueries.push(Frame {
            outer: (!own).then(|| (around, u32::from(call.syntax().text_range().start()))),
            end: u32::from(node.text_range().end()),
            negations,
            ..Frame::default()
        });
        self.open.push(self.subqueries.len());
    }

    /// Whether [`Schema::see`] reads a node of this kind.
    pub(crate) fn reads(&self, kind: K) -> bool {
        self.enabled
            && matches!(
                kind,
                K::FIELD_FILTER
                    | K::FUNCTION_CALL
                    | K::ASSIGNMENT
                    | K::REGEX
                    | K::STRING
                    | K::SAVED_QUERY
                    | K::SUBQUERY
            )
    }

    /// Reads a tag or a field name of the walk (the kinds [`Schema::reads`] leaves out, the
    /// most numerous): all it can say is that the query names `#event_simpleName`, which the
    /// text settles before `broken` (whether a parse error is inside the node) is asked.
    pub(crate) fn see_name(
        &mut self,
        node: &SyntaxNode,
        source: &str,
        broken: impl FnOnce(&SyntaxNode) -> bool,
    ) {
        if self.enabled
            && matches!(node.kind(), K::TAG | K::FIELD_NAME)
            && is_event_name_field(text(node, source))
            && !broken(node)
        {
            let frame = self.enter(node);
            self.frame_mut(frame).falcon_event = true;
        }
    }

    /// Reads one node of the walk; `negations` is how many `not` filters and negated calls
    /// stand above it (the walk's summary, so no node scans its ancestors).
    pub(crate) fn see(
        &mut self,
        node: &SyntaxNode,
        ancestors: &[SyntaxNode],
        negations: usize,
        source: &'s str,
        catalog: &Catalog,
    ) {
        if !self.enabled {
            return;
        }
        let frame = self.enter(node);
        match node.kind() {
            K::FIELD_FILTER => {
                if let Some(filter) = ast::FieldFilter::cast(node.clone()) {
                    let negated = negations > self.frame(frame).negations;
                    self.filter(&filter, frame, negated, source, catalog);
                }
            }
            K::SUBQUERY => self.subquery(node, ancestors, negations, frame, source, catalog),
            K::FUNCTION_CALL => self.pending.push(Read::Call(node.clone(), frame)),
            K::ASSIGNMENT => self.pending.push(Read::Assignment(node.clone())),
            K::REGEX => self.named_groups(text(node, source)),
            K::STRING => {
                let t = text(node, source);
                self.named_groups(t);
                if is_event_name_field(unquote(t)) {
                    self.frame_mut(frame).falcon_event = true;
                }
            }
            K::SAVED_QUERY => self.dynamic(node, frame),
            _ => {}
        }
    }

    fn dynamic(&mut self, node: &SyntaxNode, frame: usize) {
        let at = u32::from(node.text_range().start());
        let frame = self.frame_mut(frame);
        frame.dynamic_from = Some(frame.dynamic_from.map_or(at, |d| d.min(at)));
    }

    /// `(?<name>` groups: the fields a regex extracts.
    fn named_groups(&mut self, t: &'s str) {
        let mut rest = t;
        // Each `(` is looked for with a byte search; a text without one (most) is one scan.
        while let Some(open) = rest.find('(') {
            let Some(after) = rest.get(open..).and_then(|r| r.strip_prefix("(?<")) else {
                rest = rest.get(open + 1..).unwrap_or_default();
                continue;
            };
            let end = after
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .unwrap_or(after.len());
            // The name is ASCII, so `end` is a boundary. A look-behind (`(?<=`, `(?<!`)
            // has no name.
            let (name, tail) = after.split_at_checked(end).unwrap_or_default();
            if !name.is_empty() && tail.starts_with('>') {
                self.assigned.push(name);
            }
            rest = after;
        }
    }

    fn filter(
        &mut self,
        filter: &ast::FieldFilter,
        frame: usize,
        negated: bool,
        source: &'s str,
        catalog: &Catalog,
    ) {
        let Some(field) = filter.field() else {
            return;
        };
        let node = field.syntax();
        let name = unquote(text(node, source));
        match field {
            ast::FilterOperand::Tag(_) | ast::FilterOperand::String(_) if name.starts_with('#') => {
                // Only a pin reads the operator: a filter on a plain field does not look for it.
                if !negated && filter.operator().is_some_and(|t| t.kind() == K::EQ) {
                    self.pin(name, filter, frame, source, catalog);
                }
            }
            ast::FilterOperand::FieldName(_) | ast::FilterOperand::String(_) => {
                if is_event_name_field(name) {
                    // `event_simpleName=X`: the FDR field, the same data.
                    self.frame_mut(frame).falcon_event = true;
                } else {
                    self.refer(name, node, frame, None, false);
                }
            }
            _ => {}
        }
    }

    fn pin(
        &mut self,
        tag: &str,
        filter: &ast::FieldFilter,
        frame: usize,
        source: &'s str,
        catalog: &Catalog,
    ) {
        let frame = self.frame_mut(frame);
        let value = filter.value().map(|v| unquote(text(v.syntax(), source)));
        match tag {
            "#Vendor" => frame.vendor_pin = true,
            "#event.module" => frame.module_pin = true,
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
                    frame.foreign_repo_pin = true;
                }
            }
            "#event_simpleName" => {
                frame.falcon_event = true;
                if let Some(v) = value {
                    frame.pinned_events.push(v);
                }
            }
            _ => {}
        }
    }

    /// A name read as a field: kept for [`Schema::report`] in the order of the walk, with the
    /// calls' (`now`: the call's own, already being read).
    fn refer(
        &mut self,
        name: &'s str,
        node: &SyntaxNode,
        frame: usize,
        until: Option<u32>,
        now: bool,
    ) {
        // An array element (`CommandLine[0]`, `related.user[1]`) is read
        // through a name that is not the field's own.
        if name.is_empty() || name.starts_with(['#', '@', '$', '?']) || name.contains('[') {
            return;
        }
        let range = node.text_range();
        if now {
            self.references.push(Reference {
                name,
                frame,
                range,
                until: until.unwrap_or(range.start().into()),
            });
        } else {
            self.pending.push(Read::Name { name, range, frame });
        }
    }

    /// Reads what the walk left, in its order: the names, the calls' arguments and the
    /// assignments.
    fn read_pending(&mut self, source: &'s str, catalog: &Catalog) {
        for read in std::mem::take(&mut self.pending) {
            match read {
                Read::Name { name, range, frame } => {
                    self.references.push(Reference {
                        name,
                        frame,
                        range,
                        until: range.start().into(),
                    });
                }
                Read::Call(node, frame) => {
                    if let Some(call) = ast::FunctionCall::cast(node) {
                        self.call(&call, frame, source, catalog);
                    }
                }
                Read::Assignment(node) => {
                    if let Some(assignment) = ast::Assignment::cast(node)
                        && let Some(field) = assignment.field()
                    {
                        self.assigned.push(unquote(text(field.syntax(), source)));
                    }
                }
            }
        }
    }

    fn call(&mut self, call: &ast::FunctionCall, frame: usize, source: &'s str, catalog: &Catalog) {
        let name = crate::check::call_name(call, source);
        let (function, dynamic) = catalog.function_and_dynamic(name);
        if dynamic {
            self.dynamic(call.syntax(), frame);
        }
        let mut unnamed_taken = false;
        for (arg_name, value) in arguments(call) {
            let parameter = match &arg_name {
                Some(n) => {
                    let n = name_text(n, source);
                    let known = function.and_then(|f| f.parameter(n));
                    if known.is_none() {
                        // `eval(x = ...)`, or a name the catalog lacks: the query makes it.
                        self.assigned.push(n);
                    } else if n.eq_ignore_ascii_case("as")
                        && let Some(v) = &value
                    {
                        self.assigned.push(unquote(text(v, source)));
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
                self.assigned.push(unquote(text(&value, source)));
            }
            if matches!(parameter.ty.as_str(), "field" | "array<field>") {
                // `join`'s `field=` and `parseJson`'s are of the rows the call is given;
                // `key=` and `include=` are of the subquery's, or of a file.
                let before = (dynamic && parameter.name.eq_ignore_ascii_case("field"))
                    .then(|| call.syntax().text_range().start().into());
                self.field_argument(&value, frame, before, source);
            }
        }
    }

    /// The names a `field` parameter's value holds: a bare name, a string, or
    /// an array of them. A pair inside the array (`rename(field=[[old, new]])`)
    /// reads its first name and makes the second.
    fn field_argument(
        &mut self,
        value: &SyntaxNode,
        frame: usize,
        until: Option<u32>,
        source: &'s str,
    ) {
        let is_name =
            |n: &SyntaxNode| matches!(n.kind(), K::FIELD_NAME | K::ARGUMENT_NAME | K::STRING);
        match value.kind() {
            K::FIELD_NAME | K::ARGUMENT_NAME | K::STRING => {
                self.refer(unquote(text(value, source)), value, frame, until, true);
            }
            K::ARRAY => {
                for element in value.children() {
                    if is_name(&element) {
                        self.refer(
                            unquote(text(&element, source)),
                            &element,
                            frame,
                            until,
                            true,
                        );
                    } else if element.kind() == K::ARRAY {
                        let mut names = element.children().filter(is_name);
                        if let Some(read) = names.next() {
                            self.refer(unquote(text(&read, source)), &read, frame, until, true);
                        }
                        for made in names {
                            self.assigned.push(unquote(text(&made, source)));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// The frame and the ones whose rows it reads, innermost first.
    fn rows_of(&self, frame: usize) -> impl Iterator<Item = &Frame<'s>> {
        std::iter::successors(Some(self.frame(frame)), |f| {
            f.outer.map(|(around, _)| self.frame(around))
        })
    }

    /// Whether the frame reads CPS data (see the module documentation).
    fn cps_scope(&self, frame: usize) -> bool {
        self.rows_of(frame)
            .any(|f| f.vendor_pin || f.module_pin || f.foreign_repo_pin)
            && !self.rows_of(frame).any(|f| f.falcon_event)
    }

    /// The frame whose scope is the frame's: itself, or, for a subquery that says nothing of the
    /// rows it reads, the nearest one around it that does. So each frame's pins are read once.
    fn speaker(&self, mut frame: usize) -> usize {
        loop {
            let f = self.frame(frame);
            let says = f.vendor_pin
                || f.module_pin
                || f.foreign_repo_pin
                || f.falcon_event
                || !f.pinned_events.is_empty();
            match f.outer {
                Some((around, _)) if !says => frame = around,
                _ => return frame,
            }
        }
    }

    /// What a name read in the frame is checked against, from the frame's own events: a
    /// subquery's `#event_simpleName=` narrows the rows of the query it is in.
    fn scope<'c>(&self, frame: usize, catalog: &'c Catalog) -> Scope<'c> {
        if self.cps_scope(frame) {
            return Scope::Cps;
        }
        let events = self.pinned_catalogued_events(frame, catalog);
        if events.is_empty() {
            return Scope::Unknown;
        }
        Scope::Events {
            fields: events
                .iter()
                .flat_map(|e| e.fields.iter())
                .chain(&catalog.common_fields)
                .map(String::as_str)
                .collect(),
            prepared: None,
        }
    }

    /// Whether a name in the frame may be one a step that starts before `until` brought in: a
    /// step of the frame, or one of the frames around it before the call the subquery is in.
    fn after_a_dynamic_step(&self, frame: usize, until: u32) -> bool {
        let mut until = until;
        let mut frame = self.frame(frame);
        loop {
            if frame.dynamic_from.is_some_and(|from| from < until) {
                return true;
            }
            let Some((around, call)) = frame.outer else {
                return false;
            };
            until = call;
            frame = self.frame(around);
        }
    }

    /// The findings, once the whole query is read.
    pub(crate) fn report(mut self, source: &'s str, catalog: &Catalog, out: &mut Vec<Diagnostic>) {
        if !self.enabled {
            return;
        }
        let mut query = self.scope(0, catalog);
        let mut subqueries: Vec<Scope<'_>> = (1..=self.subqueries.len())
            .map(|frame| self.scope(frame, catalog))
            .collect();
        if std::iter::once(&query)
            .chain(&subqueries)
            .all(|scope| matches!(scope, Scope::Unknown))
        {
            return;
        }
        self.read_pending(source, catalog);
        // A few names are searched as a list; many are indexed.
        let indexed: Option<HashSet<&str>> =
            (self.assigned.len() > MAX_LISTED).then(|| self.assigned.iter().copied().collect());
        let assigned = |name: &str| match &indexed {
            Some(set) => set.contains(name),
            None => self.assigned.contains(&name),
        };
        for reference in &self.references {
            let name = reference.name;
            let scope = match self.speaker(reference.frame).checked_sub(1) {
                Some(i) => subqueries.get_mut(i),
                None => Some(&mut query),
            };
            let Some(scope) = scope.filter(|scope| !matches!(scope, Scope::Unknown)) else {
                continue;
            };
            if self.after_a_dynamic_step(reference.frame, reference.until)
                || name.starts_with("Vendor.")
                || assigned(name)
            {
                continue;
            }
            out.extend(match scope {
                Scope::Cps => cps_finding(reference, source, catalog),
                Scope::Events { fields, prepared } => {
                    event_finding(reference, fields, prepared, source, catalog)
                }
                Scope::Unknown => None,
            });
        }
    }

    /// The catalogued events every pinned `#event_simpleName=` of the frame names: none
    /// when it pins no event, or one the catalog lacks (its fields are unknown).
    fn pinned_catalogued_events<'c>(
        &self,
        frame: usize,
        catalog: &'c Catalog,
    ) -> Vec<&'c crate::catalog::Event> {
        let events: Option<Vec<_>> = self
            .frame(frame)
            .pinned_events
            .iter()
            .map(|&name| (!name.contains('*')).then(|| catalog.event(name)).flatten())
            .collect();
        events.unwrap_or_default()
    }
}

/// The arguments of a call: `(name node, value node)`, the name absent when the argument has
/// none; [`crate::check::call_arguments`] read off the children directly, with no typed node
/// made for each operand and no list kept.
fn arguments(
    call: &ast::FunctionCall,
) -> impl Iterator<Item = (Option<SyntaxNode>, Option<SyntaxNode>)> {
    call.arguments()
        .into_iter()
        .flat_map(|list| list.call_arguments())
        .map(|argument| match argument {
            ast::CallArgument::NamedArgument(named) => {
                let mut operands = named
                    .syntax()
                    .children()
                    .filter(|n| ast::NamedArgumentOperand::can_cast(n.kind()));
                (operands.next(), operands.next())
            }
            ast::CallArgument::Argument(plain) => (
                None,
                plain
                    .syntax()
                    .children()
                    .find(|n| ast::AttributedExpr::can_cast(n.kind())),
            ),
        })
}

fn is_event_name_field(name: &str) -> bool {
    name == "#event_simpleName" || name == "event_simpleName"
}

/// `cql_unknown_field`: `name` at the root of CPS data is a near miss of an ECS field.
fn cps_finding(reference: &Reference, source: &str, catalog: &Catalog) -> Option<Diagnostic> {
    let name = reference.name;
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
            span_to_range(source, bounds(reference.range)),
        )
        .with_suggestion(suggestion),
    )
}

/// `cql_event_field_near_miss`: `name` is a near miss of a field seen with the pinned events.
fn event_finding(
    reference: &Reference,
    seen: &[&str],
    prepared: &mut Option<Candidates>,
    source: &str,
    catalog: &Catalog,
) -> Option<Diagnostic> {
    let name = reference.name;
    // Falcon sensor fields are flat; a dotted name (`parent.FileName`,
    // `RemoteAddressIP4.org`) is one a function made: `correlate()`'s query
    // names, `ipLocation()`, a `prefix=`.
    if name.contains('.')
        || name.chars().count() < MIN_EVENT_FIELD_LEN
        || catalog.field(name).is_some()
        // Every name of `seen` is one of these: the fields of the catalogued events, and the
        // common fields.
        || event_field_names().contains(name)
    {
        return None;
    }
    // [`suggest::closest`] over `seen`, with the candidates prepared once per query.
    let candidates = prepared.get_or_insert_with(|| Candidates::new(seen.iter().copied()));
    let suggestion = *seen.get(candidates.closest(name)?)?;
    Some(
        Diagnostic::warning(
            codes::CQL_EVENT_FIELD_NEAR_MISS,
            format!(
                "`{name}` is not a field seen with the pinned #event_simpleName; did you mean `{suggestion}`? (the catalog lists the fields public queries read, not the event schema)"
            ),
            span_to_range(source, bounds(reference.range)),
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

#[cfg(test)]
mod tests {
    use super::{Schema, spells_scope_tag};

    /// The gate reads the scope tags as written, a quoted one included, and nothing else: a
    /// query without one gathers nothing.
    #[test]
    fn only_a_spelled_scope_tag_enables_the_schema() {
        for source in [
            "#Vendor = x",
            "\"#event.module\" = y",
            "a = 1 | #repo = base_sensor",
            "#event_simpleName = ProcessRollup2",
        ] {
            assert!(spells_scope_tag(source), "{source}");
            assert!(Schema::new(source).enabled, "{source}");
        }
        for source in ["a = 1", "#vendor = x", "# Vendor = x", "#type = y", ""] {
            assert!(!spells_scope_tag(source), "{source}");
            assert!(!Schema::new(source).enabled, "{source}");
        }
    }
}
