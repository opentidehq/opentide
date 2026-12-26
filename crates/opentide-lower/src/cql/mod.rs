//! The CrowdStrike Query Language (CQL) as a module of the detection MIR.
//!
//! The vendor's meaning is data, in `data/catalogs/cql/mir/`. This module reads
//! the tree and makes the parts. A query is a pipeline over the events of the
//! repositories it runs on, which the module reads as the source `events`.
//!
//! What is lowered is the plain tree of `opentide_cql::reading`. Two things
//! still walk the parser's tree: `outline`, to tell the session what is there,
//! and `saved`, to write a saved search out in the place of its call.
//!
//! Verus: pending #5245

mod aggregate;
mod array;
mod asks;
mod branch;
mod buckets;
mod call;
mod compute;
mod correlate;
mod expr;
mod fields;
mod filter;
#[cfg(verus_keep_ghost)]
pub mod flow;
mod format;
mod groups;
#[cfg(verus_keep_ghost)]
pub mod held;
mod join;
mod json;
mod matches;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod names;
mod reshape;
mod saved;
mod sequences;
#[cfg(verus_keep_ghost)]
pub mod stages;
mod stats;
mod steps;
mod strings;
mod text;
mod transform;
mod values;
mod wide;

use std::collections::BTreeMap;
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::reading::{self, Pipeline, Stage, Step, span};
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_mir::Kind as Is;
use opentide_parse::ast::AstNode;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Argument, Boxed, From, Json, Limit, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::plans;
use crate::words::BoxRows;

use names::Names;
pub use saved::Definitions;

/// How deep filters, expressions, branches and subqueries are read before the
/// rest is one box. A module may nest 400 deep, but a debug build checks a
/// deep one only on a large stack: at this depth a 1 MiB stack holds it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
const DEPTH: usize = 16;
/// The most plans that nest in one before it gets a name.
const PLANS: usize = 20;

/// The events a search reads.
const SOURCE: &str = "events";

/// How many events a search without an aggregate function shows.
const TAIL: u32 = 200;

static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
    Profile::read(&[
        opentide_dataset::text!("data/catalogs/cql/mir/profile.toml"),
        opentide_dataset::text!("data/catalogs/cql/mir/operators.toml"),
        opentide_dataset::text!("data/catalogs/cql/mir/functions.toml"),
    ])
});

/// The profile of CQL.
///
/// # Errors
///
/// When the data this crate carries does not read, which is a bug of the data.
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    PROFILE.as_ref()
}

/// A CQL query as a module. A call of a saved search that `definitions` has is
/// read as the stages of that search.
///
/// # Errors
///
/// When the query does not parse, has nothing to run, or is too long to say
/// places in.
pub fn lower(query: &str, definitions: &Definitions) -> Result<Lowered, Refused> {
    let (tree, parse) = opentide_cql::parser::parse(query);
    if let Some(error) = parse.errors.first() {
        let at = ByteSpan::new(usize::from(error.gap.start()), usize::from(error.gap.end()));
        return Err(Refused::Syntax(Some(at), error.message.clone()));
    }
    let Some(pipeline) = reading::pipeline(query, &tree) else {
        return Err(Refused::Empty);
    };
    if pipeline.steps.is_empty() {
        return Err(Refused::Empty);
    }
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.to_string()))?;
    let saved = saved::Saved::of(query, &tree, definitions);
    let mut of = Lowerer::new(profile, query, &saved, None);
    let done = of.read_query(&tree, &pipeline);
    // A stage that adds all columns of a file was met. What the query reads of
    // them is known now, so it is lowered again with that.
    let files = match of.reads.into_reads() {
        reads if reads.open.is_empty() => return done,
        reads => reads.files(),
    };
    Lowerer::new(profile, query, &saved, Some(files)).read_query(&tree, &pipeline)
}

/// Whether more than [`PLANS`] plans nest, by the inputs of the nodes.
fn deep(plan: &Json) -> bool {
    let mut level = vec![plan];
    for _ in 0..PLANS {
        let mut below = Vec::new();
        for node in level {
            let Is::Object(members) = &node.kind else {
                continue;
            };
            for (name, value) in members {
                match (name.as_str(), &value.kind) {
                    ("input" | "left" | "right" | "plan", _) => below.push(value),
                    ("inputs", Is::List(all)) => below.extend(all),
                    _ => {}
                }
            }
        }
        if below.is_empty() {
            return false;
        }
        level = below;
    }
    true
}

/// Whether a stage makes rows of its own, which are then the events.
fn makes_events(step: &Step) -> bool {
    let Stage::Call(call) = &step.is else {
        return false;
    };
    matches!(call.name.as_str(), "createEvents" | "readFile")
}

/// The calls in a text: the query's, or that of a saved search.
#[derive(Clone, Copy)]
struct Written<'a> {
    calls: &'a saved::Calls,
    all: &'a [saved::Expansion],
}

impl<'a> Written<'a> {
    /// The text that a call in this one was written out to.
    fn called(self, at: usize) -> Option<(&'a saved::Expansion, Self)> {
        let one = self.all.get(*self.calls.get(&at)?.as_ref().ok()?)?;
        let inner = Self {
            calls: &one.calls,
            ..self
        };
        Some((one, inner))
    }

    /// Whether a stage, or a saved search it calls, has a search that names no
    /// field.
    fn searches(self, step: &Step) -> bool {
        step.searches
            || step.calls.iter().any(|&at| {
                self.called(at)
                    .is_some_and(|(one, inner)| one.steps.iter().any(|s| inner.searches(s)))
            })
    }

    /// Whether a stage, or a saved search it calls, may read which order the rows
    /// stand in. A name of such a function in its text says that it may.
    fn reads_order(self, text: &str, step: &Step) -> bool {
        let written = text.get(step.at.start..step.at.end).unwrap_or_default();
        let written = written.to_ascii_lowercase();
        transform::READ_ORDER.iter().any(|f| written.contains(f))
            || step.calls.iter().any(|&at| {
                self.called(at).is_some_and(|(one, inner)| {
                    one.steps.iter().any(|s| inner.reads_order(&one.text, s))
                })
            })
    }

    /// Whether a stage changes the rows, so that free text no longer searches
    /// them as they are.
    fn changes(self, step: &Step) -> bool {
        match step.is {
            // A filter adds the columns of the named groups of an expression.
            Stage::Filter(_) => step.groups,
            Stage::Saved => match self.called(step.at.start) {
                Some((one, inner)) => one.steps.iter().any(|s| inner.changes(s)),
                None => true,
            },
            _ => !makes_events(step),
        }
    }
}

/// Tells the session what the tree has, before anything is made of it.
fn outline(s: &mut Session<'_>, tree: &SyntaxNode) {
    for node in tree.descendants() {
        match node.kind() {
            SyntaxKind::PIPELINE => {
                let nested = node
                    .parent()
                    .is_some_and(|p| p.kind() == SyntaxKind::SUBQUERY);
                let Some(pipeline) = ast::Pipeline::cast(node) else {
                    continue;
                };
                for step in pipeline.steps() {
                    match step {
                        // In a subquery it is the list of an aggregation.
                        ast::Step::StatsShorthand(_) if nested => {}
                        ast::Step::Filter(f) => {
                            s.stage(span(reading::unparen(f).syntax()));
                        }
                        other => s.stage(span(other.syntax())),
                    }
                }
            }
            SyntaxKind::AND_FILTER | SyntaxKind::OR_FILTER => {
                let same = node.kind();
                let above = node
                    .ancestors()
                    .skip(1)
                    .find(|a| a.kind() != SyntaxKind::PARENTHESIZED_FILTER);
                if above.is_some_and(|a| a.kind() == same) {
                    continue;
                }
                let at = span(&node);
                let what = if same == SyntaxKind::AND_FILTER {
                    Connective::All
                } else {
                    Connective::Any
                };
                let parts: Vec<ByteSpan> = ast::Filter::cast(node)
                    .map(|f| reading::flatten(&f))
                    .unwrap_or_default()
                    .iter()
                    .map(|f| span(f.syntax()))
                    .collect();
                s.connective(at, what, &parts);
            }
            SyntaxKind::NOT_FILTER => {
                let at = span(&node);
                if let Some(operand) = ast::NotFilter::cast(node).and_then(|n| n.operand()) {
                    let of = span(reading::unparen(operand).syntax());
                    s.connective(at, Connective::Not, &[of]);
                }
            }
            SyntaxKind::NEGATED_FUNCTION_CALL => {
                let at = span(&node);
                if let Some(call) = ast::NegatedFunctionCall::cast(node).and_then(|n| n.function())
                {
                    s.connective(at, Connective::Not, &[span(call.syntax())]);
                }
            }
            _ => {}
        }
    }
}

/// What a lowering keeps as it goes.
#[verus_verify]
struct Lowerer<'q> {
    s: Session<'q>,
    /// The text being lowered: the query's, or a saved search's.
    query: &'q str,
    /// The text of the query.
    whole: &'q str,
    /// The saved searches it calls, written out.
    saved: &'q saved::Saved,
    /// The calls in the text being lowered.
    calls: &'q saved::Calls,
    /// What tells a place in that text from one in another.
    base: usize,
    profile: &'static Profile,
    /// How deep in filters, expressions, branches and subqueries.
    depth: usize,
    /// The tables `defineTable()` made.
    tables: BTreeMap<String, join::Table>,
    /// How many names were made up.
    names: usize,
    /// How many columns that rows are ordered by.
    orders: usize,
    /// Whether a later stage reads which order the rows stand in.
    ahead: bool,
    /// Whether the module says how many elements of an array it reads.
    arrays: bool,
    /// What is read after each stage that adds all columns of a file.
    reads: wide::Kept,
    /// The columns of those files that the query reads, once that is known.
    files: Option<wide::Files>,
}

/// Where the event a row was made from is: a free-text search reads no field
/// that the pipeline added, and those it removed.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum Event {
    /// The row is still the event.
    #[default]
    Row,
    /// Its values are in the column [`KEPT`].
    Kept,
    /// Nowhere: a stage made other rows.
    Lost,
}

/// The column that keeps the values of an event for a later free-text search.
const KEPT: &str = "$event";

/// A name of the query that stands for an element of a list.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
struct Element {
    name: String,
    /// The element's name in the module.
    element: String,
}

#[verus_verify]
impl Clone for Element {
    #[verus_spec(r =>
        ensures
            r == *self,
    )]
    fn clone(&self) -> Self {
        Self {
            name: self.name.clone(),
            element: self.element.clone(),
        }
    }
}

/// What the lowering knows of the columns a pipeline has made.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Default)]
struct Columns {
    /// Those the query wrote: a name among them is read as it is, also
    /// `@timestamp`.
    made: Names,
    /// Those that hold a number.
    numbers: Names,
    /// Those that hold a list: the elements of an array of the vendor's.
    lists: Names,
    /// Whether the rows are no longer the events of the search.
    changed: bool,
    /// Whether the query dropped `@timestamp`.
    no_time: bool,
    /// Where the event is as it was sent, which free text searches.
    event: Event,
    /// Those that every row has.
    present: Names,
    /// The names that stand for the element a list function looks at. The last of
    /// a name counts.
    elements: Vec<Element>,
    /// What the rows are ordered by.
    sorted: Vec<transform::SortKey>,
    /// Whether they stand in an order that no column of theirs has.
    lost: bool,
    /// The stages that added all columns of a file.
    open: Vec<wide::Since>,
}

verus! {

/// The fields that every row has, what the rows are ordered by, and whether they stand
/// in an order that no column has.
#[cfg(verus_keep_ghost)]
type Kept = (Set<Text>, Seq<flow::ways::Way>, bool);

/// Where the event is, as the meaning says it.
spec fn event_of(event: Event) -> meaning::Event {
    match event {
        Event::Row => meaning::Event::Row,
        Event::Kept => meaning::Event::Kept,
        Event::Lost => meaning::Event::Lost,
    }
}

/// The columns that some names have in a module.
spec fn columns_of(names: Set<Text>) -> Set<Text> {
    names.map(|name: Text| meaning::column_of(name))
}

/// The columns of the names that two sets share are those that both have.
proof fn lemma_columns_of_both(one: Set<Text>, other: Set<Text>)
    ensures
        columns_of(one.intersect(other)) == columns_of(one).intersect(columns_of(other)),
{
    let of = |name: Text| meaning::column_of(name);
    assert forall|a: Text, b: Text| #[trigger] of(a) == #[trigger] of(b) implies a == b by {
        flow::columns::lemma_columns_apart(a, b);
    }
    let both = one.intersect(other);
    assert forall|c: Text| #[trigger]
        columns_of(both).contains(c) <==> columns_of(one).intersect(columns_of(other)).contains(
            c,
        ) by {
        if columns_of(one).contains(c) && columns_of(other).contains(c) {
            let a = choose|a: Text| one.contains(a) && of(a) == c;
            let b = choose|b: Text| other.contains(b) && of(b) == c;
            assert(of(a) == of(b));
            assert(both.contains(a));
        }
        if columns_of(both).contains(c) {
            let a = choose|a: Text| both.contains(a) && of(a) == c;
            assert(one.contains(a) && other.contains(a));
        }
    }
    assert(columns_of(both) =~= columns_of(one).intersect(columns_of(other)));
}

/// The columns of some names with one more, and with one less.
proof fn lemma_columns_of(names: Set<Text>, one: Text)
    ensures
        columns_of(names.insert(one)) == columns_of(names).insert(meaning::column_of(one)),
        columns_of(names.remove(one)) == columns_of(names).remove(meaning::column_of(one)),
        columns_of(names).contains(meaning::column_of(one)) == names.contains(one),
{
    let of = |name: Text| meaning::column_of(name);
    assert forall|a: Text, b: Text| #[trigger] of(a) == #[trigger] of(b) implies a == b by {
        flow::columns::lemma_columns_apart(a, b);
    }
    let (more, less) = (names.insert(one), names.remove(one));
    assert forall|c: Text| #[trigger]
        columns_of(more).contains(c) <==> columns_of(names).insert(of(one)).contains(c) by {
        if columns_of(names).contains(c) {
            let a = choose|a: Text| names.contains(a) && of(a) == c;
            assert(more.contains(a));
        }
        if columns_of(more).contains(c) {
            let a = choose|a: Text| more.contains(a) && of(a) == c;
            assert(a == one || names.contains(a));
        }
        assert(more.contains(one));
    }
    assert(columns_of(more) =~= columns_of(names).insert(of(one)));
    assert forall|c: Text| #[trigger]
        columns_of(less).contains(c) <==> columns_of(names).remove(of(one)).contains(c) by {
        if columns_of(names).contains(c) && c != of(one) {
            let a = choose|a: Text| names.contains(a) && of(a) == c;
            assert(less.contains(a));
        }
    }
    assert(columns_of(less) =~= columns_of(names).remove(of(one)));
}

/// The element that each name stands for: the last one of a name counts.
spec fn elements_of(all: Seq<Element>) -> Map<Text, Text>
    decreases all.len(),
{
    if all.len() == 0 {
        Map::empty()
    } else {
        elements_of(all.drop_last()).insert(all.last().name@, all.last().element@)
    }
}

/// The same names stand for the same elements.
proof fn lemma_same_elements(a: Seq<Element>, b: Seq<Element>)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> (#[trigger] a[i]).name@ == b[i].name@ && a[i].element@
                == b[i].element@,
    ensures
        elements_of(a) == elements_of(b),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_same_elements(a.drop_last(), b.drop_last());
        assert(a[a.len() - 1].name@ == b[a.len() - 1].name@);
    }
}

impl Columns {
    /// What the meaning does not say: the names that every row has, the order, and
    /// whether that is lost.
    pub closed spec fn kept(self) -> Kept {
        (
            self.present.of(),
            self.sorted@.map_values(|key: transform::SortKey| key.says()),
            self.lost,
        )
    }

    /// The names of those that hold a list.
    spec fn lists_named(self) -> Set<Text> {
        self.lists.of()
    }

    /// What the meaning calls the layout of the columns.
    pub closed spec fn layout(self) -> meaning::Layout {
        meaning::Layout {
            made: columns_of(self.made.of()),
            numbers: columns_of(self.numbers.of()),
            lists: columns_of(self.lists.of()),
            changed: self.changed,
            no_time: self.no_time,
            event: event_of(self.event),
            elements: elements_of(self.elements@),
            around: self.elements@.map_values(|one: Element| one.name@),
        }
    }
}

} // verus!

#[verus_verify]
impl Clone for Columns {
    #[verus_spec(r =>
        ensures
            r.layout() == self.layout(),
            r.kept() == self.kept(),
    )]
    fn clone(&self) -> Self {
        let (elements, sorted) = (self.elements.clone(), self.sorted.clone());
        proof! {
            lemma_same_elements(self.elements@, elements@);
            assert(elements@.map_values(|one: Element| one.name@)
                =~= self.elements@.map_values(|one: Element| one.name@));
            let says = |key: transform::SortKey| key.says();
            assert(sorted@.map_values(says) =~= self.sorted@.map_values(says));
        }
        Self {
            made: self.made.clone(),
            numbers: self.numbers.clone(),
            lists: self.lists.clone(),
            changed: self.changed,
            no_time: self.no_time,
            event: self.event,
            present: self.present.clone(),
            elements,
            sorted,
            lost: self.lost,
            open: self.open.clone(),
        }
    }
}

#[verus_verify]
impl Columns {
    /// The element of the module that a name stands for.
    #[verus_spec(r =>
        ensures
            r matches Some(element) ==> self.layout().elements.contains_key(name@)
                && self.layout().elements[name@] == element@,
            r is None ==> !self.layout().elements.contains_key(name@),
    )]
    fn element(&self, name: &str) -> Option<&str> {
        let mut left = self.elements.len();
        proof! { assert(self.elements@.take(left as int) =~= self.elements@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                left <= self.elements@.len(),
                elements_of(self.elements@).contains_key(name@)
                    == elements_of(self.elements@.take(left as int)).contains_key(name@),
                elements_of(self.elements@).contains_key(name@) ==> elements_of(self.elements@)[name@]
                    == elements_of(self.elements@.take(left as int))[name@],
            decreases left
        ))]
        while left > 0 {
            left -= 1;
            proof! {
                let to = self.elements@.take(left + 1);
                assert(to.drop_last() =~= self.elements@.take(left as int));
            }
            if self.elements[left].name.as_str() == name {
                return Some(self.elements[left].element.as_str());
            }
        }
        None
    }

    /// Inside a list function, a name stands for the element it looks at.
    #[verus_spec(
        ensures
            final(self).layout() == (meaning::Layout {
                elements: old(self).layout().elements.insert(name@, element@),
                around: old(self).layout().around.push(name@),
                ..old(self).layout()
            }),
            final(self).kept() == old(self).kept(),
    )]
    fn stands(&mut self, name: String, element: String) {
        proof_decl! { let ghost was = self.elements@; }
        self.elements.push(Element { name, element });
        proof! {
            assert(self.elements@.drop_last() =~= was);
            assert(self.elements@.map_values(|one: Element| one.name@)
                =~= was.map_values(|one: Element| one.name@).push(name@));
        }
    }

    /// A column the query writes.
    #[verus_spec(
        ensures
            final(self).layout() == flow::columns::set_in(old(self).layout(), name@, numeric),
            final(self).kept() == (old(self).kept().0.remove(name@), old(self).kept().1, old(self).kept().2),
    )]
    fn set(&mut self, name: &str, numeric: bool) {
        proof! {
            lemma_columns_of(self.made.of(), name@);
            lemma_columns_of(self.numbers.of(), name@);
            lemma_columns_of(self.lists.of(), name@);
        }
        self.made.insert(name.to_owned());
        wide::set(&mut self.open, name);
        self.lists.remove(name);
        self.present.remove(name);
        if numeric {
            self.numbers.insert(name.to_owned());
        } else {
            self.numbers.remove(name);
        }
    }

    /// Whether what a name has before its last `[` is an array that is one column.
    #[verus_spec(r =>
        ensures
            r == flow::layouts::array_of(self.layout(), name@) is Some,
    )]
    fn within(&self, name: &str) -> bool {
        match names::before_open(name) {
            Some(before) => {
                proof! { lemma_columns_of(self.lists.of(), before@); }
                self.lists.contains(&before)
            }
            None => false,
        }
    }

    /// Whether a name is that of one element of an array that is one column.
    #[verus_spec(r =>
        ensures
            r == (name@.len() > 0 && name@.last() == ']'
                && flow::layouts::array_of(self.layout(), name@) is Some),
    )]
    fn in_list(&self, name: &str) -> bool {
        names::ends_in(name, ']') && self.within(name)
    }

    /// A column the query takes away. What is of the event itself is then read as a
    /// column that is not there.
    #[verus_spec(
        ensures
            final(self).layout() == flow::layouts::drop_in(old(self).layout(), name@),
            final(self).kept() == (old(self).kept().0.remove(name@), old(self).kept().1, old(self).kept().2),
    )]
    fn drop(&mut self, name: &str) {
        proof! {
            lemma_columns_of(self.made.of(), name@);
            lemma_columns_of(self.numbers.of(), name@);
        }
        let of_the_event = (name == "@id" || name == "@ingesttimestamp") && !self.changed;
        if of_the_event {
            self.made.insert(name.to_owned());
        } else {
            self.made.remove(name);
        }
        self.numbers.remove(name);
        self.present.remove(name);
        self.no_time = self.no_time || name == "@timestamp";
    }

    /// Whether a name that is selected becomes a column of its own.
    #[verus_spec(r =>
        ensures
            r == flow::keeps::anew(self.layout(), name@),
    )]
    fn becomes_column(&self, name: &str) -> bool {
        proof! { lemma_columns_of(self.made.of(), name@); }
        let of_the_event = name == "@id" || name == "@ingesttimestamp";
        self.within(name) || of_the_event && !self.changed && !self.made.contains(name)
    }

    /// Only these names are left, and none holds a list: the rows are no longer the
    /// events of the search.
    #[verus_spec(
        ensures
            final(self).layout() == (meaning::Layout {
                made: old(self).layout().made.intersect(columns_of(names::texts_of(names@).to_set())),
                numbers: old(self).layout().numbers.intersect(columns_of(names::texts_of(names@).to_set())),
                lists: Set::empty(),
                changed: true,
                no_time: old(self).layout().no_time || !names::texts_of(names@).contains("@timestamp"@),
                ..old(self).layout()
            }),
            final(self).kept() == (old(self).kept().0.intersect(names::texts_of(names@).to_set()), old(self).kept().1, old(self).kept().2),
    )]
    fn only_named(&mut self, names: &[String]) {
        proof_decl! { let ghost was = *self; }
        let kept = Names::of_all(names);
        self.made.keep(&kept);
        self.numbers.keep(&kept);
        self.present.keep(&kept);
        self.lists = Names::new();
        let mut timed = false;
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                timed == names::texts_of(names@.take(next as int)).contains("@timestamp"@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            proof! {
                let (less, more) = (names::texts_of(names@.take(next as int)), names::texts_of(names@.take(next + 1)));
                assert(more =~= less.push(names@[next as int]@));
                flow::drops::lemma_pushed(less, names@[next as int]@, "@timestamp"@);
            }
            if names[next].as_str() == "@timestamp" {
                timed = true;
            }
            next += 1;
        }
        self.no_time = self.no_time || !timed;
        self.changed = true;
        proof! {
            assert(names@.take(next as int) =~= names@);
            lemma_columns_of_both(was.made.of(), kept.of());
            lemma_columns_of_both(was.numbers.of(), kept.of());
            assert(columns_of(Set::empty()) =~= Set::empty());
        }
    }

    /// The columns that the rows are ordered by.
    #[verus_spec(r =>
        ensures
            names::texts_of(r@) == flow::ways::columns(self.kept().1),
    )]
    fn sorted_columns(&self) -> Vec<String> {
        let mut columns: Vec<String> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= self.sorted@.len(),
                columns@.len() == next,
                forall|i: int| 0 <= i < next ==> (#[trigger] columns@[i])@ == self.sorted@[i].says().0,
            decreases self.sorted@.len() - next,
        ))]
        while next < self.sorted.len() {
            proof! { transform::lemma_column_of_key(self.sorted@[next as int]); }
            columns.push(self.sorted[next].column.clone());
            next += 1;
        }
        proof! {
            assert(names::texts_of(columns@) =~= flow::ways::columns(self.kept().1));
        }
        columns
    }
}

impl Columns {
    /// The rows stand in no order from here on.
    fn unsorted(&mut self) {
        self.sorted.clear();
        self.lost = false;
    }

    /// Any column may hold anything from here on.
    fn unknown(&mut self) {
        self.numbers = Names::new();
        self.lists = Names::new();
        self.present = Names::new();
    }

    /// Whether a name can be written: it is no element of an array that is one
    /// column, and not that array, whose elements would then be lost.
    fn free(&self, name: &str) -> bool {
        let within = |list: &String| {
            name.strip_prefix(list.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('['))
        };
        !name.is_empty() && !self.lists.list().iter().any(within)
    }
}

/// A pipeline at work.
#[verus_verify]
struct Flow {
    plan: Plan,
    cols: Columns,
    /// Whether an aggregate function ran, after which no events are cut.
    aggregated: bool,
    /// Which events the stages so far may give.
    #[cfg(verus_keep_ghost_body)]
    said: Ghost<flow::May>,
}

verus! {

/// What the proofs say of the rows of a flow whose columns these are: what they are
/// ordered by, and that the fields that every row has are there.
spec fn shape_of(query: Text, cols: meaning::Layout, kept: Kept) -> flow::Shape {
    flow::Shape {
        query,
        cols,
        by: flow::ways::by_keys(kept.1, false),
        also: |g, row| all_there(kept.0, row),
    }
}

/// Whether a row has all of some fields.
spec fn all_there(names: Set<Text>, row: Record) -> bool {
    forall|name: Text| #[trigger]
        names.contains(name) ==> !(value_at(row, meaning::column_of(name)) is Missing)
}

impl Flow {
    /// What the proofs say of its rows, but for the plan.
    pub closed spec fn shape(self, query: Text) -> flow::Shape {
        shape_of(query, self.cols.layout(), self.cols.kept())
    }

    /// Whether its plan gives, in every run, events that the stages so far may give.
    pub closed spec fn told(self, query: Text, names: plans::Names) -> bool {
        &&& flow::ways::all_own(self.cols.kept().1)
        &&& flow::flows(self.plan.formal(), names, self.shape(query), self.said@)
    }

    /// Which events the stages so far may give.
    pub closed spec fn may(self) -> flow::May {
        self.said@
    }
}

impl Lowerer<'_> {
    /// The plans that have a name by now.
    pub closed spec fn plans(self) -> plans::Names {
        flow::names_of(self.s.named(), self.s.alone())
    }
}

} // verus!

#[verus_verify]
impl Flow {
    #[verus_spec(r =>
        with Ghost(said): Ghost<flow::May>
        ensures
            r.plan == plan,
            r.said@ == said,
    )]
    fn new(plan: Plan) -> Self {
        proof_with! { said: Ghost(said) }
        Self {
            plan,
            cols: Columns::default(),
            aggregated: false,
        }
    }
}

impl Flow {
    /// The next node on top of what there is.
    fn then(&mut self, make: impl FnOnce(Plan) -> Plan) {
        let plan = std::mem::replace(&mut self.plan, Plan::named(""));
        self.plan = make(plan);
    }
}

/// A part that can be given its place.
trait Located: Sized {
    fn located(self, s: &Session<'_>, at: ByteSpan) -> Self;
}

macro_rules! located {
    ($($part:ty),+) => {
        $(impl Located for $part {
            fn located(self, s: &Session<'_>, at: ByteSpan) -> Self {
                self.at(s.place(at), s.via())
            }
        })+
    };
}

located!(Term, Predicate, Plan, Aggregate);

impl<'q> Lowerer<'q> {
    fn new(
        profile: &'static Profile,
        query: &'q str,
        saved: &'q saved::Saved,
        files: Option<wide::Files>,
    ) -> Self {
        Self {
            s: Session::new(profile, query),
            query,
            whole: query,
            saved,
            calls: &saved.query,
            base: 0,
            profile,
            depth: 0,
            tables: BTreeMap::new(),
            names: 0,
            orders: 0,
            ahead: false,
            arrays: false,
            reads: wide::Kept::default(),
            files,
        }
    }

    /// The whole query, once.
    fn read_query(&mut self, tree: &SyntaxNode, pipeline: &Pipeline) -> Result<Lowered, Refused> {
        outline(&mut self.s, tree);
        let mut flow = Flow::new(Plan::source(&[SOURCE.to_owned()]));
        self.pipeline(pipeline, &mut flow);
        for table in std::mem::take(&mut self.tables).into_values() {
            self.unread(&table);
        }
        self.everything(&flow.cols);
        let main = self.tail(flow);
        let session = std::mem::replace(&mut self.s, Session::new(self.profile, self.query));
        session.finish_boxing(main)
    }

    /// A part with its place.
    fn at<P: Located>(&self, part: P, at: ByteSpan) -> P {
        part.located(&self.s, at)
    }

    /// The text being lowered and its calls.
    fn as_written(&self) -> Written<'q> {
        Written {
            calls: self.calls,
            all: &self.saved.all,
        }
    }

    /// What names the stage that starts here, among those of every text.
    fn stage_key(&self, at: ByteSpan) -> usize {
        self.base + at.start
    }

    /// Whether the query, or a saved search it calls, has this in it.
    fn mentions(&self, what: &str) -> bool {
        self.whole.contains(what) || self.saved.mentions(what)
    }

    /// The next node of a pipeline, at its place.
    fn node(&self, flow: &mut Flow, at: ByteSpan, make: impl FnOnce(Plan) -> Plan) {
        flow.then(|plan| self.at(make(plan), at));
    }

    /// A name no query can write.
    fn name(&mut self, what: &str) -> String {
        self.names += 1;
        format!("{what}::{}", self.names)
    }

    fn pipeline(&mut self, of: &Pipeline, flow: &mut Flow) {
        self.stages(&of.steps, flow);
    }

    /// The stages of a pipeline, one after another.
    fn stages(&mut self, steps: &[Step], flow: &mut Flow) {
        let written = self.as_written();
        let ahead = self.ahead;
        for (i, step) in steps.iter().enumerate() {
            let after = steps.get(i + 1..).unwrap_or_default();
            self.ahead = ahead || after.iter().any(|s| written.reads_order(self.query, s));
            let changes = written.changes(step);
            if changes && flow.cols.event == Event::Row && after.iter().any(|s| written.searches(s))
            {
                let at = step.at;
                self.everything(&flow.cols);
                let row = self.at(Term::row(), at);
                self.node(flow, at, |plan| plan.map(vec![(KEPT.to_owned(), row)]));
                flow.cols.event = Event::Kept;
            }
            self.step(step, flow);
            if changes && flow.cols.event == Event::Row {
                flow.cols.event = Event::Lost;
            }
            self.eased(flow);
        }
        self.ahead = ahead;
    }

    /// Gives a deep plan a name, after each stage. The session does this too,
    /// but later, where a debug build no longer checks it on 1 MiB.
    fn eased(&mut self, flow: &mut Flow) {
        let plan = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = if deep(plan.draft()) {
            let name = self.name("stage");
            self.s.plan(&name, plan, false)
        } else {
            self.s.eased(plan)
        };
    }

    fn step(&mut self, step: &Step, flow: &mut Flow) {
        let at = step.at;
        match &step.is {
            Stage::Filter(f) => self.filter_step(f, flow),
            Stage::Call(c) => self.call_step(c, None, flow, at),
            Stage::Not(c) => self.negated_step(c, at, None, flow, at),
            Stage::Into(field, called) => self.shorthand_step(field, called, flow, at),
            Stage::Stats(elements) => self.shorthand_stats(elements, flow, at),
            Stage::Case(branches) => self.case_step(branches, flow, at),
            Stage::Match(field, branches) => self.match_step(field, branches, flow, at),
            Stage::Assign(a) => self.assignment_step(a, flow, at),
            Stage::Saved => self.saved_step(at, flow),
            Stage::Link(..) => self.opaque(flow, at, "link", Why::Unsupported),
            Stage::Deep | Stage::Broken => self.opaque(flow, at, "stage", Why::Unsupported),
        }
    }

    /// A stage of which only the text is known.
    fn opaque(&mut self, flow: &mut Flow, at: ByteSpan, name: &str, why: Why) {
        let text = self.query.get(at.start..at.end).unwrap_or_default();
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(text))]);
        self.boxed_step(flow, at, of, BoxRows::Any);
    }

    /// A stage that is a box.
    fn boxed_step(&mut self, flow: &mut Flow, at: ByteSpan, of: Boxed, rows: BoxRows) {
        if matches!(rows, BoxRows::Any) {
            self.everything(&flow.cols);
        }
        self.node(flow, at, |plan| Plan::boxed(of, vec![plan], rows));
        flow.cols.unknown();
        flow.cols.unsorted();
        flow.cols.changed = true;
        if flow.cols.event == Event::Row {
            flow.cols.event = Event::Lost;
        }
    }

    /// A search without an aggregate function shows its newest events, as if
    /// `tail(200)` ended it. A filter alert raises every event all the same, so
    /// it is of the way the query is run: a bound says it, not a node.
    fn tail(&mut self, flow: Flow) -> Plan {
        if !flow.aggregated {
            self.s.bound(
                "events of a search",
                Limit::by(From::Default, TAIL),
                "A search without an aggregate function gives its newest 200 events, as if tail(200) ended it. A filter alert takes every event.",
            );
        }
        flow.plan
    }
}
