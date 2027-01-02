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

mod added;
mod aggregate;
mod among;
mod array;
mod arrays;
mod asked_row;
mod asks;
mod branch;
mod buckets;
mod call;
mod calm;
mod captures;
mod chooses;
#[cfg(verus_keep_ghost)]
pub mod columns;
mod compared;
mod correlate;
mod counted;
mod edits;
mod elements;
mod expr;
mod expressed;
mod fields;
mod filter;
#[cfg(verus_keep_ghost)]
pub mod flow;
mod given;
mod groups;
#[cfg(verus_keep_ghost)]
pub mod held;
mod holding;
mod included;
mod join;
mod json;
mod kept_tables;
mod keyed_all;
mod keyed_test;
mod kv_build;
mod kv_value;
mod matched;
mod matches;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod named_tables;
mod names;
mod numbers;
mod passing;
mod patterns;
mod place;
// Nothing calls it before a stage that sets a query's names is proved.
#[allow(dead_code)]
mod query_words;
mod read;
mod reshape;
mod saved;
#[cfg(verus_keep_ghost)]
pub mod seen;
mod sequences;
#[cfg(verus_keep_ghost)]
pub mod stages;
mod stats;
mod steps;
mod strings;
pub(crate) mod terms;
mod text;
mod texts;
mod times;
mod tops;
mod transform;
mod unmatched;
mod unmatched_said;
mod values;
pub mod whole;
mod wide;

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
use crate::form::{Aggregate, Json, Plan, Predicate, Term};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::plans;

use kept_tables::Tables;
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
#[verus_verify]
const SOURCE: &str = "events";

/// How many events a search without an aggregate function shows.
#[verus_verify]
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

/// The stages of a query that parses. It gives the reading of the text a name,
/// `read_as`, which the meaning of a table's name asks. It parses the text itself, so
/// that the name says nothing of what a caller passes.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> p == stages::read::joins::read_as(query@),
)]
fn read_written(query: &str) -> Option<Pipeline> {
    let (tree, _) = opentide_cql::parser::parse(query);
    reading::pipeline(query, &tree)
}

/// The tree of a query's text, which no proof looks into.
#[verus_verify(external_body)]
struct Tree(SyntaxNode);

/// The tree of a query and the stages it is read as, which are at least one.
// unproved(library): `opentide_cql` parses it into a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok((_, p)) ==> p == stages::read::joins::read_as(query@),
)]
fn parsed(query: &str) -> Result<(Tree, Pipeline), Refused> {
    let (tree, parse) = opentide_cql::parser::parse(query);
    if let Some(error) = parse.errors.first() {
        let at = ByteSpan::new(usize::from(error.gap.start()), usize::from(error.gap.end()));
        return Err(Refused::Syntax(Some(at), error.message.clone()));
    }
    match reading::pipeline(query, &tree) {
        Some(pipeline) if !pipeline.steps.is_empty() => Ok((Tree(tree), pipeline)),
        _ => Err(Refused::Empty),
    }
}

/// The profile, or why there is none.
// unproved(library): std reads a profile when it is first asked for; it claims nothing
#[verus_verify(external_body)]
fn profiled() -> Result<&'static Profile, Refused> {
    profile().map_err(|wrong| Refused::Syntax(None, wrong.to_string()))
}

/// The saved searches that a query calls, written out.
// unproved(library): it walks the tree; what it finds is claimed where it is looked up
// (`Lowerer::expansion`)
#[verus_verify(external_body)]
fn called(query: &str, tree: &Tree, definitions: &Definitions) -> saved::Saved {
    saved::Saved::of(query, &tree.0, definitions)
}

/// Tells the session what the tree has.
// unproved(library): it walks the tree; `seal` holds the module to what it finds
#[verus_verify(external_body)]
fn outlined(s: &mut Session<'_>, tree: &Tree) {
    outline(s, &tree.0);
}

/// The columns that a query reads of its files, where a first lowering met a stage that
/// adds them all.
// unproved(library): it reads a `RefCell`, and claims nothing
#[verus_verify(external_body)]
fn files_read(reads: wide::Kept) -> Option<wide::Files> {
    let reads = reads.into_reads();
    if reads.known() {
        None
    } else {
        Some(reads.files())
    }
}

/// A CQL query as a module. A call of a saved search that `definitions` has is
/// read as the stages of that search.
///
/// Its module gives what the query's stages give ([`whole::answers`]), as far as
/// `pending_holds` stands for what is true.
///
/// # Errors
///
/// When the query does not parse, has nothing to run, or is too long to say
/// places in.
#[verus_spec(r =>
    requires
        steps::pending_holds(),
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 ==> whole::answers(it.module@, query@),
)]
#[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
pub fn lower(query: &str, definitions: &Definitions) -> Result<Lowered, Refused> {
    let (tree, pipeline) = parsed(query)?;
    let profile = profiled()?;
    let saved = called(query, &tree, definitions);
    let mut of = Lowerer::new(profile, query, &saved, None);
    outlined(&mut of.s, &tree);
    let done = of.answered(&pipeline);
    // A stage that adds all columns of a file was met. What the query reads of
    // them is known now, so it is lowered again with that.
    let Some(files) = files_read(of.reads) else {
        return done;
    };
    let mut of = Lowerer::new(profile, query, &saved, Some(files));
    outlined(&mut of.s, &tree);
    of.answered(&pipeline)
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
    /// The query's text and that of each saved search it calls.
    texts: Vec<&'q str>,
    /// The calls in the text being lowered.
    calls: &'q saved::Calls,
    /// What tells a place in that text from one in another.
    base: usize,
    profile: &'static Profile,
    /// How deep in filters, expressions, branches and subqueries.
    depth: usize,
    /// Whether the query may read what `parseTimestamp()` writes beside its value,
    /// `@timezone` and `@error`.
    stamp_read: bool,
    /// The tables `defineTable()` made.
    tables: Tables,
    /// Whether each of them has given what the pages say of it so far.
    #[cfg(verus_keep_ghost_body)]
    kept: Ghost<bool>,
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
#[verus_verify]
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

/// The layout says where the event is.
proof fn lemma_event_kept(cols: Columns)
    ensures
        cols.layout().event is Row <==> cols.event is Row,
        cols.layout().event is Kept <==> cols.event is Kept,
        cols.layout().event is Lost <==> cols.event is Lost,
{
}

/// The columns that some names have in a module.
spec fn columns_of(names: Set<Text>) -> Set<Text> {
    names.map(|name: Text| meaning::column_of(name))
}

/// The columns that some arrays have in a module.
spec fn list_columns_of(names: Set<Text>) -> Set<Text> {
    names.map(|name: Text| meaning::list_column(name))
}

/// A name that does not end in `]` is no list's column, and `@id` holds a number only
/// where the numbers have it.
proof fn lemma_no_list_name(cols: Columns, name: Text)
    requires
        name.len() > 0,
        name.last() != ']',
    ensures
        !cols.layout().lists.contains(name),
{
    lemma_no_list_is(cols.lists.of(), name);
}

/// A number column is one that the numbers name.
proof fn lemma_number_name(cols: Columns, name: Text)
    ensures
        cols.layout().numbers.contains(meaning::column_of(name)) == cols.numbers.of().contains(
            name,
        ),
{
    lemma_columns_of(cols.numbers.of(), name);
}

/// The column of an array ends in `]`, so no other name is one.
proof fn lemma_no_list_is(names: Set<Text>, column: Text)
    requires
        column.len() > 0,
        column.last() != ']',
    ensures
        !list_columns_of(names).contains(column),
{
    if list_columns_of(names).contains(column) {
        let name = choose|name: Text|
            names.contains(name) && #[trigger] meaning::list_column(name) == column;
        assert(meaning::list_column(name).last() == ']');
    }
}

/// A column of an array is that of one of the arrays.
proof fn lemma_list_array(cols: Columns, column: Text) -> (array: Text)
    requires
        cols.layout().lists.contains(column),
    ensures
        cols.lists.of().contains(array),
        meaning::list_column(array) == column,
{
    let names = cols.lists.of();
    assert(list_columns_of(names).contains(column));
    choose|name: Text| names.contains(name) && #[trigger] meaning::list_column(name) == column
}

/// The columns of some arrays with one more, and with one less.
proof fn lemma_list_columns_of(names: Set<Text>, one: Text)
    ensures
        list_columns_of(names.insert(one)) == list_columns_of(names).insert(
            meaning::list_column(one),
        ),
        list_columns_of(names.remove(one)) == list_columns_of(names).remove(
            meaning::list_column(one),
        ),
        list_columns_of(names).contains(meaning::list_column(one)) == names.contains(one),
{
    let of = |name: Text| meaning::list_column(name);
    assert forall|a: Text, b: Text| #[trigger] of(a) == #[trigger] of(b) implies a == b by {
        columns::lemma_list_columns(a, b);
    }
    let (more, less) = (names.insert(one), names.remove(one));
    assert forall|c: Text| #[trigger]
        list_columns_of(more).contains(c) <==> list_columns_of(names).insert(of(one)).contains(
            c,
        ) by {
        if list_columns_of(names).contains(c) {
            let a = choose|a: Text| names.contains(a) && of(a) == c;
            assert(more.contains(a));
        }
        if list_columns_of(more).contains(c) {
            let a = choose|a: Text| more.contains(a) && of(a) == c;
            assert(a == one || names.contains(a));
        }
        assert(more.contains(one));
    }
    assert(list_columns_of(more) =~= list_columns_of(names).insert(of(one)));
    assert forall|c: Text| #[trigger]
        list_columns_of(less).contains(c) <==> list_columns_of(names).remove(of(one)).contains(
            c,
        ) by {
        if list_columns_of(names).contains(c) && c != of(one) {
            let a = choose|a: Text| names.contains(a) && of(a) == c;
            assert(less.contains(a));
        }
    }
    assert(list_columns_of(less) =~= list_columns_of(names).remove(of(one)));
    if names.contains(one) {
        assert(list_columns_of(names).contains(of(one)));
    }
}

/// A field that has the column of an array has the name of an element of it, so no field
/// that is none has its column.
proof fn lemma_no_field_of_a_list(cols: Columns, name: Text)
    ensures
        cols.layout().lists.contains(meaning::column_of(name)) ==> name.len() > 0 && name.last()
            == ']' && flow::layouts::array_of(cols.layout(), name) is Some,
{
    let names = cols.lists.of();
    let c = meaning::column_of(name);
    if list_columns_of(names).contains(c) {
        let a = choose|a: Text| names.contains(a) && #[trigger] meaning::list_column(a) == c;
        columns::lemma_list_columns(name, a);
        columns::lemma_no_number(a);
        lemma_list_columns_of(names, a);
    }
}

/// The columns of the names that two sets share are those that both have.
proof fn lemma_columns_of_both(one: Set<Text>, other: Set<Text>)
    ensures
        columns_of(one.intersect(other)) == columns_of(one).intersect(columns_of(other)),
{
    let of = |name: Text| meaning::column_of(name);
    assert forall|a: Text, b: Text| #[trigger] of(a) == #[trigger] of(b) implies a == b by {
        columns::lemma_columns_apart(a, b);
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
        columns::lemma_columns_apart(a, b);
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

/// Such a name is that of an element that is gone through.
proof fn lemma_an_element(all: Seq<Element>, name: Text) -> (j: int)
    requires
        elements_of(all).contains_key(name),
    ensures
        0 <= j < all.len(),
        all[j].name@ == name,
        all[j].element@ == elements_of(all)[name],
    decreases all.len(),
{
    if all.last().name@ == name {
        all.len() - 1
    } else {
        lemma_an_element(all.drop_last(), name)
    }
}

/// The names that stand for elements are those that are gone through.
proof fn lemma_around(cols: Columns, at: int)
    requires
        0 <= at < cols.elements@.len(),
    ensures
        cols.layout().around[at] == cols.elements@[at].name@,
        cols.layout().elements.contains_key(cols.elements@[at].name@),
{
    lemma_named_element(cols.elements@, at);
}

/// Each of some names stands for an element.
proof fn lemma_named_element(all: Seq<Element>, at: int)
    requires
        0 <= at < all.len(),
    ensures
        elements_of(all).contains_key(all[at].name@),
    decreases all.len(),
{
    if at < all.len() - 1 {
        lemma_named_element(all.drop_last(), at);
        assert(all.drop_last()[at] == all[at]);
    }
}

/// Where no name stands for an element, none is gone through.
proof fn lemma_none_around(cols: Columns)
    requires
        cols.layout().elements == Map::<Text, Text>::empty(),
    ensures
        cols.layout().around.len() == 0,
{
    if cols.elements@.len() > 0 {
        lemma_named_element(cols.elements@, 0);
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

    /// What the meaning calls the layout of the columns.
    pub closed spec fn layout(self) -> meaning::Layout {
        meaning::Layout {
            made: columns_of(self.made.of()),
            numbers: columns_of(self.numbers.of()),
            lists: list_columns_of(self.lists.of()),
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

    /// Whether a name of the query stands for this element of the module.
    #[verus_spec(r =>
        ensures
            !r ==> forall|name: Text| #[trigger] self.layout().elements.contains_key(name)
                ==> self.layout().elements[name] != element@,
            r ==> exists|i: int| 0 <= i < self.elements@.len() && (#[trigger] self.elements@[i]).element@ == element@,
    )]
    fn uses(&self, element: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.elements@.len(),
                forall|name: Text| #[trigger] elements_of(self.elements@.take(i as int)).contains_key(name)
                    ==> elements_of(self.elements@.take(i as int))[name] != element@,
            decreases self.elements@.len() - i
        ))]
        while i < self.elements.len() {
            if self.elements[i].element.as_str() == element {
                return true;
            }
            proof! {
                let to = self.elements@.take(i + 1);
                assert(to.drop_last() =~= self.elements@.take(i as int));
                assert(to.last() == self.elements@[i as int]);
                assert(elements_of(to) == elements_of(to.drop_last()).insert(to.last().name@, to.last().element@));
                assert(to.last().element@ != element@);
            }
            i += 1;
        }
        proof! { assert(self.elements@.take(i as int) =~= self.elements@); }
        false
    }

    /// Whether another name of the query stands for the element of this name.
    #[verus_spec(r =>
        ensures
            r == !(forall|other: Text| #[trigger] self.layout().elements.contains_key(other) && other != name@
                ==> self.layout().elements[other] != name@),
    )]
    fn taken(&self, name: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.elements@.len(),
                forall|j: int| 0 <= j < i && (#[trigger] self.elements@[j]).name@ != name@
                    && self.elements@[j].element@ == name@
                    ==> self.layout().elements[self.elements@[j].name@] != name@,
            decreases self.elements@.len() - i
        ))]
        while i < self.elements.len() {
            let other = self.elements[i].name.as_str();
            // The last element of a name is the one that it stands for.
            let element = self.element(other).unwrap_or(other);
            proof! { lemma_named_element(self.elements@, i as int); }
            if other != name && self.elements[i].element.as_str() == name && element == name {
                return true;
            }
            i += 1;
        }
        proof! {
            assert forall|other: Text| #[trigger] self.layout().elements.contains_key(other) && other != name@
                implies self.layout().elements[other] != name@ by {
                let j = lemma_an_element(self.elements@, other);
                assert(self.elements@[j].name@ == other);
            }
        }
        false
    }

    /// The columns as the condition of an element sees them: the element goes by the
    /// name that the query gives it, and the event is out of reach.
    #[verus_spec(r =>
        ensures
            r.layout() == (meaning::Layout {
                elements: self.layout().elements.insert(name@, name@),
                around: self.layout().around.push(name@),
                event: meaning::Event::Lost,
                ..self.layout()
            }),
    )]
    fn around_element(&self, name: &str) -> Self {
        let mut r = self.clone();
        r.stands(name.to_owned(), name.to_owned());
        proof_decl! { let ghost was = r.layout(); }
        r.event = Event::Lost;
        proof! { assert(r.layout() == (meaning::Layout { event: meaning::Event::Lost, ..was })); }
        r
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
        }
        self.made.insert(name.to_owned());
        wide::set(&mut self.open, name);
        self.present.remove(name);
        if numeric {
            self.numbers.insert(name.to_owned());
        } else {
            self.numbers.remove(name);
        }
    }

    /// Whether the rows are ordered by this column.
    #[verus_spec(r =>
        ensures
            !r ==> !flow::ways::columns(self.kept().1).contains(column@),
    )]
    fn sorts_by(&self, column: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.sorted@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.sorted@[k]).column@ != column@,
            decreases self.sorted@.len() - i,
        ))]
        while i < self.sorted.len() {
            if self.sorted[i].column.as_str() == column {
                return true;
            }
            i += 1;
        }
        proof! {
            let ways = self.kept().1;
            assert(ways.len() == self.sorted@.len());
            if flow::ways::columns(ways).contains(column@) {
                let k = choose|k: int| 0 <= k < ways.len() && flow::ways::columns(ways)[k] == column@;
                assert(ways[k] == self.sorted@[k].says());
                self.sorted@[k].lemma_says_column();
            }
        }
        false
    }

    /// Whether the rows stand in no order that a column has.
    #[verus_spec(r =>
        ensures
            r == (self.kept().1.len() == 0),
    )]
    fn no_order(&self) -> bool {
        self.sorted.is_empty()
    }

    /// An array that is one column from here on, whatever elements it had.
    #[verus_spec(
        ensures
            final(self).layout() == flow::columns::list_in(old(self).layout(), name@),
            final(self).kept().0 == old(self).kept().0.remove(name@ + seq!['[', ']']),
            final(self).kept().1 == old(self).kept().1,
            final(self).kept().2 == old(self).kept().2,
    )]
    fn set_list(&mut self, name: &str) {
        let element = names::of_no_number(name);
        proof! {
            lemma_columns_of(self.numbers.of(), element@);
            lemma_list_columns_of(self.lists.of(), name@);
        }
        self.numbers.remove(&element);
        self.present.remove(&element);
        wide::set(&mut self.open, &element);
        self.lists.insert(name.to_owned());
    }

    /// An array that is no longer one column.
    #[verus_spec(
        ensures
            final(self).layout() == (meaning::Layout {
                lists: old(self).layout().lists.remove(meaning::list_column(name@)),
                ..old(self).layout()
            }),
            final(self).kept() == old(self).kept(),
    )]
    fn no_list(&mut self, name: &str) {
        proof! { lemma_list_columns_of(self.lists.of(), name@); }
        self.lists.remove(name);
    }

    /// Whether what a name has before its last `[` is an array that is one column.
    #[verus_spec(r =>
        ensures
            r == flow::layouts::array_of(self.layout(), name@) is Some,
            self.layout().lists.contains(meaning::column_of(name@)) ==> r,
    )]
    fn within(&self, name: &str) -> bool {
        proof! { lemma_no_field_of_a_list(*self, name@); }
        match names::before_open(name) {
            Some(before) => {
                proof! { lemma_list_columns_of(self.lists.of(), before@); }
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
            self.layout().lists.contains(meaning::column_of(name@)) ==> r,
    )]
    fn in_list(&self, name: &str) -> bool {
        proof! { lemma_no_field_of_a_list(*self, name@); }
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
            self.layout().lists.contains(meaning::column_of(name@)) ==> r,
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
            assert(list_columns_of(Set::empty()) =~= Set::empty());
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

#[verus_verify]
impl Columns {
    /// Those of a search: nothing written, and the rows are the events, in no order.
    #[verus_spec(r =>
        ensures
            r.layout() == flow::chain::first_layout(),
            r.kept() == (Set::<Seq<char>>::empty(), Seq::<flow::ways::Way>::empty(), false),
    )]
    fn first() -> Self {
        let r = Self {
            made: Names::new(),
            numbers: Names::new(),
            lists: Names::new(),
            changed: false,
            no_time: false,
            event: Event::Row,
            present: Names::new(),
            elements: Vec::new(),
            sorted: Vec::new(),
            lost: false,
            open: Vec::new(),
        };
        proof! {
            assert(columns_of(Set::<Seq<char>>::empty()) =~= Set::empty());
            assert(list_columns_of(Set::<Seq<char>>::empty()) =~= Set::empty());
            assert(r.elements@.map_values(|one: Element| one.name@) =~= Seq::empty());
            assert(r.kept().1 =~= Seq::empty());
        }
        r
    }
}

#[verus_verify]
impl Columns {
    /// The rows stand in no order from here on.
    #[verus_spec(
        ensures
            final(self).layout() == old(self).layout(),
            final(self).kept() == (old(self).kept().0, Seq::<flow::ways::Way>::empty(), false),
    )]
    fn unsorted(&mut self) {
        self.sorted.clear();
        self.lost = false;
        proof! { assert(self.kept().1 =~= Seq::empty()); }
    }

    /// The rows stand in no order that a column has, and that an order is lost is kept.
    #[verus_spec(
        ensures
            final(self).layout() == old(self).layout(),
            final(self).kept() == (old(self).kept().0, Seq::<flow::ways::Way>::empty(), true),
    )]
    fn lose_order(&mut self) {
        self.sorted.clear();
        self.lost = true;
        proof! { assert(self.kept().1 =~= Seq::empty()); }
    }

    /// No column is known to hold a number from here on.
    #[verus_spec(
        ensures
            final(self).layout() == flow::boxes::unknown_of(old(self).layout()),
            final(self).kept() == (
                Set::<Seq<char>>::empty(),
                old(self).kept().1,
                old(self).kept().2,
            ),
    )]
    fn unknown(&mut self) {
        self.numbers = Names::new();
        self.present = Names::new();
        proof! { assert(columns_of(Set::<Seq<char>>::empty()) =~= Set::empty()); }
    }
}

#[verus_verify]
impl Columns {
    /// Whether a name can be written: it is no element of an array that is one column.
    #[verus_spec(r =>
        ensures
            r == stages::read::calls::writable(self.layout(), name@),
    )]
    fn free(&self, name: &str) -> bool {
        !name.is_empty() && !self.in_list(name)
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

/// A flow that is told in the text of one query is told in that of another: what a row is and
/// the event it makes do not depend on the text. A saved search, which has one of its own, is
/// lowered over the flow of the statement around it.
pub(in crate::cql) proof fn lemma_told_text(flow: Flow, q1: Text, q2: Text, names: plans::Names)
    requires
        flow.told(q1, names),
    ensures
        flow.told(q2, names),
{
    flow::branches::lemma_flows_text(flow.plan.formal(), names, flow.shape(q1), q2, flow.said@);
    assert(flow.shape(q2) == (flow::Shape { query: q2, ..flow.shape(q1) }));
}

impl Lowerer<'_> {
    /// The plans that have a name by now, in a run of a query of LogScale's.
    spec fn raw_plans(self) -> plans::Names {
        flow::names_of(self.s.named(), self.s.alone())
    }

    /// Whether each table that it has gives what the pages say of its call, and has done so
    /// since the first. Once this is not so nothing is granted any more, so that a stage
    /// that leaves `plans().given` as it was has kept the tables what they were.
    spec fn sure(self) -> bool {
        self.kept@ && self.tables.fit(self.raw_plans())
    }

    /// Whether no stage has been read, so that there is no table.
    spec fn starts(self) -> bool {
        self.kept@ && self.tables.entries().len() == 0
    }

    /// The plans that have a name by now, and what is granted of a run: what the vendor
    /// answers and holds, and that the tables are what the pages say.
    pub closed spec fn plans(self) -> plans::Names {
        plans::Names { given: granted(self.sure(), self.raw_plans().given), ..self.raw_plans() }
    }
}

/// This where it is sure, else nothing.
spec fn granted(sure: bool, given: spec_fn(plans::Ground) -> bool) -> spec_fn(
    plans::Ground,
) -> bool {
    if sure {
        given
    } else {
        |g: plans::Ground| false
    }
}

/// The tables are what they were where more plans got a name, and nothing else changed.
proof fn lemma_still_sure(was: Lowerer<'_>, now: Lowerer<'_>)
    requires
        now.tables == was.tables,
        now.kept@ == was.sure(),
        plans::has_all(now.raw_plans(), was.raw_plans()),
    ensures
        now.plans().given == was.plans().given,
        plans::has_all(now.plans(), was.plans()),
{
    if was.sure() {
        kept_tables::lemma_still_fit(was.tables, was.raw_plans(), now.raw_plans());
    }
}

/// What the lowering's plans are told in is what the flows take for granted of the vendor.
proof fn lemma_plans_vendors(l: Lowerer<'_>)
    ensures
        forall|g: crate::told::plans::Ground| #[trigger] (l.plans().given)(g) ==> flow::vendors(g),
{
}

/// And of the lookup files.
proof fn lemma_plans_files(l: Lowerer<'_>)
    ensures
        forall|g: crate::told::plans::Ground| #[trigger]
            (l.plans().given)(g) ==> flow::text_files(g),
{
}

} // verus!

#[verus_verify]
impl Flow {
    #[verus_spec(r =>
        with Ghost(said): Ghost<flow::May>
        ensures
            r.plan == plan,
            r.said@ == said,
            r.cols.layout() == flow::chain::first_layout(),
            r.cols.kept() == (Set::<Seq<char>>::empty(), Seq::<flow::ways::Way>::empty(), false),
            !r.aggregated,
    )]
    fn new(plan: Plan) -> Self {
        proof_with! { said: Ghost(said) }
        Self {
            plan,
            cols: Columns::first(),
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

/// The text of a query and of each saved search it calls.
// unproved(library): it collects an iterator, and claims nothing
#[verus_verify(external_body)]
fn all_texts<'q>(query: &'q str, saved: &'q saved::Saved) -> Vec<&'q str> {
    std::iter::once(query)
        .chain(saved.all.iter().map(|one| one.text.as_str()))
        .collect()
}

#[verus_verify]
impl<'q> Lowerer<'q> {
    /// A lowering of a query of which no stage is read.
    #[verus_spec(r =>
        ensures
            r.query == query,
            r.depth == 0,
            r.starts(),
    )]
    fn new(
        profile: &'static Profile,
        query: &'q str,
        saved: &'q saved::Saved,
        files: Option<wide::Files>,
    ) -> Self {
        proof_with! { kept: Ghost(true) }
        Self {
            s: Session::new(profile, query),
            query,
            whole: query,
            saved,
            texts: all_texts(query, saved),
            calls: saved.of_query(),
            base: 0,
            profile,
            depth: 0,
            stamp_read: times::reads_stamp_fields(query, saved),
            tables: Tables::new(),
            names: 0,
            orders: 0,
            ahead: false,
            arrays: false,
            reads: wide::Kept::none(),
            files,
        }
    }
}

impl<'q> Lowerer<'q> {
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::{list, object, text};

    /// A table's name stands for the `defineTable()` that is one of the query's own
    /// stages, so those are stages of the reading, in their order, and one inside a
    /// subquery is not.
    #[test]
    fn a_reading_has_the_querys_own_define_tables_as_its_stages() {
        let query = "defineTable(query={a=1}, name=\"t\", include=[a]) \
                     | join(query={defineTable(query={b=1}, name=\"u\", include=[b])}, field=a)";
        assert!(opentide_cql::parser::parse(query).1.errors.is_empty());
        let read = read_written(query).expect("stages");
        let calls: Vec<&str> = read
            .steps
            .iter()
            .filter_map(|step| match &step.is {
                Stage::Call(call) => Some(call.name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(calls, ["defineTable", "join"]);
    }

    /// A plan is deep from the 21st plan that nests in one, through whichever member
    /// a node holds what is under it.
    #[test]
    fn a_plan_is_deep_past_twenty_plans_in_one_another() {
        for member in ["input", "left", "right", "plan", "inputs"] {
            let over = |below: Json| {
                let below = if member == "inputs" {
                    list(vec![below])
                } else {
                    below
                };
                object(vec![(member, below)])
            };
            let nested = |plans: usize| (1..plans).fold(text("events"), |under, _| over(under));
            assert!(!deep(&nested(PLANS)), "{member}");
            assert!(deep(&nested(PLANS + 1)), "{member}");
        }
    }

    /// What a module of no stages says it lost of this query's outline.
    fn lost(query: &str) -> String {
        let profile = profile().unwrap_or_else(|e| panic!("{e}"));
        let (tree, _) = opentide_cql::parser::parse(query);
        let mut session = Session::new(profile, query);
        outline(&mut session, &tree);
        let lowered = session
            .finish(Plan::source(&[SOURCE.to_owned()]))
            .unwrap_or_else(|e| panic!("{e:?}"));
        lowered.gave_up.unwrap_or_default()
    }

    /// The outline is what a module is held to: a lowering that lost a part of one of
    /// these would give up and say which.
    #[test]
    fn the_outline_has_each_stage_and_connective() {
        for (query, says) in [
            ("a=1", "the draft has no `a=1`"),
            ("[count()]", "the draft has no `[count()]`"),
            ("a=1 b=2", "the draft does not keep `a=1 b=2`"),
            ("a=1 or b=2", "the draft does not keep `a=1 or b=2`"),
            ("not a=1", "the draft does not keep `not a=1`"),
            (
                "!in(a, values=[1])",
                "the draft does not keep `!in(a, values=[1])`",
            ),
        ] {
            assert_eq!(lost(query), says);
        }
    }

    /// In a subquery, `[...]` is the list of an aggregation and no stage of its own.
    #[test]
    fn a_list_of_functions_in_a_subquery_is_no_stage() {
        let profile = profile().unwrap_or_else(|e| panic!("{e}"));
        let query = "groupBy(a, function={[count(), sum(b)]})";
        let (tree, _) = opentide_cql::parser::parse(query);
        let mut session = Session::new(profile, query);
        outline(&mut session, &tree);
        assert_eq!(session.outline().stages, [(0, query.len())]);
    }
}
