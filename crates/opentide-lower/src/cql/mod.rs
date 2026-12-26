//! The CrowdStrike Query Language (CQL) as a module of the detection MIR.
//!
//! The vendor's meaning is data, in `data/catalogs/cql/mir/`. This module reads
//! the tree and makes the parts. A query is a pipeline over the events of the
//! repositories it runs on, which the module reads as the source `events`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees, and what it
//! makes is checked by `crate::seal`

mod aggregate;
mod args;
mod array;
mod branch;
mod buckets;
mod call;
mod compute;
mod correlate;
mod expr;
mod fields;
mod filter;
mod format;
mod groups;
mod join;
mod json;
mod matches;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod reshape;
mod saved;
mod sequences;
mod stats;
mod strings;
mod text;
mod transform;
mod values;
mod wide;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::{SyntaxKind, SyntaxNode};
use opentide_mir::Kind as Is;
use opentide_parse::ast::AstNode;

use crate::form::{Aggregate, Argument, Boxed, From, Json, Limit, Plan, Predicate, Term, Why};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::BoxRows;

pub use saved::Definitions;

/// How deep filters, expressions, branches and subqueries are read before the
/// rest is one box. A module may nest 400 deep, but a debug build checks a
/// deep one only on a large stack: at this depth a 1 MiB stack holds it.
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
    let Some(pipeline) = ast::SourceFile::cast(tree.clone()).and_then(|f| f.pipeline()) else {
        return Err(Refused::Empty);
    };
    if pipeline.steps().next().is_none() {
        return Err(Refused::Empty);
    }
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.to_string()))?;
    let saved = saved::Saved::of(query, &tree, definitions);
    let mut of = Lowerer::new(profile, query, &saved, None);
    let done = of.read_query(&tree, &pipeline);
    // A stage that adds all columns of a file was met. What the query reads of
    // them is known now, so it is lowered again with that.
    let files = match of.reads.into_inner() {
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
fn makes_events(step: &ast::Step, query: &str) -> bool {
    let ast::Step::FunctionCall(call) = step else {
        return false;
    };
    let call = args::Call::read(query, call);
    matches!(call.name.as_str(), "createEvents" | "readFile")
}

/// Whether a filter adds columns: those of the named groups of an expression.
fn names_groups(step: &ast::Step) -> bool {
    let text = step.syntax().text().to_string();
    text.contains("(?<") || text.contains("(?P<")
}

/// A text and the calls in it: the query's, or that of a saved search.
#[derive(Clone, Copy)]
struct Written<'a> {
    text: &'a str,
    calls: &'a saved::Calls,
    all: &'a [saved::Expansion],
}

impl<'a> Written<'a> {
    /// The text that a call in this one was written out to.
    fn called(self, at: usize) -> Option<(&'a saved::Expansion, Self)> {
        let one = self.all.get(*self.calls.get(&at)?.as_ref().ok()?)?;
        let inner = Self {
            text: &one.text,
            calls: &one.calls,
            ..self
        };
        Some((one, inner))
    }

    /// Whether a stage, or a saved search it calls, has a search that names no
    /// field.
    fn searches(self, step: &ast::Step) -> bool {
        step.syntax().descendants().any(|n| match n.kind() {
            SyntaxKind::FREE_TEXT => true,
            SyntaxKind::FUNCTION_CALL => ast::FunctionCall::cast(n).is_some_and(|c| {
                let call = args::Call::read(self.text, &c);
                call.name == "wildcard" && call.get("field").is_none()
            }),
            SyntaxKind::SAVED_QUERY => self
                .called(text::span(&n).start)
                .is_some_and(|(one, inner)| one.steps.iter().any(|s| inner.searches(s))),
            _ => false,
        })
    }

    /// Whether a stage changes the rows, so that free text no longer searches
    /// them as they are.
    fn changes(self, step: &ast::Step) -> bool {
        match step {
            ast::Step::Filter(_) => names_groups(step),
            ast::Step::SavedQuery(call) => match self.called(text::span(call.syntax()).start) {
                Some((one, inner)) => one.steps.iter().any(|s| inner.changes(s)),
                None => true,
            },
            _ => !makes_events(step, self.text),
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
                            s.stage(text::span(filter::unparen(f).syntax()));
                        }
                        other => s.stage(text::span(other.syntax())),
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
                let at = text::span(&node);
                let what = if same == SyntaxKind::AND_FILTER {
                    Connective::All
                } else {
                    Connective::Any
                };
                let parts: Vec<ByteSpan> = ast::Filter::cast(node)
                    .map(|f| filter::flatten(&f))
                    .unwrap_or_default()
                    .iter()
                    .map(|f| text::span(f.syntax()))
                    .collect();
                s.connective(at, what, &parts);
            }
            SyntaxKind::NOT_FILTER => {
                let at = text::span(&node);
                if let Some(operand) = ast::NotFilter::cast(node).and_then(|n| n.operand()) {
                    let of = text::span(filter::unparen(operand).syntax());
                    s.connective(at, Connective::Not, &[of]);
                }
            }
            SyntaxKind::NEGATED_FUNCTION_CALL => {
                let at = text::span(&node);
                if let Some(call) = ast::NegatedFunctionCall::cast(node).and_then(|n| n.function())
                {
                    s.connective(at, Connective::Not, &[text::span(call.syntax())]);
                }
            }
            _ => {}
        }
    }
}

/// What a lowering keeps as it goes.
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
    /// Whether the module says how many elements of an array it reads.
    arrays: bool,
    /// What is read after each stage that adds all columns of a file.
    reads: RefCell<wide::Reads>,
    /// The columns of those files that the query reads, once that is known.
    files: Option<wide::Files>,
}

/// Where the event a row was made from is: a free-text search reads no field
/// that the pipeline added, and those it removed.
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

/// What the lowering knows of the columns a pipeline has made.
#[derive(Debug, Clone, Default)]
struct Columns {
    /// Those the query wrote: a name among them is read as it is, also
    /// `@timestamp`.
    made: BTreeSet<String>,
    /// Those that hold a number.
    numbers: BTreeSet<String>,
    /// Those that hold a list: the elements of an array of the vendor's.
    lists: BTreeSet<String>,
    /// Whether the rows are no longer the events of the search.
    changed: bool,
    /// Whether the query dropped `@timestamp`.
    no_time: bool,
    /// Where the event is as it was sent, which free text searches.
    event: Event,
    /// Those that every row has.
    present: BTreeSet<String>,
    /// The names that stand for the element a list function looks at.
    elements: BTreeMap<String, String>,
    /// What the rows are ordered by.
    sorted: Vec<transform::SortKey>,
    /// The stages that added all columns of a file, by where they start, and
    /// the columns set since.
    open: BTreeMap<usize, BTreeSet<String>>,
}

impl Columns {
    /// A column the query writes.
    /// Whether a name is that of one element of an array that is one column.
    fn in_list(&self, name: &str) -> bool {
        name.ends_with(']')
            && name
                .split_once('[')
                .is_some_and(|(base, _)| self.lists.contains(base))
    }

    fn set(&mut self, name: &str, numeric: bool) {
        self.made.insert(name.to_owned());
        for since in self.open.values_mut() {
            since.insert(name.to_owned());
        }
        self.lists.remove(name);
        self.present.remove(name);
        if numeric {
            self.numbers.insert(name.to_owned());
        } else {
            self.numbers.remove(name);
        }
    }
}

/// A pipeline at work.
struct Flow {
    plan: Plan,
    cols: Columns,
    /// Whether an aggregate function ran, after which no events are cut.
    aggregated: bool,
}

impl Flow {
    fn new(plan: Plan) -> Self {
        Self {
            plan,
            cols: Columns::default(),
            aggregated: false,
        }
    }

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
            arrays: false,
            reads: RefCell::default(),
            files,
        }
    }

    /// The whole query, once.
    fn read_query(
        &mut self,
        tree: &SyntaxNode,
        pipeline: &ast::Pipeline,
    ) -> Result<Lowered, Refused> {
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
            text: self.query,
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

    fn pipeline(&mut self, of: &ast::Pipeline, flow: &mut Flow) {
        let steps: Vec<ast::Step> = of.steps().collect();
        self.stages(&steps, flow);
    }

    /// The stages of a pipeline, one after another.
    fn stages(&mut self, steps: &[ast::Step], flow: &mut Flow) {
        let written = self.as_written();
        for (i, step) in steps.iter().enumerate() {
            let changes = written.changes(step);
            if changes && flow.cols.event == Event::Row {
                let after = steps.get(i + 1..).unwrap_or_default();
                if after.iter().any(|s| written.searches(s)) {
                    let at = text::span(step.syntax());
                    self.everything(&flow.cols);
                    let row = self.at(Term::row(), at);
                    self.node(flow, at, |plan| plan.map(vec![(KEPT.to_owned(), row)]));
                    flow.cols.event = Event::Kept;
                }
            }
            self.step(step, flow);
            if changes && flow.cols.event == Event::Row {
                flow.cols.event = Event::Lost;
            }
            self.eased(flow);
        }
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

    fn step(&mut self, step: &ast::Step, flow: &mut Flow) {
        let at = text::span(step.syntax());
        match step {
            ast::Step::Filter(f) => self.filter_step(f, flow),
            ast::Step::FunctionCall(c) => self.call_step(c, None, flow, at),
            ast::Step::NegatedFunctionCall(n) => self.negated_step(n, None, flow, at),
            ast::Step::FieldShorthand(f) => self.shorthand_step(f, flow, at),
            ast::Step::StatsShorthand(s) => self.shorthand_stats(s, flow, at),
            ast::Step::CaseStatement(c) => self.case_step(c, flow, at),
            ast::Step::MatchStatement(m) => self.match_step(m, flow, at),
            ast::Step::Assignment(a) => self.assignment_step(a, flow, at),
            ast::Step::SavedQuery(call) => self.saved_step(call, flow),
            ast::Step::LinkConstraint(_) => self.opaque(flow, at, "link", Why::Unsupported),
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
