//! The plan of a hunt, made of what `opentide_s1ql::hunt` reads: each command makes
//! a plan of the plan before it, and changes what is known of its table. The
//! expressions are lowered as a rule body's are.

#![cfg_attr(
    not(test),
    expect(dead_code, reason = "`lower_search` reads the tree itself")
)]

mod combine;
mod groups;
mod order;
mod rows;
#[cfg(test)]
mod tests;

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Does, Hunt, Stage, Start, Unread, Within};

use crate::form::{Argument, Boxed, From, Keys as Per, Limit, Plan, Predicate, Term, Why};
use crate::session::Session;
use crate::words::{BoxRows, Dir};

use super::kind::{Kind, kind_of};
use super::{SOURCE, aside, place};
use order::{carried_keys, has};

/// The pipelines inside one another that are lowered: a join's queries, a
/// union's and a subquery's.
const MOST_PIPELINES: u32 = 4;

/// The rows a query with no `limit` and no `group` gives.
const MOST_ROWS: u32 = 1_000;

/// The keys of the order of a table.
pub(super) enum Keys {
    /// Columns, and whether each descends; none where the table has no order.
    Columns(Vec<(String, Dir)>),
    /// The keys of a `group` and what each holds, which are not written yet.
    Grouped(Vec<(String, Option<Kind>)>),
}

/// What is known of the table that the commands have made so far.
pub(super) struct Known {
    /// A command made the table: no column of it is the event's.
    pub fresh: bool,
    /// The columns that commands have set since.
    pub defined: Vec<String>,
    /// The keys of its order.
    pub keys: Keys,
    /// A `sort` or a `top` set that order.
    pub sorted: bool,
    /// Rows are not the events: a `group`, `sort` or `limit` has passed.
    pub capped: bool,
}

impl Known {
    /// The table of the events.
    // unproved(no-decision): nothing is known yet
    fn events() -> Self {
        Self {
            fresh: false,
            defined: Vec::new(),
            keys: Keys::Columns(Vec::new()),
            sorted: false,
            capped: false,
        }
    }

    /// The column that a table of this query holds under a name: an event's
    /// `timestamp` is its time.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn column(&self, name: &str) -> String {
        if name == "timestamp" && !self.fresh && !has(&self.defined, name) {
            return "$time".to_owned();
        }
        name.to_owned()
    }

    /// The columns that a command made are all there are.
    // unproved(no-decision): each fact of a new table
    fn new_table(&mut self) {
        self.fresh = true;
        self.defined.clear();
        self.keys = Keys::Columns(Vec::new());
        self.sorted = false;
    }

    /// The rows are no longer the events', and nothing is known of their columns.
    // unproved(no-decision): each fact of it
    fn opaque(&mut self) {
        self.new_table();
        self.capped = true;
    }

    /// The names that a command sets beside the others.
    // unproved(pending #5247): a hunt's stages come next
    fn define(&mut self, names: Vec<String>) {
        for name in names {
            if !has(&self.defined, &name) {
                self.defined.push(name);
            }
        }
    }
}

/// What is known after a command that is lowered.
// unproved(pending #5247): a hunt's stages come next
pub(super) fn after(mut known: Known, stage: &Stage) -> Known {
    match &stage.does {
        Does::Filter(_) | Does::Unlimited => {}
        Does::Columns(sets) => {
            let keys = carried_keys(&known.keys);
            let sorted = known.sorted;
            known.new_table();
            known.keys = Keys::Columns(keys);
            known.sorted = sorted;
            known.define(rows::names(sets));
        }
        Does::Let(sets, _) => known.define(rows::names(sets)),
        Does::Group(group) => {
            known.new_table();
            let mut keys = Vec::with_capacity(group.by.len());
            let mut i = 0;
            while i < group.by.len() {
                let key = &group.by[i];
                keys.push((key.name.clone(), kind_of(&key.value)));
                i += 1;
            }
            known.keys = Keys::Grouped(keys);
            known.capped = true;
        }
        Does::Top(top) => {
            known.new_table();
            known.keys = Keys::Columns(vec![(top.score.column.clone(), Dir::Desc)]);
            known.sorted = true;
            known.capped = true;
        }
        Does::Sort(keys) => {
            let mut columns = Vec::with_capacity(keys.len());
            let mut i = 0;
            while i < keys.len() {
                let dir = if keys[i].1 { Dir::Desc } else { Dir::Asc };
                columns.push((format!("$sort{i}"), dir));
                i += 1;
            }
            known.keys = Keys::Columns(columns);
            known.sorted = true;
            known.capped = true;
        }
        Does::Limit(_) => known.capped = true,
        Does::Parse(_, pieces) => known.define(rows::captured(pieces)),
        Does::Lookup(lookup) => {
            let mut names = Vec::with_capacity(lookup.taken.len());
            let mut i = 0;
            while i < lookup.taken.len() {
                names.push(lookup.taken[i].1.clone());
                i += 1;
            }
            known.define(names);
        }
        Does::Save(_) | Does::Unread(_) => known.opaque(),
    }
    known
}

/// The plan of a hunt.
// unproved(pending #5247): a hunt's stages come next
pub(super) fn plan<'q>(session: &mut Session<'q>, query: &'q str, hunt: &Hunt) -> Plan {
    let nolimit = unlimited(hunt);
    let mut making = Making {
        session,
        query,
        nolimit,
        depth: 0,
    };
    making.pipeline(hunt, false).0
}

/// Whether a query has `nolimit`, which raises the limits wherever it stands.
// unproved(pending #5247): a hunt's stages come next
fn unlimited(of: &Hunt) -> bool {
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        match &next.start {
            Start::Events(_, within) => inner(within, &mut open),
            Start::Join(join) => branches(&join.queries, &mut open),
            Start::Union(_, queries) => branches(queries, &mut open),
            Start::Table(..) | Start::Unread(..) => {}
        }
        let mut i = 0;
        while i < next.stages.len() {
            if matches!(next.stages[i].does, Does::Unlimited) {
                return true;
            }
            inner(&next.stages[i].within, &mut open);
            i += 1;
        }
    }
    false
}

// unproved(no-decision): it lists the queries
fn inner<'h>(of: &'h [Within], open: &mut Vec<&'h Hunt>) {
    let mut i = 0;
    while i < of.len() {
        open.push(&of[i].hunt);
        i += 1;
    }
}

// unproved(no-decision): it lists the queries
fn branches<'h>(of: &'h [opentide_s1ql::hunt::Branch], open: &mut Vec<&'h Hunt>) {
    let mut i = 0;
    while i < of.len() {
        open.push(&of[i].hunt);
        i += 1;
    }
}

/// Whether the rows of a query are few without the default limit: it says a
/// `limit`, a `group` or a `top`, also one that a module does not say.
// unproved(pending #5247): a hunt's stages come next
fn limited(stages: &[Stage]) -> bool {
    let mut i = 0;
    while i < stages.len() {
        match &stages[i].does {
            Does::Limit(_) | Does::Group(_) | Does::Top(_) => return true,
            Does::Unread(of) if matches!(of.name, "limit" | "group" | "top") => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

/// What makes the plans of one hunt.
pub(super) struct Making<'s, 'q> {
    pub session: &'s mut Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The query has `nolimit`.
    pub nolimit: bool,
    /// How many pipelines the one being made is inside of.
    pub depth: u32,
}

impl<'q> Making<'_, 'q> {
    /// What lowers an expression of a command, whose subqueries found these.
    // unproved(no-decision): the parts of one lowering
    pub(super) fn lower<'l>(&'l self, found: &'l [Term]) -> place::Lower<'l, 'q> {
        place::Lower {
            s: &*self.session,
            query: self.query,
            language: "powerquery",
            found,
        }
    }

    // unproved(no-decision): it places a term
    pub(super) fn term_at(&self, of: Term, at: ByteSpan) -> Term {
        of.at(self.session.place(at), self.session.via())
    }

    // unproved(no-decision): it places a predicate
    pub(super) fn pred_at(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    /// The text at a place.
    // unproved(library): it cuts the text at bytes, which the parser gave
    pub(super) fn text_of(&self, at: ByteSpan) -> &'q str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    /// The text at a place, as the argument of a box.
    // unproved(no-decision): the argument of a box
    pub(super) fn argument(&self, at: ByteSpan) -> Argument {
        Argument::Of(self.term_at(Term::text(self.text_of(at)), at))
    }

    /// A box for what is at a place, as a value.
    // unproved(no-decision): a box of the text of a place
    pub(super) fn box_term(&self, name: &str, why: Why, at: ByteSpan) -> Term {
        let args = vec![Argument::Of(Term::text(self.text_of(at)))];
        self.term_at(Term::boxed(Boxed::new(name, why, args)), at)
    }

    /// A command that is not lowered: any rows, made from the table before it.
    // unproved(no-decision): a box of the text of a command
    pub(super) fn boxed_stage(
        &mut self,
        plan: Plan,
        known: &mut Known,
        name: &str,
        why: Why,
        at: ByteSpan,
    ) -> Plan {
        let boxed = Boxed::new(name, why, vec![self.argument(at)]);
        known.opaque();
        Plan::boxed(boxed, vec![plan], BoxRows::Any).at(self.session.place(at), self.session.via())
    }

    /// Rows that no table gives: any rows.
    // unproved(no-decision): a box of the text of a place
    fn boxed_source(&self, name: &str, why: Why, at: ByteSpan) -> Plan {
        let boxed = Boxed::new(name, why, vec![self.argument(at)]);
        Plan::boxed(boxed, Vec::new(), BoxRows::Any).at(self.session.place(at), self.session.via())
    }

    /// A plan under a name of its own, which is evaluated once.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn shared(&mut self, what: &str, plan: Plan) -> Plan {
        let mut index: usize = 1;
        let mut name = format!("{what}::{index}");
        while self.session.has_plan(&name) {
            index = index.saturating_add(1);
            name = format!("{what}::{index}");
        }
        self.session.plan(&name, plan, true)
    }

    /// One query: where its rows come from, and its commands in turn. `whole` is a
    /// query whose rows SentinelOne gives all of.
    // unproved(pending #5247): a hunt's stages come next
    pub(super) fn pipeline(&mut self, hunt: &Hunt, whole: bool) -> (Plan, Known) {
        if self.depth >= MOST_PIPELINES {
            let mut known = Known::events();
            known.opaque();
            return (
                self.boxed_source("nesting", Why::Unsupported, hunt.at),
                known,
            );
        }
        self.depth += 1;
        let (mut plan, mut known) = self.start(&hunt.start);
        let mut i = 0;
        while i < hunt.stages.len() {
            (plan, known) = self.stage(plan, known, &hunt.stages[i]);
            plan = self.session.eased(plan);
            i += 1;
        }
        if !whole && !self.nolimit && !limited(&hunt.stages) {
            let at = hunt.at;
            plan = self.ordered(plan, &mut known, at);
            let order = self.order(&known, at);
            plan = plan
                .keep(Limit::by(From::Default, MOST_ROWS), Per::None, order)
                .at(self.session.place(at), self.session.via());
        }
        self.depth -= 1;
        (plan, known)
    }

    /// Where the rows of a query come from.
    // unproved(pending #5247): a hunt's stages come next
    fn start(&mut self, start: &Start) -> (Plan, Known) {
        let mut known = Known::events();
        let source = Plan::source(&[SOURCE.to_owned()]);
        let plan = match start {
            Start::Events(None, _) => return (source, known),
            Start::Events(Some(part), within) => {
                let found = self.found(within);
                aside(part, self.session);
                let meets = self.lower(&found).holds(part, true);
                let plan = source
                    .filter(meets)
                    .at(self.session.place(part.at), self.session.via());
                return (plan, known);
            }
            Start::Table(name, at, columns) => {
                known.opaque();
                self.table(name, columns, *at)
            }
            Start::Join(join) => self.join(source, &mut known, join),
            Start::Union(at, queries) => self.union(source, &mut known, queries, *at),
            Start::Unread(Unread { name, closed }, at) => {
                let why = why(*closed);
                if *name == "datasource" {
                    known.opaque();
                    self.boxed_source(name, why, *at)
                } else {
                    self.boxed_stage(source, &mut known, name, why, *at)
                }
            }
        };
        (self.session.eased(plan), known)
    }

    /// One command.
    // unproved(pending #5247): a hunt's stages come next
    fn stage(&mut self, plan: Plan, mut known: Known, stage: &Stage) -> (Plan, Known) {
        let at = stage.at;
        let found = self.found(&stage.within);
        let made = match &stage.does {
            Does::Filter(part) => Ok(self.filter(plan, &mut known, stage, part, &found)),
            Does::Columns(sets) => self.columns(plan, &mut known, stage, sets, &found),
            Does::Let(sets, expand) => self.assign(plan, &mut known, stage, sets, expand, &found),
            Does::Group(group) => self.group(plan, &mut known, stage, group, &found),
            Does::Top(top) => Ok(self.top(plan, &mut known, stage, top, &found)),
            Does::Sort(keys) => self.sort(plan, &mut known, stage, keys, &found),
            Does::Limit(number) => Ok(self.limit(plan, &mut known, *number, at)),
            Does::Unlimited => {
                self.session
                    .leave_out(at, "nolimit only raises the limits of the query");
                Ok(plan)
            }
            Does::Parse(source, pieces) => {
                self.parse(plan, &mut known, stage, source, pieces, &found)
            }
            Does::Lookup(lookup) => Ok(self.lookup(plan, &mut known, stage, lookup, &found)),
            Does::Save(name) => {
                let plan = plan
                    .write(name)
                    .at(self.session.place(at), self.session.via());
                // It returns a row of its own that says what it saved.
                Ok(self.boxed_stage(plan, &mut known, "savelookup", Why::Closed, at))
            }
            Does::Unread(of) => Ok(self.boxed_stage(plan, &mut known, of.name, why(of.closed), at)),
        };
        match made {
            Ok(plan) => (plan, after(known, stage)),
            Err((plan, name, why)) => {
                let plan = self.boxed_stage(plan, &mut known, name, why, at);
                (plan, known)
            }
        }
    }
}

/// A command that is not lowered after all: the plan before it, the name of its
/// box, and why.
pub(super) type Refused = (Plan, &'static str, Why);

/// Why a command that is not said is not.
// unproved(no-decision): the two reasons
const fn why(closed: bool) -> Why {
    if closed {
        Why::Closed
    } else {
        Why::Unsupported
    }
}
