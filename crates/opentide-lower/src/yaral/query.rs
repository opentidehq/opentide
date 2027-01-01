//! A whole query: which event variables it has, what each condition of
//! `events` reads, the joins, `match`, `outcome`, `condition` and what comes
//! after them.
//!
//! What is proved: `assemble` gives a box, or the plan of `whole::is_plan_of`, with what `outcome`
//! and `condition` make of the lines of the query, in their order, by the keys, the window and
//! the lowering that `read_first` gives (`is_made_of`), which reads the lines of `events` by
//! `Lowering::events` (`is_read`), and its joined rows are made of these (`has_joins`); and what `match_names`, `assignment` and
//! `bare_variable` read. The rest of the file is pending #5246.

#[cfg(verus_keep_ghost)]
use super::apart::stands_up;
#[cfg(verus_keep_ghost)]
use super::spelled::written_of_path;
use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, Sign};
use vstd::prelude::*;

use super::clauses::written_of;
use super::compare::Compare;
use super::fields::{self, Raw, Source};
#[cfg(verus_keep_ghost)]
use super::given::{gives_field, used_told};
#[cfg(verus_keep_ghost)]
use super::keyed::{names_part, names_parts};
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::lines::assigned;
#[cfg(verus_keep_ghost)]
use super::marked::{definitions_told, names_in};
use super::named::Named;
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_pointed_push, lemma_preorder, pointed, preorder};
#[cfg(verus_keep_ghost)]
use super::shape::is_a_box;
#[cfg(verus_keep_ghost)]
use super::sorting::is_sorted;
#[cfg(verus_keep_ghost)]
use super::whole::{
    Joining, Made, Whole, is_beside, is_joined_up, is_plan_of, is_whole, joins_plainly, lemma_made,
    taken_by,
};
use super::{Lowering, Matched, walk};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Plan, Predicate, Term};

/// Whether there is nothing that reads or says what to read.
// unproved(pending #5246)
pub(super) fn is_empty(parts: &Query) -> bool {
    parts.events.is_empty()
        && parts.matched.is_empty()
        && parts.outcome.is_empty()
        && parts.condition.is_empty()
        && parts.dedup.is_empty()
        && parts.limit.is_empty()
        && !parts.limit_unsaid
        && parts.select.is_empty()
}

/// The expression a line says: of a `left join`, what it joins on.
// unproved(pending #5246)
pub(super) fn said(line: &Line) -> Option<&Part> {
    match &line.says {
        Says::Part(part) | Says::Outer(Some(part)) => Some(part),
        Says::Cross(_) | Says::Outer(None) => None,
    }
}

/// The comparison a line is, where no parentheses stand around it.
#[verus_spec(r =>
    ensures
        match r {
            Some((left, sign, right)) => line.says matches Says::Part(part) && part.at == line.at
                && (part.is matches Kind::Compare(a, by, b, _) && *a == *left && by == sign && *b == *right),
            None => assigned(*line) is None,
        },
)]
pub(super) fn assignment(line: &Line) -> Option<(&Part, Sign, &Part)> {
    match &line.says {
        Says::Part(Part {
            at,
            is: Kind::Compare(left, sign, right, _),
        }) if at.start == line.at.start && at.end == line.at.end => Some((left, *sign, right)),
        _ => None,
    }
}

/// A condition of `events`, and the inputs it reads.
#[verus_verify]
pub(super) struct Conjunct<'p> {
    pub(super) part: &'p Part,
    pub(super) reads: BTreeSet<usize>,
    /// The inputs of which it needs an event, one of each set.
    pub(super) needs: Vec<BTreeSet<usize>>,
}

/// An equality between two inputs, the key of a join.
#[verus_verify]
pub(super) struct Pair {
    pub(super) left: usize,
    pub(super) right: usize,
    pub(super) terms: (Term, Term),
}

/// The variable an expression is about, and how.
// unproved(pending #5246)
pub(super) fn counted(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(name) => Some((name.clone(), false)),
        Kind::Count(name) => Some((name.clone(), true)),
        _ => None,
    }
}

/// Whether a condition also holds where its variable has no event, as `#e = 0`,
/// `#e < 2` and `#e >= 0` do, and `$e` and `#e > 1` do not.
// unproved(pending #5246)
pub(super) fn part_of(part: &Part) -> Option<(String, bool)> {
    match &part.is {
        Kind::Variable(_) | Kind::Count(_) => Some((counted(part)?.0, false)),
        Kind::Compare(left, sign, right, _) => compared_to_none(left, *sign, right, &|e| {
            counted(e).filter(|(_, count)| *count).map(|(n, _)| n)
        }),
        _ => None,
    }
}

/// The number that `named` finds the name of, in a comparison with a literal,
/// and whether the comparison holds of 0.
// unproved(pending #5246)
pub(super) fn compared_to_none(
    left: &Part,
    sign: Sign,
    right: &Part,
    named: &dyn Fn(&Part) -> Option<String>,
) -> Option<(String, bool)> {
    let op = Compare::read(sign);
    let number = |e: &Part| match e.is {
        Kind::Int(n) => Some(n),
        _ => None,
    };
    let (name, op, n) = match (named(left), number(right)) {
        (Some(name), Some(n)) => (name, op, n),
        _ => (named(right)?, op.swapped(), number(left)?),
    };
    let holds = match op {
        Compare::Eq => n == 0,
        Compare::Ne => n != 0,
        Compare::Lt => 0 < n,
        Compare::Le => 0 <= n,
        Compare::Gt => 0 > n,
        Compare::Ge => 0 >= n,
    };
    Some((name, holds))
}

/// The event variables, tables and bare fields a part reads, in order.
// unproved(pending #5246)
pub(super) fn variables_of(part: &Part, out: &mut Vec<(String, Option<Root0>)>) {
    for found in walk(part) {
        match &found.is {
            Kind::Field(Path { of, steps, .. }) => {
                out.push((of.clone(), root0(steps.first())));
            }
            Kind::Column(table, _) => {
                out.push((format!("%{table}"), Some(Root0::Table)));
            }
            _ => {}
        }
    }
}

/// The data source a path starts with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root0 {
    Graph,
    Detection,
    Table,
}

pub(super) fn root0(first: Option<&Raw>) -> Option<Root0> {
    match first {
        Some(Raw::Name(n)) if n == "graph" => Some(Root0::Graph),
        Some(Raw::Name(n)) if n == "detection" => Some(Root0::Detection),
        _ => None,
    }
}

impl Lowering<'_, '_> {
    /// Finds every event variable, table and bare field, and makes its input.
    // unproved(pending #5246)
    pub(super) fn scan(&mut self, parts: &Query) {
        let mut found: Vec<(String, Option<Root0>)> = Vec::new();
        for part in parts.events.iter().filter_map(said) {
            variables_of(part, &mut found);
        }
        for part in parts
            .outcome
            .iter()
            .chain(&parts.condition)
            .filter_map(said)
        {
            variables_of(part, &mut found);
        }
        for part in parts.matched.iter().flat_map(|clause| &clause.by) {
            variables_of(part, &mut found);
        }
        for part in parts.dedup.iter().flat_map(|section| &section.of) {
            variables_of(part, &mut found);
        }
        // What a stage shows is left out, and `unselect` reads nothing: an event
        // that is named only there is none that the query reads.
        if !self.staged {
            for part in parts.select.iter().flat_map(|section| &section.of) {
                variables_of(part, &mut found);
            }
        }
        for (part, _) in parts.order.iter().flat_map(|order| &order.by) {
            variables_of(part, &mut found);
        }
        for line in &parts.events {
            if let Says::Cross(variables) = &line.says {
                for v in variables {
                    found.push((v.clone(), None));
                }
            }
        }
        let mut names: Vec<(String, Source)> = Vec::new();
        for (name, root) in found {
            let source = if self.stages.contains_key(&name) {
                Source::Stage(name.clone())
            } else {
                match root {
                    Some(Root0::Graph) => Source::Graph,
                    Some(Root0::Detection) => Source::Detections,
                    Some(Root0::Table) => Source::Table(name.trim_start_matches('%').to_owned()),
                    None => Source::Events,
                }
            };
            match names.iter_mut().find(|(n, _)| *n == name) {
                Some((_, held)) if *held == Source::Events && source != Source::Events => {
                    *held = source;
                }
                Some(_) => {}
                None => names.push((name, source)),
            }
        }
        // Events come first, then what they are joined with.
        names.sort_by_key(|(_, s)| {
            !matches!(s, Source::Events | Source::Detections | Source::Stage(_))
        });
        for (name, source) in names {
            let at = parts.at;
            self.inputs.push(fields::Input::new(&name, source, at));
        }
        if self.inputs.is_empty() {
            self.inputs
                .push(fields::Input::new("", Source::Events, parts.at));
        }
    }
}

/// The variables an expression names that are not fields.
#[verus_spec(r =>
    ensures
        part.is is Field ==> r@.len() == 0,
        r@.map_values(|name: String| name@) == names_in(preorder(*part)),
)]
pub(super) fn placeholder_names(part: &Part) -> Vec<String> {
    let mut parts = Vec::new();
    parts_of(part, &mut parts);
    let mut names: Vec<String> = Vec::new();
    let mut n = 0;
    proof! {
        assert(pointed(parts@) =~= preorder(*part));
        lemma_preorder(*part);
        if part.is is Field {
            assert(children(*part) =~= Seq::empty());
            assert(preorder(*part) =~= seq![*part]);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            pointed(parts@) == preorder(*part),
            part.is is Field ==> preorder(*part) == seq![*part] && names@.len() == 0,
            names@.map_values(|name: String| name@) =~= names_in(preorder(*part).take(n as int)),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        proof! {
            let all = preorder(*part);
            assert(all.take(n + 1).drop_last() =~= all.take(n as int));
            assert(all.take(n + 1).last() == all[n as int]);
        }
        proof! { assert(pointed(parts@)[n as int] == *parts@[n as int]); }
        if let Kind::Variable(name) = &parts[n].is {
            names.push(name.clone());
        }
        n += 1;
    }
    proof! { assert(preorder(*part).take(n as int) =~= preorder(*part)); }
    names
}

/// The name of a bare `$x`.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => part.is matches Kind::Variable(of) && of@ == name@,
            None => !(part.is is Variable),
        },
)]
pub(super) fn bare_variable(part: &Part) -> Option<String> {
    match &part.is {
        Kind::Variable(name) => Some(name.clone()),
        _ => None,
    }
}

/// What later stages have to know of a stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Stage {
    /// Its columns' types, by name.
    pub(super) columns: Named<Typed>,
    /// Its window, if it has one.
    pub(super) window: Option<Blocks>,
}

/// What a stage's window leaves of time.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Blocks {
    /// The seconds of a tumbling window, whose rows are each inside one block
    /// of a longer one.
    Apart(i64),
    /// Windows that overlap.
    Over,
}

impl Blocks {
    pub(super) const fn seconds(self) -> Option<i64> {
        match self {
            Self::Apart(seconds) => Some(seconds),
            Self::Over => None,
        }
    }
}

/// What a query makes of its joined rows, and what it reads them by.
#[verus_verify]
pub(super) struct Read<'p> {
    /// The things that `match` lists.
    pub(super) names: Vec<(String, Option<&'p Part>)>,
    pub(super) events: Events<'p>,
    pub(super) rest: Rest,
    /// Whether the query groups its joined rows.
    pub(super) grouped: bool,
}

verus! {

/// What `Lowering::named_first` leaves of a lowering: its name alone. Nothing is known of it, so a
/// theorem that needs more of it asks that.
pub(super) uninterp spec fn names_first(before: Lowering, query: Query, after: Lowering) -> bool;

/// What `Lowering::grouped_first` makes of `match`: its name alone, the same.
pub(super) uninterp spec fn groups_first(
    before: Lowering,
    query: Query,
    after: Lowering,
    rest: Rest,
    grouped: bool,
) -> bool;

/// Whether the lines of `events` are read by `Lowering::events`, between the lowering that
/// `named_first` leaves and the one that `grouped_first` is given.
pub(super) open spec fn read_by(
    before: Lowering,
    first: Lowering,
    then: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
) -> bool {
    &&& names_first(before, query, first)
    &&& are_sorted(first, then, query.events@, read.events)
    &&& groups_first(then, query, after, read.rest, read.grouped)
}

/// What `Lowering::read_first` gives of a query, and the lowering that it leaves.
pub(super) open spec fn is_read(
    before: Lowering,
    query: Query,
    after: Lowering,
    read: Read,
) -> bool {
    exists|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, after, read)
}

/// Whether the lowering before `outcome`, the keys, the window and whether the query groups are
/// those that `Lowering::read_first` gave of the query.
pub(super) closed spec fn is_made_of(before: Lowering, made: Made, query: Query) -> bool {
    exists|read: Read|
        {
            &&& #[trigger] is_read(before, query, made.first, read)
            &&& made.grouped == read.grouped
            &&& made.keys == read.rest.keys@
            &&& made.window == read.rest.window
        }
}

/// The same, and the joined rows of the plan are those of the lines of `events` that it gave,
/// where they are joined plainly, and where events may be absent the left joins of those over the
/// joins of the others.
pub(super) open spec fn has_joins(
    before: Lowering,
    of: Whole,
    made: Made,
    query: Query,
    read: Read,
) -> bool {
    &&& is_read(before, query, made.first, read)
    &&& made.grouped == read.grouped
    &&& made.keys == read.rest.keys@
    &&& made.window == read.rest.window
    &&& joins_plainly(made.last, read.events, query, made.window) ==> exists|join: Joining|
     #[trigger]
        is_joined_up(of, join, made.last, read.events, query, made.window, made.grouped)
    &&& stands_up(of, made.last, read.events, query, made.window, made.grouped)
}

} // verus!

#[verus_verify]
impl<'a> Lowering<'a, '_> {
    /// Reads all of a query before its `outcome`.
    #[verus_spec(r =>
        ensures
            is_read(*old(self), *parts, *final(self), r),
    )]
    fn read_first(&mut self, parts: &'a Query) -> Read<'a> {
        proof_decl! { let ghost before = *self; }
        let names = self.named_first(parts);
        proof_decl! { let ghost first = *self; }
        let events = self.events(parts);
        proof_decl! { let ghost then = *self; }
        let (rest, grouped) = self.grouped_first(parts, names.as_slice());
        let read = Read {
            names,
            events,
            rest,
            grouped,
        };
        proof! { assert(read_by(before, first, then, *parts, *self, read)); }
        read
    }

    /// Finds the inputs of a query and names what it says, before its lines are read.
    // unproved(pending #5246): it claims nothing, and `names_first` is just a name for it
    #[verus_verify(external_body)]
    #[verus_spec(
        ensures
            names_first(*old(self), *parts, *final(self)),
    )]
    fn named_first(&mut self, parts: &'a Query) -> Vec<(String, Option<&'a Part>)> {
        self.scan(parts);
        self.read_setup(parts);
        let names = self.match_names(parts);
        for statement in &parts.outcome {
            if let Some(name) = assignment(statement).and_then(|(left, ..)| bare_variable(left)) {
                self.outcomes.insert(name);
            }
        }
        for (name, _) in &names {
            self.keys.insert(name.clone());
        }
        names
    }

    /// Reads `match`, and says whether the query groups.
    // unproved(pending #5246): it claims nothing, and `groups_first` is just a name for it
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            groups_first(*old(self), *parts, *final(self), r.0, r.1),
    )]
    fn grouped_first(
        &mut self,
        parts: &'a Query,
        names: &[(String, Option<&'a Part>)],
    ) -> (Rest, bool) {
        let mut rest = Rest::default();
        self.group_keys(parts, names, &mut rest);
        let grouped = !rest.keys.is_empty() || self.aggregates(parts);
        self.rows = !grouped;
        (rest, grouped)
    }

    /// What a later stage has to know of a query that is read.
    #[verus_spec(
        ensures
            *final(self) == *old(self),
    )]
    fn stage_of(
        &mut self,
        parts: &Query,
        names: &[(String, Option<&Part>)],
        window: Option<&Window>,
    ) -> Stage {
        let window = Self::blocks_of(parts, window);
        let mut columns = self.defined_so_far();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                *self == *old(self),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            let (name, expr) = &names[n];
            let typed = match expr {
                Some(expr) => self.typed(expr),
                None => self.typed_placeholder(name.as_str()),
            };
            columns.insert(name.clone(), typed);
            n += 1;
        }
        Stage { columns, window }
    }

    /// The types of the variables of `outcome`.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn defined_so_far(&self) -> Named<Typed> {
        self.defined.clone()
    }

    /// What the window of a stage leaves of time.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn blocks_of(parts: &Query, window: Option<&Window>) -> Option<Blocks> {
        window
            .map(|w| {
                if w.kind == WindowKind::Tumbling {
                    Blocks::Apart(w.seconds)
                } else {
                    Blocks::Over
                }
            })
            .or_else(|| {
                parts
                    .matched
                    .iter()
                    .any(|m| m.window.is_some())
                    .then_some(Blocks::Over)
            })
    }
}

/// The plan of a query, whose parts `session` is told of as they are read, and
/// what a later stage has to know of it.
#[verus_spec(r =>
    ensures
        is_a_box(r.0.formal()) || exists|of: Whole, made: Made| #[trigger]
            is_plan_of(of, made, r.0.formal(), *parts) && is_made_of(*old(l), made, *parts)
                && of.then == *final(l) && exists|read: Read| #[trigger] has_joins(*old(l), of, made, *parts, read),
)]
pub(super) fn assemble<'a>(l: &mut Lowering<'a, '_>, parts: &'a Query) -> (Plan, Stage) {
    let read = l.read_first(parts);
    proof_decl! { let ghost (first, given) = (*l, read); }
    let Read {
        names,
        events,
        rest,
        grouped,
    } = read;
    let outcomes = l.outcome(parts, !rest.keys.is_empty(), grouped);
    proof_decl! { let ghost then = *l; }
    let condition = l.condition(parts, grouped);
    proof_decl! {
        let ghost made = Made {
            first,
            last: *l,
            by: rest.keys@.len() > 0,
            grouped,
            keys: rest.keys@,
            window: rest.window,
            outcomes,
            filters: condition.filters@,
        };
    }
    proof! {
        lemma_made(made, then, *parts);
        assert(is_read(*old(l), *parts, made.first, given));
        assert(is_made_of(*old(l), made, *parts));
    }
    let stage = l.stage_of(parts, names.as_slice(), rest.window.as_ref());
    let plan = l.materialize(parts, events, rest, outcomes, condition, grouped);
    proof! {
        if !is_a_box(plan.formal()) {
            let of = choose|of: Whole| #[trigger] is_whole(
                of,
                plan.formal(),
                taken_by(grouped, made.keys),
                made.window,
                made.outcomes,
                made.filters,
            ) && of.then == *l && is_beside(of, made.window, *parts) && (joins_plainly(
                made.last, given.events, *parts, made.window) ==> exists|join: Joining| #[trigger]
                is_joined_up(of, join, made.last, given.events, *parts, made.window, grouped))
                && stands_up(of, made.last, given.events, *parts, made.window, grouped);
            assert(is_plan_of(of, made, plan.formal(), *parts));
            assert(has_joins(*old(l), of, made, *parts, given));
        }
    }
    (plan, stage)
}

/// The inputs' filters, and the order in which they are joined.
#[verus_verify]
pub(super) struct Events<'p> {
    pub(super) filters: Vec<Vec<Predicate>>,
    /// Columns that stand for placeholders, set on an input in this order.
    pub(super) bound: Vec<Vec<(String, Term, ByteSpan)>>,
    pub(super) pairs: Vec<Pair>,
    pub(super) wheres: Vec<Conjunct<'p>>,
}

/// What `match` makes of the joined rows.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Default)]
pub(super) struct Rest {
    pub(super) keys: Vec<(String, Term)>,
    /// The inputs that the window's bins or hops go on.
    pub(super) window: Option<Window>,
    pub(super) at: Option<ByteSpan>,
}

/// The window of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone)]
pub(super) struct Window {
    pub(super) seconds: i64,
    pub(super) kind: WindowKind,
    pub(super) at: ByteSpan,
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, PartialEq, Eq)]
pub(super) enum WindowKind {
    Tumbling,
    Hop,
    After(usize),
    Before(usize),
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Outcomes {
    pub(super) aggregates: Vec<Aggregate>,
    /// Columns made after the group, in their order.
    pub(super) after: Vec<(String, Term, ByteSpan)>,
    /// Columns made of each row, where nothing is grouped.
    pub(super) rows: Vec<(String, Term, ByteSpan)>,
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) struct Conditions {
    /// The filters above the group or above the joins.
    pub(super) filters: Vec<(Predicate, ByteSpan)>,
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The names `match` groups by, with the expression that reads each: one for each thing
    /// that `match` lists, in its order, where it lists no name twice.
    ///
    /// A field has its path for a name, after its event variable where `match`
    /// has the same path of another one too.
    #[verus_spec(r =>
        ensures
            parts.matched@.len() == 1 && r@.len() == parts.matched@[0].by@.len() ==> names_parts(
                r@,
                parts.matched@[0].by@,
            ),
            forall|i: int, j: int|
                0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0@ != (#[trigger] r@[j]).0@,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::collapsible_if,
            clippy::manual_map,
            reason = "Verus reads no let chains, and follows a match further than a closure"
        )
    )]
    pub(super) fn match_names<'p>(&mut self, parts: &'p Query) -> Vec<(String, Option<&'p Part>)> {
        self.match_fields(parts);
        let mut out: Vec<(String, Option<&Part>)> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= parts.matched@.len(),
                c == 0 ==> out@.len() == 0,
                c == 1 ==> out@.len() <= parts.matched@[0].by@.len() && (out@.len()
                    == parts.matched@[0].by@.len() ==> names_parts(out@, parts.matched@[0].by@)),
                forall|i: int, j: int|
                    0 <= i < j < out@.len() ==> (#[trigger] out@[i]).0@ != (#[trigger] out@[j]).0@,
            decreases parts.matched@.len() - c,
        ))]
        while c < parts.matched.len() {
            let by = &parts.matched[c].by;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c < parts.matched@.len(),
                    *by == parts.matched@[c as int].by,
                    i <= by@.len(),
                    c == 0 ==> out@.len() <= i && (out@.len() == i ==> forall|k: int|
                        0 <= k < i ==> names_part(#[trigger] out@[k], by@[k])),
                    forall|i: int, j: int|
                        0 <= i < j < out@.len() ==> (#[trigger] out@[i]).0@ != (#[trigger] out@[j]).0@,
                decreases by@.len() - i,
            ))]
            while i < by.len() {
                let field = &by[i];
                let found = match &field.is {
                    Kind::Variable(name) => Some((name.clone(), None)),
                    Kind::Field(path) => match self.grouped_by(path) {
                        Some(column) => Some((column.to_owned(), Some(field))),
                        None => None,
                    },
                    _ => None,
                };
                if let Some(one) = found {
                    if !is_named(&out, one.0.as_str()) {
                        out.push(one);
                    }
                }
                i += 1;
            }
            c += 1;
        }
        out
    }

    /// The fields that `match` groups by, each with the column of the groups that has it.
    // unproved(pending #5246): it claims nothing
    #[verus_verify(external_body)]
    fn match_fields(&mut self, parts: &Query) {
        let fields: BTreeSet<(&str, String)> = (parts.matched.iter())
            .flat_map(|clause| &clause.by)
            .filter_map(|field| match &field.is {
                Kind::Field(path) => Some((path.of.as_str(), written_of(path))),
                _ => None,
            })
            .collect();
        for (of, path) in &fields {
            let shared = fields.iter().filter(|(_, other)| other == path).count() > 1;
            self.matched.push(Matched {
                of: (*of).to_owned(),
                path: path.clone(),
                column: if shared && !of.is_empty() {
                    format!("{of}.{path}")
                } else {
                    path.clone()
                },
            });
        }
    }
}

/// Whether one of some names is this one.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i]).0@ == name@,
)]
fn is_named(names: &[(String, Option<&Part>)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k]).0@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The column of the groups that has the value of a field, where `match`
    /// groups by it.
    #[verus_spec(r =>
        ensures
            match r {
                Some(column) => exists|i: int|
                    0 <= i < self.matched@.len() && (#[trigger] self.matched@[i]).of@ == path.of@
                        && self.matched@[i].path@ == written_of_path(*path)
                        && self.matched@[i].column@ == column@,
                None => forall|i: int|
                    0 <= i < self.matched@.len() ==> (#[trigger] self.matched@[i]).of@ != path.of@
                        || self.matched@[i].path@ != written_of_path(*path),
            },
    )]
    pub(super) fn grouped_by(&self, path: &Path) -> Option<&str> {
        let written = written_of(path);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.matched@.len(),
                written@ == written_of_path(*path),
                forall|k: int|
                    0 <= k < i ==> (#[trigger] self.matched@[k]).of@ != path.of@
                        || self.matched@[k].path@ != written_of_path(*path),
            decreases self.matched@.len() - i,
        ))]
        while i < self.matched.len() {
            let field = &self.matched[i];
            if field.of.as_str() == path.of.as_str() && field.path.as_str() == written.as_str() {
                return Some(field.column.as_str());
            }
            i += 1;
        }
        None
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The conditions of `events`, sorted into filters, keys and the rest.
    #[verus_spec(r =>
        ensures
            are_sorted(*old(self), *final(self), parts.events@, r),
    )]
    pub(super) fn events<'p>(&mut self, parts: &'p Query) -> Events<'p> {
        let mut out = Events {
            filters: Vec::new(),
            bound: Vec::new(),
            pairs: Vec::new(),
            wheres: Vec::new(),
        };
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= self.inputs@.len(),
                *self == *old(self),
                out.filters@.len() == n,
                out.bound@.len() == n,
                forall|k: int| 0 <= k < n ==> (#[trigger] out.bound@[k])@.len() == 0,
                forall|k: int| 0 <= k < n ==> (#[trigger] out.filters@[k])@.len() == 0,
                out.pairs@.len() == 0,
                out.wheres@.len() == 0,
            decreases self.inputs@.len() - n,
        ))]
        while n < self.inputs.len() {
            out.filters.push(Vec::new());
            out.bound.push(Vec::new());
            n += 1;
        }
        let mut conjuncts: Vec<&'p Part> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts.events@.len(),
                self.inputs == old(self).inputs,
                self.outcomes == old(self).outcomes,
                self.placeholders == old(self).placeholders,
                self.profile == old(self).profile,
                self.quantified == old(self).quantified,
                pointed(conjuncts@) == all_conjuncts(parts.events@, n as int),
            decreases parts.events@.len() - n,
        ))]
        while n < parts.events.len() {
            let statement = &parts.events[n];
            match &statement.says {
                Says::Cross(_) => {
                    self.session.stage(statement.at);
                    self.session.leave_out(
                        statement.at,
                        "a join with no keys is made of the inputs this names",
                    );
                }
                // The whole query is a box: `Lowering::refused`.
                Says::Outer(_) => self.session.stage(statement.at),
                // The lines of a section are one `and`, so an `and` written on
                // one of them is a part of the same chain.
                Says::Part(expr) => add_conjuncts(expr, &mut conjuncts),
            }
            n += 1;
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= conjuncts@.len(),
                self.inputs == old(self).inputs,
                self.outcomes == old(self).outcomes,
                self.placeholders == old(self).placeholders,
                self.profile == old(self).profile,
                self.quantified == old(self).quantified,
            decreases conjuncts@.len() - n,
        ))]
        while n < conjuncts.len() {
            self.tell(conjuncts[n], 0);
            n += 1;
        }
        proof_decl! { let ghost (from, none) = (*self, out); }
        let used = self.definitions(parts, &conjuncts, &mut out);
        proof_decl! { let ghost (mid, had) = (*self, out); }
        proof! {
            assert forall|c: int, name: Text, input: usize| 0 <= c < conjuncts@.len() && #[trigger] gives_field(
                *old(self), *conjuncts@[c], name, input) implies used@[c] by {
                assert(gives_field(from, *conjuncts@[c], name, input));
            }
            assert(used_told(*old(self), conjuncts@, used@));
        }
        self.sort_lines(&conjuncts, &used, &mut out);
        proof! {
            assert(defined_from(*old(self), from, mid, conjuncts@, none, had));
            assert(sorted_from(*old(self), mid, *self, parts.events@, conjuncts@, used@, had, out));
        }
        out
    }
}

verus! {

/// The lines that a part is: those of an `and`, or the part.
pub(super) open spec fn conjuncts(part: Part) -> Seq<Part> {
    match part.is {
        Kind::And(of) => of@,
        _ => seq![part],
    }
}

/// The lines of the first `n` statements of `events`, an `and` as its parts.
pub(super) open spec fn all_conjuncts(events: Seq<Line>, n: int) -> Seq<Part>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        all_conjuncts(events, n - 1) + match events[n - 1].says {
            Says::Part(part) => conjuncts(part),
            _ => Seq::empty(),
        }
    }
}

/// Whether some lines are those of `events`, the ones `used` are its definitions
/// ([`used_told`]), and the others were sorted into what `r` has more than `had`.
pub(super) open spec fn sorted_from(
    l: Lowering,
    mid: Lowering,
    is: Lowering,
    events: Seq<Line>,
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    r: Events,
) -> bool {
    &&& pointed(lines) == all_conjuncts(events, events.len() as int)
    &&& used_told(l, lines, used)
    &&& exists|from: Lowering, none: Events| #[trigger] defined_from(l, from, mid, lines, none, had)
    &&& is_sorted(mid, is, lines, used, had, r)
}

/// Whether nothing is there but the lists of each input.
pub(super) open spec fn is_bare(l: Lowering, none: Events) -> bool {
    &&& none.filters@.len() == l.inputs@.len() && none.bound@.len() == l.inputs@.len()
    &&& forall|k: int| 0 <= k < none.filters@.len() ==> (#[trigger] none.filters@[k])@.len() == 0
    &&& forall|k: int| 0 <= k < none.bound@.len() ==> (#[trigger] none.bound@[k])@.len() == 0
    &&& none.pairs@.len() == 0 && none.wheres@.len() == 0
}

/// Whether `had` is what `Lowering::definitions` has made of the lines, in a lowering with the
/// inputs, the outcomes and the placeholders of `l`, with nothing there before.
pub(super) open spec fn defined_from(
    l: Lowering,
    from: Lowering,
    mid: Lowering,
    lines: Seq<&Part>,
    none: Events,
    had: Events,
) -> bool {
    &&& from.inputs == l.inputs && from.outcomes == l.outcomes && from.placeholders
        == l.placeholders
    &&& from.profile == l.profile && from.quantified == l.quantified
    &&& is_bare(l, none)
    &&& definitions_told(from, mid, lines, none, had)
}

/// Whether `r` is the lines of `events`, sorted.
pub(super) open spec fn are_sorted(
    l: Lowering,
    is: Lowering,
    events: Seq<Line>,
    r: Events,
) -> bool {
    exists|mid: Lowering, lines: Seq<&Part>, used: Seq<bool>, had: Events| #[trigger]
        sorted_from(l, mid, is, events, lines, used, had, r)
}

} // verus!

/// Adds the lines that a part is.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + conjuncts(*part),
)]
fn add_conjuncts<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    proof! { broadcast use lemma_pointed_push; }
    proof_decl! { let ghost was = pointed(out@); }
    if let Kind::And(of) = &part.is {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= of@.len(),
                pointed(out@) =~= was + of@.take(n as int),
            decreases of@.len() - n,
        ))]
        while n < of.len() {
            proof_decl! { let ghost before = out@; }
            out.push(&of[n]);
            proof! { lemma_pointed_push(before, &of@[n as int]); }
            proof! { assert(of@.take(n + 1) =~= of@.take(n as int).push(of@[n as int])); }
            n += 1;
        }
        proof! { assert(of@.take(n as int) =~= of@); }
    } else {
        out.push(part);
        proof! { assert(pointed(out@) =~= was + seq![*part]); }
    }
}
