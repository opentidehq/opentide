//! The advanced form: the stages of a search, one after the other, as
//! `opentide_exabeam::statements` reads them.
//!
//! What is proved: a search gives rows that `results` says it may give, for every stage
//! that has a meaning there.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Part;
use opentide_exabeam::statements::{Each, Limited, Stage, Stages, Statement};
use vstd::prelude::*;

use super::column::Shown;
#[cfg(verus_keep_ghost)]
use super::column::names_of;
#[cfg(verus_keep_ghost)]
use super::each::holds_no_list;
#[cfg(verus_keep_ghost)]
use super::extracted_told::extracts_to;
#[cfg(verus_keep_ghost)]
use super::filtered_told::{
    lemma_fits, lemma_given_kept_or_named, lemma_given_none_found, lemma_given_one_more,
    lemma_looks_one_more, lemma_placed,
};
#[cfg(verus_keep_ghost)]
use super::first::{Sorted, sorts_of, ways_of};
#[cfg(verus_keep_ghost)]
use super::given::{How, May, given, known_by, knows, lowers, place_of, sorts, then};
#[cfg(verus_keep_ghost)]
use super::given::{
    beside, is_read, lemma_given_dressed, lemma_given_events, lemma_given_filter, lemma_given_more,
    lemma_given_wider, setting,
};
use super::glyphs::{is, lower};
#[cfg(verus_keep_ghost)]
use super::looked_told::{flat_at, flat_in, lemma_flat};
#[cfg(verus_keep_ghost)]
use super::lookup::Table;
use super::lookup::filled;
#[cfg(verus_keep_ghost)]
use super::lookup::lists;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, looks_in, value_of};
use super::names::{copied, distinct, groups, listed, unread, with_extractions};
#[cfg(verus_keep_ghost)]
use super::piped_told::looked_at;
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::declared;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked, asked_names, passes};
#[cfg(verus_keep_ghost)]
use super::search_told::{
    are_looked, emptied, ends_limited, gathered, lemma_emptied_none, lemma_emptied_one,
    lemma_search_first, lemma_search_whole, the_events,
};
#[cfg(verus_keep_ghost)]
use super::stages_told::{
    apart, arrived, lemma_each, lemma_given_eased, lemma_kept, lemma_kept_sorted, lemma_looked,
    lemma_stage_unread, lemma_staged_none, lemma_staged_one, lemma_statement_limit,
    lemma_statement_unread, lemma_statement_whole, lemma_unread_same, making,
};
use super::stated::sorted_by;
use super::{DEFAULT_ROWS, Lowering, events};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{From, Plan, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each, lemma_filter_from, nodes, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::true_when;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::{env::Scope, json::Json, meaning::World, module as means};

verus! {

impl Lowering<'_> {
    /// What a query can say of the result at hand.
    pub(super) open(super) spec fn known(self) -> Known {
        known_by(
            self.shown,
            ways_of(self.order),
            match self.named {
                Some((name, _)) => Some(name@),
                None => None,
            },
        )
    }

    /// How a plan made now is read, in the runs that `when` looks at.
    pub(super) open(super) spec fn how(self, when: spec_fn(Setting) -> bool) -> How {
        How {
            query: self.query@,
            each: match self.each {
                Some(field) => Some(field@),
                None => None,
            },
            named: self.session.named(),
            cut: declared(self.session.cuts()),
            when,
        }
    }

    /// Whether what it knows of the order is of one length, and the session has none of
    /// the tokenizers or all three.
    pub(super) open(super) spec fn is_well(self) -> bool {
        &&& self.order matches Some(of) ==> of.by@.len() == of.ways@.len()
        &&& self.session.cuts() == Map::<Text, Text>::empty() || declared(self.session.cuts())
    }

    /// Whether a step from an earlier state kept what no stage changes, kept the
    /// tokenizers, and only added plans with a name, which no other has.
    pub(super) open(super) spec fn follows(self, before: Self) -> bool {
        &&& self.query@ == before.query@
        &&& declared(before.session.cuts()) ==> declared(self.session.cuts())
        &&& self.session.alone() == before.session.alone()
        &&& self.session.call() == before.session.call()
        &&& before.session.named().is_prefix_of(self.session.named())
        &&& apart(before.session.named()) ==> apart(self.session.named())
    }

    /// Whether it also kept what is known of the result at hand and the statement.
    pub(super) open(super) spec fn stays(self, before: Self) -> bool {
        &&& self.follows(before)
        &&& self.each == before.each
        &&& self.shown == before.shown
        &&& self.limited == before.limited
    }

    /// Whether it adds the tables that these filters look in.
    pub(super) open(super) spec fn looks_too(
        self,
        before: Self,
        filters: Seq<(Part, ByteSpan)>,
    ) -> bool {
        forall|table: Text| #[trigger]
            lists(self.tables@, table) <==> lists(before.tables@, table) || exists|i: int|
                0 <= i < filters.len() && looks_in((#[trigger] filters[i]).0, table)
    }
}

/// Whether what is known says that `AS` gave the result this name.
pub open spec fn calls(k: Known, named: Option<(String, ByteSpan)>) -> bool {
    k.called == match named {
        Some((name, _)) => Some(name@),
        None => None,
    }
}

/// The step of a filter that is every one of these.
pub open spec fn finding(k: Known, filters: Seq<(Part, ByteSpan)>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out == before.filter(|one: Row| passes(asked(s, k, one.row), filters))
}

/// The step of a statement.
pub open spec fn stating(k: Known, of: Statement, at: ByteSpan, later: Seq<Stage>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::may_give(s, k, of, at, later, before, out)
}

/// The step of a stage.
pub open spec fn staging(k: Known, of: Stage, preceded: bool, later: Seq<Stage>) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::stage_gives(s, k, of, preceded, later, before, out)
}

/// The step of some stages.
pub open spec fn staged(stages: Seq<Stage>, preceded: bool, n: int) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        results::stages_give(s, stages, preceded, n, before, out)
}

/// The rows that a search may give.
pub open spec fn searching(filter: Seq<(Part, ByteSpan)>, stages: Seq<Stage>) -> May {
    |s: Setting, out: Seq<Row>| results::search_gives(s, first_filter(filter), stages, out)
}

/// The filter that a search begins with, where there is one.
pub open spec fn first_filter(of: Seq<(Part, ByteSpan)>) -> Option<Part> {
    if of.len() == 0 {
        None
    } else {
        Some(of[0].0)
    }
}

/// The tables after one stage more: those of before, and those it looks in.
proof fn lemma_listed_in_turn(
    first: Seq<Table>,
    before: Seq<Table>,
    now: Seq<Table>,
    stages: Seq<Stage>,
    preceded: bool,
    i: int,
)
    requires
        0 <= i < stages.len(),
        forall|table: Text| #[trigger]
            lists(before, table) <==> lists(first, table) || exists|j: int|
                0 <= j < i && #[trigger] results::nth_looks_in(stages, preceded, j, table),
        forall|table: Text| #[trigger]
            lists(now, table) <==> lists(before, table) || results::stage_looks_in(
                results::known(stages, preceded, i),
                stages[i],
                preceded || i > 0,
                table,
            ),
    ensures
        forall|table: Text| #[trigger]
            lists(now, table) <==> lists(first, table) || exists|j: int|
                0 <= j < i + 1 && #[trigger] results::nth_looks_in(stages, preceded, j, table),
{
    assert forall|table: Text| #[trigger]
        lists(now, table) <==> lists(first, table) || exists|j: int|
            0 <= j < i + 1 && #[trigger] results::nth_looks_in(stages, preceded, j, table) by {
        assert(results::nth_looks_in(stages, preceded, i, table) == results::stage_looks_in(
            results::known(stages, preceded, i),
            stages[i],
            preceded || i > 0,
            table,
        ));
        assert(lists(now, table) <==> lists(before, table) || results::nth_looks_in(
            stages,
            preceded,
            i,
            table,
        ));
        if exists|j: int|
            0 <= j < i + 1 && #[trigger] results::nth_looks_in(stages, preceded, j, table) {
            let j = choose|j: int|
                0 <= j < i + 1 && #[trigger] results::nth_looks_in(stages, preceded, j, table);
            if j < i {
                assert(lists(before, table));
            }
        }
    }
}

} // verus!

/// Whether the names of a statement are of the result just before it: it has no `FROM`,
/// or one with the name that `AS` gave that result.
#[verus_spec(r =>
    ensures
        forall|k: Known| #[trigger] calls(k, *named) ==> r == results::reads_before(*of, k),
)]
#[expect(
    clippy::ref_option,
    reason = "its contract speaks of the field as it is"
)]
fn reads_before(of: &Statement, named: &Option<(String, ByteSpan)>) -> bool {
    match (&of.from, named) {
        (None, _) => true,
        (Some((name, _)), Some((given, _))) => is(name, &lower(given)),
        (Some(_), None) => false,
    }
}

/// The statement that a `FOREACH` repeats, where it is one that it takes: one that shows
/// the rows it reads, one by one, and names nothing. With it, where it is written.
#[verus_spec(r =>
    ensures
        match r {
            Some((inner, at)) => results::repeated(*of) == Some(*inner) && at == of.inner->0.at,
            None => results::repeated(*of) is None,
        },
)]
fn repeated(of: &Each) -> Option<(&Statement, ByteSpan)> {
    match &of.inner {
        Some(inner) => match &inner.says {
            Stages::Statement(of)
                if !groups(of)
                    && of.order.is_none()
                    && of.from.is_none()
                    && of.alias.is_none()
                    && !distinct(of) =>
            {
                Some((of, inner.at))
            }
            _ => None,
        },
        None => None,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// What lowers the parts of a statement whose clauses read these names.
    #[verus_spec(r =>
        ensures
            forall|when: spec_fn(Setting) -> bool| lowers(r, #[trigger] self.how(when)),
            *r.shown == *shown,
            r.query@ == self.query@,
    )]
    pub(super) fn reading<'l>(&'l self, shown: &'l Shown) -> Lower<'l, 'l> {
        Lower {
            s: &self.session,
            query: self.query,
            each: match &self.each {
                Some(field) => Some(field.as_str()),
                None => None,
            },
            shown,
        }
    }

    /// The rows of a search: of the events that its filter finds, where it begins with
    /// one, what its stages give, and no more than a search returns. None come where a
    /// context table that it looks in is empty.
    #[verus_spec(r =>
        requires
            old(self).known() == results::as_events(),
            old(self).each is None,
            old(self).order is None,
            old(self).is_well(),
            !old(self).limited,
            old(self).tables@.len() == 0,
            filter@.len() <= 1,
            given(plan.formal(), old(self).how(looked_at(first_filter(filter@), stages@)), Seq::empty(),
                |s: Setting, out: Seq<Row>| out == s.events),
        ensures
            final(self).follows(*old(self)),
            final(self).each is None,
            exists|by: Seq<Named>| #[trigger] given(r.formal(), final(self).how(looked_at(first_filter(filter@), stages@)), by,
                searching(filter@, stages@)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    pub(super) fn search(
        &mut self,
        plan: Plan,
        filter: &[(Part, ByteSpan)],
        stages: &[Stage],
        all: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost events = plan.formal();
            let ghost when = looked_at(first_filter(filter@), stages@);
            let ghost how = self.how(when);
        }
        let none = Shown::of_events();
        proof! {
            assert(names_of(none.names@) =~= Seq::<(Text, Named)>::empty());
            assert(knows(none, results::as_events()));
            assert(given(events, how, Seq::empty(), the_events()));
        }
        let mut plan = self.filtered(plan, filter, &none);
        proof_decl! {
            let ghost first = then(the_events(), finding(results::as_events(), filter@));
            assert(given(plan.formal(), self.how(when), Seq::empty(), first));
            lemma_flat(filter@, stages@);
            assert(flat_in(when, first, stages@, filter@.len() > 0));
            assert(sorts_of(self.order) =~= Seq::<Named>::empty());
            assert(given(plan.formal(), self.how(when), sorts_of(self.order), first));
        }
        proof_decl! { let ghost of_filter = self.tables@; }
        proof! {
            assert forall|name: Text| #[trigger] lists(of_filter, name)
                <==> exists|i: int| 0 <= i < filter@.len() && looks_in((#[trigger] filter@[i]).0, name) by {}
        }
        plan = self.stages(plan, stages, !filter.is_empty());
        proof_decl! {
            let ghost preceded = filter@.len() > 0;
            let ghost many = stages@.len() as int;
            let ghost k = results::known(stages@, preceded, many);
            let ghost after = then(first, staged(stages@, preceded, many));
            assert(given(plan.formal(), self.how(when), sorts_of(self.order), after));
            assert(k.sorted == ways_of(self.order));
        }
        self.leave_name("no FROM reads the name");
        self.table_bounds();
        proof_decl! {
            let ghost how = self.how(when);
            let ghost by = sorts_of(self.order);
            let ghost looked = self.tables@;
            assert(are_looked(filter@, stages@, looked)) by {
                assert forall|name: Text| #[trigger] lists(looked, name) <==> results::looks_anywhere(
                    super::stages::first_filter(filter@),
                    stages@,
                    name,
                ) by {
                    lemma_looked(filter@, stages@, name);
                    assert((first_filter(filter@) is Some) == !(filter@.len() == 0));
                    assert(lists(looked, name) <==> lists(of_filter, name) || exists|i: int|
                        0 <= i < stages@.len() && #[trigger] results::nth_looks_in(stages@, first_filter(filter@) is Some, i, name));
                }
            }
            lemma_emptied_none(plan.formal(), how, by, after, looked);
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.tables@.len(),
                self.tables@ == looked,
                self.how(when) == how,
                sorts_of(self.order) == by,
                given(plan.formal(), how, by, then(after, emptied(looked, i as int))),
            decreases self.tables@.len() - i,
        ))]
        while i < self.tables.len() {
            let table = &self.tables[i];
            let meets = filled(&self.session, table);
            proof_decl! {
                let ghost input = plan.formal();
                let ghost condition = meets;
                let ghost name = looked[i as int].name@;
                let ghost finds = |s: Setting, row: Record| (s.env.references)(name).len() > 0;
                let ghost before = then(after, emptied(looked, i as int));
            }
            let filtered = plan.filter(meets);
            proof_decl! { let ghost plain = filtered.formal(); }
            let filtered = filtered.from(From::Engine);
            proof_decl! { let ghost node = filtered.formal(); }
            plan = filtered.at(self.session.place(table.at), self.session.via());
            proof! {
                assert(nodes::is_node(node, "filter"@, seq![("input"@, input), ("where"@, condition.formal()), ("from"@, From::Engine.formal())])) by {
                    assert(nodes::is_node(plain, "filter"@, seq![("input"@, input), ("where"@, condition.formal())]));
                    assert(seq![("input"@, input), ("where"@, condition.formal())] + seq![("from"@, From::Engine.formal())]
                        =~= seq![("input"@, input), ("where"@, condition.formal()), ("from"@, From::Engine.formal())]);
                }
                assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies (p matches means::Plan::Filter { input: q, condition: c }
                    && says_plan(input, *q) && says(condition.formal(), c)) by {
                    lemma_filter_from(node, input, condition.formal(), From::Engine.formal(), p);
                }
                assert forall|w: World, here: Scope| is_read(how, w, here)
                    implies #[trigger] true_when(w, condition, here, finds(setting(how, w, here), here.row)) by {}
                lemma_given_filter(input, node, condition, how, by, before, finds);
                lemma_given_dressed(
                    plan.formal(),
                    node,
                    how,
                    by,
                    then(before, |s: Setting, rows: Seq<Row>, out: Seq<Row>| out == rows.filter(|one: Row| finds(s, one.row))),
                );
                lemma_emptied_one(plan.formal(), how, by, after, looked, i as int, finds);
            }
            i += 1;
        }
        proof_decl! {
            let ghost input = plan.formal();
            let ghost all_of = gathered(filter@, stages@, looked);
            assert(given(input, how, by, all_of));
            if self.limited {
                lemma_search_whole(plan.formal(), how, by, filter@, stages@, looked);
            }
        }
        if !self.limited {
            plan = self
                .reading(&self.shown)
                .first(plan, &self.order, DEFAULT_ROWS, false, all);
            proof! {
                let top = |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(s, k, DEFAULT_ROWS as nat, before, out);
                assert(k.sorted == ways_of(self.order));
                assert(given(plan.formal(), how, by, then(all_of, top)));
                assert(!ends_limited(filter@, stages@));
                lemma_search_first(plan.formal(), how, by, filter@, stages@, looked);
            }
            self.is_read();
        }
        self.forget_order();
        proof! {
            assert(given(plan.formal(), self.how(when), by, searching(filter@, stages@)));
        }
        plan
    }

    /// The stages, one after the other. `preceded` says that a filter stands before them.
    #[verus_spec(r =>
        requires
            old(self).is_well(),
            old(self).each is None,
            old(self).known() == results::as_events(),
        ensures
            final(self).is_well(),
            final(self).follows(*old(self)),
            final(self).each is None,
            final(self).known() == results::known(stages@, preceded, stages@.len() as int),
            stages@.len() > 0 ==> final(self).limited == results::has_limit(
                results::known(stages@, preceded, stages@.len() - 1),
                stages@.last(),
                preceded || stages@.len() > 1,
            ),
            stages@.len() == 0 ==> final(self).limited == old(self).limited,
            forall|table: Text| #[trigger] lists(final(self).tables@, table) <==> lists(old(self).tables@, table)
                || exists|i: int| 0 <= i < stages@.len() && #[trigger] results::nth_looks_in(stages@, preceded, i, table),
            forall|when: spec_fn(Setting) -> bool, may: May|
                #[trigger] given(plan.formal(), old(self).how(when), sorts_of(old(self).order), may)
                    && flat_in(when, may, stages@, preceded)
                ==> given(r.formal(), final(self).how(when), sorts_of(final(self).order), then(may, staged(stages@, preceded, stages@.len() as int))),
    )]
    pub(super) fn stages(&mut self, plan: Plan, stages: &[Stage], preceded: bool) -> Plan {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost by = sorts_of(self.order);
        }
        let mut plan = plan;
        proof! {
            assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                implies given(plan.formal(), self.how(when), sorts_of(self.order), then(may, staged(stages@, preceded, 0))) by {
                lemma_staged_none(input, old(self).how(when), by, may, stages@, preceded);
            }
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= stages@.len(),
                self.is_well(),
                self.follows(*old(self)),
                self.each is None,
                self.known() == results::known(stages@, preceded, i as int),
                i > 0 ==> self.limited == results::has_limit(
                    results::known(stages@, preceded, i - 1),
                    stages@[i - 1],
                    preceded || i > 1,
                ),
                i == 0 ==> self.limited == old(self).limited,
                forall|table: Text| #[trigger] lists(self.tables@, table) <==> lists(old(self).tables@, table)
                    || exists|j: int| 0 <= j < i && #[trigger] results::nth_looks_in(stages@, preceded, j, table),
                forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                    && flat_in(when, may, stages@, preceded)
                    ==> given(plan.formal(), self.how(when), sorts_of(self.order), then(may, staged(stages@, preceded, i as int))),
            decreases stages@.len() - i,
        ))]
        while i < stages.len() {
            self.limited = false;
            proof_decl! {
                let ghost before = plan.formal();
                let ghost state_before = *self;
                let ghost by_before = sorts_of(self.order);
                let ghost tables_before = self.tables@;
                let ghost k = self.known();
            }
            let later = &stages[i + 1..];
            proof! { assert(later@ =~= stages@.skip(i + 1)); }
            plan = self.stage(plan, &stages[i], preceded || i > 0, later);
            proof_decl! {
                let ghost made = plan.formal();
                let ghost state_made = *self;
                let ghost by_made = sorts_of(self.order);
                let ghost known_made = self.known();
            }
            plan = self.session.eased(plan);
            proof! {
                assert(self.known() == known_made);
                assert((preceded || i + 1 > 1) == (preceded || i > 0));
                assert(self.known() == results::known(stages@, preceded, i + 1));
                lemma_listed_in_turn(old(self).tables@, tables_before, self.tables@, stages@, preceded, i as int);
                assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                    && flat_in(when, may, stages@, preceded)
                    implies given(plan.formal(), self.how(when), sorts_of(self.order), then(may, staged(stages@, preceded, i + 1))) by {
                    let so_far = then(may, staged(stages@, preceded, i as int));
                    let how_made = state_made.how(when);
                    assert(given(before, state_before.how(when), by_before, so_far));
                    assert(super::looked_told::flat_before(when, may, stages@, preceded, i as int));
                    assert(flat_at(when, so_far, k, stages@[i as int], preceded || i > 0));
                    assert(given(made, how_made, by_made, then(so_far, staging(k, stages@[i as int], preceded || i > 0, stages@.skip(i + 1)))));
                    lemma_staged_one(made, how_made, by_made, may, stages@, preceded, i as int);
                    lemma_given_eased(made, plan.formal(), how_made, self.how(when).named, by_made, then(may, staged(stages@, preceded, i + 1)));
                    assert(beside(how_made, self.how(when).named) == self.how(when));
                }
            }
            i += 1;
        }
        plan
    }

    /// One of them.
    #[verus_spec(r =>
        requires
            old(self).is_well(),
            old(self).each is None,
            !old(self).limited,
        ensures
            final(self).is_well(),
            final(self).follows(*old(self)),
            final(self).each is None,
            final(self).known() == results::stage_after(old(self).known(), *stage, preceded, later@),
            final(self).limited == results::has_limit(old(self).known(), *stage, preceded),
            forall|table: Text| #[trigger] lists(final(self).tables@, table) <==> lists(old(self).tables@, table)
                || results::stage_looks_in(old(self).known(), *stage, preceded, table),
            forall|when: spec_fn(Setting) -> bool, may: May|
                #[trigger] given(plan.formal(), old(self).how(when), sorts_of(old(self).order), may)
                    && flat_at(when, may, old(self).known(), *stage, preceded)
                ==> given(r.formal(), final(self).how(when), sorts_of(final(self).order), then(may, staging(old(self).known(), *stage, preceded, later@))),
    )]
    fn stage(&mut self, plan: Plan, stage: &Stage, preceded: bool, later: &[Stage]) -> Plan {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost by = sorts_of(self.order);
            let ghost k = self.known();
            let ghost tables_before = self.tables@;
        }
        match &stage.says {
            Stages::Statement(of) => {
                let r = self.statement(plan, of, stage.at, later);
                proof! {
                    let read = results::filters_read(results::start(k, *of), *of);
                    assert forall|table: Text| #[trigger] lists(self.tables@, table) <==> lists(tables_before, table)
                        || results::stage_looks_in(k, *stage, preceded, table) by {
                        assert(!results::unread_stage(k, *stage, preceded));
                        assert(results::stage_looks_in(k, *stage, preceded, table) == results::any_looks_in(read, table));
                    }
                    assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                        implies given(r.formal(), self.how(when), sorts_of(self.order), then(may, staging(k, *stage, preceded, later@))) by {
                        let (from, to) = (then(may, stating(k, *of, stage.at, later@)), then(may, staging(k, *stage, preceded, later@)));
                        assert forall|s: Setting, out: Seq<Row>| #[trigger] from(s, out) implies to(s, out) by {
                            let before = choose|before: Seq<Row>| #[trigger] may(s, before) && stating(k, *of, stage.at, later@)(s, before, out);
                            let step = staging(k, *stage, preceded, later@);
                            assert(step(s, before, out));
                        }
                        lemma_given_wider(r.formal(), self.how(when), sorts_of(self.order), from, to);
                    }
                }
                r
            }
            Stages::Each(each) => {
                proof! { assert(*stage == (Stage { at: stage.at, says: Stages::Each(*each) })); }
                {
                    proof_with! { Ghost(later@) }
                    self.foreach(plan, each, stage.at, preceded)
                }
            }
            Stages::Unread => {
                self.leave_name("the next stage is a box over the result it names");
                proof_decl! { let ghost state_left = *self; }
                let r = self.unlowered("statement", plan, stage.at);
                proof! {
                    assert(self.known() == results::as_events());
                    assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                        implies given(r.formal(), self.how(when), sorts_of(self.order), then(may, staging(k, *stage, preceded, later@))) by {
                        assert(state_left.how(when) == old(self).how(when));
                        assert(results::unread_stage(k, *stage, preceded));
                        lemma_stage_unread(r.formal(), self.how(when), may, k, *stage, preceded, later@);
                    }
                }
                r
            }
        }
    }

    /// Says why the name of the result just before is not in the module.
    #[verus_spec(
        ensures
            final(self).stays(*old(self)),
            final(self).session.named() == old(self).session.named(),
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).tables == old(self).tables,
            final(self).order == old(self).order,
            final(self).named is None,
    )]
    pub(super) fn leave_name(&mut self, because: &'static str) {
        if let Some((_, at)) = self.named.take() {
            self.session.leave_out(at, because);
        }
    }

    /// Drops the order at hand, saying so where nothing read it.
    #[verus_spec(
        ensures
            final(self).stays(*old(self)),
            final(self).session.named() == old(self).session.named(),
            final(self).session.cuts() == old(self).session.cuts(),
            final(self).tables == old(self).tables,
            final(self).named == old(self).named,
            final(self).order is None,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
    )]
    pub(super) fn forget_order(&mut self) {
        if let Some(sorted) = self.order.take() {
            if !sorted.read {
                self.session
                    .leave_out(sorted.at, "no LIMIT reads the order");
            }
        }
    }

    /// One statement, each clause at the point of the search where it applies.
    #[verus_spec(r =>
        requires
            old(self).is_well(),
        ensures
            final(self).is_well(),
            final(self).follows(*old(self)),
            final(self).each == old(self).each,
            final(self).known() == results::after(old(self).known(), *of, later@),
            final(self).limited == (old(self).limited || of.limit is Some && !results::unread(results::start(old(self).known(), *of), *of)),
            final(self).looks_too(*old(self), results::filters_read(results::start(old(self).known(), *of), *of)),
            forall|when: spec_fn(Setting) -> bool, may: May|
                #[trigger] given(plan.formal(), old(self).how(when), sorts_of(old(self).order), may)
                ==> given(r.formal(), final(self).how(when), sorts_of(final(self).order), then(may, stating(old(self).known(), *of, at, later@))),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    fn statement(&mut self, plan: Plan, of: &Statement, at: ByteSpan, later: &[Stage]) -> Plan {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost by = sorts_of(self.order);
            let ghost k = self.known();
            let ghost start = results::start(k, *of);
        }
        let mut plan = plan;
        let reads = reads_before(of, &self.named);
        proof! { assert(calls(k, self.named)); }
        self.leave_name(if of.from.is_some() && reads {
            "the next statement reads the result it names"
        } else {
            "no FROM reads the name"
        });
        // Another FROM reads a result of which nothing is known.
        let before = if reads {
            copied(&self.shown)
        } else {
            Shown::of_events()
        };
        proof! {
            assert(names_of(before.names@) =~= start.shown);
            assert(knows(before, start));
        }
        let shows = listed(of);
        if let Some((columns, _)) = &shows {
            let named = with_extractions(&before, columns);
            if let Some(clause) = unread(&before, &named, of, columns) {
                proof! { assert(results::unread(start, *of)); }
                proof_decl! { let ghost state_left = *self; }
                let r = self.unlowered(clause, plan, at);
                proof! {
                    assert(self.known() == results::as_events());
                    assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                        implies given(r.formal(), self.how(when), sorts_of(self.order), then(may, stating(k, *of, at, later@))) by {
                        assert(state_left.how(when) == old(self).how(when));
                        lemma_statement_unread(r.formal(), self.how(when), may, k, *of, at, later@);
                    }
                }
                return r;
            }
        }
        proof! { assert(!results::unread(start, *of)); }
        if let Some((_, at)) = &of.from {
            if reads {
                self.session
                    .leave_out(*at, "it reads the result just before it");
            } else {
                self.forget_order();
                plan = self.boxed("FROM", Why::Unresolved, plan, *at);
                proof! { assert(results::from_at(*of) == *at); }
            }
        }
        proof_decl! {
            let ghost came = plan.formal();
            let ghost by_came = sorts_of(self.order);
            let ghost state_came = *self;
            assert(ways_of(self.order) == start.sorted);
            assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                implies given(came, state_came.how(when), by_came, arrived(may, reads, results::from_at(*of))) by {
                assert(state_came.how(when) == old(self).how(when));
                assert(given(input, state_came.how(when), by, may));
            }
        }
        match &shows {
            Some((columns, select_at)) => {
                // The rows are new ones: an order of the old ones is gone.
                self.forget_order();
                proof! {
                    assert forall|x: Known| #[trigger] knows(before, x) implies !results::unread(x, *of) by {
                        lemma_unread_same(x, start, *of);
                    }
                }
                proof_decl! { let ghost state_shown = *self; }
                plan = self.selecting(plan, of, columns, &before, *select_at, later);
                proof! {
                    assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                        implies given(plan.formal(), self.how(when), sorts_of(self.order), then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))) by {
                        assert(given(came, state_came.how(when), by_came, arrived(may, reads, results::from_at(*of))));
                        assert(state_shown.how(when) == state_came.how(when));
                        assert(knows(before, start));
                    }
                }
            }
            None => {
                plan = self.filtered(plan, &of.filters, &before);
                proof_decl! {
                    let ghost found = plan.formal();
                    let ghost state_found = *self;
                }
                if let Some((fields, at)) = &of.order {
                    self.forget_order();
                    let sorted = sorted_by(&before, fields, *at);
                    proof! {
                        assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                            implies given(found, state_found.how(when), sorts(sorted.by@), then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))) by {
                            let how_found = state_found.how(when);
                            assert(given(came, state_came.how(when), by_came, arrived(may, reads, results::from_at(*of))));
                            assert(knows(before, start));
                            assert(given(found, how_found, by_came, then(arrived(may, reads, results::from_at(*of)), finding(start, of.filters@))));
                            assert forall|s: Setting, row: Record| #[trigger] place_of(s.env, sorts(sorted.by@), row)
                                == fields@.map_values(|field: (String, Option<bool>)| {
                                    let q = asked(s, start, row);
                                    value_of(q, super::meaning::field_of(q, field.0@))
                                }) by {
                                assert(asked(s, start, row).row == row);
                            }
                            lemma_kept_sorted(found, how_found, by_came, sorts(sorted.by@), arrived(may, reads, results::from_at(*of)), start, *of, later@);
                        }
                    }
                    proof_decl! { let ghost by_sorted = sorts(sorted.by@); }
                    self.order = Some(sorted);
                    self.shown = before;
                    proof! {
                        assert(sorts_of(self.order) == by_sorted);
                        assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                            implies given(plan.formal(), self.how(when), sorts_of(self.order), then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))) by {
                            assert(self.how(when) == state_found.how(when));
                            assert(given(found, state_found.how(when), by_sorted, then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))));
                        }
                    }
                } else {
                    proof! {
                        assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                            implies given(plan.formal(), self.how(when), sorts_of(self.order), then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))) by {
                            let how_found = state_found.how(when);
                            assert(given(came, state_came.how(when), by_came, arrived(may, reads, results::from_at(*of))));
                            assert(knows(before, start));
                            assert(given(found, how_found, by_came, then(arrived(may, reads, results::from_at(*of)), finding(start, of.filters@))));
                            lemma_kept(found, how_found, by_came, arrived(may, reads, results::from_at(*of)), start, *of, later@);
                            assert(self.how(when) == how_found);
                        }
                    }
                    self.shown = before;
                }
            }
        }
        proof_decl! {
            let ghost made = plan.formal();
            let ghost state_made = *self;
            let ghost by_made = sorts_of(self.order);
            let ghost after = results::after(start, *of, later@);
            assert(after.sorted == ways_of(self.order));
            assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                implies given(made, state_made.how(when), by_made, then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))) by {}
        }
        if let Some((rows, limit_at)) = of.limit {
            plan = self
                .reading(&self.shown)
                .first(plan, &self.order, rows, true, limit_at);
            proof! {
                let top = |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_first(s, after, rows as nat, before, out);
                assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                    implies given(plan.formal(), state_made.how(when), by_made, then(may, stating(k, *of, at, later@))) by {
                    let how_made = state_made.how(when);
                    let so_far = then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@));
                    assert(given(made, how_made, by_made, so_far));
                    assert(after.sorted == ways_of(self.order));
                    assert(given(plan.formal(), how_made, by_made, then(so_far, top)));
                    lemma_statement_limit(plan.formal(), how_made, by_made, may, k, *of, at, later@, rows);
                }
            }
            self.is_read();
            self.limited = true;
        } else {
            proof! {
                assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                    implies given(plan.formal(), state_made.how(when), by_made, then(may, stating(k, *of, at, later@))) by {
                    let how_made = state_made.how(when);
                    assert(given(made, how_made, by_made, then(arrived(may, reads, results::from_at(*of)), making(start, *of, later@))));
                    lemma_statement_whole(plan.formal(), how_made, by_made, may, k, *of, at, later@);
                }
            }
        }
        if let Some((name, at)) = &of.alias {
            self.named = Some((name.clone(), *at));
        }
        proof! {
            assert(sorts_of(self.order) == by_made);
            assert(self.known() == results::after(k, *of, later@));
            assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                implies given(plan.formal(), self.how(when), sorts_of(self.order), then(may, stating(k, *of, at, later@))) by {
                assert(self.how(when) == state_made.how(when));
            }
        }
        plan
    }

    /// `FOREACH field [ … ]`: the statement for each value of the field.
    #[verus_spec(r =>
        with Ghost(later): Ghost<Seq<Stage>>
        requires
            old(self).is_well(),
            old(self).each is None,
            !old(self).limited,
        ensures
            final(self).is_well(),
            final(self).follows(*old(self)),
            final(self).each is None,
            ({
                let of = Stage { at, says: Stages::Each(*each) };
                let k = old(self).known();
                &&& final(self).known() == results::stage_after(k, of, preceded, later)
                &&& final(self).limited == results::has_limit(k, of, preceded)
                &&& forall|table: Text| #[trigger] lists(final(self).tables@, table) <==> lists(old(self).tables@, table)
                    || results::stage_looks_in(k, of, preceded, table)
                &&& forall|when: spec_fn(Setting) -> bool, may: May|
                    #[trigger] given(plan.formal(), old(self).how(when), sorts_of(old(self).order), may)
                        && flat_at(when, may, k, of, preceded)
                    ==> given(r.formal(), final(self).how(when), sorts_of(final(self).order), then(may, staging(k, of, preceded, later)))
            }),
    )]
    fn foreach(&mut self, plan: Plan, each: &Each, at: ByteSpan, preceded: bool) -> Plan {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost by = sorts_of(self.order);
            let ghost k = self.known();
            let ghost stage = Stage { at, says: Stages::Each(*each) };
        }
        self.leave_name("no FROM reads the name");
        let limit = match each.limit {
            Limited::Rows(rows, at) => Some((rows, at)),
            Limited::Absent | Limited::Unread => None,
        };
        let (Some(field), Some((inner, inner_at)), true) = (
            &each.field,
            repeated(each),
            preceded && !matches!(each.limit, Limited::Unread),
        ) else {
            proof_decl! { let ghost state_left = *self; }
            let r = self.unlowered("FOREACH", plan, at);
            proof! {
                assert(results::unread_stage(k, stage, preceded));
                assert(self.known() == results::as_events());
                assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                    implies given(r.formal(), self.how(when), sorts_of(self.order), then(may, staging(k, stage, preceded, later))) by {
                    assert(state_left.how(when) == old(self).how(when));
                    lemma_stage_unread(r.formal(), self.how(when), may, k, stage, preceded, later);
                }
            }
            return r;
        };
        self.forget_order();
        let outer = copied(&self.shown);
        self.shown = Shown::of_events();
        self.each = Some(field.clone());
        proof! {
            assert(names_of(self.shown.names@) =~= Seq::<(Text, Named)>::empty());
            assert(self.known() == results::as_events());
        }
        proof_decl! { let ghost state_inner = *self; }
        let source = events();
        proof_decl! { let ghost bare = source.formal(); }
        let source = source.at(self.session.place(at), self.session.via());
        proof_decl! {
            let ghost from = source.formal();
            assert forall|when: spec_fn(Setting) -> bool| given(from, #[trigger] state_inner.how(when), Seq::empty(), the_events()) by {
                lemma_given_events(bare, state_inner.how(when));
                lemma_given_dressed(from, bare, state_inner.how(when), Seq::empty(), the_events());
            }
        }
        // No stage comes behind the statement that is repeated.
        let none_behind: &[Stage] = &[];
        proof! { assert(none_behind@ =~= Seq::<Stage>::empty()); }
        let sub = self.statement(source, inner, inner_at, none_behind);
        proof_decl! {
            let ghost made = sub.formal();
            let ghost own = then(the_events(), stating(results::as_events(), *inner, inner_at, Seq::empty()));
            assert(inner_at == each.inner->0.at);
            assert(sorts_of(None::<Sorted>) =~= Seq::<Named>::empty());
            assert(ways_of(self.order) is None);
            assert(self.order is None);
            assert forall|when: spec_fn(Setting) -> bool|
                given(made, #[trigger] self.how(when), Seq::empty(), own) by {
                assert(given(from, state_inner.how(when), Seq::empty(), the_events()));
            }
        }
        proof_decl! { let ghost state_ran = *self; }
        self.each = None;
        self.limited = limit.is_some();
        proof_decl! { let ghost state_after = *self; }
        let r = self.reading(&outer).each_value(plan, field, sub, limit, at);
        proof! {
            assert(self.known() == results::stage_after(k, stage, preceded, later));
            assert(knows(outer, k));
            assert forall|when: spec_fn(Setting) -> bool, may: May| #[trigger] given(input, old(self).how(when), by, may)
                && flat_at(when, may, k, stage, preceded)
                implies given(r.formal(), self.how(when), sorts_of(self.order), then(may, staging(k, stage, preceded, later))) by {
                let how_after = state_after.how(when);
                assert(self.how(when) == how_after);
                lemma_given_more(input, old(self).how(when), how_after, by, may);
                assert(given(input, how_after, by, may));
                assert(holds_no_list(when, may, k, field@));
                assert((How { each: Some(field@), ..how_after }) == state_ran.how(when));
                assert(given(made, How { each: Some(field@), ..how_after }, Seq::empty(), own));
                let most = match limit {
                    Some((most, _)) => Some(most as nat),
                    None => None,
                };
                assert(given(r.formal(), how_after, Seq::empty(), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::repeats(s, k, field@, match limit {
                        Some((most, _)) => Some(most as nat),
                        None => None,
                    }, own, before, out))));
                lemma_each(r.formal(), how_after, may, k, at, *each, preceded, later, *field, *inner, limit);
            }
        }
        r
    }
}
