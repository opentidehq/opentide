//! `rename()`: a field under its new name.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;

use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::placed;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::flow::columns::{can_set, lemma_field_settled, set_in, settled};
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::fields::{fields_of, lemma_assigned, may_put, put_says};
#[cfg(verus_keep_ghost)]
use super::super::flow::filters::lemma_sets_elements;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::{array_of, sets_in};
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::{lemma_as_worth, lemma_either, lemma_or_else, or_else};
#[cfg(verus_keep_ghost)]
use super::super::flow::{
    self, Shape, alike, asked, assigns, changes, each_by, event_of, fit, holds_field, sound,
};
#[cfg(verus_keep_ghost)]
use super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::assigned;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, rows};
use super::super::{Flow, Lowerer};
use super::Field;
#[cfg(verus_keep_ghost)]
use super::chain::{between, lemma_drops_keep};
#[cfg(verus_keep_ghost)]
use super::drops::{in_array, lemma_columns_of_list, lemma_no_field, no_field};
#[cfg(verus_keep_ghost)]
use super::written::pairs_of;
use super::written::pairs_written;

#[verus_verify]
impl Lowerer<'_> {
    /// `rename()`, of one field or of pairs. `false` where the call is not lowered, and
    /// the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
            final(self).depth == old(self).depth,
            !r ==> *final(flow) == *old(flow),
            between(*old(flow), *final(flow)),
            r ==> rename_stage(*call) is Some
                && final(flow).told(final(self).query@, final(self).plans())
                && final(flow).may() == flow::behind(old(flow).may(), rename_stage(*call)->0),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(in crate::cql) fn renaming(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        let Some(pairs) = pairs_written(call) else {
            return false;
        };
        // An array that is one column cannot take a field beside its elements, and
        // one element cannot be taken out of it.
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= pairs@.len(),
                *flow == *old(flow),
                forall|i: int| 0 <= i < next ==> can_move(flow.cols.layout(), #[trigger] pairs_of(pairs@)[i]),
            decreases pairs@.len() - next,
        ))]
        while next < pairs.len() {
            let (old, new) = &pairs[next];
            proof! {
                assert(pairs_of(pairs@)[next as int] == (old@, new@));
                lemma_columns_of_list(flow.cols, new@);
            }
            if old.is_empty()
                || new.is_empty()
                || (old != new
                    && (flow.cols.lists.contains(new)
                        || flow.cols.within(new)
                        || flow.cols.in_list(old)))
            {
                return false;
            }
            next += 1;
        }
        proof_decl! {
            let ghost all = pairs_of(pairs@);
            let ghost (start, lists) = (flow.may(), flow.cols.layout().lists);
            let ghost layout = flow.cols.layout();
        }
        proof! {
            lemma_stays(start);
            lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(self.query@), start,
                flow::behind(start, each_by(to_each(|e: Event| e))));
            flow.said@ = flow::behind(start, each_by(to_each(|e: Event| e)));
            assert(all.take(0) =~= Seq::empty());
            assert((|e: Event| e) =~= renaming_of(all.take(0)));
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= pairs@.len(),
                all == pairs_of(pairs@),
                self.query == old(self).query,
                self.plans() == old(self).plans(),
                flow.told(self.query@, self.plans()),
                flow.may() == flow::behind(start, each_by(to_each(renaming_of(all.take(next as int))))),
                flow.cols.layout().lists == layout.lists,
                between(*old(flow), *flow),
                forall|i: int| 0 <= i < pairs@.len() ==> can_move(layout, #[trigger] all[i]),
            decreases pairs@.len() - next,
        ))]
        while next < pairs.len() {
            let (old, new) = &pairs[next];
            proof_decl! {
                let ghost k = next as int;
                let ghost so_far = renaming_of(all.take(k));
                let ghost further = renaming_of(all.take(k + 1));
                let ghost (from, to) = (old@, new@);
            }
            proof! {
                assert(all[k] == (from, to));
                assert(all.take(k + 1).drop_last() =~= all.take(k));
                assert(all.take(k + 1).last() == (from, to));
                assert(can_move(layout, all[k]));
                lemma_columns_of_list(flow.cols, from);
                lemma_columns_of_list(flow.cols, to);
            }
            if old == new {
                self.s
                    .leave_out(at, "a field renamed to its own name stays as it is");
                proof! {
                    let none = |g: Ground, x: Event, y: Event| y == x;
                    assert forall|g: Ground, was: Event, x: Event, y: Event|
                        #![trigger none(g, x, y), so_far(was)]
                        none(g, x, y) && alike(so_far(was), x) implies alike(further(was), y) by {
                        lemma_same_name(all.take(k + 1), was);
                    }
                    lemma_narrow(self.plans(), flow.plan.formal(), flow.shape(self.query@), flow.may(), start, so_far, none, further);
                    flow.said@ = flow::behind(start, each_by(to_each(further)));
                }
            } else if flow.cols.lists.contains(old) || flow.cols.within(old) {
                // The vendor has no field of the name, so there is none to move.
                self.s
                    .leave_out(at, "an array has no field of its own name to rename");
                proof! {
                    assert(no_field(flow.cols.layout(), from));
                    let none = |g: Ground, x: Event, y: Event| y == x && x(from) is Missing;
                    assert forall|g: Ground, was: Event, x: Event, y: Event|
                        #![trigger none(g, x, y), so_far(was)]
                        none(g, x, y) && alike(so_far(was), x) implies alike(further(was), y) by {
                        assert(so_far(was)(from) == x(from));
                        lemma_no_value(all.take(k + 1), was);
                    }
                    let s = flow.shape(self.query@);
                    assert forall|w: World, row: Record|
                        #![trigger has_plans(w, self.plans()), fit(ground(w), s, row)]
                        has_plans(w, self.plans()) && fit(ground(w), s, row) implies {
                        let was = event_of(ground(w), s.query, s.cols, row);
                        changes(ground(w), none, was, without(was, Seq::empty()))
                    } by {
                        let was = event_of(ground(w), s.query, s.cols, row);
                        lemma_no_field(ground(w), s.query, s.cols, row, from);
                        assert(none(ground(w), was, was));
                        assert(without(was, Seq::empty()) =~= was);
                    }
                    lemma_drops_nothing(flow.plan.formal(), self.plans(), s, flow.may(), none);
                    lemma_then(start, so_far, none, further);
                    lemma_weaker(flow.plan.formal(), self.plans(), s, flow::behind(flow.may(), each_by(none)),
                        flow::behind(start, each_by(to_each(further))));
                    flow.said@ = flow::behind(start, each_by(to_each(further)));
                }
            } else {
                self.move_field(flow, at, old, new);
                proof! {
                    let middle = |e: Event| assigned(so_far(e), to, so_far(e)(from));
                    let sets = assigns(to, |q: Asked| field(q, from));
                    let takes_it = |g: Ground, x: Event, y: Event| y == without(x, seq![from]);
                    assert forall|g: Ground, was: Event, x: Event, y: Event|
                        #![trigger sets(g, x, y), so_far(was)]
                        sets(g, x, y) && alike(so_far(was), x) implies alike(middle(was), y) by {
                        lemma_assigned_alike(g, so_far(was), x, y, from, to);
                    }
                    assert forall|g: Ground, was: Event, x: Event, y: Event|
                        #![trigger takes_it(g, x, y), middle(was)]
                        takes_it(g, x, y) && alike(middle(was), x) implies alike(further(was), y) by {
                        lemma_moved(rows_asked(g), so_far(was), x, from, to);
                        lemma_step(all.take(k + 1), was);
                    }
                    let first = flow::behind(start, each_by(to_each(so_far)));
                    lemma_then(start, so_far, sets, middle);
                    lemma_then(start, middle, takes_it, further);
                    let both = flow::behind(flow::behind(first, each_by(sets)), each_by(takes_it));
                    lemma_behind_more(flow::behind(first, each_by(sets)), flow::behind(start, each_by(to_each(middle))), takes_it);
                    lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(self.query@), both,
                        flow::behind(start, each_by(to_each(further))));
                    flow.said@ = flow::behind(start, each_by(to_each(further)));
                }
            }
            next += 1;
        }
        proof! {
            assert(all.take(next as int) =~= all);
            let reading = rename_stage(*call)->0;
            let does = |g: Ground, x: Event, y: Event| rows::renames(rows_asked(g), x, all, y);
            assert(rename_stage(*call) == Some(each_by(does)));
            let done = renaming_of(all);
            assert forall|g: Ground, x: Event, y: Event| #[trigger] to_each(done)(g, x, y) implies does(g, x, y) by {
                lemma_renames(rows_asked(g), x, all);
                lemma_renaming(rows_asked(g), x, all);
            }
            lemma_more_done(start, to_each(done), does);
            lemma_weaker(flow.plan.formal(), self.plans(), flow.shape(self.query@), flow.may(),
                flow::behind(start, each_by(does)));
            flow.said@ = flow::behind(start, each_by(does));
        }
        true
    }

    /// The field that `to` is to be: what `from` holds, and where that has no value,
    /// what it held itself.
    #[verus_spec(r =>
        requires
            from@.len() > 0,
            to@.len() > 0,
            can_set(flow.cols.layout(), to@),
        ensures
            r.name@ == to@,
            may_put(flow.shape(self.query@), flow.cols.kept(), seq![r], Seq::empty()),
            put_says(
                self.plans(),
                flow.shape(self.query@),
                seq![r],
                Seq::empty(),
                flow::fields::alone(|q: Asked| or_else(field(q, from@), field(q, to@))),
                assigns(to@, |q: Asked| field(q, from@)),
            ),
    )]
    fn taken_over(&self, flow: &Flow, at: ByteSpan, from: &str, to: &str) -> Field {
        proof_decl! {
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost says: flow::Says = |q: Asked| field(q, from@);
            let ghost is: flow::Says = |q: Asked| or_else(says(q), field(q, to@));
        }
        let (value, numeric) = self.field(from, &flow.cols, at);
        let (kept, was) = self.field(to, &flow.cols, at);
        let number = numeric && was;
        let term = Term::call("coalesce", vec![value, kept]);
        proof! {
            lemma_either(plans, query, cols, term, value, kept, says, to@);
        }
        let one = Field {
            name: to.to_owned(),
            value: placed::term(&self.s, term, at),
            number,
        };
        proof! {
            lemma_as_worth(plans, query, cols, one.value, term, is);
            lemma_holds(plans, query, cols, says, from@, numeric);
            if exists|x: opentide_semantics::module::Term| #[trigger] says_term(one.value.formal(), x) {
                let x = choose|x: opentide_semantics::module::Term| #[trigger] says_term(one.value.formal(), x);
                assert(says_term(term.formal(), x));
                lemma_or_else(plans, query, cols, value, says, to@, number, false);
            }
            lemma_assigned(plans, flow.shape(query), flow.cols.kept(), one, says);
        }
        one
    }

    /// One field under its new name: the new one holds what the old one did, where
    /// that has a value, and the old one is gone.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            from@.len() > 0,
            to@.len() > 0,
            to@ != from@,
            can_set(old(flow).cols.layout(), to@),
            droppable(old(flow).cols.layout(), from@),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(
                flow::behind(old(flow).may(), each_by(assigns(to@, |q: Asked| field(q, from@)))),
                each_by(|g: Ground, x: Event, y: Event| y == without(x, seq![from@])),
            ),
            final(flow).cols.layout().lists == old(flow).cols.layout().lists,
            between(*old(flow), *final(flow)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn move_field(&self, flow: &mut Flow, at: ByteSpan, from: &str, to: &str) {
        proof_decl! {
            let ghost cols = flow.cols.layout();
            let ghost says: flow::Says = |q: Asked| field(q, from@);
            let ghost is: flow::Says = |q: Asked| or_else(says(q), field(q, to@));
        }
        let one = self.taken_over(flow, at, from, to);
        proof_decl! { let ghost number = one.number; }
        let fields = vec![one];
        let own = Vec::new();
        proof! {
            assert(fields@ =~= seq![one]);
            assert(own@ =~= Seq::empty());
        }
        proof_with! { Ghost(flow::fields::alone(is)), Ghost(assigns(to@, says)) }
        self.put(flow, at, fields, own);
        proof_decl! {
            let ghost takes_it = |g: Ground, x: Event, y: Event| y == without(x, seq![from@]);
        }
        let gone = vec![from.to_owned()];
        proof! {
            assert(texts_of(gone@) =~= seq![from@]);
            assert(fields_of(seq![one]) =~= seq![(to@, number)]);
            lemma_one_set(cols, to@, number);
            lemma_still_droppable(cols, from@, to@, number);
            lemma_takes_all(self.plans(), flow.shape(self.query@), seq![from@]);
        }
        proof_with! { Ghost(takes_it) }
        self.forget(flow, at, gone, Vec::new());
        proof! {
            lemma_drop_all(sets_in(cols, seq![(to@, number)]), seq![from@]);
            lemma_sets_elements(cols, seq![(to@, number)]);
            lemma_drops_keep(sets_in(cols, seq![(to@, number)]), seq![from@]);
        }
    }
}

verus! {

// ---- Renaming
/// An event with some pairs renamed. It is asked nothing of a run.
spec fn renaming_of(pairs: Seq<(Text, Text)>) -> spec_fn(Event) -> Event {
    |e: Event| renamed_all(arbitrary(), e, pairs)
}

/// What a pair may be moved in: both have a name, and where they differ, the new one
/// can be set and the old one is no element of an array that is one column.
spec fn can_move(cols: Layout, pair: (Text, Text)) -> bool {
    &&& pair.0.len() > 0
    &&& pair.1.len() > 0
    &&& pair.0 != pair.1 ==> !cols.lists.contains(column_of(pair.1)) && array_of(
        cols,
        pair.1,
    ) is None && !in_array(cols, pair.0)
}

/// Renaming asks nothing of the run.
proof fn lemma_renaming(q: super::super::stages::Asked, e: Event, pairs: Seq<(Text, Text)>)
    ensures
        renamed_all(q, e, pairs) == renaming_of(pairs)(e),
    decreases pairs.len(),
{
    if pairs.len() > 0 {
        lemma_renaming(q, e, pairs.drop_last());
        lemma_renaming(arbitrary(), e, pairs.drop_last());
    }
}

/// One pair more is one renaming more.
proof fn lemma_step(pairs: Seq<(Text, Text)>, e: Event)
    requires
        pairs.len() > 0,
    ensures
        renaming_of(pairs)(e) == rows::rename(
            arbitrary(),
            renaming_of(pairs.drop_last())(e),
            pairs.last().0,
            pairs.last().1,
        ),
{
}

/// A pair of one name twice changes nothing.
proof fn lemma_same_name(pairs: Seq<(Text, Text)>, e: Event)
    requires
        pairs.len() > 0,
        pairs.last().0 == pairs.last().1,
    ensures
        renaming_of(pairs)(e) == renaming_of(pairs.drop_last())(e),
{
}

/// A pair whose old field has no value changes nothing.
proof fn lemma_no_value(pairs: Seq<(Text, Text)>, e: Event)
    requires
        pairs.len() > 0,
        renaming_of(pairs.drop_last())(e)(pairs.last().0) is Missing,
    ensures
        renaming_of(pairs)(e) == renaming_of(pairs.drop_last())(e),
{
}

/// Setting the new field, of events that are alike.
proof fn lemma_assigned_alike(g: Ground, was: Event, x: Event, y: Event, from: Text, to: Text)
    requires
        from.len() > 0,
        assigns(to, |q: Asked| field(q, from))(g, x, y),
        alike(was, x),
    ensures
        alike(assigned(was, to, was(from)), y),
{
    let q = choose|q: Asked| #[trigger]
        flow::is_row(g, q, x) && y == assigned(x, to, field(q, from));
    assert(x(from) == field(q, from));
    assert(was(from) == x(from));
    assert forall|n: Text| n.len() > 0 implies #[trigger] assigned(was, to, was(from))(n)
        == #[trigger] y(n) by {
        assert(was(n) == x(n));
    }
}

/// Setting the new field and then taking the old one away is renaming.
proof fn lemma_moved(q: super::super::stages::Asked, was: Event, x: Event, from: Text, to: Text)
    requires
        from.len() > 0,
        from != to,
        alike(assigned(was, to, was(from)), x),
    ensures
        alike(rows::rename(q, was, from, to), without(x, seq![from])),
{
    let (one, two) = (rows::rename(q, was, from, to), without(x, seq![from]));
    assert forall|n: Text| n.len() > 0 implies #[trigger] one(n) == #[trigger] two(n) by {
        assert(assigned(was, to, was(from))(n) == x(n));
        assert(seq![from].contains(n) == (n == from)) by {
            assert(seq![from][0] == from);
        }
    }
}

/// A stage that changes no field keeps what was made of the events before it.
proof fn lemma_narrow(
    names: Names,
    plan: formal::Json,
    s: Shape,
    now: flow::May,
    start: flow::May,
    so_far: spec_fn(Event) -> Event,
    none: spec_fn(Ground, Event, Event) -> bool,
    further: spec_fn(Event) -> Event,
)
    requires
        flow::flows(plan, names, s, now),
        now == flow::behind(start, each_by(to_each(so_far))),
        none == (|g: Ground, x: Event, y: Event| y == x),
        forall|g: Ground, was: Event, x: Event, y: Event|
            #![trigger none(g, x, y), so_far(was)]
            none(g, x, y) && alike(so_far(was), x) ==> alike(further(was), y),
    ensures
        flow::flows(plan, names, s, flow::behind(start, each_by(to_each(further)))),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(ground(w), none, was, without(was, Seq::empty()))
    } by {
        let was = event_of(ground(w), s.query, s.cols, row);
        assert(none(ground(w), was, was));
        assert(without(was, Seq::empty()) =~= was);
    }
    lemma_drops_nothing(plan, names, s, now, none);
    lemma_then(start, so_far, none, further);
    lemma_weaker(
        plan,
        names,
        s,
        flow::behind(now, each_by(none)),
        flow::behind(start, each_by(to_each(further))),
    );
}

/// A field that is a number where the columns say so holds what a field may.
proof fn lemma_holds(
    names: Names,
    query: Text,
    cols: Layout,
    says: flow::Says,
    name: Text,
    number: bool,
)
    requires
        name.len() > 0,
        says == (|q: Asked| field(q, name)),
        forall|q: Asked| q.cols == cols && number ==> #[trigger] is_number(q, name),
    ensures
        holds_field(names, query, cols, says, number),
{
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) implies {
        let v = says(asked(ground(w), query, cols, row));
        settled(v) && one_string(v) && (number ==> numeral(v) || v is Missing)
    } by {
        lemma_field_settled(ground(w), query, cols, row, name);
        let q = asked(ground(w), query, cols, row);
        if number {
            assert(is_number(q, name));
        }
    }
}

/// Setting a field that is no list leaves the lists.
proof fn lemma_one_set(cols: Layout, name: Text, number: bool)
    requires
        !cols.lists.contains(column_of(name)),
    ensures
        sets_in(cols, seq![(name, number)]).lists == cols.lists,
{
    let to = seq![(name, number)];
    assert(to.drop_last() =~= Seq::empty());
    assert(sets_in(cols, to.drop_last()) == cols);
    assert(set_in(cols, name, number).lists =~= cols.lists);
}

/// Setting another field leaves one that can go able to.
proof fn lemma_still_droppable(cols: Layout, name: Text, other: Text, number: bool)
    requires
        droppable(cols, name),
        !cols.lists.contains(column_of(other)),
    ensures
        droppable(sets_in(cols, seq![(other, number)]), name),
{
    lemma_one_set(cols, other, number);
}

/// Every flow allows each event to lose fields.
proof fn lemma_takes_all(names: Names, s: Shape, fields: Seq<Text>)
    ensures
        takes(names, s, fields, |g: Ground, x: Event, y: Event| y == without(x, fields)),
{
    let does = |g: Ground, x: Event, y: Event| y == without(x, fields);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(ground(w), does, was, without(was, fields))
    } by {
        let was = event_of(ground(w), s.query, s.cols, row);
        assert(does(ground(w), was, without(was, fields)));
    }
}

} // verus!
