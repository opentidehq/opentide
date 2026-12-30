//! `select()`, and every stage that leaves only some fields.
use opentide_core::ByteSpan;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};
use vstd::prelude::*;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::flow::drops::lemma_pushed;
#[cfg(verus_keep_ghost)]
use super::super::flow::keeps::*;
#[cfg(verus_keep_ghost)]
use super::super::flow::layouts::{array_of, of_the_event};
#[cfg(verus_keep_ghost)]
use super::super::flow::maps::{lemma_projects, says_map};
#[cfg(verus_keep_ghost)]
use super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::flow::ways::{columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::flow::{self, Shape, each_by, fit, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, args_of, column_of, field, is_number};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;
use super::super::{Columns, Event, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use super::chain::between;
#[cfg(verus_keep_ghost)]
use super::drops::lemma_columns_of_list;
use super::written::{all_of, names_written};

#[verus_verify]
impl Lowerer<'_> {
    /// Says that these names are read and that the rows have columns of their own from
    /// here on, which the next lowering of the query uses.
    #[verus_verify(external_body)]
    fn reads_only(&self, names: &[String], cols: &Columns) {
        for name in names {
            self.wants(name, cols);
        }
        self.closes(cols);
    }

    /// Leaves only these fields in the rows, with the columns of the module's own that
    /// stand for the event and for the order.
    #[verus_spec(
        requires
            old(flow).told(self.query@, self.plans()),
            forall|i: int| 0 <= i < names@.len() ==> (#[trigger] names@[i])@.len() > 0,
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == flow::behind(old(flow).may(), selects(texts_of(names@))),
            final(flow).cols.layout().lists == Set::<Text>::empty(),
            final(flow).cols.layout().elements == old(flow).cols.layout().elements,
            final(flow).cols.kept().1 == old(flow).cols.kept().1,
            final(flow).cols.kept().2 == old(flow).cols.kept().2,
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(in crate::cql) fn keep_only(&self, flow: &mut Flow, at: ByteSpan, names: &[String]) {
        proof_decl! {
            let ghost was = *flow;
            let ghost cols = flow.cols.layout();
            let ghost all = texts_of(names@);
        }
        self.reads_only(names, &flow.cols);
        flow.cols.open.clear();
        // An element of an array that is one column becomes a column, and so does
        // what is of the event itself. The array has no field of its own name.
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut made: Vec<(String, bool)> = Vec::new();
        let mut left: Vec<String> = Vec::new();
        let mut next = 0;
        proof! {
            assert(all.take(0) =~= Seq::empty());
            assert(texts_of(left@) =~= Seq::empty());
            assert(made_names(made@) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                all == texts_of(names@),
                cols == was.cols.layout(),
                flow.plan == was.plan,
                flow.said == was.said,
                flow.cols.layout() == cols,
                flow.cols.kept() == was.cols.kept(),
                parted(cols, all.take(next as int), texts_of(left@), made_names(made@)),
                set@.len() == made@.len(),
                forall|i: int| 0 <= i < set@.len() ==> (#[trigger] set@[i]).0@ == column_of(made@[i].0@),
                forall|i: int| 0 <= i < set@.len() ==> worth_there(self.plans(), self.query@, cols,
                    (#[trigger] set@[i]).1, |q: Asked| field(q, made@[i].0@)),
                forall|i: int| #![trigger made@[i]] 0 <= i < made@.len() && made@[i].1
                    ==> forall|q: Asked| q.cols == cols ==> #[trigger] is_number(q, made@[i].0@),
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            let name = &names[next];
            proof_decl! {
                let ghost n = name@;
                let ghost (kept_so_far, made_so_far) = (texts_of(left@), made_names(made@));
            }
            proof! {
                assert(all.take(next + 1) =~= all.take(next as int).push(n));
                lemma_columns_of_list(flow.cols, n);
            }
            let becomes = flow.cols.becomes_column(name);
            if becomes {
                let (term, numeric) = self.field(name, &flow.cols, at);
                proof_decl! { let ghost (terms, before) = (set@, made@); }
                set.push((stored(name), term));
                made.push((name.clone(), numeric));
                proof! {
                    assert(made_names(made@) =~= made_so_far.push(n));
                }
            } else if !flow.cols.lists.contains(name) {
                proof_decl! { let ghost before = left@; }
                left.push(name.clone());
                proof! { assert(texts_of(left@) =~= kept_so_far.push(n)); }
            }
            proof! {
                let (less, more) = (all.take(next as int), all.take(next + 1));
                assert forall|m: Text| #[trigger] texts_of(left@).contains(m)
                    <==> more.contains(m) && stays(cols, m) by {
                    lemma_pushed(less, n, m);
                    lemma_pushed(kept_so_far, n, m);
                    assert(kept_so_far.contains(m) <==> less.contains(m) && stays(cols, m));
                }
                assert forall|m: Text| #[trigger] made_names(made@).contains(m)
                    <==> more.contains(m) && anew(cols, m) by {
                    lemma_pushed(less, n, m);
                    lemma_pushed(made_so_far, n, m);
                    assert(made_so_far.contains(m) <==> less.contains(m) && anew(cols, m));
                }
            }
            next += 1;
        }
        proof_decl! {
            let ghost kept_names = texts_of(left@);
            let ghost set_names = made_names(made@);
            let ghost numeric = made@.map_values(|one: (String, bool)| one.1);
        }
        proof! { assert(all.take(next as int) =~= all); }
        flow.cols.only_named(&left);
        let mut next = 0;
        proof! {
            lemma_columns_of_names(left@);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= made@.len(),
                set_names == made_names(made@),
                numeric == made@.map_values(|one: (String, bool)| one.1),
                flow.plan == was.plan,
                flow.said == was.said,
                selected(cols, flow.cols.layout(), kept_names, set_names.take(next as int),
                    numeric.take(next as int)),
                forall|n: Text| #[trigger] flow.cols.kept().0.contains(n)
                    <==> was.cols.kept().0.contains(n) && kept_names.contains(n)
                        && !set_names.take(next as int).contains(n),
                flow.cols.kept().1 == was.cols.kept().1,
                flow.cols.kept().2 == was.cols.kept().2,
            decreases made@.len() - next,
        ))]
        while next < made.len() {
            let (name, numeric_one) = &made[next];
            proof_decl! { let ghost before = flow.cols.layout(); }
            flow.cols.set(name, *numeric_one);
            proof! {
                let k = next as int;
                assert(set_names.take(k + 1) =~= set_names.take(k).push(name@));
                assert(numeric.take(k + 1) =~= numeric.take(k).push(*numeric_one));
                lemma_one_more(cols, before, flow.cols.layout(), kept_names, set_names.take(k),
                    numeric.take(k), name@, *numeric_one);
                assert forall|n: Text| #[trigger] set_names.take(k + 1).contains(n)
                    <==> set_names.take(k).contains(n) || n == name@ by {
                    lemma_pushed(set_names.take(k), name@, n);
                }
            }
            next += 1;
        }
        proof! {
            assert(set_names.take(next as int) =~= set_names);
            assert(numeric.take(next as int) =~= numeric);
        }
        // What the rows keep of the module's own: the event and the order.
        let mut keep: Vec<String> = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= left@.len(),
                keep@.len() == next,
                forall|i: int| 0 <= i < next ==> (#[trigger] keep@[i])@ == column_of(left@[i]@),
            decreases left@.len() - next,
        ))]
        while next < left.len() {
            keep.push(stored(&left[next]));
            next += 1;
        }
        proof_decl! { let ghost theirs = texts_of(keep@); }
        proof! { assert(theirs =~= columns_of_names(kept_names)); }
        let mut own_ones = vec![
            "$time".to_owned(),
            "$arrived".to_owned(),
            "$id".to_owned(),
            "$source".to_owned(),
        ];
        if matches!(flow.cols.event, Event::Kept) {
            own_ones.push("$event".to_owned());
        }
        let sorted = flow.cols.sorted_columns();
        let mut next = 0;
        proof! {
            reveal_strlit("$time");
            reveal_strlit("$arrived");
            reveal_strlit("$id");
            reveal_strlit("$source");
            reveal_strlit("$event");
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= sorted@.len(),
                4 <= own_ones@.len(),
                own_ones@[0]@ == "$time"@,
                own_ones@[1]@ == "$arrived"@,
                own_ones@[2]@ == "$id"@,
                forall|i: int| 0 <= i < own_ones@.len() ==> own((#[trigger] own_ones@[i])@),
                texts_of(sorted@) == columns(was.cols.kept().1),
                flow::ways::all_own(was.cols.kept().1),
                forall|i: int| 0 <= i < next ==> texts_of(own_ones@).contains((#[trigger] sorted@[i])@),
            decreases sorted@.len() - next,
        ))]
        while next < sorted.len() {
            proof_decl! { let ghost before = own_ones@; }
            proof! {
                reveal_strlit("$time");
                let ways = was.cols.kept().1;
                assert(columns(ways).len() == ways.len() && texts_of(sorted@).len() == sorted@.len());
                assert(texts_of(sorted@)[next as int] == sorted@[next as int]@);
                assert(columns(ways)[next as int] == ways[next as int].0);
                assert(own(ways[next as int].0));
            }
            if sorted[next].as_str() != "$time" {
                own_ones.push(sorted[next].clone());
            }
            proof! {
                assert forall|i: int| 0 <= i < next + 1 implies texts_of(own_ones@).contains((#[trigger] sorted@[i])@) by {
                    if i < next {
                        let k = texts_of(before).index_of(sorted@[i]@);
                        assert(texts_of(own_ones@)[k] == sorted@[i]@);
                    } else if sorted@[i]@ == "$time"@ {
                        assert(texts_of(own_ones@)[0] == sorted@[i]@);
                    } else {
                        assert(texts_of(own_ones@)[own_ones@.len() - 1] == sorted@[i]@);
                    }
                }
            }
            next += 1;
        }
        proof_decl! { let ghost ours = texts_of(own_ones@); }
        keep.append(&mut own_ones);
        proof! { assert(texts_of(keep@) =~= theirs + ours); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost (terms, kept_columns) = (set@, keep@); }
        let node = input.project(set, keep);
        flow.plan = self.plan_placed(node, at);
        proof! {
            let reading = selects(all);
            flow.said@ = flow::behind(was.said@, reading);
            let (plans, s) = (self.plans(), was.shape(self.query@));
            let kept = texts_of(kept_columns);
            assert forall|p: opentide_semantics::module::Plan| #[trigger] says_plan(node.formal(), p)
                implies says_map(p, input.formal(), terms, Some(kept), Seq::empty()) by {
                lemma_projects(node.formal(), input.formal(), terms, kept_columns, p);
                assert(kept_columns.map_values(|n: String| n@) =~= kept);
            }
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).len() > 0 by {
                assert(all[i] == names@[i]@);
            }
            assert forall|i: int| 0 <= i < set_names.len() implies (#[trigger] terms[i]).0@
                == column_of(set_names[i]) && worth_there(plans, s.query, s.cols, terms[i].1,
                |q: Asked| field(q, set_names[i])) by {
                assert(set_names[i] == made@[i].0@);
            }
            assert forall|i: int| #![trigger set_names[i]] 0 <= i < set_names.len() && numeric[i]
                implies forall|q: Asked| q.cols == s.cols ==> #[trigger] is_number(q, set_names[i]) by {
                assert(set_names[i] == made@[i].0@);
            }
            lemma_keep_columns(theirs, ours, kept_names);
            assert(kept.take(theirs.len() as int) =~= theirs);
            let keys = columns(was.cols.kept().1);
            lemma_by_keys(was.cols.kept().1, false);
            assert forall|i: int| 0 <= i < keys.len() implies own(#[trigger] keys[i]) && kept.contains(keys[i]) by {
                assert(keys[i] == was.cols.kept().1[i].0);
                assert(keys[i] == sorted@[i]@);
                let k = ours.index_of(sorted@[i]@);
                assert(kept[theirs.len() + k] == keys[i]);
            }
            let also = flow.shape(self.query@).also;
            assert forall|g: Ground, row: Record, new: Record|
                #![trigger (s.also)(g, row), also(g, new)]
                (s.also)(g, row) && (forall|c: Text| !column_in(set_names, c) && kept.contains(c)
                    ==> #[trigger] value_at(new, c) == value_at(row, c)) implies also(g, new) by {
                lemma_still_present(was.cols.kept().0, flow.cols.kept().0, kept_names, set_names,
                    theirs, kept, row, new);
            }
            lemma_select_flows(node.formal(), input.formal(), terms, kept, plans, s,
                flow.cols.layout(), also, was.said@, keys, all, kept_names, set_names, numeric);
            lemma_as_flows(flow.plan.formal(), node.formal(), plans, flow.shape(self.query@),
                flow::behind(was.said@, reading));
        }
    }

    /// `select()`. `false` where the call is not lowered, and the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).plans() == old(self).plans(),
            final(self).depth == old(self).depth,
            !r ==> *final(flow) == *old(flow),
            between(*old(flow), *final(flow)),
            r ==> select_stage(*call) is Some
                && final(flow).told(final(self).query@, final(self).plans())
                && final(flow).may() == flow::behind(old(flow).may(), select_stage(*call)->0),
    )]
    pub(in crate::cql) fn selecting(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof! { reveal_strlit("fields"); }
        let Some(names) = names_written(call, "fields") else {
            return false;
        };
        if names.is_empty() || !all_of(call, "fields") {
            return false;
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= names@.len(),
                forall|i: int| 0 <= i < next ==> (#[trigger] names@[i])@.len() > 0,
            decreases names@.len() - next,
        ))]
        while next < names.len() {
            if names[next].is_empty() {
                return false;
            }
            next += 1;
        }
        self.keep_only(flow, at, &names);
        proof! {
            let args = args_of(*call);
            assert forall|i: int| 0 <= i < args.len() implies seq!["fields"@].contains((#[trigger] args[i]).0) by {
                assert(seq!["fields"@][0] == "fields"@);
            }
            assert(of_parameters(args, seq!["fields"@]));
        }
        true
    }
}

verus! {

/// The names of the columns that are set.
spec fn made_names(made: Seq<(String, bool)>) -> Seq<Text> {
    made.map_values(|one: (String, bool)| one.0@)
}

/// The names of what stays have these columns.
proof fn lemma_columns_of_names(left: Seq<String>)
    ensures
        forall|c: Text| #[trigger]
            column_in(texts_of(left), c) <==> texts_of(left).to_set().map(
                |n: Text| column_of(n),
            ).contains(c),
{
    let names = texts_of(left);
    let of = |n: Text| column_of(n);
    assert forall|c: Text| #[trigger]
        column_in(names, c) <==> names.to_set().map(of).contains(c) by {
        if column_in(names, c) {
            let i = choose|i: int| 0 <= i < names.len() && column_of(#[trigger] names[i]) == c;
            assert(names.to_set().contains(names[i]));
            assert(of(names[i]) == c);
        }
        if names.to_set().map(of).contains(c) {
            let n = choose|n: Text| names.to_set().contains(n) && of(n) == c;
            assert(names.contains(n));
            let i = names.index_of(n);
            assert(column_of(names[i]) == c);
        }
    }
}

/// One more column set.
proof fn lemma_one_more(
    cols: Layout,
    before: Layout,
    after: Layout,
    left: Seq<Text>,
    made: Seq<Text>,
    numeric: Seq<bool>,
    name: Text,
    number: bool,
)
    requires
        selected(cols, before, left, made, numeric),
        numeric.len() == made.len(),
        after == super::super::flow::columns::set_in(before, name, number),
    ensures
        selected(cols, after, left, made.push(name), numeric.push(number)),
{
    let (more, flags) = (made.push(name), numeric.push(number));
    let c_new = column_of(name);
    assert(after.lists =~= Set::<Text>::empty());
    assert forall|c: Text| #[trigger] column_in(more, c) <==> column_in(made, c) || c == c_new by {
        if column_in(more, c) {
            let i = choose|i: int| 0 <= i < more.len() && column_of(#[trigger] more[i]) == c;
            if i < made.len() {
                assert(made[i] == more[i]);
            }
        }
        if column_in(made, c) {
            let i = choose|i: int| 0 <= i < made.len() && column_of(#[trigger] made[i]) == c;
            assert(more[i] == made[i]);
        }
        if c == c_new {
            assert(more[made.len() as int] == name);
        }
    }
    assert forall|c: Text| #[trigger] after.numbers.contains(c) implies cols.numbers.contains(c)
        && column_in(left, c) && !column_in(more, c) || exists|i: int|
        #![trigger more[i]]
        0 <= i < more.len() && flags[i] && column_of(more[i]) == c by {
        if c == c_new {
            assert(number);
            assert(more[made.len() as int] == name && flags[made.len() as int]);
        } else {
            assert(before.numbers.contains(c));
            if exists|i: int|
                #![trigger made[i]]
                0 <= i < made.len() && numeric[i] && column_of(made[i]) == c {
                let i = choose|i: int|
                    #![trigger made[i]]
                    0 <= i < made.len() && numeric[i] && column_of(made[i]) == c;
                assert(more[i] == made[i] && flags[i] == numeric[i]);
            }
        }
    }
}

/// What is kept of columns that are not the module's own is what stays.
proof fn lemma_keep_columns(theirs: Seq<Text>, ours: Seq<Text>, left: Seq<Text>)
    requires
        theirs == columns_of_names(left),
        4 <= ours.len(),
        ours[0] == "$time"@,
        ours[1] == "$arrived"@,
        ours[2] == "$id"@,
        forall|i: int| 0 <= i < ours.len() ==> own(#[trigger] ours[i]),
    ensures
        forall|c: Text|
            (!own(c) || of_the_event(c)) ==> (#[trigger] (theirs + ours).contains(c)
                <==> of_the_event(c) || column_in(left, c)),
{
    let all = theirs + ours;
    assert forall|c: Text| !own(c) || of_the_event(c) implies (#[trigger] all.contains(c)
        <==> of_the_event(c) || column_in(left, c)) by {
        if all.contains(c) {
            let k = all.index_of(c);
            if k < theirs.len() {
                assert(column_of(left[k]) == c);
            } else {
                assert(ours[k - theirs.len()] == c);
            }
        }
        if of_the_event(c) {
            let at: int = if c == "$time"@ {
                0
            } else if c == "$arrived"@ {
                1
            } else {
                2
            };
            assert(all[theirs.len() + at] == c);
        }
        if column_in(left, c) {
            let i = choose|i: int| 0 <= i < left.len() && column_of(#[trigger] left[i]) == c;
            assert(all[i] == c);
        }
    }
}

/// The fields that every row has are in what stays.
proof fn lemma_still_present(
    was: Set<Text>,
    is: Set<Text>,
    left: Seq<Text>,
    made: Seq<Text>,
    theirs: Seq<Text>,
    kept: Seq<Text>,
    row: Record,
    new: Record,
)
    requires
        forall|n: Text| #[trigger]
            is.contains(n) <==> was.contains(n) && left.contains(n) && !made.contains(n),
        super::super::all_there(was, row),
        theirs == columns_of_names(left),
        theirs.len() <= kept.len(),
        kept.take(theirs.len() as int) == theirs,
        forall|c: Text|
            !column_in(made, c) && kept.contains(c) ==> #[trigger] value_at(new, c) == value_at(
                row,
                c,
            ),
    ensures
        super::super::all_there(is, new),
{
    assert forall|n: Text| #[trigger] is.contains(n) implies !(value_at(
        new,
        column_of(n),
    ) is Missing) by {
        let c = column_of(n);
        let i = left.index_of(n);
        assert(theirs[i] == c);
        assert(kept.take(theirs.len() as int)[i] == c);
        assert(kept[i] == c);
        assert(!column_in(made, c)) by {
            if column_in(made, c) {
                let k = choose|k: int| 0 <= k < made.len() && column_of(#[trigger] made[k]) == c;
                lemma_columns_apart(made[k], n);
            }
        }
        assert(!(value_at(row, c) is Missing));
    }
}

} // verus!
