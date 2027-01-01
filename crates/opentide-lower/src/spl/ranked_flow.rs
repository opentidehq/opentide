//! What a table of groups that is sorted and cut says of the table of the groups.
//!
//! What is proved: where a node keeps the first rows of a table in the order of their counts and
//! of the texts of their fields, they are the first of what each table that is allowed has, in
//! the order that [`picks`] asks for; and where nothing is cut, the rows stand in some such order
//! ([`lemma_picked_flow`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, is_order, taken};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_semantics::words::{KeepTies, PastKeep};
use vstd::prelude::*;

use super::Lowering;
use super::beside_flow::lemma_back;
use super::flows::{
    as_told, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, may_run, names, order_known,
};
use super::held::Whole;
use super::meaning::stages::Flow;
use super::meaning::stages::rows::at as at_name;
use super::meaning::stages::statistics::Ranked;
use super::meaning::{Layout, column_of, place_of};
use super::ranked_said::{picks, rank_values, rank_ways};
use super::table::{Running, Table, reads};
use crate::form::{Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::told::arranged::{arranged, lemma_some_order};
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
use crate::told::rows::{directions, is_sorted, lemma_keep_sorted_on, within};
use crate::told::{first_in, gives, worth};

verus! {

/// What the table after is: the rows of one that is allowed before it, sorted and cut.
pub(in crate::spl) open spec fn picked_of(
    of: Whole,
    cols: Layout,
    asks: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        after.cols == cols && exists|before: Flow, found: Seq<int>| #[trigger]
            may(g, before) && before.cols == cols && #[trigger] picks(
                cols,
                asks,
                rare,
                before.rows,
                found,
                after.rows,
            )
}

/// The columns that a cut goes by: how many rows, and the fields.
pub open spec fn cut_names(asks: Ranked) -> Seq<Text> {
    seq![asks.count] + asks.fields
}

/// Whether a plan keeps the first rows of a table, in the order of these keys.
pub(in crate::spl) open spec fn is_cut(
    from: Table,
    asks: Ranked,
    rare: bool,
    keys: Seq<Term>,
    p: means::Plan,
) -> bool {
    p matches means::Plan::Keep { input, n, per, order, ties, past } && {
        &&& says_plan(from.plan.formal(), *input)
        &&& n == means::Choice::Set(asks.most)
        &&& per.terms.len() == 0
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
        &&& order matches means::Choice::Set(all) && {
            &&& all.len() == keys.len()
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term((#[trigger] keys[k]).formal(), all[k].by)
            &&& forall|e: opentide_semantics::env::Env| #[trigger]
                directions(e, all) == rank_ways(0, asks.fields.len(), rare)
        }
    }
}

/// The rows of a table in an order are those of a flow of it in one.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_picks(
    cols: Layout,
    asks: Ranked,
    rare: bool,
    rows: Tuples,
    from: Seq<int>,
    found: Seq<int>,
    some: Seq<Record>,
) -> (r: Seq<int>)
    requires
        is_order(from, rows.len()),
        is_order(found, rows.len()),
        is_sorted(
            rows,
            found,
            rank_ways(asks.by.len(), asks.fields.len(), rare),
            |row: Record| rank_values(cols, asks, row),
        ),
        some.len() == if 0 < asks.most < rows.len() {
            asks.most
        } else {
            rows.len()
        },
        forall|i: int| 0 <= i < some.len() ==> #[trigger] some[i] == rows[found[i]].row,
    ensures
        picks(cols, asks, rare, arranged(rows, from), r, some),
{
    hide(crate::told::rows::stands);
    hide(rank_values);
    hide(rank_ways);
    let r = lemma_back(from, found, rows.len());
    let was = arranged(rows, from);
    let by = rank_ways(asks.by.len(), asks.fields.len(), rare);
    let read = |row: Record| rank_values(cols, asks, row);
    assert forall|i: int| 0 <= i < rows.len() implies was[#[trigger] r[i]]
        == rows[found[i]].row by {
        assert(from[r[i]] == found[i]);
    }
    assert forall|i: int, j: int| #![trigger r[i], r[j]] 0 <= i < j < r.len() implies !(
    crate::told::rows::stands(
        by,
        opentide_semantics::keys::as_keys(rank_values(cols, asks, was[r[i]])),
        opentide_semantics::keys::as_keys(rank_values(cols, asks, was[r[j]])),
        by.len(),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        assert(read(rows[a].row) == rank_values(cols, asks, was[r[i]]));
        assert(read(rows[b].row) == rank_values(cols, asks, was[r[j]]));
    }
    r
}

/// The first rows of a table of groups, or all in the order of none, are picked of what it says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_picked_flow(
    me: Lowering,
    from: Table,
    to: Table,
    asks: Ranked,
    rare: bool,
    keys: Seq<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(to) == cols_of(from),
        to.order is Unknown,
        forall|n: Text| #[trigger] place_of(cols_of(from), n) == column_of(n),
        asks.most == 0 ==> to.plan == from.plan,
        asks.most > 0 ==> {
            &&& asks.by.len() == 0
            &&& keys.len() == cut_names(asks).len()
            &&& forall|k: int|
                0 <= k < keys.len() ==> reads(#[trigger] keys[k], column_of(cut_names(asks)[k]))
            &&& forall|p: means::Plan| #[trigger]
                says_plan(to.plan.formal(), p) ==> is_cut(from, asks, rare, keys, p)
        },
    ensures
        flows(me, to, picked_of(me.whole(), cols_of(from), asks, rare, may)),
{
    hide(is_row);
    hide(order_known);
    hide(cols_of);
    hide(picks);
    hide(rank_values);
    hide(rank_ways);
    hide(is_sorted);
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let more = picked_of(of, cols, asks, rare, may);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, cols, to.order, values, more);
    assert(order_known(all, to.order, values)) by {
        reveal(order_known);
    }
    let read = |row: Record| rank_values(cols, asks, row);
    let by = rank_ways(asks.by.len(), asks.fields.len(), rare);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            if asks.most == 0 {
                lemma_table_of(w, from.plan.formal(), p, at, all, told);
                let rows = gives_table(w, p, at)->Ok_0;
                let was = lemma_a_flow(g, of, cols, from.order, values, may, rows);
                let found = lemma_some_order(rows, by, read);
                let some = arranged(rows, found);
                let r = lemma_picks(cols, asks, rare, rows, was, found, some);
                let (before, after) = (flow_in(cols, rows, was), flow_in(cols, rows, found));
                assert(may(g, before) && before.cols == cols);
                assert(picks(cols, asks, rare, before.rows, r, after.rows));
                assert(more(g, after));
                assert(may_run(g, to.order, values, rows, found));
            } else {
                assert(is_cut(from, asks, rare, keys, p));
                let input = *p->Keep_input;
                let order = p->Keep_order->Set_0;
                lemma_table_of(w, from.plan.formal(), input, at.part(0), all, told);
                let rows = gives_table(w, input, at.part(0))->Ok_0;
                let was = lemma_a_flow(g, of, cols, from.order, values, may, rows);
                let good = |row: Record| is_row(g, of, cols, row);
                assert forall|row: Record| #[trigger] read(row).len() == order.len() by {
                    reveal(rank_values);
                }
                assert forall|here: Scope, k: int|
                    within(here, at) && good(here.row) && 0 <= k
                        < order.len() implies #[trigger] gives(
                    w,
                    order[k].by,
                    here,
                    read(here.row)[k],
                ) by {
                    let name = cut_names(asks)[k];
                    assert(reads(keys[k], column_of(name)));
                    assert(read(here.row)[k] == at_name(here.row, column_of(name))) by {
                        reveal(rank_values);
                        assert(place_of(cols, name) == column_of(name));
                    }
                    assert(worth(w, keys[k], here, read(here.row)[k]));
                    assert(says_term(keys[k].formal(), order[k].by));
                }
                assert(flowing(g, of, cols, from.order, values, may, rows));
                lemma_keep_sorted_on(w, p, at, read, good);
                let out = gives_table(w, p, at)->Ok_0;
                assert(directions(w.env, order) == by);
                assert(taken(w.env, p->Keep_n) == asks.most);
                let found = choose|found: Seq<int>| #[trigger]
                    is_order(found, rows.len()) && is_sorted(rows, found, by, read) && out
                        == first_in(rows, found, asks.most);
                let left = Seq::new(out.len(), |i: int| i);
                let some = arranged(out, left);
                let r = lemma_picks(cols, asks, rare, rows, was, found, some);
                let (before, after) = (flow_in(cols, rows, was), flow_in(cols, out, left));
                assert(may(g, before) && before.cols == cols);
                assert(picks(cols, asks, rare, before.rows, r, after.rows));
                assert(more(g, after));
                assert(may_run(g, to.order, values, out, left));
                assert forall|i: int| 0 <= i < out.len() implies is_row(
                    g,
                    of,
                    cols,
                    (#[trigger] out[i]).row,
                ) by {
                    assert(out[i] == rows[found[i]]);
                }
            }
        }
    }
}

} // verus!
