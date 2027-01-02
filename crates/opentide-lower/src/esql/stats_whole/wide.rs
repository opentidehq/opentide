//! A `STATS` that is a `group` with more aggregates than the query has, and a `map` after it
//! that keeps what the query gives.
//!
//! `MIN` and `MAX` of a column whose type only the mapping says are two aggregates in the
//! module: the extreme by the values' own order, and all the values, of which the engine is
//! asked where the mapping says an address or a version. The `map` takes one of the two.
//! What is proved is the first ([`orders_ok`](super::super::stats_proof::orders_ok)).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Stats};
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map, behind, taken};
use opentide_semantics::form;
use opentide_semantics::json::Json as Written;
use opentide_semantics::keys::{Group, those, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, own};
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

use super::super::columns_proof::{flat as is_flat, lemma_one_flat, tidy_row};
use super::super::evaluated_proof::{lemma_gives_more, lemma_gives_named, plain};
use super::super::expr::Lower;
use super::super::fits::cols_of;
use super::super::meaning::Columns;
use super::super::staged::{How, gives, gives_so, is_read, singles, then};
use super::super::stages::{
    Flow, Told, asked, field_is, group_values, keyed_row, on, put_all, stats_groups, title, titles,
};
use super::super::stats_made::{
    is_flag, is_open, lemma_call_reads, lemma_list_reads, lemma_written_reads, name_in,
    names_apart, open_id, takes_name, written_call, written_list,
};
use super::super::stats_proof::ends::gives_one;
use super::super::stats_proof::{
    agg_is, among, bared, call_in, counts_rows, estimates_ok, flags, has_keys, key_values,
    keys_written, lemma_field_is, lemma_group_row, lemma_groups, lemma_key_no_list,
    lemma_ready_titled, lemma_table_said, only_of, order_name, orders_ok, reads_one, row_said,
    rows_cols, shown, stats_cols, stats_ready, stats_row_ok, stats_step, value_of,
};
use super::super::stats_values::is_plain;
use super::super::value::{Val, doubled};
use super::{
    at_place, covers_stats, field_made, is_made, keys_made, lemma_gives_ok, lemma_is_keys,
    lemma_node_reads, lemma_ready_of, made_wide, only_made, rows_ok, stats_node, terms_of, wide_so,
    with_ok,
};
use crate::form::{Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::{is_node, lemma_aggregate_says, lemma_map_says, says_aggregate};
use crate::made::{dressed, each, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::session::refers;
use crate::told::applied::{
    lemma_column_there, lemma_less_over, lemma_over_in_order, lemma_over_map, lemma_staying_less,
    less, not_listed,
};
use crate::told::fields::lemma_open_term_taken;
use crate::told::groups::each::beside::is_of_group;
use crate::told::groups::each::{
    are_groups, is_row_each, is_told, lemma_group_each, read_each, reads_as,
};
use crate::told::groups::{counted, is_grouped, keys_by};
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{gives as term_gives, lemma_plain_gives, second};

verus! {

/// Whether an aggregate of the node is the one of a field.
pub(in crate::esql) open spec fn is_of_field(
    t: Told,
    cols: Columns,
    of: Stats,
    aggs: Seq<means::Aggregate>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    i: int,
    n: int,
) -> bool {
    &&& 0 <= n < aggs.len()
    &&& agg_is(call_in(of.gives@[i].value), aggs[n])
    &&& reads[n] == value_of(t, cols, call_in(of.gives@[i].value))
    &&& onlys[n] == only_of(t, cols, of.gives@[i])
}

/// Whether a `group` has the keys of a `STATS`, and among its aggregates those of its fields,
/// each at its place.
pub(in crate::esql) open spec fn is_wide_node(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
) -> bool {
    &&& has_keys(t, cols, of, rows, w, p, at)
    &&& p matches means::Plan::Group { aggs, .. } && {
        &&& read_each(w, aggs, at, reads, onlys, among(rows))
        &&& place.len() == of.gives@.len()
        &&& forall|i: int|
            0 <= i < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                i,
                #[trigger] place[i],
            )
        &&& apart(aggs)
    }
}

/// Whether the names of some aggregates are the module's own, each once.
pub(in crate::esql) open spec fn apart(aggs: Seq<means::Aggregate>) -> bool {
    &&& forall|a: int, b: int|
        0 <= a < b < aggs.len() ==> (#[trigger] aggs[a]).name != (#[trigger] aggs[b]).name
    &&& forall|a: int| 0 <= a < aggs.len() ==> own((#[trigger] aggs[a]).name)
}

/// What such a group gives for one group of the rows.
pub(in crate::esql) open spec fn wide_said(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    g: Group,
    said: Seq<Value>,
    row: Tuple,
) -> bool {
    &&& row.behind == behind(those(rows, g.rows))
    &&& g.values.len() == of.by@.len()
    &&& forall|k: int| 0 <= k < g.values.len() ==> is_plain(#[trigger] g.values[k])
    &&& said.len() == aggs.len()
    &&& row.row == over(
        over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])))),
        Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
    )
    &&& forall|i: int|
        #![trigger place[i]]
        0 <= i < of.gives@.len() ==> field_is(
            t,
            rows_cols(t, cols, of),
            of.by@,
            of.gives@[i],
            g.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row)),
            put_all(Seq::empty(), titles(t, of.by@), g.values),
            one(shown(call_in(of.gives@[i].value), said[place[i]])),
        ) && (one(said[place[i]]) is List ==> !gives_one(cols, call_in(of.gives@[i].value)))
            && is_flat(said[place[i]]) && (flags(call_in(of.gives@[i].value))
            ==> said[place[i]] is Int)
}

/// The groups of such a node, and what it gives for each.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::esql) proof fn lemma_wide_groups(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    p: means::Plan,
    at: Scope,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
) -> (r: (Seq<Group>, Seq<Seq<Value>>))
    requires
        t.env == w.env,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        is_wide_node(t, cols, of, rows, w, p, at, place, reads, onlys),
        p matches means::Plan::Group { input, .. } && table(w, *input, at.part(0)) == Ok::<
            Table,
            _,
        >(rows),
    ensures
        table(w, p, at) matches Ok(out) && {
            &&& r.0.len() == out.len() && r.1.len() == out.len()
            &&& stats_groups(t, cols, rows, of.by@, of.gives@, r.0)
            &&& forall|g: int|
                0 <= g < out.len() ==> wide_said(
                    t,
                    cols,
                    of,
                    rows,
                    p->Group_names,
                    p->Group_aggs,
                    place,
                    r.0[g],
                    r.1[g],
                    #[trigger] out[g],
                )
        },
{
    hide(on);
    hide(stats_row_ok);
    hide(estimates_ok);
    hide(stats_ready);
    hide(agg_is);
    hide(only_of);
    hide(value_of);
    hide(field_is);
    let (names, keys, aggs) = (p->Group_names, p->Group_keys, p->Group_aggs);
    let good = among(rows);
    let values = key_values(t, cols, of.by@);
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k
            < keys.terms.len() implies #[trigger] term_gives(
        w,
        keys.terms[k],
        here,
        values(here.row)[k],
    ) by {
        assert(term_gives(w, keys.terms[k], here, on(t, cols, here.row, of.by@[k].value)));
    }
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {}
    lemma_group_each(w, p, at, values, reads, onlys, good);
    let out = table(w, p, at)->Ok_0;
    let none = p->Group_on_empty matches Some(o) && taken(w.env, o) is Row;
    let groups = choose|groups: Seq<Group>|
        #![trigger groups.len()]
        {
            &&& out.len() == groups.len()
            &&& are_groups(rows, names.len(), none, keys_by(w.env, keys, values), groups)
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_row_each(
                    w.env,
                    rows,
                    names,
                    aggs,
                    reads,
                    onlys,
                    groups[g],
                    #[trigger] out[g],
                )
        };
    assert forall|i: int, k: int|
        #![trigger rows[i], of.by@[k]]
        0 <= i < rows.len() && 0 <= k < of.by@.len() && !(on(
            t,
            cols,
            rows[i].row,
            of.by@[k].value,
        ) is List) implies !(one(on(t, cols, rows[i].row, of.by@[k].value)) is List) by {}
    lemma_groups(t, cols, of, rows, w.env, keys, none, groups);
    let mine = keys_by(w.env, keys, values);
    let said_of = Seq::new(
        groups.len(),
        |g: int|
            choose|said: Seq<Value>|
                wide_said(t, cols, of, rows, names, aggs, place, groups[g], said, out[g]),
    );
    assert forall|g: int| 0 <= g < out.len() implies wide_said(
        t,
        cols,
        of,
        rows,
        names,
        aggs,
        place,
        groups[g],
        said_of[g],
        #[trigger] out[g],
    ) by {
        let group = groups[g];
        assert(is_row_each(w.env, rows, names, aggs, reads, onlys, group, out[g]));
        if rows.len() == 0 && names.len() == 0 && none {
        } else {
            assert(is_grouped(rows, mine, groups));
            assert forall|k: int| 0 <= k < group.rows.len() implies 0 <= #[trigger] group.rows[k]
                < rows.len() by {
                assert(groups[g].rows.contains(group.rows[k]));
            }
            lemma_key_no_list(t, cols, of, rows, w.env, keys, groups, g);
        }
        let said = lemma_wide_row(
            t,
            cols,
            of,
            rows,
            w.env,
            names,
            aggs,
            place,
            reads,
            onlys,
            group,
            out[g],
        );
        assert(wide_said(t, cols, of, rows, names, aggs, place, groups[g], said, out[g]));
    }
    (groups, said_of)
}

/// The same of one group.
#[verifier::spinoff_prover]
proof fn lemma_wide_row(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    g: Group,
    row: Tuple,
) -> (said: Seq<Value>)
    requires
        t.env == e,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        reads.len() == aggs.len() && onlys.len() == aggs.len(),
        place.len() == of.gives@.len(),
        forall|i: int|
            0 <= i < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                i,
                #[trigger] place[i],
            ),
        forall|k: int| 0 <= k < g.rows.len() ==> 0 <= #[trigger] g.rows[k] < rows.len(),
        g.values.len() == of.by@.len(),
        forall|k: int| 0 <= k < g.values.len() ==> is_plain(#[trigger] g.values[k]),
        is_row_each(e, rows, names, aggs, reads, onlys, g, row),
    ensures
        wide_said(t, cols, of, rows, names, aggs, place, g, said, row),
{
    hide(stats_ready);
    hide(estimates_ok);
    hide(stats_row_ok);
    hide(field_is);
    hide(is_told);
    hide(agg_is);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, g.rows, onlys[k]),
                reads[k],
                #[trigger] said[k],
            )) && row.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    let key_row = put_all(Seq::empty(), titles(t, of.by@), g.values);
    assert forall|i: int| #![trigger place[i]] 0 <= i < of.gives@.len() implies field_is(
        t,
        rows_cols(t, cols, of),
        of.by@,
        of.gives@[i],
        g.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row)),
        key_row,
        one(shown(call_in(of.gives@[i].value), said[place[i]])),
    ) && (one(said[place[i]]) is List ==> !gives_one(cols, call_in(of.gives@[i].value))) && is_flat(
        said[place[i]],
    ) && (flags(call_in(of.gives@[i].value)) ==> said[place[i]] is Int) by {
        let n = place[i];
        assert(is_of_field(t, cols, of, aggs, reads, onlys, i, n));
        assert(is_told(e, aggs[n], rows, counted(rows, g.rows, onlys[n]), reads[n], said[n]));
        lemma_field_is(t, cols, of, rows, e, aggs[n], i, g.rows, key_row, said[n]);
    }
    said
}

// The columns that the `map` keeps ------------------------------------------------------
/// What stands under a name of some columns that have different names.
pub(in crate::esql) proof fn lemma_named_once(of: Record, n: int)
    requires
        0 <= n < of.len(),
        forall|a: int, b: int|
            0 <= a < b < of.len() ==> (#[trigger] of[a]).0 != (#[trigger] of[b]).0,
    ensures
        as_map(of).contains_key(of[n].0),
        as_map(of)[of[n].0] == of[n].1,
    decreases of.len(),
{
    if n < of.len() - 1 {
        let rest = of.drop_last();
        assert(rest[n] == of[n]);
        assert(of[n].0 != of[of.len() - 1].0);
        lemma_named_once(rest, n);
    }
}

/// The columns of a group that stay are its keys.
proof fn lemma_keys_stay(
    keys: Record,
    more: Record,
    set: Seq<(Text, means::Term)>,
    keep: means::Naming,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        keep.like.len() == 0,
        drop.names.len() == 0 && drop.like.len() == 0,
        forall|k: int| 0 <= k < keys.len() ==> keep.names.contains((#[trigger] keys[k]).0),
        forall|k: int| 0 <= k < more.len() ==> !keep.names.contains((#[trigger] more[k]).0),
    ensures
        set_on(over(over(Seq::empty(), keys), more), set, Some(keep), drop, values) == over(
            over(Seq::empty(), keys),
            Seq::new(set.len(), |k: int| (set[k].0, values[k])),
        ),
{
    let none: Record = Seq::empty();
    let gone = not_listed(keep);
    let left = |c: (Text, Value)| !gone(c.0);
    assert(in_order(none));
    lemma_over_in_order(none, keys);
    lemma_staying_less(over(over(none, keys), more), keep, drop);
    lemma_less_over(over(none, keys), more, gone);
    lemma_less_over(none, keys, gone);
    assert(less(none, gone) =~= none) by {
        reveal(Seq::filter);
    }
    assert(less(keys, gone) == keys) by {
        assert forall|k: int| 0 <= k < keys.len() implies left(#[trigger] keys[k]) by {}
        crate::told::lemma_all_stay(keys, left);
    }
    lemma_none_stays(more, left);
}

/// Of what nothing stays nothing is left.
proof fn lemma_none_stays(of: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> !keep(#[trigger] of[k]),
    ensures
        of.filter(keep) == Seq::<(Text, Value)>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies !keep(#[trigger] rest[k]) by {
            assert(rest[k] == of[k]);
        }
        lemma_none_stays(rest, keep);
        assert(!keep(of[of.len() - 1]));
    }
}

/// Whether a term is the column of this name, or it is the first of two of which the engine
/// takes that.
pub(in crate::esql) open spec fn takes_column(e: Env, x: means::Term, c: Call, name: Text) -> bool {
    if flags(c) {
        is_flag(x, c, name)
    } else {
        ||| x == means::Term::Field(name, None)
        ||| x matches means::Term::Open(o) && {
            &&& !second(e, o.id)
            &&& o.candidates matches Some(of) && of.len() == 2 && of[0] == means::Term::Field(
                name,
                None,
            )
        }
    }
}

/// Such a term is worth the column.
pub(in crate::esql) proof fn lemma_takes_gives(
    w: World,
    x: means::Term,
    c: Call,
    name: Text,
    at: Scope,
)
    requires
        takes_column(w.env, x, c, name),
        flags(c) ==> column(Value::Map(at.row), name) is Int,
    ensures
        term_gives(w, x, at, one(shown(c, column(Value::Map(at.row), name)))),
{
    if flags(c) {
        let n = column(Value::Map(at.row), name)->Int_0;
        assert(term_gives(w, x, at, one(shown(c, Value::Int(n)))));
        return;
    }
    let v = one(column(Value::Map(at.row), name));
    lemma_plain_gives(w, means::Term::Field(name, None), at, v);
    if let means::Term::Open(o) = x {
        lemma_open_term_taken(w, o, at, v);
    }
}

/// A value that is no list of one stays as it is.
proof fn lemma_one_twice(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    reveal_with_fuel(one, 2);
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_twice(items[0]);
        }
    }
}

/// Whether a `map` keeps the keys of a group and gives each field of a `STATS` the column of
/// its aggregate.
pub(in crate::esql) open spec fn is_wide_map(
    t: Told,
    of: Stats,
    e: Env,
    q: means::Plan,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
) -> bool {
    q matches means::Plan::Map { set, keep: Some(keep), drop, .. } && {
        &&& keep.names == names && keep.like.len() == 0
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& set.len() == of.gives@.len()
        &&& forall|i: int|
            0 <= i < set.len() ==> (#[trigger] set[i]).0 == doubled(title(t, of.gives@[i])->Some_0)
                && takes_column(e, set[i].1, call_in(of.gives@[i].value), aggs[place[i]].name)
    }
}

/// The row that the `map` makes of the row of a group is that of the `STATS`.
#[verifier::spinoff_prover]
proof fn lemma_wide_mapped(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    q: means::Plan,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    g: Group,
    said: Seq<Value>,
    row: Tuple,
    values: Seq<Value>,
    after: Tuple,
) -> (vs: Seq<Value>)
    requires
        stats_ready(t, cols, of),
        is_wide_map(t, of, e, q, names, aggs, place),
        place.len() == of.gives@.len(),
        forall|i: int| 0 <= i < place.len() ==> 0 <= #[trigger] place[i] < aggs.len(),
        apart(aggs),
        names.len() == of.by@.len(),
        forall|k: int|
            0 <= k < names.len() ==> #[trigger] names[k] == doubled(title(t, of.by@[k])->Some_0),
        wide_said(t, cols, of, rows, names, aggs, place, g, said, row),
        values == Seq::new(
            of.gives@.len(),
            |i: int|
                one(
                    shown(
                        call_in(of.gives@[i].value),
                        column(Value::Map(row.row), aggs[place[i]].name),
                    ),
                ),
        ),
        after.behind == row.behind,
        after.row == set_on(row.row, q->Map_set, q->Map_keep, q->Map_drop, values),
    ensures
        group_values(t, cols, rows, of.by@, of.gives@, g, vs),
        bared(after.row) == row_said(t, of, keys_written(g.values), vs),
        keeps_single(t, cols, of, after.row),
        tidy_row(stats_cols(t, cols, of), after.row),
        in_order(after.row),
{
    hide(stats_ready);
    hide(field_is);
    let keys = Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])));
    let more = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    let keep = q->Map_keep->Some_0;
    let set = q->Map_set;
    assert forall|k: int| 0 <= k < keys.len() implies keep.names.contains(
        (#[trigger] keys[k]).0,
    ) by {
        assert(keep.names[k] == names[k]);
    }
    assert forall|k: int| 0 <= k < more.len() implies !keep.names.contains(
        (#[trigger] more[k]).0,
    ) by {
        assert(own(aggs[k].name));
        assert forall|n: int| 0 <= n < names.len() implies #[trigger] names[n] != aggs[k].name by {
            super::super::columns_proof::lemma_sort_own(doubled(title(t, of.by@[n])->Some_0));
        }
    }
    lemma_keys_stay(keys, more, set, keep, q->Map_drop, values);
    let none: Record = Seq::empty();
    assert(in_order(none));
    lemma_over_in_order(none, keys);
    lemma_over_in_order(over(none, keys), more);
    lemma_over_map(over(none, keys), more);
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0 != (
    #[trigger] more[b]).0 by {
        assert(aggs[a].name != aggs[b].name);
    }
    assert forall|i: int| 0 <= i < of.gives@.len() implies #[trigger] values[i] == one(
        shown(call_in(of.gives@[i].value), said[place[i]]),
    ) by {
        let n = place[i];
        lemma_named_once(more, n);
        assert(more[n].0 == aggs[n].name);
        assert(as_map(row.row).contains_key(more[n].0) && as_map(row.row)[more[n].0] == said[n]);
        lemma_column_there(row.row, more[n].0);
    }
    let fields = Seq::new(
        of.gives@.len(),
        |k: int| (doubled(title(t, of.gives@[k])->Some_0), values[k]),
    );
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= fields);
    assert forall|i: int| 0 <= i < of.gives@.len() implies field_is(
        t,
        rows_cols(t, cols, of),
        of.by@,
        of.gives@[i],
        g.rows.map_values(|i: int| keyed_row(t, cols, rows, of.by@, rows[i].row)),
        put_all(Seq::empty(), titles(t, of.by@), g.values),
        one(#[trigger] values[i]),
    ) && (one(values[i]) is List ==> !gives_one(cols, call_in(of.gives@[i].value))) && is_flat(
        values[i],
    ) by {
        lemma_one_flat(said[place[i]]);
        lemma_one_twice(said[place[i]]);
        lemma_one_twice(shown(call_in(of.gives@[i].value), said[place[i]]));
        reveal_with_fuel(one, 1);
    }
    lemma_group_row(t, cols, of, rows, names, g, values, after)
}

/// A row of such a group holds what its aggregates gave.
proof fn lemma_said_column(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    g: Group,
    said: Seq<Value>,
    row: Tuple,
    i: int,
)
    requires
        wide_said(t, cols, of, rows, names, aggs, place, g, said, row),
        0 <= i < of.gives@.len(),
        0 <= place[i] < aggs.len(),
        apart(aggs),
    ensures
        flags(call_in(of.gives@[i].value)) ==> column(
            Value::Map(row.row),
            aggs[place[i]].name,
        ) is Int,
{
    hide(field_is);
    let keys = Seq::new(names.len(), |c: int| (names[c], with_ints(g.values[c])));
    let more = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    let none: Record = Seq::empty();
    assert(in_order(none));
    lemma_over_in_order(none, keys);
    lemma_over_in_order(over(none, keys), more);
    lemma_over_map(over(none, keys), more);
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0 != (
    #[trigger] more[b]).0 by {
        assert(aggs[a].name != aggs[b].name);
    }
    let n = place[i];
    lemma_named_once(more, n);
    assert(more[n].0 == aggs[n].name);
    assert(as_map(row.row).contains_key(more[n].0) && as_map(row.row)[more[n].0] == said[n]);
    lemma_column_there(row.row, more[n].0);
}

/// Whether a row keeps what the columns after a `STATS` say of it.
pub(in crate::esql) open spec fn keeps_single(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
) -> bool {
    super::super::fits::singles_hold(asked(t, stats_cols(t, cols, of), row))
}

/// A `map` after such a `group` gives what the `STATS` says of the rows that the input of
/// the group gives.
#[verifier::rlimit(40)]
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_wide_table(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    w: World,
    q: means::Plan,
    at: Scope,
    series: bool,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
)
    requires
        t.env == w.env,
        estimates_ok(t, cols, of, rows),
        stats_ready(t, cols, of),
        forall|k: int|
            0 <= k < rows.len() ==> stats_row_ok(t, cols, of, rows, (#[trigger] rows[k]).row),
        q matches means::Plan::Map { input: p, .. } && {
            &&& is_wide_node(t, cols, of, rows, w, *p, at.part(0), place, reads, onlys)
            &&& is_wide_map(t, of, w.env, q, p->Group_names, p->Group_aggs, place)
            &&& table(w, *p->Group_input, at.part(0).part(0)) == Ok::<Table, _>(rows)
        },
    ensures
        table(w, q, at) matches Ok(out) && singles(t, stats_cols(t, cols, of), out) && stats_step(
            t,
            of,
        )(
            Flow { cols, rows, series },
            Flow { cols: stats_cols(t, cols, of), rows: out, series: false },
        ),
{
    hide(stats_row_ok);
    hide(estimates_ok);
    hide(stats_ready);
    hide(stats_cols);
    hide(group_values);
    hide(bared);
    hide(row_said);
    hide(keys_written);
    hide(wide_said);
    hide(stats_groups);
    hide(stats_step);
    hide(tidy_row);
    let p = *q->Map_input;
    let (names, aggs, set) = (p->Group_names, p->Group_aggs, q->Map_set);
    lemma_ready_titled(t, cols, of);
    let (groups, said) = lemma_wide_groups(
        t,
        cols,
        of,
        rows,
        w,
        p,
        at.part(0),
        place,
        reads,
        onlys,
    );
    let mid = table(w, p, at.part(0))->Ok_0;
    let values = |r: Record|
        Seq::new(
            of.gives@.len(),
            |i: int|
                one(shown(call_in(of.gives@[i].value), column(Value::Map(r), aggs[place[i]].name))),
        );
    let good = |r: Record|
        forall|i: int|
            0 <= i < of.gives@.len() && flags(call_in(of.gives@[i].value)) ==> column(
                Value::Map(r),
                aggs[#[trigger] place[i]].name,
            ) is Int;
    assert forall|k: int| 0 <= k < mid.len() implies good(#[trigger] mid[k].row) by {
        assert(wide_said(t, cols, of, rows, names, aggs, place, groups[k], said[k], mid[k]));
        assert forall|i: int|
            0 <= i < of.gives@.len() && flags(call_in(of.gives@[i].value)) implies column(
            Value::Map(mid[k].row),
            aggs[#[trigger] place[i]].name,
        ) is Int by {
            assert(is_of_field(t, cols, of, aggs, reads, onlys, i, place[i]));
            lemma_said_column(t, cols, of, rows, names, aggs, place, groups[k], said[k], mid[k], i);
        }
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] term_gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(is_of_field(t, cols, of, aggs, reads, onlys, k, place[k]));
        lemma_takes_gives(w, set[k].1, call_in(of.gives@[k].value), aggs[place[k]].name, here);
    }
    lemma_map_on(w, q, at, values, good);
    let out = table(w, q, at)->Ok_0;
    assert(out.len() == mid.len());
    let gives_of = Seq::new(
        groups.len(),
        |g: int|
            choose|vs: Seq<Value>|
                {
                    &&& #[trigger] group_values(t, cols, rows, of.by@, of.gives@, groups[g], vs)
                    &&& bared(out[g].row) == row_said(t, of, keys_written(groups[g].values), vs)
                },
    );
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] out[g]).behind == behind(those(rows, groups[g].rows))
        &&& group_values(t, cols, rows, of.by@, of.gives@, groups[g], gives_of[g])
        &&& groups[g].values.len() == of.by@.len()
        &&& bared(out[g].row) == row_said(t, of, keys_written(groups[g].values), gives_of[g])
        &&& keeps_single(t, cols, of, out[g].row)
        &&& tidy_row(stats_cols(t, cols, of), out[g].row)
        &&& in_order(out[g].row)
    } by {
        assert(wide_said(t, cols, of, rows, names, aggs, place, groups[g], said[g], mid[g]));
        assert(mid[g].behind == behind(those(rows, groups[g].rows)) && groups[g].values.len()
            == of.by@.len()) by {
            reveal(wide_said);
        }
        assert forall|i: int| 0 <= i < place.len() implies 0 <= #[trigger] place[i]
            < aggs.len() by {
            assert(is_of_field(t, cols, of, aggs, reads, onlys, i, place[i]));
        }
        let vs = lemma_wide_mapped(
            t,
            cols,
            of,
            rows,
            w.env,
            q,
            names,
            aggs,
            place,
            groups[g],
            said[g],
            mid[g],
            values(mid[g].row),
            out[g],
        );
        assert(group_values(t, cols, rows, of.by@, of.gives@, groups[g], vs));
    }
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values.len()
        == of.by@.len() by {
        assert(wide_said(t, cols, of, rows, names, aggs, place, groups[g], said[g], mid[g]));
        reveal(wide_said);
    }
    lemma_table_said(t, cols, of, rows, groups, out, gives_of, series);
    assert(singles(t, stats_cols(t, cols, of), out)) by {
        assert forall|k: int| 0 <= k < out.len() implies super::super::fits::singles_hold(
            asked(t, stats_cols(t, cols, of), (#[trigger] out[k]).row),
        ) by {
            assert(k < groups.len());
        }
    }
}

// The nodes that the lowering writes -----------------------------------------------------
/// A `map` that keeps the keys of a group and sets the columns that a `STATS` gives.
pub(in crate::esql) open spec fn wide_map(
    mapped: Written,
    node: Written,
    set: Seq<(String, Term)>,
    names: Seq<String>,
    keys: Seq<(String, Term)>,
    outputs: Seq<(String, Val)>,
) -> bool {
    &&& is_node(
        mapped,
        "map"@,
        seq![("input"@, node), ("set"@, each_pair(set)), ("keep"@, each(names))],
    )
    &&& names.len() == keys.len()
    &&& forall|k: int| 0 <= k < names.len() ==> (#[trigger] names[k])@ == keys[k].0@
    &&& set.len() == outputs.len()
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0@ == doubled(outputs[i].0@) && set[i].1.formal()
            == outputs[i].1.term.formal()
}

/// The two nodes together, as they are written.
pub(in crate::esql) open spec fn wide_node(
    r: Written,
    input: Written,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
) -> bool {
    exists|
        mapped: Written,
        node: Written,
        grouped: Written,
        set: Seq<(String, Term)>,
        names: Seq<String>,
    |
        #![trigger wide_map(mapped, node, set, names, keys, outputs), stats_node(grouped, input, keys, lists, aggs)]
        dressed(r, mapped) && dressed(node, grouped) && wide_map(
            mapped,
            node,
            set,
            names,
            keys,
            outputs,
        ) && stats_node(grouped, input, keys, lists, aggs)
}

/// The names in a list of texts, where each is one.
proof fn lemma_names(of: Seq<String>)
    ensures
        form::names(each(of)) matches Some(names) ==> names == of.map_values(|n: String| n@),
{
    if let Some(names) = form::names(each(of)) {
        assert forall|i: int| 0 <= i < of.len() implies names[i] == #[trigger] of[i]@ by {
            assert(each(of)->List_0[i] == of[i].formal());
        }
        assert(names =~= of.map_values(|n: String| n@));
    }
}

/// What such a `map` is read as.
proof fn lemma_map_reads(
    j: Written,
    input: Written,
    of: Seq<(String, Term)>,
    keep: Seq<String>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, input), ("set"@, each_pair(of)), ("keep"@, each(keep))]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input: q, set, keep: Some(stay), drop } && {
            &&& says_plan(input, *q)
            &&& set.len() == of.len()
            &&& forall|i: int|
                0 <= i < of.len() ==> (#[trigger] set[i]).0 == of[i].0@ && says_term(
                    of[i].1.formal(),
                    set[i].1,
                )
            &&& stay.names == keep.map_values(|n: String| n@) && stay.like.len() == 0
            &&& drop.names.len() == 0 && drop.like.len() == 0
        },
{
    letters!["node" "map" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    let members = seq![("input"@, input), ("set"@, each_pair(of)), ("keep"@, each(keep))];
    crate::told::plans::lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "keep"@);
    lemma_map_says(j, p);
    let set = p->Map_set;
    assert(each_pair(of)->List_0.len() == of.len());
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] set[i]).0 == of[i].0@ && says_term(
        of[i].1.formal(),
        set[i].1,
    ) by {
        assert(each_pair(of)->List_0[i] == crate::made::pair(of[i]));
    }
    lemma_names(keep);
}

/// The aggregates of the group are read as those of the fields, and as the values for the
/// engine.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::esql) proof fn lemma_wide_reads(
    l: Lower<'_>,
    of: Stats,
    made: Seq<Aggregate>,
    terms: Seq<Written>,
    place: Seq<int>,
    owner: Seq<int>,
    aggs: Seq<means::Aggregate>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
)
    requires
        wide_so(l, made, terms, of.gives@, place, owner),
        terms.len() == of.gives@.len(),
        is_read(h, w),
        l.aggs matches Some(a) && a.is_grouped == (of.by@.len() > 0),
        h.t.text == l.text@,
        stats_ready(h.t, cols_of(l.aggs->Some_0.env), of),
        singles(h.t, cols_of(l.aggs->Some_0.env), rows),
        rows_ok(h.t, cols_of(l.aggs->Some_0.env), of, rows),
        aggs.len() == made.len(),
        forall|k: int| 0 <= k < made.len() ==> says_aggregate(made[k].formal(), #[trigger] aggs[k]),
        reads == Seq::new(
            made.len(),
            |k: int| value_of(h.t, cols_of(l.aggs->Some_0.env), call_in(of.gives@[owner[k]].value)),
        ),
        onlys == Seq::new(
            made.len(),
            |k: int| only_of(h.t, cols_of(l.aggs->Some_0.env), of.gives@[owner[k]]),
        ),
    ensures
        forall|k: int| 0 <= k < aggs.len() ==> is_of_group(#[trigger] aggs[k]),
        read_each(w, aggs, at, reads, onlys, among(rows)),
        forall|i: int|
            0 <= i < place.len() ==> is_of_field(
                h.t,
                cols_of(l.aggs->Some_0.env),
                of,
                aggs,
                reads,
                onlys,
                i,
                #[trigger] place[i],
            ),
{
    hide(is_read);
    hide(stats_ready);
    hide(stats_row_ok);
    hide(estimates_ok);
    hide(singles);
    hide(agg_is);
    hide(value_of);
    hide(only_of);
    hide(written_call);
    hide(written_list);
    hide(reads_as);
    let (t, cols) = (h.t, cols_of(l.aggs->Some_0.env));
    assert forall|k: int| 0 <= k < aggs.len() implies reads_as(
        w,
        #[trigger] aggs[k],
        at,
        reads[k],
        onlys[k],
        among(rows),
    ) && (is_made(l, made[k], of.gives@[owner[k]]) ==> agg_is(
        call_in(of.gives@[owner[k]].value),
        aggs[k],
    )) && is_of_group(aggs[k]) by {
        let i = owner[k];
        let f = of.gives@[i];
        assert(says_aggregate(made[k].formal(), aggs[k]));
        lemma_ready_of(t, cols, of, l, i);
        if is_made(l, made[k], f) {
            let name = choose|name: Text| #[trigger] field_made(l, made[k].formal(), name, f);
            lemma_field_reads(l, of, made[k].formal(), name, i, aggs[k], h, w, at, rows);
        } else {
            let only = choose|only: Option<Predicate>|
                only_made(l, only, f) && #[trigger] written_list(
                    l,
                    made[k].formal(),
                    only,
                    call_in(f.value),
                    plain(),
                );
            lemma_list_reads(l, made[k].formal(), only, of, i, aggs[k], h, w, at, rows);
        }
    }
    assert forall|i: int| 0 <= i < place.len() implies is_of_field(
        t,
        cols,
        of,
        aggs,
        reads,
        onlys,
        i,
        #[trigger] place[i],
    ) by {
        let n = place[i];
        assert(owner[n] == i);
        assert(says_aggregate(made[n].formal(), aggs[n]));
        let f = of.gives@[i];
        assert(at_place(l, made[n].formal(), terms[i], f));
        let name = choose|name: Text| #[trigger]
            field_made(l, made[n].formal(), name, f) && takes_name(
                terms[i],
                call_in(f.value),
                name,
                open_id(*l.aggs->Some_0, call_in(f.value)),
            );
        assert(is_made(l, made[n], f));
    }
}

/// None of these aggregates is one that only a `window` has.
proof fn lemma_call_of_group(c: Call, a: means::Aggregate)
    requires
        counts_rows(c) || reads_one(c),
        agg_is(c, a),
    ensures
        is_of_group(a),
{
}

/// An aggregate that is written as that of a field is read as it.
#[verifier::spinoff_prover]
proof fn lemma_field_reads(
    l: Lower<'_>,
    of: Stats,
    j: Written,
    name: Text,
    i: int,
    a: means::Aggregate,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
)
    requires
        is_read(h, w),
        l.aggs matches Some(a) && a.is_grouped == (of.by@.len() > 0),
        h.t.text == l.text@,
        0 <= i < of.gives@.len(),
        stats_ready(h.t, cols_of(l.aggs->Some_0.env), of),
        singles(h.t, cols_of(l.aggs->Some_0.env), rows),
        rows_ok(h.t, cols_of(l.aggs->Some_0.env), of, rows),
        field_made(l, j, name, of.gives@[i]),
        says_aggregate(j, a),
    ensures
        is_of_group(a),
        a.name == name,
        agg_is(call_in(of.gives@[i].value), a),
        reads_as(
            w,
            a,
            at,
            value_of(h.t, cols_of(l.aggs->Some_0.env), call_in(of.gives@[i].value)),
            only_of(h.t, cols_of(l.aggs->Some_0.env), of.gives@[i]),
            among(rows),
        ),
{
    hide(is_read);
    hide(stats_ready);
    hide(stats_row_ok);
    hide(estimates_ok);
    hide(singles);
    let f = of.gives@[i];
    let only = choose|only: Option<Predicate>|
        only_made(l, only, f) && #[trigger] written_call(
            l,
            j,
            name,
            only,
            call_in(f.value),
            plain(),
        );
    lemma_ready_of(h.t, cols_of(l.aggs->Some_0.env), of, l, i);
    lemma_written_reads(l, j, name, only, call_in(f.value), plain());
    lemma_call_reads(l, j, name, only, of, i, a, h, w, at, rows);
    lemma_call_of_group(call_in(f.value), a);
}

/// The names of the aggregates, as they are read.
pub(in crate::esql) proof fn lemma_names_read(made: Seq<Aggregate>, aggs: Seq<means::Aggregate>)
    requires
        names_apart(made),
        aggs.len() == made.len(),
        forall|k: int| 0 <= k < made.len() ==> says_aggregate(made[k].formal(), #[trigger] aggs[k]),
    ensures
        apart(aggs),
        forall|k: int| 0 <= k < made.len() ==> "$agg."@.is_prefix_of((#[trigger] aggs[k]).name),
        forall|k: int|
            0 <= k < made.len() ==> name_in(made[k].formal()) == Some((#[trigger] aggs[k]).name),
{
    assert forall|k: int| 0 <= k < made.len() implies name_in(made[k].formal()) == Some(
        (#[trigger] aggs[k]).name,
    ) by {
        lemma_aggregate_says(made[k].formal(), aggs[k]);
    }
    assert forall|a: int, b: int| 0 <= a < b < aggs.len() implies (#[trigger] aggs[a]).name != (
    #[trigger] aggs[b]).name by {
        assert(name_in(made[a].formal()) != name_in(made[b].formal()));
    }
    assert forall|a: int| 0 <= a < aggs.len() implies own((#[trigger] aggs[a]).name)
        && "$agg."@.is_prefix_of(aggs[a].name) by {
        assert(name_in(made[a].formal()) == Some(aggs[a].name));
    }
}

/// What the plan of such a `STATS` gives.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_wide_gives(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    r: Written,
    input: Written,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        keys_made(before, of, keys, lists),
        l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0),
        l.text@ == before.text@,
        made_wide(l, aggs, terms_of(outputs), of.gives@),
        outputs.len() == of.gives@.len(),
        forall|i: int|
            0 <= i < of.gives@.len() ==> #[trigger] title(h.t, of.gives@[i]) == Some(outputs[i].0@),
        wide_node(r, input, keys, lists, aggs, outputs),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        gives(input, h, cols_of(before.env), series, with_ok(may, h.t, cols_of(before.env), of)),
    ensures
        gives(
            r,
            h,
            stats_cols(h.t, cols_of(before.env), of),
            false,
            then(may, stats_step(h.t, of)),
        ),
{
    hide(stats_ready);
    hide(stats_row_ok);
    hide(is_read);
    hide(stats_node);
    hide(singles);
    hide(keys_made);
    hide(wide_so);
    hide(wide_map);
    hide(read_each);
    hide(is_of_field);
    hide(value_of);
    hide(only_of);
    reveal(gives);
    reveal(made_wide);
    let (t, cols) = (h.t, cols_of(before.env));
    let after = stats_cols(t, cols, of);
    let terms = terms_of(outputs);
    let (place, owner) = choose|place: Seq<int>, owner: Seq<int>| #[trigger]
        wide_so(l, aggs, terms, of.gives@, place, owner);
    let (mapped, node, grouped, set, names) = choose|
        mapped: Written,
        node: Written,
        grouped: Written,
        set: Seq<(String, Term)>,
        names: Seq<String>,
    |
        #![trigger wide_map(mapped, node, set, names, keys, outputs), stats_node(grouped, input, keys, lists, aggs)]
        dressed(r, mapped) && dressed(node, grouped) && wide_map(
            mapped,
            node,
            set,
            names,
            keys,
            outputs,
        ) && stats_node(grouped, input, keys, lists, aggs);
    let reads = Seq::new(
        aggs.len(),
        |k: int| value_of(t, cols, call_in(of.gives@[owner[k]].value)),
    );
    let onlys = Seq::new(aggs.len(), |k: int| only_of(t, cols, of.gives@[owner[k]]));
    assert forall|q: means::Plan, w: World, at: Scope|
        says_plan(r, q) && is_read(h, w) implies #[trigger] gives_so(
        q,
        h,
        w,
        at,
        after,
        false,
        then(may, stats_step(t, of)),
    ) by {
        lemma_dressed_plan(r, mapped, q);
        assert(is_node(
            mapped,
            "map"@,
            seq![("input"@, node), ("set"@, each_pair(set)), ("keep"@, each(names))],
        )) by {
            reveal(wide_map);
        }
        lemma_map_reads(mapped, node, set, names, q);
        let p = *q->Map_input;
        lemma_dressed_plan(node, grouped, p);
        lemma_node_reads(grouped, input, keys, lists, aggs, p);
        let under = at.part(0);
        let below = *p->Group_input;
        assert(gives_so(below, h, w, under.part(0), cols, series, with_ok(may, t, cols, of)));
        let rows = table(w, below, under.part(0))->Ok_0;
        let first = Flow { cols, rows, series };
        assert(with_ok(may, t, cols, of)(first));
        assert(rows_ok(t, cols, of, rows));
        lemma_is_keys(before, of, keys, lists, aggs, grouped, input, h, w, p, under, rows);
        let made = p->Group_aggs;
        lemma_wide_reads(l, of, aggs, terms, place, owner, made, reads, onlys, h, w, under, rows);
        assert(t.env == w.env) by {
            reveal(is_read);
        }
        assert(names_apart(aggs) && place.len() == terms.len()) by {
            reveal(wide_so);
        }
        lemma_names_read(aggs, made);
        assert(is_wide_node(t, cols, of, rows, w, p, under, place, reads, onlys));
        lemma_is_map(
            l,
            of,
            keys,
            aggs,
            outputs,
            set,
            names,
            mapped,
            node,
            place,
            owner,
            t,
            w.env,
            q,
            made,
            rows,
        );
        lemma_wide_table(t, cols, of, rows, w, q, at, series, place, reads, onlys);
        let out = table(w, q, at)->Ok_0;
        let last = Flow { cols: after, rows: out, series: false };
        assert(may(first) && stats_step(t, of)(first, last));
        assert(then(may, stats_step(t, of))(last));
    }
}

/// The `map` gives each field the column of its aggregate.
#[verifier::spinoff_prover]
proof fn lemma_is_map(
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    set: Seq<(String, Term)>,
    names: Seq<String>,
    mapped: Written,
    node: Written,
    place: Seq<int>,
    owner: Seq<int>,
    t: Told,
    e: Env,
    q: means::Plan,
    made: Seq<means::Aggregate>,
    rows: Table,
)
    requires
        t.env == e,
        l.aggs matches Some(a) && a.is_grouped == (of.by@.len() > 0),
        stats_ready(t, cols_of(l.aggs->Some_0.env), of),
        estimates_ok(t, cols_of(l.aggs->Some_0.env), of, rows),
        wide_so(l, aggs, terms_of(outputs), of.gives@, place, owner),
        outputs.len() == of.gives@.len(),
        forall|i: int|
            0 <= i < of.gives@.len() ==> #[trigger] title(t, of.gives@[i]) == Some(outputs[i].0@),
        wide_map(mapped, node, set, names, keys, outputs),
        says_plan(mapped, q),
        made.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> name_in(aggs[k].formal()) == Some((#[trigger] made[k]).name),
        q matches means::Plan::Map { input: p, .. } && p->Group_names.len() == keys.len() && forall|
            k: int,
        |
            0 <= k < keys.len() ==> #[trigger] p->Group_names[k] == keys[k].0@,
    ensures
        is_wide_map(t, of, e, q, (*q->Map_input)->Group_names, made, place),
{
    hide(written_call);
    hide(stats_ready);
    lemma_map_reads(mapped, node, set, names, q);
    let keep = q->Map_keep->Some_0;
    let sets = q->Map_set;
    let read = (*q->Map_input)->Group_names;
    assert(keep.names =~= read) by {
        assert forall|k: int| 0 <= k < read.len() implies #[trigger] keep.names[k] == read[k] by {
            assert(names[k]@ == keys[k].0@);
        }
    }
    let cols = cols_of(l.aggs->Some_0.env);
    assert forall|i: int| 0 <= i < sets.len() implies (#[trigger] sets[i]).0 == doubled(
        title(t, of.gives@[i])->Some_0,
    ) && takes_column(e, sets[i].1, call_in(of.gives@[i].value), made[place[i]].name) by {
        assert(set[i].0@ == doubled(outputs[i].0@));
        assert(title(t, of.gives@[i]) == Some(outputs[i].0@));
        let f = of.gives@[i];
        let n = place[i];
        assert(terms_of(outputs)[i] == outputs[i].1.term.formal());
        assert(at_place(l, aggs[n].formal(), terms_of(outputs)[i], f));
        let c = call_in(f.value);
        let name = choose|name: Text| #[trigger]
            field_made(l, aggs[n].formal(), name, f) && takes_name(
                terms_of(outputs)[i],
                c,
                name,
                open_id(*l.aggs->Some_0, c),
            );
        assert(made[n].name == name) by {
            reveal(written_call);
        }
        assert(says_term(terms_of(outputs)[i], sets[i].1));
        if !flags(c) && sets[i].1 is Open {
            assert(is_open(*l.aggs->Some_0, c));
            assert(orders_ok(t, cols, of));
            assert(!second(e, order_name(cols, c.args@[0])));
        }
    }
}

/// From the parts of such a `STATS` to what its plan gives.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_wide_whole(
    start: Lower<'_>,
    beside: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    aggs: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    input: Written,
    eased: Written,
    r: Written,
    mid: Seq<(Text, Written)>,
    last: Seq<(Text, Written)>,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        keys_made(start, of, keys, lists),
        beside.aggs matches Some(a) && a.env == start.env && a.is_grouped == (of.by@.len() > 0),
        beside.text@ == start.text@,
        made_wide(beside, aggs, terms_of(outputs), of.gives@),
        outputs.len() == of.gives@.len(),
        forall|i: int|
            0 <= i < of.gives@.len() ==> #[trigger] title(h.t, of.gives@[i]) == Some(outputs[i].0@),
        h.t.text == start.text@,
        h.named == start.s.named(),
        start.s.named().is_prefix_of(mid),
        eased == input && last == mid || exists|name: Text|
            last == mid.push((name, input)) && #[trigger] refers(eased, name),
        wide_node(r, eased, keys, lists, aggs, outputs),
        gives(input, h, cols_of(start.env), series, may),
        stats_ready(h.t, cols_of(start.env), of),
        covers_stats(input, h, cols_of(start.env), of),
    ensures
        gives(
            r,
            How { t: h.t, named: last },
            stats_cols(h.t, cols_of(start.env), of),
            false,
            then(may, stats_step(h.t, of)),
        ),
{
    hide(keys_made);
    hide(wide_node);
    hide(stats_ready);
    hide(stats_cols);
    let cols = cols_of(start.env);
    let ok = with_ok(may, h.t, cols, of);
    lemma_gives_ok(input, h, cols, series, may, of);
    let h1 = How { t: h.t, named: mid };
    let h2 = How { t: h.t, named: last };
    lemma_gives_more(input, h, h1, cols, series, ok);
    if !(eased == input && last == mid) {
        let name = choose|name: Text|
            last == mid.push((name, input)) && #[trigger] refers(eased, name);
        lemma_gives_named(input, eased, name, h1, cols, series, ok);
    }
    lemma_wide_gives(start, beside, of, keys, lists, aggs, outputs, r, eased, h2, series, may);
}

} // verus!
