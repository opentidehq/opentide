//! The `window` that a picking aggregate with others beside it is lowered to gives the rows in,
//! group by group, each with what the others may say of its group (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #6100
use crate::kql::grouped::what_asks;
use crate::kql::grouped::{lemma_asked_may_say, lemma_calls_asked, lemma_said_asked, saids_of};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Scope, Stop, Table as Tuples, Tuple};
use opentide_semantics::form::{self, readers};
use opentide_semantics::json as formal;
use opentide_semantics::keys::Group;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Value, one, over};
use opentide_semantics::words::{ListKey, MissingKey};
use vstd::prelude::*;

use super::super::super::Kql;
use super::super::super::extended::item_value;
use super::super::super::extended::values_in;
use super::super::super::frame::{had_room, walks_terms};
use super::super::super::grouped::all_suit;
use super::super::super::grouped::{
    Made, aggregate_name, are_aggs, covers_call, covers_calls, covers_read, finish_of, fits_type,
    has_its_own, has_values, is_agg, is_read, is_ready, is_whole, keys_one, lemma_agg_read,
    lemma_calls_mean, lemma_covered_said, lemma_keys_mean, lemma_members, lemma_said_of,
    lemma_test_tells, lemma_value_given, made_ty, may_say, means_call, members_of, read_of,
    read_type, reads_ty, reads_what, reads_where, said, same_table, walks_calls,
};
use super::super::super::grouped::{gives_read, item_type};
use super::super::super::meaning::tables::grouped::{aggregates_of, keys_of, rows_at};
use super::super::super::meaning::tables::on_row;
use super::super::super::meaning::tables::rows::reads_freely;
use super::super::super::meaning::{Asked, Tabled};
use super::super::super::staged::{
    all_fit, at_work, bare, bare_rows, fits_row, gives, gives_so, reads_table, runs, sees,
};
use super::super::super::tabular::picked::per_of;
use super::super::super::tree::{Item, Stage};
use super::super::super::types::{Table, Type};
use super::super::told::{
    ends, lemma_end_given, lemma_ends_said, lemma_groups_cells, lemma_row_key, lemma_rows_cells,
    picked_good, picked_keys,
};
use super::super::{few_of, groups_rows, picked_by, picks_from, shown_of};
use super::ended::{ended_said, is_raw_row, is_raw_said, is_raw_windowed, is_ready_of};
use super::kept::{added, is_said_beside, lemma_beside_typed, rows_covered};
use super::*;
use crate::form::{Frame, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_set, lemma_window_says, says_aggregate, says_frame, says_order,
};
use crate::made::{each as listed_as, says_plan, says_term};
use crate::told::groups::{counted, is_given, is_grouped, keys_by, read_given};
use crate::told::partitioned::{
    is_beside, is_beside_of_each, is_beside_of_group, lemma_beside_rows, reads_frame,
};
use crate::told::plans::lemma_node;
use crate::told::rows::within;

verus! {

/// What the `window` asks of a row.
spec fn window_good(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>) -> spec_fn(
    Record,
) -> bool {
    let pick = the_pick(aggs);
    |row: Record|
        picked_good(q, t, ends(keys, pick), picked_by(keys, pick), shown_of(pick))(row)
            && covers_calls(
            on_row(q, t, row),
            on_row(q, t, Seq::empty()),
            values_in(others_of(aggs)),
        )
}

/// The node of the `window`, read: the same as `lemma_beside_node`, with its order written as
/// an empty list.
#[verifier::spinoff_prover]
proof fn lemma_window_node(
    j: formal::Json,
    input: formal::Json,
    per: Seq<Term>,
    aggs: Seq<formal::Json>,
    p: means_as::Plan,
)
    requires
        is_window_of(j, input, per, aggs),
        says_plan(j, p),
    ensures
        p matches means_as::Plan::Window {
            input: q,
            partition,
            order: by,
            frame,
            before,
            after,
            aggs: of,
        } && {
            &&& says_plan(input, *q)
            &&& partition.terms.len() == per.len()
            &&& forall|k: int|
                0 <= k < per.len() ==> says_term(per[k].formal(), #[trigger] partition.terms[k])
            &&& partition.missing == Some(means_as::Choice::Set(MissingKey::Same))
            &&& partition.list == means_as::Choice::Set(ListKey::Whole)
            &&& by == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty())
            &&& frame is All
            &&& before is None
            &&& after is None
            &&& of.len() == aggs.len()
            &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("partition");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("order");
    reveal_strlit("frame");
    reveal_strlit("aggs");
    reveal_strlit("reset");
    reveal_strlit("window");
    reveal_strlit("all");
    let empty = formal::Json::List(Seq::empty());
    let members = seq![
        ("input"@, input),
        ("partition"@, listed_as(per)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, empty),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(aggs)),
    ];
    lemma_node(j, "window"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "partition"@ && members[2].0
        == "missing_key"@ && members[3].0 == "order"@ && members[4].0 == "frame"@ && members[5].0
        == "aggs"@);
    assert(get(j, "reset"@) is None);
    assert(get(j, "list_key"@) is None);
    lemma_window_says(j, p);
    if let means_as::Plan::Window { partition, order: by, frame, aggs: of, .. } = p {
        lemma_set::<MissingKey>(MissingKey::Same, partition.missing->0);
        assert(by == means_as::Choice::Set(Seq::<means_as::OrderKey>::empty())) by {
            reveal(says_order);
            reveal(form::order);
            assert(by->Set_0 =~= Seq::<means_as::OrderKey>::empty());
        }
        assert(frame is All) by {
            reveal(says_frame);
            let deep = choose|deep: nat| #[trigger]
                form::frame(readers(deep), Frame::All.formal()) == Some(frame);
            reveal(form::frame);
        }
        assert forall|k: int| 0 <= k < per.len() implies says_term(
            per[k].formal(),
            #[trigger] partition.terms[k],
        ) by {
            assert(listed_as(per)->List_0[k] == per[k].formal());
        }
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            aggs[k],
            #[trigger] of[k],
        ) by {}
    }
}

/// Each row that the input gives is one that the `window` asks nothing strange of.
proof fn lemma_window_covered(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, rows: Tuples)
    requires
        covers_beside(q, t, keys, aggs),
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> window_good(q, t, keys, aggs)(#[trigger] rows[i].row),
{
    let all = bare_rows(rows);
    assert forall|i: int| 0 <= i < rows.len() implies window_good(q, t, keys, aggs)(
        #[trigger] rows[i].row,
    ) by {
        assert(all[i] == rows[i].row);
        assert(beside_covers(q, t, keys, aggs, all[i]));
        assert(fits_row(q, t, all[i]));
    }
}

/// What the module's aggregates read of a row, and which rows.
proof fn lemma_window_reads(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    made: Seq<(Term, Type)>,
    calls: Seq<Made>,
    said_as: Seq<formal::Json>,
    w: World,
    own: Seq<means_as::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
)
    requires
        covers_beside(q, t, keys, aggs),
        walks_terms(k0, row0, mid, row1, values_in(ends(keys, the_pick(aggs))), made),
        walks_calls(mid, rowb, after, row2, saids_of(values_in(others_of(aggs))), calls),
        reads_table(k0, row0, q, t),
        same_table(row0, rowb),
        had_room(k0, after),
        had_room(k0, mid),
        made.len() == ends(keys, the_pick(aggs)).len(),
        are_aggs(said_as, other_names(aggs), saids_of(values_in(others_of(aggs))), calls),
        sees(q, w),
        crate::kql::frame::plans_said(after.s.named(), w),
        bare(at),
        own.len() == said_as.len(),
        forall|k: int| 0 <= k < said_as.len() ==> says_aggregate(said_as[k], #[trigger] own[k]),
        read == Seq::new(
            own.len(),
            |k: int| reads_what(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
        whole == Seq::new(
            own.len(),
            |k: int| reads_where(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
    ensures
        read_given(w, own, at, read, whole, window_good(q, t, keys, aggs)),
        forall|k: int| 0 <= k < own.len() ==> reads_frame(#[trigger] own[k]),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == other_names(aggs)[k] && is_read(
                own[k],
                what_asks(item_value(others_of(aggs)[k])),
                calls[k],
            ) && is_whole(calls[k], what_asks(item_value(others_of(aggs)[k]))),
{
    let others = others_of(aggs);
    let names = other_names(aggs);
    let good = window_good(q, t, keys, aggs);
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_window_mid(k0, row0, mid, row1, rowb, after, q, t, keys, aggs, made, w);
    assert forall|k: int| 0 <= k < own.len() implies (#[trigger] own[k]).name == names[k]
        && is_read(own[k], what_asks(item_value(others[k])), calls[k]) && is_whole(
        calls[k],
        what_asks(item_value(others[k])),
    ) && crate::told::groups::is_bare(own[k]) && reads_frame(own[k]) && (own[k].condition is None
        <==> whole[k] is None) && (own[k].of is None <==> read[k] is None) && (own[k].of is None
        ==> own[k].agg is Count) by {
        assert(says_aggregate(said_as[k], own[k]));
        assert(values_in(others)[k] == item_value(others[k]));
        assert(is_whole(calls[k], what_asks(values_in(others)[k])));
        assert(is_agg(said_as[k], names[k], what_asks(values_in(others)[k]), calls[k]));
        assert(aggregate_name(others[k]) is Some);
        lemma_covered_said(others[k]);
        lemma_said_asked(item_value(others[k]));
        lemma_agg_read(said_as[k], names[k], what_asks(item_value(others[k])), calls[k], own[k]);
    }
    assert forall|here: Scope, k: int|
        #![trigger within(here, at), own[k]]
        within(here, at) && good(here.row) && 0 <= k < own.len() implies (
    own[k].condition matches Some(c) ==> crate::told::tells(
        w,
        c,
        here,
        (whole[k]->Some_0)(here.row),
    )) && (own[k].of matches Some(x) ==> crate::told::gives(
        w,
        x,
        here,
        (read[k]->Some_0)(here.row),
    )) by {
        let e = item_value(others[k]);
        assert(is_read(own[k], what_asks(e), calls[k]));
        lemma_calls_asked(on_row(q, t, here.row), on_row(q, t, Seq::empty()), values_in(others));
        lemma_calls_mean(
            mid,
            rowb,
            after,
            row2,
            saids_of(values_in(others)),
            calls,
            q,
            t,
            here.row,
            w,
            here,
        );
        assert(values_in(others)[k] == e);
        assert(covers_call(
            on_row(q, t, here.row),
            on_row(q, t, Seq::empty()),
            values_in(others)[k],
        ));
        assert(means_call(
            calls[k],
            on_row(q, t, here.row),
            w,
            here,
            what_asks(values_in(others)[k]),
        ));
        if let Some(c) = own[k].condition {
            lemma_test_tells(q, t, what_asks(e), calls[k], w, here, c);
        }
        if let Some(x) = own[k].of {
            lemma_value_given(q, t, what_asks(e), calls[k], w, here, x);
        }
    }
}

/// Each row has its own test and value for each of the others.
proof fn lemma_window_own(
    mid: Kql,
    rowb: Row,
    after: Kql,
    row2: Row,
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    calls: Seq<Made>,
    w: World,
    own: Seq<means_as::Aggregate>,
    at: Scope,
    rows: Tuples,
    n: int,
)
    requires
        walks_calls(mid, rowb, after, row2, saids_of(values_in(others_of(aggs))), calls),
        reads_table(mid, rowb, q, t),
        had_room(mid, after),
        sees(q, w),
        crate::kql::frame::plans_said(after.s.named(), w),
        bare(at),
        0 <= n < others_of(aggs).len(),
        calls.len() == others_of(aggs).len(),
        own.len() == others_of(aggs).len(),
        is_read(own[n], what_asks(item_value(others_of(aggs)[n])), calls[n]),
        is_whole(calls[n], what_asks(item_value(others_of(aggs)[n]))),
        forall|i: int|
            0 <= i < rows.len() ==> window_good(q, t, keys, aggs)(#[trigger] rows[i].row),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(
                q,
                t,
                what_asks(item_value(others_of(aggs)[n])),
                (#[trigger] rows[i]).row,
            ),
{
    let others = others_of(aggs);
    let e = item_value(others[n]);
    assert forall|i: int| 0 <= i < rows.len() implies has_its_own(
        q,
        t,
        what_asks(e),
        (#[trigger] rows[i]).row,
    ) by {
        let here = at.on(i as nat, rows[i].row);
        assert(window_good(q, t, keys, aggs)(rows[i].row));
        lemma_calls_asked(on_row(q, t, here.row), on_row(q, t, Seq::empty()), values_in(others));
        lemma_calls_mean(
            mid,
            rowb,
            after,
            row2,
            saids_of(values_in(others)),
            calls,
            q,
            t,
            here.row,
            w,
            here,
        );
        assert(values_in(others)[n] == e);
        assert(covers_call(
            on_row(q, t, here.row),
            on_row(q, t, Seq::empty()),
            values_in(others)[n],
        ));
        assert(means_call(
            calls[n],
            on_row(q, t, here.row),
            w,
            here,
            what_asks(values_in(others)[n]),
        ));
        if let Some(c) = own[n].condition {
            lemma_test_tells(q, t, what_asks(e), calls[n], w, here, c);
        }
        if let Some(x) = own[n].of {
            lemma_value_given(q, t, what_asks(e), calls[n], w, here, x);
        }
    }
}

/// An other aggregate is given values of a type that suits it.
proof fn lemma_window_suited(q: Asked, t: Tabled, keys: Seq<Item>, aggs: Seq<Item>, n: int)
    requires
        covers_beside(q, t, keys, aggs),
        0 <= n < others_of(aggs).len(),
    ensures
        aggregate_name(others_of(aggs)[n]) is Some,
        item_type(on_row(q, t, Seq::empty()), others_of(aggs)[n]) == Type::Str ==> reads_ty(
            q,
            t,
            what_asks(item_value(others_of(aggs)[n])),
        ) == Type::Str && gives_read(what_asks(item_value(others_of(aggs)[n])).which),
        fits_type(
            what_asks(item_value(others_of(aggs)[n])).which,
            read_type(on_row(q, t, Seq::empty()), what_asks(item_value(others_of(aggs)[n]))),
        ),
{
    let others = others_of(aggs);
    let shape = on_row(q, t, Seq::empty());
    let e = item_value(others[n]);
    super::told::lemma_beside_seen(q, t, keys, aggs);
    let row = choose|row: Record|
        {
            &&& fits_row(q, t, row)
            &&& #[trigger] covers_calls(on_row(q, t, row), shape, values_in(others))
            &&& crate::kql::grouped::covers_keys(
                on_row(q, t, row),
                shape,
                ends(keys, the_pick(aggs)),
            )
        };
    assert(values_in(others)[n] == e);
    assert(covers_call(on_row(q, t, row), shape, values_in(others)[n]));
    assert(aggregate_name(others[n]) is Some);
    lemma_covered_said(others[n]);
    if let Some(x) = read_of(e) {
        assert(covers_read(on_row(q, t, row), shape, what_asks(e).which, x));
    }
}

/// What an other aggregate gives of a group is what KQL may say of it.
proof fn lemma_window_one(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    a: means_as::Aggregate,
    made: Made,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
    n: int,
)
    requires
        covers_beside(q, t, keys, aggs),
        sees(q, w),
        0 <= n < others_of(aggs).len(),
        is_read(a, what_asks(item_value(others_of(aggs)[n])), made),
        made_ty(made) == reads_ty(q, t, what_asks(item_value(others_of(aggs)[n]))),
        is_whole(made, what_asks(item_value(others_of(aggs)[n]))),
        members.len() > 0,
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(
                q,
                t,
                what_asks(item_value(others_of(aggs)[n])),
                (#[trigger] rows[i]).row,
            ),
        is_given(
            w.env,
            a,
            rows,
            counted(rows, members, reads_where(q, t, what_asks(item_value(others_of(aggs)[n])))),
            reads_what(q, t, what_asks(item_value(others_of(aggs)[n]))),
            v,
        ),
    ensures
        may_say(
            q,
            t,
            others_of(aggs)[n],
            rows_at(bare_rows(rows), members),
            finish_of(q, t, what_asks(item_value(others_of(aggs)[n])), v),
        ),
        item_type(on_row(q, t, Seq::empty()), others_of(aggs)[n]) == Type::Str ==> !(one(
            finish_of(q, t, what_asks(item_value(others_of(aggs)[n])), v),
        ) is Missing),
        is_ready(
            what_asks(item_value(others_of(aggs)[n])).which,
            reads_ty(q, t, what_asks(item_value(others_of(aggs)[n]))),
            v,
        ),
{
    let others = others_of(aggs);
    let it = others[n];
    lemma_window_suited(q, t, keys, aggs, n);
    assert(has_values(on_row(q, t, Seq::empty()), keys, what_asks(item_value(others[n]))));
    assert(read_of(item_value(others[n])) is Some ==> reads_freely(t));
    assert(w.env == q.env);
    assert(picks_beside(keys, aggs));
    lemma_covered_said(it);
    lemma_said_asked(item_value(it));
    lemma_said_of(q, t, what_asks(item_value(it)), a, made, rows, members, v);
    lemma_asked_may_say(
        q,
        t,
        it,
        rows_at(bare_rows(rows), members),
        finish_of(q, t, what_asks(item_value(it)), v),
    );
}

/// A row that the `window` gives is the row in with what is said of its group.
#[verifier::spinoff_prover]
proof fn lemma_window_row(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    own: Seq<means_as::Aggregate>,
    calls: Seq<Made>,
    rows: Tuples,
    groups: Seq<Group>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    i: int,
    one_out: Tuple,
)
    requires
        covers_beside(q, t, keys, aggs),
        sees(q, w),
        own.len() == others_of(aggs).len(),
        calls.len() == others_of(aggs).len(),
        read == Seq::new(
            own.len(),
            |k: int| reads_what(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
        whole == Seq::new(
            own.len(),
            |k: int| reads_where(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == other_names(aggs)[k] && is_read(
                own[k],
                what_asks(item_value(others_of(aggs)[k])),
                calls[k],
            ) && is_whole(calls[k], what_asks(item_value(others_of(aggs)[k]))),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                what_asks(item_value(others_of(aggs)[k])),
            ),
        forall|n: int, j: int|
            0 <= n < others_of(aggs).len() && 0 <= j < rows.len() ==> has_its_own(
                q,
                t,
                what_asks(item_value(#[trigger] others_of(aggs)[n])),
                (#[trigger] rows[j]).row,
            ),
        forall|g: int, m: int|
            0 <= g < groups.len() && 0 <= m < groups[g].rows.len() ==> 0
                <= #[trigger] groups[g].rows[m] < rows.len(),
        0 <= i < rows.len(),
        is_beside_of_group(w.env, rows, own, read, whole, groups, i, one_out),
    ensures
        is_raw_row(q, t, aggs, bare_rows(rows), members_of(groups), i, one_out.row),
{
    let others = others_of(aggs);
    let g = choose|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            w.env,
            rows,
            own,
            read,
            whole,
            groups[g].rows,
            i,
            one_out,
        );
    let of = groups[g].rows;
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == own.len() && (forall|k: int|
            0 <= k < own.len() ==> is_given(
                w.env,
                own[k],
                rows,
                counted(rows, of, whole[k]),
                read[k],
                #[trigger] said[k],
            )) && one_out == (Tuple {
            row: over(rows[i].row, Seq::new(own.len(), |k: int| (own[k].name, said[k]))),
            ..rows[i]
        });
    let all = bare_rows(rows);
    let members = members_of(groups);
    assert(members[g] == of);
    let at_i = of.index_of(i);
    assert(0 <= at_i < of.len());
    let done = ended_said(q, t, aggs, said);
    assert forall|j: int| #![trigger said[j]] 0 <= j < others.len() implies may_say(
        q,
        t,
        others[j],
        rows_at(all, members[g]),
        done[j],
    ) && (item_type(on_row(q, t, Seq::empty()), others[j]) == Type::Str ==> !(one(
        done[j],
    ) is Missing)) && is_ready_of(q, t, aggs, j, said[j]) by {
        assert(own[j].name == other_names(aggs)[j]);
        assert(made_ty(calls[j]) == reads_ty(q, t, what_asks(item_value(others[j]))));
        assert forall|m: int| 0 <= m < of.len() implies 0 <= #[trigger] of[m] < rows.len() by {
            assert(0 <= groups[g].rows[m] < rows.len());
        }
        assert forall|x: int| 0 <= x < rows.len() implies has_its_own(
            q,
            t,
            what_asks(item_value(others[j])),
            (#[trigger] rows[x]).row,
        ) by {}
        lemma_window_one(q, t, keys, aggs, w, own[j], calls[j], rows, of, said[j], j);
    }
    assert(Seq::new(own.len(), |k: int| (own[k].name, said[k])) =~= added(aggs, said));
    assert(all[i] == rows[i].row);
    assert(is_said_beside(q, t, aggs, rows_at(all, members[g]), done));
    assert(is_raw_said(q, t, aggs, rows_at(all, members[g]), said));
}

/// The groups of the `window` are those of the rows' keys.
proof fn lemma_window_groups(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    by_k: means_as::Keyed,
    rows: Tuples,
    groups: Seq<Group>,
)
    requires
        covers_beside(q, t, keys, aggs),
        forall|i: int|
            0 <= i < rows.len() ==> window_good(q, t, keys, aggs)(#[trigger] rows[i].row),
        by_k.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        by_k.list == means_as::Choice::Set(ListKey::Whole),
        is_grouped(
            rows,
            keys_by(
                w.env,
                by_k,
                picked_keys(q, t, ends(keys, the_pick(aggs)), shown_of(the_pick(aggs)).ordered),
            ),
            groups,
        ),
    ensures
        groups_rows(
            t,
            bare_rows(rows),
            few_of(picked_by(keys, the_pick(aggs)), shown_of(the_pick(aggs))),
            members_of(groups),
        ),
        forall|g: int| 0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.len() > 0,
        forall|g: int, m: int|
            0 <= g < groups.len() && 0 <= m < groups[g].rows.len() ==> 0
                <= #[trigger] groups[g].rows[m] < rows.len(),
{
    let pick = the_pick(aggs);
    let (e, by, shown) = (ends(keys, pick), picked_by(keys, pick), shown_of(pick));
    super::told::lemma_beside_seen(q, t, keys, aggs);
    assert(picks_from(t, by, shown));
    assert forall|i: int| 0 <= i < rows.len() implies picked_good(q, t, e, by, shown)(
        #[trigger] rows[i].row,
    ) by {
        assert(window_good(q, t, keys, aggs)(rows[i].row));
    }
    lemma_rows_cells(q, t, keys, pick, rows);
    let kf = picked_keys(q, t, e, shown.ordered);
    let keyed = rows.map_values(|one: Tuple| kf(one.row));
    let of = keys_by(w.env, by_k, kf);
    assert forall|i: int| 0 <= i < rows.len() implies of((#[trigger] rows[i]).row) == seq![
        keyed[i],
    ] by {
        lemma_row_key(q, t, keys, pick, w, by_k, rows[i].row);
    }
    assert(keys_one(of, rows, keyed));
    lemma_groups_cells(t, rows, of, keyed, few_of(by, shown), groups);
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).rows.len() > 0 by {
        lemma_members(of, rows, keyed, groups, g);
    }
    assert forall|g: int, m: int| 0 <= g < groups.len() && 0 <= m < groups[g].rows.len() implies 0
        <= #[trigger] groups[g].rows[m] < rows.len() by {
        lemma_members(of, rows, keyed, groups, g);
        assert(groups[g].rows.contains(groups[g].rows[m]));
    }
}

/// What the `window` gives of rows that it asks nothing strange of is what is said of them.
#[verifier::spinoff_prover]
proof fn lemma_window_given(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    w: World,
    mid: Kql,
    rowb: Row,
    after: Kql,
    row2: Row,
    calls: Seq<Made>,
    partition: means_as::Keyed,
    own: Seq<means_as::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    whole: Seq<Option<spec_fn(Record) -> bool>>,
    at: Scope,
    rows: Tuples,
    groups: Seq<Group>,
    which: Seq<int>,
    out: Tuples,
)
    requires
        covers_beside(q, t, keys, aggs),
        walks_calls(mid, rowb, after, row2, saids_of(values_in(others_of(aggs))), calls),
        reads_table(mid, rowb, q, t),
        had_room(mid, after),
        sees(q, w),
        crate::kql::frame::plans_said(after.s.named(), w),
        bare(at),
        calls.len() == others_of(aggs).len(),
        own.len() == others_of(aggs).len(),
        read == Seq::new(
            own.len(),
            |k: int| reads_what(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
        whole == Seq::new(
            own.len(),
            |k: int| reads_where(q, t, what_asks(item_value(others_of(aggs)[k]))),
        ),
        forall|k: int|
            0 <= k < own.len() ==> (#[trigger] own[k]).name == other_names(aggs)[k] && is_read(
                own[k],
                what_asks(item_value(others_of(aggs)[k])),
                calls[k],
            ) && is_whole(calls[k], what_asks(item_value(others_of(aggs)[k]))),
        forall|k: int|
            0 <= k < calls.len() ==> made_ty(#[trigger] calls[k]) == reads_ty(
                q,
                t,
                what_asks(item_value(others_of(aggs)[k])),
            ),
        partition.missing == Some(means_as::Choice::Set(MissingKey::Same)),
        partition.list == means_as::Choice::Set(ListKey::Whole),
        forall|i: int|
            0 <= i < rows.len() ==> window_good(q, t, keys, aggs)(#[trigger] rows[i].row),
        is_beside_of_each(
            w.env,
            rows,
            keys_by(
                w.env,
                partition,
                picked_keys(q, t, ends(keys, the_pick(aggs)), shown_of(the_pick(aggs)).ordered),
            ),
            own,
            read,
            whole,
            groups,
            which,
            out,
        ),
    ensures
        is_raw_windowed(
            q,
            t,
            keys,
            aggs,
            bare_rows(rows),
            members_of(groups),
            which,
            bare_rows(out),
        ),
        forall|i: int|
            0 <= i < rows.len() ==> picked_good(
                q,
                t,
                ends(keys, the_pick(aggs)),
                picked_by(keys, the_pick(aggs)),
                shown_of(the_pick(aggs)),
            )(#[trigger] bare_rows(rows)[i]),
{
    let others = others_of(aggs);
    let all = bare_rows(rows);
    let members = members_of(groups);
    lemma_window_groups(q, t, keys, aggs, w, partition, rows, groups);
    assert forall|n: int, j: int| 0 <= n < others.len() && 0 <= j < rows.len() implies has_its_own(
        q,
        t,
        what_asks(item_value(#[trigger] others[n])),
        (#[trigger] rows[j]).row,
    ) by {
        assert(own[n].name == other_names(aggs)[n]);
        lemma_window_own(mid, rowb, after, row2, q, t, keys, aggs, calls, w, own, at, rows, n);
    }
    assert forall|c: int|
        #![trigger which[c]]
        #![trigger bare_rows(out)[c]]
        0 <= c < bare_rows(out).len() implies 0 <= which[c] < all.len() && is_raw_row(
        q,
        t,
        aggs,
        all,
        members,
        which[c],
        bare_rows(out)[c],
    ) by {
        assert(bare_rows(out)[c] == out[c].row);
        lemma_window_row(
            q,
            t,
            keys,
            aggs,
            w,
            own,
            calls,
            rows,
            groups,
            read,
            whole,
            which[c],
            out[c],
        );
    }
    assert forall|i: int| 0 <= i < rows.len() implies picked_good(
        q,
        t,
        ends(keys, the_pick(aggs)),
        picked_by(keys, the_pick(aggs)),
        shown_of(the_pick(aggs)),
    )(#[trigger] all[i]) by {
        assert(all[i] == rows[i].row);
        assert(window_good(q, t, keys, aggs)(rows[i].row));
    }
}

/// The walk of the others reads the same table as that of the keys.
proof fn lemma_window_mid(
    k0: Kql,
    row0: Row,
    mid: Kql,
    row1: Row,
    rowb: Row,
    after: Kql,
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    made: Seq<(Term, Type)>,
    w: World,
)
    requires
        covers_beside(q, t, keys, aggs),
        walks_terms(k0, row0, mid, row1, values_in(ends(keys, the_pick(aggs))), made),
        reads_table(k0, row0, q, t),
        same_table(row0, rowb),
        had_room(k0, after),
        had_room(k0, mid),
        sees(q, w),
    ensures
        reads_table(mid, rowb, q, t),
        had_room(mid, after),
{
    let e = ends(keys, the_pick(aggs));
    super::told::lemma_beside_seen(q, t, keys, aggs);
    let row = choose|row: Record| #[trigger] super::told::is_seen(q, t, e, others_of(aggs), row);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    lemma_keys_mean(k0, row0, mid, row1, e, made, q, t, row, w, here);
    crate::kql::staged::lemma_reads_on(k0, mid, row0, rowb, q, t);
}

/// (W) The rows of the `window`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_beside_window(
    k: Kql,
    from: Table,
    after: Kql,
    s: Stage,
    walked: Walked,
    to: Table,
    q: Asked,
    t: Tabled,
    w: World,
    node: opentide_semantics::json::Json,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Summarize,
        covers_beside(q, t, keys_of(s), aggregates_of(s)),
        is_walked_beside(k, from, after, to, keys_of(s), aggregates_of(s), walked),
        at_work(k, from, q, t),
        all_suit(walked.calls, saids_of(values_in(others_of(aggregates_of(s))))),
        had_room(k, after),
        gives(from.plan.formal(), after.s.named(), q, t),
        is_window_of(
            node,
            from.plan.formal(),
            per_of(walked.made, shown_of(the_pick(aggregates_of(s)))),
            walked.aggs,
        ),
        says_plan(node, p),
        runs(q, w, after.s.named()),
        bare(at),
    ensures
        match table(w, p, at) {
            Err(stop) => (t.may)(Err(stop)),
            Ok(out) => exists|all: Seq<Record>, members: Seq<Seq<int>>, which: Seq<int>|
                #![trigger is_raw_windowed(q, t, keys_of(s), aggregates_of(s), all, members, which, bare_rows(out))]
                rows_covered(q, t, keys_of(s), aggregates_of(s), all) && is_raw_windowed(
                    q,
                    t,
                    keys_of(s),
                    aggregates_of(s),
                    all,
                    members,
                    which,
                    bare_rows(out),
                ),
        },
{
    let (keys, aggs) = (keys_of(s), aggregates_of(s));
    let pick = the_pick(aggs);
    let (e, shown) = (ends(keys, pick), shown_of(pick));
    let others = others_of(aggs);
    let per = per_of(walked.made, shown);
    let ordered = shown.ordered;
    super::told::lemma_beside_seen(q, t, keys, aggs);
    lemma_ends_said(keys, pick);
    assert(picked_values(keys, pick) == values_in(e));
    crate::kql::sourced::lemma_at_hand(k, q);
    assert(reads_table(k, walked.row0, q, t));
    assert(same_table(walked.row0, walked.rowb));
    assert(walked.made.len() == e.len());
    lemma_beside_typed(k, from, after, s, walked, to, q, t, w);
    lemma_window_mid(
        k,
        walked.row0,
        walked.mid,
        walked.row1,
        walked.rowb,
        after,
        q,
        t,
        keys,
        aggs,
        walked.made,
        w,
    );
    assert(from.copies.keeps_none() && from.order@.len() == 0);
    assert(are_aggs(walked.aggs, other_names(aggs), saids_of(values_in(others)), walked.calls));
    lemma_window_node(node, from.plan.formal(), per, walked.aggs, p);
    if let means_as::Plan::Window { input, partition, aggs: own, .. } = p {
        let values = picked_keys(q, t, e, ordered);
        let read = Seq::new(own.len(), |k: int| reads_what(q, t, what_asks(item_value(others[k]))));
        let whole = Seq::new(
            own.len(),
            |k: int| reads_where(q, t, what_asks(item_value(others[k]))),
        );
        let good = window_good(q, t, keys, aggs);
        lemma_window_reads(
            k,
            walked.row0,
            walked.mid,
            walked.row1,
            walked.rowb,
            after,
            walked.row2,
            q,
            t,
            keys,
            aggs,
            walked.made,
            walked.calls,
            walked.aggs,
            w,
            own,
            at,
            read,
            whole,
        );
        assert forall|here: Scope, n: int|
            within(here, at) && good(here.row) && 0 <= n
                < partition.terms.len() implies #[trigger] crate::told::gives(
            w,
            partition.terms[n],
            here,
            values(here.row)[n],
        ) by {
            assert(per[n] == walked.made[n].0);
            lemma_end_given(
                k,
                walked.row0,
                walked.mid,
                walked.row1,
                q,
                t,
                e,
                walked.made,
                w,
                here,
                partition.terms[n],
                n,
            );
        }
        assert forall|row: Record| (#[trigger] values(row)).len() == partition.terms.len() by {}
        assert(gives_so(q, t, w, *input, at.part(0))) by {
            reveal(gives);
        }
        let given = table(w, *input, at.part(0));
        if let Ok(rows) = given {
            lemma_window_covered(q, t, keys, aggs, rows);
        }
        lemma_beside_rows(w, p, at, values, read, whole, good);
        match given {
            Err(stop) => {},
            Ok(rows) => {
                let out = table(w, p, at)->Ok_0;
                let (groups, which) = choose|groups: Seq<Group>, which: Seq<int>| #[trigger]
                    is_beside_of_each(
                        w.env,
                        rows,
                        keys_by(w.env, partition, values),
                        own,
                        read,
                        whole,
                        groups,
                        which,
                        out,
                    );
                lemma_window_given(
                    q,
                    t,
                    keys,
                    aggs,
                    w,
                    walked.mid,
                    walked.rowb,
                    after,
                    walked.row2,
                    walked.calls,
                    partition,
                    own,
                    read,
                    whole,
                    at,
                    rows,
                    groups,
                    which,
                    out,
                );
                assert(rows_covered(q, t, keys, aggs, bare_rows(rows)));
                assert(is_raw_windowed(
                    q,
                    t,
                    keys,
                    aggs,
                    bare_rows(rows),
                    members_of(groups),
                    which,
                    bare_rows(out),
                ));
            },
        }
    }
}

} // verus!
