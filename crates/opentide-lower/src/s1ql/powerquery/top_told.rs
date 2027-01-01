//! What a `top` comes to once its groups have a score: the rows in the order of the score, the first
//! of them, and the place of each, which is what the meaning calls [`topped`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Does, Stage, Top, Window};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over, lemma_with};
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, holds as has_name, one, over, turned, value_at, with,
};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::agg_numbers_told::lemma_cell_one;
use super::flows::{
    Hunting, Knows, after_knows, carries, commands, flow_of, found_at, hunted, lemma_then, made_at,
    makes, orders, plain, rank_of, ways_of,
};
use super::grouped_told::{is_with, lemma_set_over, lemma_under, lemma_with_rows, set_rows};
use super::meaning::groups::{
    covered, every_group, is_key, is_partial, may_be_nan, nan_place, one_of_each, ranking,
    ranks_before, rows_of_ranking, score_rank, score_ways, scores, shown_key, together, top_is_box,
    top_names, top_row, topped,
};
use super::meaning::rows::{unusable, widened};
use super::meaning::{Flow, Hunted, a_table, cell, is_box, keys_of, seen};
use super::order_told::{firsts_as_they_are, takes_first, turned_so, values_set};
use super::scored_told::lemma_top_names;
use crate::form::{Agg, Aggregate, Frame, Order, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg_plain, lemma_aggregate_says, lemma_order, lemma_order_key,
    lemma_window_says, says_aggregate,
};
use crate::made::{dressed, each, lemma_dressed_plan, says_plan};
use crate::told::groups::lemma_order_has;
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::rows::{directions, is_sorted, lemma_stands_order, stands, within};
use crate::told::windows::{lemma_numbered_on, numbered};
use crate::told::{first_in, gives, worth};

verus! {

// ---- A table of groups with their scores
/// The row of a group: its keys, its score, and nothing else that a query can name.
pub open spec fn scored_row(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    row: Record,
) -> bool {
    &&& forall|b: int|
        0 <= b < of.by@.len() ==> value_at(row, (#[trigger] of.by@[b]).name@) == shown_key(
            s,
            found,
            wide,
            rep,
            of.by@[b],
        )
    &&& scores(s, of, found, wide, partial, rep, value_at(row, of.score.column@))
    &&& has_name(row, of.score.column@)
    &&& forall|name: Text|
        seen(name) && !is_key(of.by@, name) && name != of.score.column@ ==> #[trigger] value_at(
            row,
            name,
        ) is Missing
}

/// Whether a table has such a row for each of some groups of `wide`.
pub open spec fn has_scores(
    s: Hunted,
    windows: Seq<Window>,
    of: Top,
    found: Seq<Value>,
    before: Flow,
    wide: Flow,
    reps: Seq<int>,
    out: Tuples,
) -> bool {
    &&& widened(s, windows, found, before, wide)
    &&& one_of_each(s, of.by@, found, wide, reps)
    &&& !s.nolimit ==> reps.len() <= 100_000
    &&& s.nolimit || reps.len() < 100_000 ==> every_group(s, of.by@, found, wide, reps)
    &&& out.len() == reps.len()
    &&& forall|j: int|
        0 <= j < out.len() ==> scored_row(
            s,
            of,
            found,
            wide,
            is_partial(s, of.by@, found, wide, reps),
            reps[j],
            (#[trigger] out[j]).row,
        )
}

/// What a plan gives that has the groups of a `top`, each with its score.
pub open spec fn scored(of: Hunting, windows: Seq<Window>, top: Top, k0: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        exists|wide: Flow, reps: Seq<int>| #[trigger]
            has_scores(
                hunted(ground(w), of),
                windows,
                top,
                found,
                flow_of(hunted(ground(w), of), k0, rows),
                wide,
                reps,
                out,
            )
}

/// Whether a row has beside its score where that stands, if it may be `NaN`.
pub open spec fn is_marked(s: Hunted, top: Top, row: Record) -> bool {
    may_be_nan(top) ==> has_name(row, "$nan"@) && value_at(row, "$nan"@) == nan_place(
        s,
        one(value_at(row, top.score.column@)),
    )
}

/// The same table with that of each row.
pub open spec fn has_places(
    s: Hunted,
    windows: Seq<Window>,
    of: Top,
    found: Seq<Value>,
    before: Flow,
    wide: Flow,
    reps: Seq<int>,
    out: Tuples,
) -> bool {
    &&& has_scores(s, windows, of, found, before, wide, reps, out)
    &&& forall|j: int| 0 <= j < out.len() ==> is_marked(s, of, (#[trigger] out[j]).row)
}

/// What a plan gives that has it.
pub open spec fn placed(of: Hunting, windows: Seq<Window>, top: Top, k0: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        exists|wide: Flow, reps: Seq<int>| #[trigger]
            has_places(
                hunted(ground(w), of),
                windows,
                top,
                found,
                flow_of(hunted(ground(w), of), k0, rows),
                wide,
                reps,
                out,
            )
}

/// Whether a `map` sets that column, where the score may be `NaN`.
pub open spec fn sets_place(names: Names, of: Hunting, top: Top, set: Seq<(String, Term)>) -> bool {
    &&& set.len() == if may_be_nan(top) {
        1nat
    } else {
        0
    }
    &&& may_be_nan(top) ==> set[0].0@ == "$nan"@ && forall|w: World, here: Scope|
        carries(w, names) && plain(here) ==> #[trigger] worth(
            w,
            set[0].1,
            here,
            nan_place(hunted(ground(w), of), one(cell(here.row, top.score.column@))),
        )
}

/// A row with that column is the same to a query.
proof fn lemma_marked_row(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    set: Seq<(String, Term)>,
    row: Record,
    full: Record,
)
    requires
        !top_is_box(of),
        scored_row(s, of, found, wide, partial, rep, row),
        set.len() == if may_be_nan(of) {
            1nat
        } else {
            0
        },
        may_be_nan(of) ==> set[0].0@ == "$nan"@,
        full == over(
            row,
            values_set(
                set,
                Seq::new(set.len(), |i: int| nan_place(s, one(cell(row, of.score.column@)))),
            ),
        ),
    ensures
        scored_row(s, of, found, wide, partial, rep, full),
        is_marked(s, of, full),
{
    hide(scores);
    hide(shown_key);
    hide(nan_place);
    let column = of.score.column@;
    let values = Seq::new(set.len(), |i: int| nan_place(s, one(cell(row, column))));
    let added = values_set(set, values);
    lemma_top_names(of);
    reveal_strlit("$nan");
    reveal_strlit("$time");
    assert("$nan"@[1] == 'n' && "$time"@[1] == 't');
    assert("$nan"@ != column);
    assert forall|name: Text| name != "$nan"@ || !may_be_nan(of) implies #[trigger] value_at(
        full,
        name,
    ) == value_at(row, name) by {
        lemma_set_over(row, set, values, name);
    }
    lemma_over(row, added, column);
    assert(value_at(full, column) == value_at(row, column));
    assert forall|b: int| 0 <= b < of.by@.len() implies value_at(full, (#[trigger] of.by@[b]).name@)
        == value_at(row, of.by@[b].name@) by {
        assert(of.by@[b].name@ != "$nan"@);
    }
    assert(!seen("$nan"@));
    if may_be_nan(of) {
        lemma_set_over(row, set, values, "$nan"@);
        assert(set[0].0@ == "$nan"@);
        assert(value_at(full, "$nan"@) == values[0]);
        lemma_cell_one(row, column);
        assert(has_name(added, "$nan"@)) by {
            assert(added[0].0 == "$nan"@);
            lemma_listed(added, "$nan"@);
        }
        lemma_over(row, added, "$nan"@);
    }
}

/// The map that gives each row where its score stands.
#[verifier::spinoff_prover]
pub proof fn lemma_marked(
    to: formal::Json,
    scores_of: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    windows: Seq<Window>,
    top: Top,
    k0: Knows,
    set: Seq<(String, Term)>,
)
    requires
        makes(scores_of, from, names, terms, scored(of, windows, top, k0)),
        is_with(to, scores_of, set),
        sets_place(names, of, top, set),
        !top_is_box(top),
    ensures
        makes(to, from, names, terms, placed(of, windows, top, k0)),
{
    hide(scored_row);
    hide(top_is_box);
    hide(is_marked);
    hide(nan_place);
    hide(widened);
    hide(one_of_each);
    hide(every_group);
    reveal(makes);
    let so = scored(of, windows, top, k0);
    let does = placed(of, windows, top, k0);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        let s = hunted(ground(w), of);
        let (under, down) = lemma_under(to, scores_of, set, p, at);
        assert(made_at(w, under, down, from, found, so));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, under, down) matches Ok(out) && so(w, found, rows, out)));
        if gives_table(w, q, here) is Ok {
            let rows = gives_table(w, q, here)->Ok_0;
            let all = gives_table(w, under, down)->Ok_0;
            assert(so(w, found, rows, all));
            let before = flow_of(s, k0, rows);
            let (wide, reps) = choose|wide: Flow, reps: Seq<int>| #[trigger]
                has_scores(s, windows, top, found, before, wide, reps, all);
            let values = |row: Record|
                Seq::new(set.len(), |i: int| nan_place(s, one(cell(row, top.score.column@))));
            let good = |row: Record| true;
            assert forall|there: Scope, i: int|
                plain(there) && good(there.row) && 0 <= i < set.len() implies #[trigger] worth(
                w,
                set[i].1,
                there,
                values(there.row)[i],
            ) by {
                assert(i == 0);
            }
            assert forall|i: int| 0 <= i < all.len() implies good(#[trigger] all[i].row) by {}
            lemma_with_rows(w, to, scores_of, set, p, at, under, down, values, good, all);
            let out = set_rows(all, set, values);
            let partial = is_partial(s, top.by@, found, wide, reps);
            assert forall|j: int| 0 <= j < out.len() implies scored_row(
                s,
                top,
                found,
                wide,
                partial,
                reps[j],
                (#[trigger] out[j]).row,
            ) && is_marked(s, top, out[j].row) by {
                let row = all[j].row;
                assert(out[j].row == over(row, values_set(set, values(row))));
                assert(scored_row(s, top, found, wide, partial, reps[j], all[j].row));
                lemma_marked_row(s, top, found, wide, partial, reps[j], set, row, out[j].row);
            }
            assert(has_places(s, windows, top, found, before, wide, reps, out));
        }
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

// ---- The place of each row
/// Whether `out` is the rows of a table in an order that goes by what they stand by, each with its
/// place in it.
pub open spec fn ranks(s: Hunted, k: Knows, rows: Tuples, out: Tuples) -> bool {
    exists|turn: Seq<int>| #[trigger]
        turned_so(s, k, rows, turn) && out == Seq::new(
            rows.len(),
            |i: int| numbered(rows[turn[i]], "rank"@, i),
        )
}

/// The same of what a plan gives.
pub open spec fn ranked(of: Hunting, k: Knows) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        ranks(hunted(ground(w), of), k, rows, out)
}

/// The `window` that gives them.
#[verifier::spinoff_prover]
pub proof fn lemma_ranked(
    to: formal::Json,
    bare: formal::Json,
    mid: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    order: Order,
    rank: Aggregate,
)
    requires
        dressed(to, bare),
        is_node(
            bare,
            "window"@,
            seq![
                ("input"@, mid),
                ("partition"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, each(seq![rank])),
            ],
        ),
        rank.formal() == aggregate_json("rank"@, Agg::RowNumber),
        orders(order, names, of, k),
    ensures
        makes(to, mid, names, terms, ranked(of, k)),
{
    reveal(makes);
    let does = ranked(of, k);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(to, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, mid, found, does) by {
        reveal_strlit("node");
        reveal_strlit("window");
        reveal_strlit("input");
        reveal_strlit("partition");
        reveal_strlit("order");
        reveal_strlit("frame");
        reveal_strlit("aggs");
        reveal_strlit("reset");
        let s = hunted(ground(w), of);
        lemma_dressed_plan(to, bare, p);
        let aggs = seq![rank];
        let members = seq![
            ("input"@, mid),
            ("partition"@, each(Seq::<Term>::empty())),
            ("order"@, order.formal()),
            ("frame"@, Frame::All.formal()),
            ("aggs"@, each(aggs)),
        ];
        lemma_node(bare, "window"@, members);
        assert(members[0].0 == "input"@ && members[1].0 == "partition"@ && members[2].0 == "order"@
            && members[3].0 == "frame"@ && members[4].0 == "aggs"@);
        assert(get(bare, "input"@) == Some(mid));
        assert(get(bare, "partition"@) == Some(each(Seq::<Term>::empty())));
        assert(get(bare, "order"@) == Some(order.formal()));
        assert(get(bare, "aggs"@) == Some(each(aggs)));
        assert(get(bare, "reset"@) is None);
        lemma_window_says(bare, p);
        if let means::Plan::Window {
            input,
            partition,
            order: ordering,
            frame: reach,
            before,
            after,
            aggs: list,
        } = p {
            let here = at.part(0);
            lemma_order(order, ordering);
            let keys = ordering->Set_0;
            assert(directions(w.env, keys) == ways_of(s, k));
            let values = |row: Record| rank_of(s, k, row);
            let good = |row: Record| true;
            assert forall|there: Scope, i: int|
                within(there, at) && good(there.row) && 0 <= i
                    < keys.len() implies #[trigger] gives(
                w,
                keys[i].by,
                there,
                values(there.row)[i],
            ) by {
                lemma_order_key(order.0@[i], keys[i]);
                assert(worth(w, order.0@[i].0, there, rank_of(s, k, there.row)[i]));
            }
            let said = each(aggs);
            assert(said->List_0[0] == rank.formal());
            assert(list.len() == 1 && says_aggregate(rank.formal(), list[0]));
            lemma_rank_reads(rank.formal(), list[0]);
            lemma_numbered_on(w, p, at, values, good);
            if let Ok(rows) = gives_table(w, *input, here) {
                let out = gives_table(w, p, at)->Ok_0;
                let turn = choose|turn: Seq<int>| #[trigger]
                    is_order(turn, rows.len()) && is_sorted(
                        rows,
                        turn,
                        directions(w.env, keys),
                        values,
                    ) && out == Seq::new(
                        rows.len(),
                        |i: int| numbered(rows[turn[i]], list[0].name, i),
                    );
                assert(turned_so(s, k, rows, turn));
                assert(out =~= Seq::new(rows.len(), |i: int| numbered(rows[turn[i]], "rank"@, i)));
                assert(ranks(s, k, rows, out));
            }
            assert(says_plan(mid, *input) && plain(here) && gives_table(w, *input, here)
                == gives_table(w, *input, here));
        }
    }
}

/// The number of a row is read as that, under its name.
proof fn lemma_rank_reads(j: formal::Json, m: means::Aggregate)
    requires
        j == aggregate_json("rank"@, Agg::RowNumber),
        says_aggregate(j, m),
    ensures
        m.name == "rank"@,
        m.agg is RowNumber,
{
    reveal_strlit("name");
    reveal_strlit("agg");
    assert("name"@.len() == 4 && "agg"@.len() == 3);
    lemma_aggregate_says(j, m);
    let all = j->Object_0;
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
    assert(all[0] == ("name"@, formal::Json::Str("rank"@)));
    assert(all[1] == ("agg"@, formal::Json::Str("row_number"@)));
    lemma_agg_plain(j, m.agg, "row_number"@);
}

// ---- The ranking
/// The order of all the groups: those that stay in the order of their place, then the others.
proof fn lemma_two_turns(one: Seq<int>, two: Seq<int>, all: nat, some: nat) -> (turn: Seq<int>)
    requires
        is_order(one, all),
        is_order(two, some),
        some <= all,
    ensures
        is_order(turn, all),
        forall|i: int| 0 <= i < some ==> #[trigger] turn[i] == one[two[i]],
        forall|i: int| some <= i < all ==> #[trigger] turn[i] == one[i],
{
    let at = |i: int|
        if i < some {
            two[i]
        } else {
            i
        };
    let turn = Seq::new(all, |i: int| one[at(i)]);
    assert forall|i: int| 0 <= i < all implies 0 <= #[trigger] at(i) < all by {
        if i < some {
            assert(0 <= two[i] < some);
        }
    }
    assert forall|i: int| 0 <= i < all implies 0 <= #[trigger] turn[i] < all by {
        assert(0 <= at(i) < all);
        assert(0 <= one[at(i)] < all);
    }
    assert forall|i: int, j: int| 0 <= i < j < all implies #[trigger] turn[i]
        != #[trigger] turn[j] by {
        assert(0 <= at(i) < all && 0 <= at(j) < all);
        assert(at(i) != at(j)) by {
            if i < some {
                assert(0 <= two[i] < some);
            }
            if j < some {
                assert(0 <= two[j] < some);
                assert(two[i] != two[j]);
            }
        }
        if at(i) < at(j) {
            assert(one[at(i)] != one[at(j)]);
        } else {
            assert(one[at(j)] != one[at(i)]);
        }
    }
    turn
}

/// Some groups in another order are the same groups.
proof fn lemma_groups_turned(
    s: Hunted,
    by: Seq<opentide_s1ql::hunt::Set>,
    found: Seq<Value>,
    wide: Flow,
    reps: Seq<int>,
    turn: Seq<int>,
    turned_reps: Seq<int>,
)
    requires
        one_of_each(s, by, found, wide, reps),
        is_order(turn, reps.len()),
        turned_reps == Seq::new(reps.len(), |j: int| reps[turn[j]]),
    ensures
        one_of_each(s, by, found, wide, turned_reps),
        every_group(s, by, found, wide, turned_reps) == every_group(s, by, found, wide, reps),
        is_partial(s, by, found, wide, turned_reps) == is_partial(s, by, found, wide, reps),
{
    assert forall|j: int| 0 <= j < turned_reps.len() implies 0 <= #[trigger] turned_reps[j]
        < wide.rows.len() by {
        assert(0 <= turn[j] < reps.len());
        assert(0 <= reps[turn[j]] < wide.rows.len());
    }
    assert forall|j: int, k: int| 0 <= j < k < turned_reps.len() implies !together(
        s,
        by,
        found,
        wide,
        #[trigger] turned_reps[j],
        #[trigger] turned_reps[k],
    ) by {
        let (a, b) = (turn[j], turn[k]);
        assert(0 <= a < reps.len() && 0 <= b < reps.len() && a != b);
        if together(s, by, found, wide, reps[a], reps[b]) {
            assert(together(s, by, found, wide, reps[b], reps[a]));
            if a < b {
                assert(!together(s, by, found, wide, reps[a], reps[b]));
            } else {
                assert(!together(s, by, found, wide, reps[b], reps[a]));
            }
        }
    }
    assert forall|i: int| #[trigger]
        covered(s, by, found, wide, turned_reps, i) == covered(s, by, found, wide, reps, i) by {
        if covered(s, by, found, wide, turned_reps, i) {
            let j = choose|j: int|
                0 <= j < turned_reps.len() && together(
                    s,
                    by,
                    found,
                    wide,
                    i,
                    #[trigger] turned_reps[j],
                );
            assert(0 <= turn[j] < reps.len());
            assert(together(s, by, found, wide, i, reps[turn[j]]));
        }
        if covered(s, by, found, wide, reps, i) {
            let j = choose|j: int|
                0 <= j < reps.len() && together(s, by, found, wide, i, #[trigger] reps[j]);
            lemma_order_has(turn, reps.len(), j);
            let x = choose|x: int| 0 <= x < turn.len() && turn[x] == j;
            assert(turned_reps[x] == reps[j]);
        }
    }
    if every_group(s, by, found, wide, turned_reps) {
        assert forall|i: int| 0 <= i < wide.rows.len() implies #[trigger] covered(
            s,
            by,
            found,
            wide,
            reps,
            i,
        ) by {
            assert(covered(s, by, found, wide, turned_reps, i));
        }
    }
    if every_group(s, by, found, wide, reps) {
        assert forall|i: int| 0 <= i < wide.rows.len() implies #[trigger] covered(
            s,
            by,
            found,
            wide,
            turned_reps,
            i,
        ) by {
            assert(covered(s, by, found, wide, reps, i));
        }
    }
}

/// What is known of the table of a `top`.
pub open spec fn top_knows(of: Top) -> Knows {
    after_knows(arbitrary(), Does::Top(of))
}

/// That table is turned by its scores.
proof fn lemma_score_turns(s: Hunted, of: Top)
    ensures
        ways_of(s, top_knows(of)) =~= score_ways(s, of),
{
}

/// What a row of that table stands by is what its score does.
proof fn lemma_stands_by_score(s: Hunted, of: Top, row: Record)
    requires
        has_name(row, of.score.column@),
        is_marked(s, of, row),
    ensures
        rank_of(s, top_knows(of), row) == score_rank(s, of, value_at(row, of.score.column@)),
{
    let score = value_at(row, of.score.column@);
    lemma_cell_one(row, of.score.column@);
    if may_be_nan(of) {
        lemma_cell_one(row, "$nan"@);
        opentide_semantics::value::lemma_one_is_settled(nan_place(s, one(score)));
        assert(one(nan_place(s, one(score))) == nan_place(s, one(score)));
    }
    assert(rank_of(s, top_knows(of), row) =~= score_rank(s, of, score));
}

/// A row that stands no later than another does not score less.
proof fn lemma_no_later(s: Hunted, of: Top, a: Record, b: Record)
    requires
        has_name(a, of.score.column@),
        has_name(b, of.score.column@),
        is_marked(s, of, a),
        is_marked(s, of, b),
        !(stands(
            ways_of(s, top_knows(of)),
            as_keys(rank_of(s, top_knows(of), a)),
            as_keys(rank_of(s, top_knows(of), b)),
            ways_of(s, top_knows(of)).len(),
        ) is After),
    ensures
        !ranks_before(s, of, value_at(b, of.score.column@), value_at(a, of.score.column@)),
{
    let column = of.score.column@;
    let k = top_knows(of);
    let (x, y) = (value_at(a, column), value_at(b, column));
    assert(ways_of(s, k) =~= score_ways(s, of));
    lemma_stands_by_score(s, of, a);
    lemma_stands_by_score(s, of, b);
    let (p, q) = (keys_of(score_rank(s, of, x)), keys_of(score_rank(s, of, y)));
    assert(as_keys(rank_of(s, k, a)) =~= p && as_keys(rank_of(s, k, b)) =~= q);
    lemma_stands_order(score_ways(s, of), p, q, q);
}

/// A row of a score with its place is a row of a `top`.
proof fn lemma_top_row(
    s: Hunted,
    of: Top,
    found: Seq<Value>,
    wide: Flow,
    partial: bool,
    rep: int,
    i: int,
    row: Record,
    rows: Tuples,
)
    requires
        scored_row(s, of, found, wide, partial, rep, row),
        is_marked(s, of, row),
        !top_is_box(of),
        0 <= i < rows.len(),
        rows[i].row == with(row, "rank"@, Value::Int(i + 1)),
    ensures
        top_row(
            s,
            of,
            found,
            wide,
            i,
            rep,
            value_at(row, of.score.column@),
            flow_of(s, top_knows(of), rows).rows[i],
        ),
{
    let column = of.score.column@;
    let names = top_names(of);
    assert(names[names.len() - 1] == "rank"@ && names[names.len() - 2] == column);
    let full = with(row, "rank"@, Value::Int(i + 1));
    assert(flow_of(s, top_knows(of), rows).rows[i].cols == full);
    assert forall|name: Text| #[trigger]
        value_at(full, name) == if name == "rank"@ {
            Value::Int(i + 1)
        } else {
            value_at(row, name)
        } by {
        lemma_with(row, "rank"@, Value::Int(i + 1), name);
    }
    lemma_with(row, "rank"@, Value::Int(i + 1), column);
    assert(names[names.len() - 2] != names[names.len() - 1]);
    assert forall|b: int| 0 <= b < of.by@.len() implies (#[trigger] of.by@[b]).name@ != "rank"@ by {
        assert(names[b] == of.by@[b].name@);
        assert(names[b] != names[names.len() - 1]);
    }
    assert(is_marked(s, of, full)) by {
        reveal_strlit("$nan");
        reveal_strlit("rank");
        assert("$nan"@[0] != "rank"@[0]);
        lemma_with(row, "rank"@, Value::Int(i + 1), "$nan"@);
    }
    lemma_stands_by_score(s, of, full);
}

/// In the order of the first rows and then of the rest, no row scores more than one before it.
proof fn lemma_in_turn(
    s: Hunted,
    of: Top,
    all: Tuples,
    one: Seq<int>,
    two: Seq<int>,
    turn: Seq<int>,
    j: int,
    l: int,
)
    requires
        forall|i: int| 0 <= i < all.len() ==> is_marked(s, of, (#[trigger] all[i]).row),
        forall|i: int| 0 <= i < all.len() ==> has_name((#[trigger] all[i]).row, of.score.column@),
        turned_so(s, top_knows(of), all, one),
        turned_so(s, top_knows(of), first_in(all, one, of.n as nat), two),
        is_order(turn, all.len()),
        forall|i: int|
            0 <= i < first_in(all, one, of.n as nat).len() ==> #[trigger] turn[i] == one[two[i]],
        forall|i: int|
            first_in(all, one, of.n as nat).len() <= i < all.len() ==> #[trigger] turn[i] == one[i],
        0 <= j < l < all.len(),
    ensures
        !ranks_before(
            s,
            of,
            value_at(all[turn[l]].row, of.score.column@),
            value_at(all[turn[j]].row, of.score.column@),
        ),
{
    hide(ranks_before);
    hide(is_marked);
    let some = first_in(all, one, of.n as nat);
    let (many, few) = (all.len(), some.len());
    let (a, b) = (all[turn[j]].row, all[turn[l]].row);
    assert(0 <= turn[j] < many && 0 <= turn[l] < many);
    if l < few {
        let (x, y) = (two[j], two[l]);
        assert(0 <= x < few && 0 <= y < few);
        assert(some[x] == all[one[x]] && some[y] == all[one[y]]);
    } else if j < few {
        let x = two[j];
        assert(0 <= x < few);
        assert(one[x] == turn[j] && one[l] == turn[l]);
    } else {
        assert(one[j] == turn[j] && one[l] == turn[l]);
    }
    lemma_no_later(s, of, a, b);
}

/// The first rows by the score, each with its place among them, are a `top`.
#[verifier::spinoff_prover]
pub proof fn lemma_topped(
    s: Hunted,
    windows: Seq<Window>,
    of: Top,
    found: Seq<Value>,
    before: Flow,
    wide: Flow,
    reps: Seq<int>,
    all: Tuples,
    some: Tuples,
    out: Tuples,
)
    requires
        has_places(s, windows, of, found, before, wide, reps, all),
        takes_first(s, top_knows(of), all, of.n as nat, some),
        ranks(s, top_knows(of), some, out),
        !top_is_box(of),
    ensures
        topped(s, of, found, wide, flow_of(s, top_knows(of), out)),
{
    hide(ranks_before);
    hide(scores);
    hide(top_row);
    hide(widened);
    hide(is_marked);
    hide(rank_of);
    hide(ways_of);
    let k = top_knows(of);
    let column = of.score.column@;
    let one_turn = choose|turn: Seq<int>| #[trigger]
        turned_so(s, k, all, turn) && some == first_in(all, turn, of.n as nat);
    let two_turn = choose|turn: Seq<int>| #[trigger]
        turned_so(s, k, some, turn) && out == Seq::new(
            some.len(),
            |i: int| numbered(some[turn[i]], "rank"@, i),
        );
    let (many, few) = (all.len(), some.len());
    let turn = lemma_two_turns(one_turn, two_turn, many, few);
    let order = Seq::new(many, |j: int| reps[turn[j]]);
    let score_of = Seq::new(many, |j: int| value_at(all[turn[j]].row, column));
    let which = Seq::new(few, |i: int| i);
    lemma_groups_turned(s, of.by@, found, wide, reps, turn, order);
    let partial = is_partial(s, of.by@, found, wide, reps);
    assert forall|i: int| 0 <= i < many implies has_name((#[trigger] all[i]).row, column) by {
        assert(scored_row(s, of, found, wide, partial, reps[i], all[i].row));
    }
    assert forall|j: int| 0 <= j < order.len() implies scores(
        s,
        of,
        found,
        wide,
        partial,
        order[j],
        #[trigger] score_of[j],
    ) by {
        assert(0 <= turn[j] < many);
        assert(scored_row(s, of, found, wide, partial, reps[turn[j]], all[turn[j]].row));
    }
    assert forall|j: int, l: int| 0 <= j < l < order.len() implies !ranks_before(
        s,
        of,
        #[trigger] score_of[l],
        #[trigger] score_of[j],
    ) by {
        lemma_in_turn(s, of, all, one_turn, two_turn, turn, j, l);
    }
    assert(ranking(s, of, found, wide, order, score_of));
    let after = flow_of(s, k, out);
    assert forall|i: int| 0 <= i < after.rows.len() implies top_row(
        s,
        of,
        found,
        wide,
        which[i],
        order[which[i]],
        score_of[which[i]],
        #[trigger] after.rows[i],
    ) by {
        let x = two_turn[i];
        assert(0 <= x < few);
        let row = some[x].row;
        assert(some[x] == all[one_turn[x]] && turn[i] == one_turn[x]);
        assert(0 <= turn[i] < many);
        assert(scored_row(s, of, found, wide, partial, reps[turn[i]], all[turn[i]].row));
        assert(is_marked(s, of, all[turn[i]].row));
        lemma_top_row(s, of, found, wide, partial, reps[turn[i]], i, row, out);
    }
    assert(rows_of_ranking(s, of, found, wide, order, score_of, which, after.rows));
    lemma_score_turns(s, of);
    assert(after.ways == ways_of(s, k));
}

/// The plan of a `top`, from that of its groups.
pub proof fn lemma_top_makes(
    to: formal::Json,
    kept: formal::Json,
    groups: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    stage: Stage,
    top: Top,
    k0: Knows,
    k: Knows,
)
    requires
        makes(groups, from, names, terms, placed(of, stage.windows@, top, k0)),
        makes(kept, groups, names, terms, firsts_as_they_are(of, top_knows(top), top.n as nat)),
        makes(to, kept, names, terms, ranked(of, top_knows(top))),
        stage.does == Does::Top(top),
        !top_is_box(top),
    ensures
        makes(to, from, names, terms, commands(of, stage, k0, after_knows(k, Does::Top(top)))),
{
    let first = placed(of, stage.windows@, top, k0);
    let then = firsts_as_they_are(of, top_knows(top), top.n as nat);
    let last = ranked(of, top_knows(top));
    let few = |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        exists|all: Tuples| #[trigger] first(w, found, rows, all) && then(w, found, all, out);
    let does = commands(of, stage, k0, after_knows(k, Does::Top(top)));
    assert(after_knows(k, Does::Top(top)) == top_knows(top));
    lemma_then(kept, groups, from, names, terms, first, then, few);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] few(w, found, rows, some) && #[trigger] last(
            w,
            found,
            some,
            out,
        ) implies does(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        let all = choose|all: Tuples| #[trigger]
            first(w, found, rows, all) && then(w, found, all, some);
        let before = flow_of(s, k0, rows);
        let (wide, reps) = choose|wide: Flow, reps: Seq<int>| #[trigger]
            has_places(s, stage.windows@, top, found, before, wide, reps, all);
        lemma_topped(s, stage.windows@, top, found, before, wide, reps, all, some, out);
        assert(a_table(wide));
        assert(!is_box(stage, before));
    }
    lemma_then(to, kept, from, names, terms, few, last, does);
}

} // verus!
