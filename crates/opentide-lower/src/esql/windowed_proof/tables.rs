//! The whole table of an `INLINE STATS` that is a `window` and a `map`: each of its rows is
//! what [`windowed_proof`](super) says of one, so in each order of the `SORT` before they are
//! the rows that [`stages::inline_command`](super::super::stages::inline_command) says.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_esql::reading::Stats;
use opentide_semantics::env::{Env, Table, Tuple, is_order};
use opentide_semantics::keys::Group;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, in_order, one, value_at};
use vstd::prelude::*;

use super::super::columns_proof::{
    apart, flat, lemma_one_flat, lemma_one_one, lemma_sort_own, lemma_unsorted_at, tidy_row,
};
use super::super::fits::singles_hold;
use super::super::inline_proof::{
    agg_names, fields_told, inline_step, lemma_in_one_group, no_aggregates, said_well,
    stats_minds_no_sort,
};
use super::super::meaning::Columns;
use super::super::sorted_proof::{in_turn, sort_column, unsorted};
use super::super::stages::{
    Flow, Told, asked, behind_inline, group_values, in_any_order, inline_command, key_term,
    keyed_row, of_events, of_its_groups, on, put_all, single_keys, stats_groups, title, titles,
};
use super::super::stats_over_proof::{lemma_put_all_at, lemma_rendered_at, reads_alike};
use super::super::stats_proof::ends::gives_one;
use super::super::stats_proof::{
    call_in, key_ready, key_values, keys_ok, shown, stats_ready, stats_row_ok,
};
use super::super::stats_values::whole_value;
use super::super::stats_whole::rows_ok;
use super::super::stats_whole::wide::is_of_field;
use super::super::value::doubled;
use super::{
    group_said, inline_cols, is_window_map, lemma_groups_in_turn, lemma_keys_unsorted,
    lemma_names_apart, lemma_one_group, lemma_window_like, row_ready, window_row,
};
use crate::told::groups::{has_key, is_grouped, keys_by};
use crate::words::{ListKey, MissingKey};

verus! {

// One row ---------------------------------------------------------------------------------
/// What one value of a field is: a value of a column, and a list only where there may be one.
proof fn lemma_field_well(cols: Columns, of: Stats, place: Seq<int>, said: Seq<Value>, n: int)
    requires
        0 <= n < of.gives@.len(),
        said_well(cols, call_in(of.gives@[n].value), said[place[n]]),
    ensures
        flat(fields_told(of, place, said)[n]),
        one(fields_told(of, place, said)[n]) == fields_told(of, place, said)[n],
        whole_value(fields_told(of, place, said)[n]),
        fields_told(of, place, said)[n] is List ==> !gives_one(cols, call_in(of.gives@[n].value)),
{
    let v = shown(call_in(of.gives@[n].value), said[place[n]]);
    assert(flat(v) && whole_value(v));
    lemma_one_flat(v);
    lemma_one_one(v);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is List) && !(items[0] is Map));
            assert(one(v) == items[0]) by {
                reveal_with_fuel(one, 2);
            }
        } else {
            assert(one(v) == v);
        }
    }
}

/// A key that is ready is no list of nothing and no map, and is no list where it is said so.
proof fn lemma_key_flat(t: Told, cols: Columns, of: Stats, row: Record, b: int)
    requires
        0 <= b < of.by@.len(),
        keys_ok(t, cols, of, row),
        !(on(t, cols, row, of.by@[b].value) is List),
    ensures
        flat(key_values(t, cols, of.by@)(row)[b]),
        !(one(key_values(t, cols, of.by@)(row)[b]) is List),
{
    let v = on(t, cols, row, of.by@[b].value);
    let all = opentide_semantics::keys::choices(v, ListKey::Each);
    assert(one(v) == v);
    assert(all == seq![v]);
    assert(all[0] == v);
    assert(all.contains(v));
}

/// A row of the table and what the aggregates say of its group are what
/// [`row_ready`] asks.
#[verifier::spinoff_prover]
pub(in crate::esql) proof fn lemma_row_ready(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    place: Seq<int>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
)
    requires
        row_given(t, cols, of, row, picks),
        apart(cols),
        stats_ready(t, cols, of),
        single_keys(cols, of.by@),
        agg_names(more),
        said.len() == more.len(),
        is_window_map(t, of, set, picks, drop, more),
        forall|n: int|
            #![trigger place[n]]
            0 <= n < of.gives@.len() ==> said_well(
                cols,
                call_in(of.gives@[n].value),
                said[place[n]],
            ),
    ensures
        row_ready(
            t,
            cols,
            of,
            row,
            more,
            said,
            set,
            picks,
            drop,
            key_values(t, cols, of.by@)(row),
            fields_told(of, place, said),
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(single_keys);
    hide(singles_hold);
    hide(gives_one);
    hide(keys_ok);
    hide(said_well);
    hide(fields_told);
    hide(is_window_map);
    let own = key_values(t, cols, of.by@)(row);
    let values = fields_told(of, place, said);
    assert(values.len() == of.gives@.len()) by {
        reveal(fields_told);
    }
    assert forall|b: int| 0 <= b < of.by@.len() implies flat(#[trigger] own[b]) && !(one(
        own[b],
    ) is List) by {
        lemma_key_flat(t, cols, of, row, b);
    }
    assert forall|n: int| 0 <= n < of.gives@.len() implies flat(#[trigger] values[n]) && (one(
        values[n],
    ) is List ==> !gives_one(cols, call_in(of.gives@[n].value))) by {
        let m = place[n];
        lemma_field_well(cols, of, place, said, n);
    }
    reveal(row_ready);
}

/// What is known of a row that comes in: each is what every row is, its keys are no lists,
/// and a key that the `map` does not set is the row's own column.
pub(in crate::esql) open spec fn row_given(
    t: Told,
    cols: Columns,
    of: Stats,
    row: Record,
    picks: Seq<int>,
) -> bool {
    &&& tidy_row(cols, row)
    &&& in_order(row)
    &&& no_aggregates(row)
    &&& singles_hold(asked(t, cols, row))
    &&& keys_ok(t, cols, of, row)
    &&& forall|b: int|
        #![trigger of.by@[b]]
        0 <= b < of.by@.len() ==> !(on(t, cols, row, of.by@[b].value) is List) && (picks.contains(b)
            || one(value_at(row, doubled(title(t, of.by@[b])->Some_0))) == one(
            on(t, cols, row, of.by@[b].value),
        ))
}

/// The row of `inline_command` whose aggregates give `values`.
pub(in crate::esql) open spec fn bare_row(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    row: Record,
    values: Seq<Value>,
) -> Record {
    put_all(keyed_row(t, cols, rows, of.by@, row), titles(t, of.gives@), values)
}

/// A row that reads as the row that came in with its keys and fields reads so without the
/// keys of the `SORT` too.
#[verifier::spinoff_prover]
proof fn lemma_bare_unsorted(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    row: Record,
    made: Record,
    values: Seq<Value>,
)
    requires
        apart(cols),
        tidy_row(cols, row),
        in_order(row),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
        values.len() == of.gives@.len(),
        reads_alike(
            made,
            put_all(
                put_all(row, titles(t, of.by@), key_values(t, cols, of.by@)(row)),
                titles(t, of.gives@),
                values,
            ),
            Seq::empty(),
        ),
    ensures
        reads_alike(
            unsorted(made),
            bare_row(t, cols, of, rows, unsorted(row), values),
            Seq::empty(),
        ),
{
    hide(stats_ready);
    hide(tidy_row);
    hide(stats_minds_no_sort);
    let (by, gives) = (titles(t, of.by@), titles(t, of.gives@));
    let own = key_values(t, cols, of.by@)(row);
    lemma_names_apart(t, cols, of);
    lemma_keys_unsorted(t, cols, of, row);
    let terms = of.by@.map_values(
        |f: opentide_esql::reading::Field| key_term(t, cols, rows, f.value, unsorted(row)),
    );
    assert(terms =~= own) by {
        assert forall|k: int| 0 <= k < of.by@.len() implies terms[k] == own[k] by {
            assert(key_ready(t, cols, of.by@[k])) by {
                reveal(stats_ready);
            }
            assert(own[k] == key_values(t, cols, of.by@)(unsorted(row))[k]);
        }
    }
    let first = put_all(row, by, own);
    let under = put_all(unsorted(row), by, own);
    let meant = put_all(first, gives, values);
    let bare = put_all(under, gives, values);
    assert(bare == bare_row(t, cols, of, rows, unsorted(row), values));
    crate::told::applied::lemma_filter_in_order(row, |c: (Text, Value)| !sort_column(c.0));
    assert forall|s: Text| #[trigger]
        one(value_at(unsorted(made), s)) == one(
            value_at(super::super::stats_proof::rendered(bare, Seq::empty()), s),
        ) by {
        let keep = |c: (Text, Value)| !sort_column(c.0);
        lemma_rendered_at(bare, Seq::empty(), s);
        lemma_rendered_at(meant, Seq::empty(), s);
        lemma_put_all_at(row, by, own, s);
        lemma_put_all_at(unsorted(row), by, own, s);
        lemma_put_all_at(first, gives, values, s);
        lemma_put_all_at(under, gives, values, s);
        opentide_semantics::kept_columns::lemma_left(row, keep, s);
        opentide_semantics::kept_columns::lemma_left(made, keep, s);
        if sort_column(s) {
            lemma_sort_own(s);
        }
        assert(one(value_at(made, s)) == one(
            value_at(super::super::stats_proof::rendered(meant, Seq::empty()), s),
        ));
    }
}

// The table -------------------------------------------------------------------------------
/// Whether a row of the table that comes out is that of row `i`, with what the aggregates say
/// of group `g`, which it is in.
pub(in crate::esql) open spec fn comes_of(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    i: int,
    g: int,
    done: Tuple,
) -> bool {
    &&& 0 <= g < groups.len()
    &&& groups[g].rows.contains(i)
    &&& group_said(e, rows, aggs, place, reads, onlys, groups[g].rows, said[g])
    &&& done.behind == rows[i].behind
    &&& done.row == window_row(
        rows[i].row,
        names_of(aggs),
        said[g],
        set,
        picks,
        drop,
        key_values(t, cols, of.by@)(rows[i].row),
        fields_told(of, place, said[g]),
    )
}

/// The names that the aggregates are written under.
pub(in crate::esql) open spec fn names_of(aggs: Seq<means::Aggregate>) -> Seq<Text> {
    aggs.map_values(|a: means::Aggregate| a.name)
}

/// An order of an order.
proof fn lemma_order_of(which: Seq<int>, f: Seq<int>, n: nat)
    requires
        is_order(which, n),
        is_order(f, n),
    ensures
        is_order(Seq::new(f.len(), |k: int| which[f[k]]), n),
{
    let g = Seq::new(f.len(), |k: int| which[f[k]]);
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] g[i] != #[trigger] g[j] by {
        assert(f[i] != f[j]);
        if f[i] < f[j] {
            assert(which[f[i]] != which[f[j]]);
        } else {
            assert(which[f[j]] != which[f[i]]);
        }
    }
}

/// The table that comes out, in an order, is what `inline_command` says of the one that came
/// in, in the same order.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(in crate::esql) proof fn lemma_window_step(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    which: Seq<int>,
    done: Table,
    f: Seq<int>,
)
    requires
        t.env == e,
        apart(cols),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
        single_keys(cols, of.by@),
        forall|i: int|
            0 <= i < rows.len() ==> row_given(t, cols, of, (#[trigger] rows[i]).row, picks),
        forall|p: Seq<int>|
            is_order(p, rows.len()) ==> rows_ok(t, cols, of, #[trigger] in_turn(rows, p)),
        reads.len() == aggs.len() && onlys.len() == aggs.len(),
        place.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < place.len() ==> is_of_field(
                t,
                cols,
                of,
                aggs,
                reads,
                onlys,
                n,
                #[trigger] place[n],
            ),
        partition.missing == Some(means::Choice::Set(MissingKey::Same)) || of.by@.len() == 0
            && partition.missing is None,
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        said.len() == groups.len(),
        agg_names(names_of(aggs)),
        is_window_map(t, of, set, picks, drop, names_of(aggs)),
        is_order(which, rows.len()),
        is_order(f, rows.len()),
        done.len() == rows.len(),
        forall|k: int|
            #![trigger done[k]]
            0 <= k < done.len() ==> exists|g: int| #[trigger]
                comes_of(
                    t,
                    cols,
                    of,
                    rows,
                    e,
                    aggs,
                    place,
                    reads,
                    onlys,
                    set,
                    picks,
                    drop,
                    groups,
                    said,
                    which[k],
                    g,
                    done[k],
                ),
    ensures
        inline_step(t, of)(
            Flow {
                cols,
                rows: in_turn(rows, Seq::new(f.len(), |k: int| which[f[k]])),
                series: false,
            },
            Flow { cols: inline_cols(t, cols, of), rows: in_turn(done, f), series: false },
        ),
{
    hide(stats_ready);
    hide(rows_ok);
    hide(stats_groups);
    hide(group_values);
    hide(is_grouped);
    hide(said_well);
    hide(fields_told);
    hide(row_given);
    hide(stats_minds_no_sort);
    hide(single_keys);
    hide(is_window_map);
    hide(is_of_field);
    hide(group_said);
    hide(reads_alike);
    hide(inline_cols);
    hide(tidy_row);
    let q = Seq::new(f.len(), |k: int| which[f[k]]);
    let next = in_turn(rows, q);
    let after = in_turn(done, f);
    let n = rows.len();
    lemma_order_of(which, f, n);
    let before_flow = Flow { cols, rows: next, series: false };
    let after_flow = Flow { cols: inline_cols(t, cols, of), rows: after, series: false };
    if n == 0 && of.by@.len() == 0 {
        lemma_step_of_none(t, cols, of, before_flow, after_flow);
        return;
    }
    let owner = Seq::new(
        n,
        |k: int|
            choose|g: int| #[trigger]
                comes_of(
                    t,
                    cols,
                    of,
                    rows,
                    e,
                    aggs,
                    place,
                    reads,
                    onlys,
                    set,
                    picks,
                    drop,
                    groups,
                    said,
                    which[k],
                    g,
                    done[k],
                ),
    );
    assert forall|k: int| #![trigger done[k]] 0 <= k < done.len() implies comes_of(
        t,
        cols,
        of,
        rows,
        e,
        aggs,
        place,
        reads,
        onlys,
        set,
        picks,
        drop,
        groups,
        said,
        which[k],
        owner[k],
        done[k],
    ) by {
        let g = choose|g: int| #[trigger]
            comes_of(
                t,
                cols,
                of,
                rows,
                e,
                aggs,
                place,
                reads,
                onlys,
                set,
                picks,
                drop,
                groups,
                said,
                which[k],
                g,
                done[k],
            );
        assert(comes_of(
            t,
            cols,
            of,
            rows,
            e,
            aggs,
            place,
            reads,
            onlys,
            set,
            picks,
            drop,
            groups,
            said,
            which[k],
            g,
            done[k],
        ));
    }
    assert forall|g: int| 0 <= g < groups.len() implies group_said(
        e,
        rows,
        aggs,
        place,
        reads,
        onlys,
        groups[g].rows,
        #[trigger] said[g],
    ) by {
        lemma_all_said(
            t,
            cols,
            of,
            rows,
            e,
            partition,
            aggs,
            place,
            reads,
            onlys,
            set,
            picks,
            drop,
            groups,
            said,
            which,
            done,
            owner,
            g,
        );
    }
    assert forall|i: int| 0 <= i < rows.len() implies tidy_row(cols, (#[trigger] rows[i]).row) by {
        reveal(row_given);
    }
    assert forall|i: int, k: int|
        #![trigger rows[i], of.by@[k]]
        0 <= i < rows.len() && 0 <= k < of.by@.len() implies !(on(
        t,
        cols,
        rows[i].row,
        of.by@[k].value,
    ) is List) by {
        reveal(row_given);
        assert(row_given(t, cols, of, rows[i].row, picks));
    }
    let r = lemma_groups_in_turn(
        t,
        cols,
        of,
        rows,
        e,
        partition,
        aggs,
        place,
        reads,
        onlys,
        groups,
        said,
        q,
    );
    let gave = Seq::new(said.len(), |g: int| fields_told(of, place, said[g]));
    let mine = |i: int| owner[f[i]];
    let bare = Seq::new(
        n,
        |i: int|
            Tuple {
                row: bare_row(t, cols, of, next, next[i].row, gave[mine(i)]),
                behind: after[i].behind,
            },
    );
    let bare_flow = Flow { cols: inline_cols(t, cols, of), rows: bare, series: false };
    assert forall|i: int| 0 <= i < n implies {
        &&& behind_inline(next, r, i, (#[trigger] bare[i]).behind)
        &&& reads_alike(after[i].row, bare[i].row, Seq::empty())
        &&& gave[mine(i)].len() == of.gives@.len()
        &&& forall|k: int|
            0 <= k < of.gives@.len() ==> if of.by@.len() == 0 {
                #[trigger] gave[mine(i)][k] == gave[0][k]
            } else {
                in_any_order(of_its_groups(r, gave, i, k), gave[mine(i)][k])
            }
    } by {
        let _ = done[f[i]];
        lemma_row_step(
            t,
            cols,
            of,
            rows,
            e,
            partition,
            aggs,
            place,
            reads,
            onlys,
            set,
            picks,
            drop,
            groups,
            said,
            r,
            q,
            i,
            mine(i),
            done[f[i]],
            gave,
        );
    }
    assert forall|g: int| 0 <= g < r.len() implies group_values(
        t,
        cols,
        next,
        of.by@,
        of.gives@,
        r[g],
        #[trigger] gave[g],
    ) by {
        let _ = said[g];
    }
    let values = Seq::new(n, |i: int| gave[mine(i)]);
    assert forall|i: int| #![trigger bare[i]] #![trigger values[i]] 0 <= i < n implies {
        &&& behind_inline(next, r, i, bare[i].behind)
        &&& values[i].len() == of.gives@.len()
        &&& bare[i].row == bare_row(t, cols, of, next, next[i].row, values[i])
    } by {
        let _ = bare[i];
        assert(behind_inline(next, r, i, bare[i].behind));
    }
    assert forall|i: int, k: int| 0 <= i < n && 0 <= k < of.gives@.len() implies if of.by@.len()
        == 0 {
        #[trigger] values[i][k] == gave[0][k]
    } else {
        in_any_order(of_its_groups(r, gave, i, k), values[i][k])
    } by {
        let _ = bare[i];
        assert(values[i][k] == gave[mine(i)][k]);
    }
    lemma_commanded(t, of, before_flow, bare_flow, r, gave, values);
    assert forall|i: int| 0 <= i < after.len() implies reads_alike(
        (#[trigger] after[i]).row,
        bare[i].row,
        Seq::empty(),
    ) && after[i].behind == bare[i].behind by {
        let _ = bare[i];
    }
}

/// Such rows are what `inline_command` says: `gave` is what each group gives, and `values` what
/// each row takes of its groups.
proof fn lemma_commanded(
    t: Told,
    of: Stats,
    before: Flow,
    after: Flow,
    groups: Seq<Group>,
    gave: Seq<Seq<Value>>,
    values: Seq<Seq<Value>>,
)
    requires
        after.cols == inline_cols(t, before.cols, of),
        after.series == before.series,
        after.rows.len() == before.rows.len(),
        values.len() == after.rows.len(),
        stats_groups(t, before.cols, before.rows, of.by@, of.gives@, groups),
        gave.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> group_values(
                t,
                before.cols,
                before.rows,
                of.by@,
                of.gives@,
                groups[g],
                #[trigger] gave[g],
            ),
        forall|i: int|
            #![trigger after.rows[i]]
            0 <= i < after.rows.len() ==> {
                &&& behind_inline(before.rows, groups, i, after.rows[i].behind)
                &&& values[i].len() == of.gives@.len()
                &&& after.rows[i].row == bare_row(
                    t,
                    before.cols,
                    of,
                    before.rows,
                    before.rows[i].row,
                    values[i],
                )
            },
        forall|i: int, k: int|
            0 <= i < after.rows.len() && 0 <= k < of.gives@.len() ==> if of.by@.len() == 0 {
                #[trigger] values[i][k] == gave[0][k]
            } else {
                in_any_order(of_its_groups(groups, gave, i, k), values[i][k])
            },
    ensures
        inline_command(t, of.by@, of.gives@, before, after),
{
    hide(stats_groups);
    hide(group_values);
    hide(in_any_order);
    hide(of_its_groups);
    hide(behind_inline);
    hide(keyed_row);
    assert forall|i: int| #![trigger after.rows[i]] 0 <= i < after.rows.len() implies exists|
        v: Seq<Value>,
    |
        {
            &&& #[trigger] v.len() == of.gives@.len()
            &&& forall|k: int|
                0 <= k < of.gives@.len() ==> if of.by@.len() == 0 {
                    #[trigger] v[k] == gave[0][k]
                } else {
                    in_any_order(of_its_groups(groups, gave, i, k), v[k])
                }
            &&& after.rows[i].row == put_all(
                keyed_row(t, before.cols, before.rows, of.by@, before.rows[i].row),
                titles(t, of.gives@),
                v,
            )
        } by {
        let v = values[i];
        let _ = after.rows[i];
        assert(behind_inline(before.rows, groups, i, after.rows[i].behind));
        assert forall|k: int| 0 <= k < of.gives@.len() implies if of.by@.len() == 0 {
            #[trigger] v[k] == gave[0][k]
        } else {
            in_any_order(of_its_groups(groups, gave, i, k), v[k])
        } by {
            assert(values[i][k] == v[k]);
        }
        assert(v.len() == of.gives@.len());
    }
}

/// Of a table with no row an `INLINE STATS` without keys says that there is none.
proof fn lemma_step_of_none(t: Told, cols: Columns, of: Stats, before: Flow, after: Flow)
    requires
        of.by@.len() == 0,
        before.rows.len() == 0 && after.rows.len() == 0,
        before.cols == cols && after.cols == inline_cols(t, cols, of),
        before.series == after.series,
    ensures
        inline_step(t, of)(before, after),
{
    let none = Group { values: Seq::empty(), rows: Seq::empty() };
    let groups = seq![none];
    let said = seq![Seq::<Value>::empty()];
    assert(Seq::new(before.rows.len(), |i: int| i) =~= Seq::<int>::empty());
    assert(stats_groups(t, cols, before.rows, of.by@, of.gives@, groups));
    assert(said.len() == groups.len());
    assert(inline_command(t, of.by@, of.gives@, before, after));
}

/// The aggregates say so of each group: it has a row, which comes out with what they say of a
/// group that it is in, and it is in no other.
#[verifier::spinoff_prover]
proof fn lemma_all_said(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    which: Seq<int>,
    done: Table,
    owner: Seq<int>,
    g: int,
)
    requires
        0 <= g < groups.len(),
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        is_order(which, rows.len()),
        done.len() == rows.len(),
        owner.len() == done.len(),
        forall|k: int|
            #![trigger done[k]]
            0 <= k < done.len() ==> comes_of(
                t,
                cols,
                of,
                rows,
                e,
                aggs,
                place,
                reads,
                onlys,
                set,
                picks,
                drop,
                groups,
                said,
                which[k],
                owner[k],
                done[k],
            ),
    ensures
        group_said(e, rows, aggs, place, reads, onlys, groups[g].rows, said[g]),
{
    hide(group_said);
    hide(window_row);
    let i = groups[g].rows[0];
    assert(groups[g].rows.contains(i));
    assert(0 <= i < rows.len());
    let own = Seq::new(rows.len(), |j: int| j);
    let back = crate::told::orders::lemma_turned_back(own, which);
    let k = back[i];
    assert(crate::told::orders::turned(crate::told::orders::turned(own, which), back)[i] == own[i]);
    assert(which[k] == i);
    let _ = done[k];
    let h = owner[k];
    lemma_one_group(rows, e, partition, key_values(t, cols, of.by@), groups, i, g, h);
}

/// One row of the table that comes out is the row of `inline_command`.
#[verifier::spinoff_prover]
proof fn lemma_row_step(
    t: Told,
    cols: Columns,
    of: Stats,
    rows: Table,
    e: Env,
    partition: means::Keyed,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    set: Seq<(Text, means::Term)>,
    picks: Seq<int>,
    drop: means::Naming,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    r: Seq<Group>,
    q: Seq<int>,
    i: int,
    g: int,
    done: Tuple,
    gave: Seq<Seq<Value>>,
)
    requires
        apart(cols),
        stats_ready(t, cols, of),
        stats_minds_no_sort(t, cols, of),
        single_keys(cols, of.by@),
        is_order(q, rows.len()),
        0 <= i < rows.len(),
        row_given(t, cols, of, rows[q[i]].row, picks),
        place.len() == of.gives@.len(),
        partition.list == means::Choice::Set(ListKey::Whole),
        said.len() == groups.len() && r.len() == groups.len(),
        agg_names(names_of(aggs)),
        is_window_map(t, of, set, picks, drop, names_of(aggs)),
        comes_of(
            t,
            cols,
            of,
            rows,
            e,
            aggs,
            place,
            reads,
            onlys,
            set,
            picks,
            drop,
            groups,
            said,
            q[i],
            g,
            done,
        ),
        is_grouped(in_turn(rows, q), keys_by(e, partition, key_values(t, cols, of.by@)), r),
        stats_groups(t, cols, in_turn(rows, q), of.by@, of.gives@, r),
        forall|h: int, k: int|
            0 <= h < r.len() ==> (#[trigger] r[h].rows.contains(k) <==> 0 <= k < rows.len()
                && groups[h].rows.contains(q[k])),
        forall|h: int, n: int|
            #![trigger said[h], place[n]]
            0 <= h < r.len() && 0 <= n < of.gives@.len() ==> said_well(
                cols,
                call_in(of.gives@[n].value),
                said[h][place[n]],
            ),
        gave == Seq::new(said.len(), |h: int| fields_told(of, place, said[h])),
    ensures
        behind_inline(in_turn(rows, q), r, i, done.behind),
        reads_alike(
            unsorted(done.row),
            bare_row(t, cols, of, in_turn(rows, q), in_turn(rows, q)[i].row, gave[g]),
            Seq::empty(),
        ),
        gave[g].len() == of.gives@.len(),
        forall|k: int|
            0 <= k < of.gives@.len() ==> if of.by@.len() == 0 {
                #[trigger] gave[g][k] == gave[0][k]
            } else {
                in_any_order(of_its_groups(r, gave, i, k), gave[g][k])
            },
{
    hide(stats_ready);
    hide(is_grouped);
    hide(said_well);
    hide(stats_minds_no_sort);
    hide(single_keys);
    hide(is_window_map);
    hide(group_said);
    hide(reads_alike);
    hide(tidy_row);
    hide(in_any_order);
    hide(of_its_groups);
    hide(keys_ok);
    hide(singles_hold);
    hide(window_row);
    hide(bare_row);
    let next = in_turn(rows, q);
    let row = rows[q[i]].row;
    let more = names_of(aggs);
    let values = fields_told(of, place, said[g]);
    assert(said[g].len() == more.len()) by {
        reveal(group_said);
    }
    lemma_row_ready(t, cols, of, row, more, said[g], place, set, picks, drop);
    lemma_window_like(
        t,
        cols,
        of,
        row,
        more,
        said[g],
        set,
        picks,
        drop,
        key_values(t, cols, of.by@)(row),
        values,
    );
    assert(next[i] == of_events(rows[q[i]], unsorted(row)));
    lemma_bare_unsorted(t, cols, of, next, row, done.row, values);
    assert(r[g].rows.contains(i));
    assert forall|k: int| 0 <= k < of.gives@.len() implies if of.by@.len() == 0 {
        #[trigger] gave[g][k] == gave[0][k]
    } else {
        in_any_order(of_its_groups(r, gave, i, k), gave[g][k])
    } by {
        if of.by@.len() == 0 {
            assert(r.len() == 1);
        } else {
            let m = place[k];
            lemma_field_well(cols, of, place, said[g], k);
            lemma_in_one_group(next, e, partition, key_values(t, cols, of.by@), r, gave, i, g, k);
        }
    }
}

} // verus!
