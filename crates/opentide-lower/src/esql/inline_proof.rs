//! What an `INLINE STATS` of which no key is a list gives: the statement that
//! [`Lower::inline_window`](super::expr::Lower::inline_window) owes, and what it asks. The
//! lemmas here are its parts; those of one row and of a table are in `windowed_proof`.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_esql::reading::{Call, Expr, Field, Stats};
use opentide_semantics::env::{Env, Scope, Site, Table, Tuple, is_order, taken};
use opentide_semantics::function::present;
use opentide_semantics::json::Json;
use opentide_semantics::keys::{Group, as_keys};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Order, Record, Text, Value, in_order, listed, one, over, texts, value_at, with,
};
use vstd::prelude::*;

use super::columns_proof::{
    apart, flat, flat_row, known_to, lemma_doubled_one, lemma_over_flat, lemma_sort_own,
    lemma_stored_kinds, lemma_unmarked_names, marked, tidy, tidy_row, unmarked,
};
use super::evaluated_proof::plain;
use super::expr::Lower;
use super::fits::{cols_of, covered, proved, steady, typed, written_only};
use super::meaning::{Columns, single, stored};
use super::sorted_proof::{Turns, allowed, in_turn, turn_values, turned, ways};
use super::staged::{How, gives, then};
use super::staged::{is_read, singles};
use super::stages::{
    Flow, Told, asked, field_is, given_columns, group_values, in_any_order, inline_command,
    key_columns, keyed_row, of_its_groups, on, put_all, read_values, reordered, shaped,
    single_keys, stats_groups, titles,
};
use super::stats_named::inline::looked::{lemma_based_at, lemma_over_at};
use super::stats_over_proof::{lemma_put_all_at, lemma_rendered_at, plain_rows, reads_alike};
use super::stats_proof::ends::{ends, gives_one, named};
use super::stats_proof::{
    among, call_in, counts_rows, estimates_ok, flags, is_key, key_ready, key_values,
    lemma_field_is, lemma_groups, only_of, reads_one, rendered, rows_cols, shown, stats_ready,
    stats_row_ok, value_of,
};
use super::stats_values::whole_value;
use super::stats_whole::wide::{is_of_field, lemma_wide_reads};
use super::stats_whole::{
    all_ready, covers_stats, kept_beside, key_made, keys_made, keys_proved, lemma_key_reads,
    lemma_ready_of, lemma_rows_key, made_ready, made_wide, quiet_keys, rows_ok, types_kept,
    wide_so,
};
use super::steps::is_steady;
use super::unsorted_proof::{events_alike, events_mind_no_sort};
use super::value::doubled;
use super::windowed_proof::inline_cols;
use crate::form::{Aggregate, Frame, Order as SortBy, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_frame, lemma_map_says, lemma_order, lemma_set, lemma_window_says, says_aggregate,
};
use crate::made::{dressed, each, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::told::applied::{lemma_staying_dropped, less};
use crate::told::gives as term_gives;
use crate::told::groups::each::beside::{
    computes_once, is_of_group, is_of_groups, is_of_groups_told, lemma_told_turned,
    lemma_window_each,
};
use crate::told::groups::each::is_told;
use crate::told::groups::each::read_each;
use crate::told::groups::each::{is_exactly, pairs_of, read_of};
use crate::told::groups::{counted, has_key, is_grouped, keys_by};
use crate::told::groups::{in_a_group, rises};
use crate::told::orders::lemma_turned_back;
use crate::told::plans::lemma_node;
use crate::told::rows::set_on;
use crate::told::rows::stands;
use crate::told::rows::{lemma_map_on, within};
use crate::told::windowed::{lemma_one_key, lemma_whole_ways, ones};
use crate::words::{ListKey, MissingKey};
use opentide_semantics::canonical::get;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Rows that read as those that `inline_command` says of the rows before: the same columns,
/// series and number of rows, and each row reads alike, behind the same events.
pub(super) open spec fn inline_step(t: Told, of: Stats) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|bare: Flow|
            {
                &&& #[trigger] inline_command(t, of.by@, of.gives@, before, bare)
                &&& after.cols == bare.cols
                &&& after.series == bare.series
                &&& after.rows.len() == bare.rows.len()
                &&& forall|i: int|
                    0 <= i < after.rows.len() ==> reads_alike(
                        (#[trigger] after.rows[i]).row,
                        bare.rows[i].row,
                        Seq::empty(),
                    ) && after.rows[i].behind == bare.rows[i].behind
            }
}

/// A row with the aggregates of a `window` beside it.
pub(super) open spec fn beside_row(row: Record, more: Seq<Text>, said: Seq<Value>) -> Record {
    over(row, Seq::new(more.len(), |k: int| (more[k], said[k])))
}

/// Whether some names are those of the aggregates of a `window`, each once.
pub(super) open spec fn agg_names(more: Seq<Text>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < more.len() ==> #[trigger] more[i] != #[trigger] more[j]
    &&& forall|i: int| 0 <= i < more.len() ==> "$agg."@.is_prefix_of(#[trigger] more[i])
}

/// Whether the lowering and the meaning agree on a key on a row with aggregates beside it, and
/// no event tells that row apart from the one without them.
pub(super) open spec fn key_beside(
    t: Told,
    cols: Columns,
    key: Expr,
    row: Record,
    beside: Record,
) -> bool {
    &&& covered(asked(t, cols, beside), false, key)
    &&& steady(asked(t, cols, beside), plain(), key)
    &&& events_alike(asked(t, cols, row), asked(t, cols, beside), key)
}

/// The same of each key of the `STATS`, whatever the aggregates say. The `map` after the
/// `window` computes a key again, on the row with the aggregates.
pub(super) open spec fn keys_beside(t: Told, cols: Columns, of: Stats, row: Record) -> bool {
    forall|more: Seq<Text>, said: Seq<Value>, k: int|
        #![trigger beside_row(row, more, said), of.by@[k]]
        0 <= k < of.by@.len() && agg_names(more) && said.len() == more.len() ==> key_beside(
            t,
            cols,
            of.by@[k].value,
            row,
            beside_row(row, more, said),
        )
}

/// Whether what an aggregate and its condition read of a row does not turn on the keys of a
/// `SORT` before, as [`events_mind_no_sort`] says it.
pub(super) open spec fn gives_mind_no_sort(t: Told, cols: Columns, f: Field) -> bool {
    let c = call_in(f.value);
    &&& !counts_rows(c) ==> events_mind_no_sort(t, cols, c.args@[0])
    &&& ends(c) && named(c) ==> events_mind_no_sort(t, cols, c.args@[1])
    &&& f.only matches Some(only) ==> events_mind_no_sort(t, cols, only)
}

/// The same of each key and each field of the `STATS`.
pub(super) open spec fn stats_minds_no_sort(t: Told, cols: Columns, of: Stats) -> bool {
    &&& forall|k: int|
        0 <= k < of.by@.len() ==> events_mind_no_sort(t, cols, (#[trigger] of.by@[k]).value)
    &&& forall|i: int|
        0 <= i < of.gives@.len() ==> gives_mind_no_sort(t, cols, #[trigger] of.gives@[i])
}

/// Whether a row has no column of an aggregate: a `STATS` or an `INLINE STATS` before drops its
/// own, and no event has one.
pub(super) open spec fn no_aggregates(row: Record) -> bool {
    forall|s: Text| "$agg."@.is_prefix_of(s) ==> #[trigger] value_at(row, s) is Missing
}

/// A tidy row has none.
pub(super) proof fn lemma_no_aggregates(cols: Columns, row: Record)
    requires
        tidy_row(cols, row),
    ensures
        no_aggregates(row),
{
    assert forall|s: Text| "$agg."@.is_prefix_of(s) implies #[trigger] value_at(
        row,
        s,
    ) is Missing by {
        assert(marked(s));
    }
}

/// What is asked of the rows of a table before the `window`: each is what every row is, with
/// aggregates beside it a key is worth the same, and without the keys of a `SORT`, in any
/// order, they are what a `STATS` asks for.
pub(super) open spec fn window_rows_ok(t: Told, cols: Columns, of: Stats, rows: Table) -> bool {
    &&& plain_rows(rows)
    &&& forall|i: int| 0 <= i < rows.len() ==> keys_beside(t, cols, of, (#[trigger] rows[i]).row)
    &&& forall|p: Seq<int>|
        is_order(p, rows.len()) ==> rows_ok(t, cols, of, #[trigger] in_turn(rows, p))
}

/// The same of each table that a plan, written as `j`, gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_window(j: Json, h: How, cols: Columns, of: Stats) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> window_rows_ok(
            h.t,
            cols,
            of,
            rows,
        ))
}

/// What is asked of the query, of the rows that come in and of the engine: what a `STATS` asks,
/// that nothing in it turns on the keys of a `SORT` before, and that the engine computes each
/// aggregate once for a group and gives each row of the group that, as Elasticsearch does.
/// Nothing is asked of a plan that is only said to exist.
pub(super) open spec fn window_ready(h: How, l: Lower<'_>, input: Json, of: Stats) -> bool {
    let cols = cols_of(l.env);
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& stats_ready(h.t, cols, of)
    &&& quiet_keys(h.t, cols, of)
    &&& stats_minds_no_sort(h.t, cols, of)
    &&& covers_stats(input, h, cols, of)
    &&& covers_window(input, h, cols, of)
    &&& computes_once(h.t.env)
}

/// Whether the plan `r`, written of `input`, gives wherever it is read the rows that
/// `inline_command` says of those that `input` gives, each in the order of the `SORT` before.
pub(super) open spec fn window_said(
    before: Lower<'_>,
    after: Lower<'_>,
    input: Json,
    of: Stats,
    r: Json,
) -> bool {
    forall|h: How, turns: Turns, may: spec_fn(Flow) -> bool|
        #![trigger gives(input, h, cols_of(before.env), false, turned(turns, may))]
        is_steady(before, turns) && gives(input, h, cols_of(before.env), false, turned(turns, may))
            && tidy(input, h, cols_of(before.env)) && window_ready(h, before, input, of) ==> {
            let more = How { t: h.t, named: after.s.named() };
            &&& !after.env.series
            &&& cols_of(after.env) == inline_cols(h.t, cols_of(before.env), of)
            &&& gives(
                r,
                more,
                cols_of(after.env),
                false,
                turned(turns, then(may, inline_step(h.t, of))),
            )
            &&& tidy(r, more, cols_of(after.env))
        }
}

/// What an aggregate of a field says: no map and no list in a list, a list only where the
/// field's column is not said to hold none, none of nothing and none with a null in it, and a
/// number of what is compared with 0.
pub(super) open spec fn said_well(cols: Columns, c: Call, v: Value) -> bool {
    &&& flat(v)
    &&& whole_value(v)
    &&& one(v) is List ==> !gives_one(cols, c)
    &&& flags(c) ==> v is Int
}

/// What the fields of an `INLINE STATS` give, of what the aggregates of the `window` say:
/// `place` is where the aggregate of each field is.
pub(super) open spec fn fields_told(of: Stats, place: Seq<int>, said: Seq<Value>) -> Seq<Value> {
    Seq::new(of.gives@.len(), |n: int| one(shown(call_in(of.gives@[n].value), said[place[n]])))
}

/// The groups of the window's partition are those of the `STATS`, and what the aggregates say
/// of one of them is what the fields say of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_group(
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
    groups: Seq<Group>,
    g: int,
    said: Seq<Value>,
)
    requires
        t.env == e,
        stats_ready(t, cols, of),
        rows_ok(t, cols, of, rows),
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
        forall|n: int, k: int|
            #![trigger rows[n], of.by@[k]]
            0 <= n < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                t,
                cols,
                rows[n].row,
                of.by@[k].value,
            ) is List),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        rows.len() > 0 || of.by@.len() > 0,
    ensures
        stats_groups(t, cols, rows, of.by@, of.gives@, groups),
        0 <= g < groups.len() && said.len() == aggs.len() && (forall|n: int|
            #![trigger place[n]]
            0 <= n < place.len() ==> is_told(
                e,
                aggs[place[n]],
                rows,
                counted(rows, groups[g].rows, onlys[place[n]]),
                reads[place[n]],
                said[place[n]],
            )) ==> {
            &&& group_values(
                t,
                cols,
                rows,
                of.by@,
                of.gives@,
                groups[g],
                fields_told(of, place, said),
            )
            &&& forall|n: int|
                #![trigger place[n]]
                0 <= n < of.gives@.len() ==> said_well(
                    cols,
                    call_in(of.gives@[n].value),
                    said[place[n]],
                )
        },
{
    hide(stats_ready);
    hide(estimates_ok);
    hide(stats_row_ok);
    hide(is_told);
    hide(field_is);
    let values = key_values(t, cols, of.by@);
    let keys = if of.by@.len() == 0 {
        means::Keyed { terms: partition.terms, missing: None, list: partition.list }
    } else {
        partition
    };
    assert(keys_by(e, keys, values) =~= keys_by(e, partition, values));
    lemma_groups(t, cols, of, rows, e, keys, of.by@.len() == 0, groups);
    if 0 <= g < groups.len() && said.len() == aggs.len() && (forall|n: int|
        #![trigger place[n]]
        0 <= n < place.len() ==> is_told(
            e,
            aggs[place[n]],
            rows,
            counted(rows, groups[g].rows, onlys[place[n]]),
            reads[place[n]],
            said[place[n]],
        )) {
        let group = groups[g];
        assert forall|k: int| 0 <= k < group.rows.len() implies 0 <= #[trigger] group.rows[k]
            < rows.len() by {
            assert(groups[g].rows.contains(group.rows[k]));
        }
        let key_row = put_all(Seq::empty(), titles(t, of.by@), group.values);
        let members = group.rows.map_values(|n: int| keyed_row(t, cols, rows, of.by@, rows[n].row));
        let got = fields_told(of, place, said);
        let kc = key_columns(t, cols, of.by@, false, cols);
        assert forall|n: int| #![trigger place[n]] 0 <= n < of.gives@.len() implies field_is(
            t,
            kc,
            of.by@,
            of.gives@[n],
            members,
            key_row,
            got[n],
        ) && said_well(cols, call_in(of.gives@[n].value), said[place[n]]) by {
            let m = place[n];
            assert(is_of_field(t, cols, of, aggs, reads, onlys, n, m));
            assert(is_told(
                e,
                aggs[m],
                rows,
                counted(rows, group.rows, onlys[m]),
                reads[m],
                said[m],
            ));
            lemma_field_is(t, cols, of, rows, e, aggs[m], n, group.rows, key_row, said[m]);
        }
        assert forall|n: int| 0 <= n < of.gives@.len() implies field_is(
            t,
            kc,
            of.by@,
            of.gives@[n],
            members,
            key_row,
            #[trigger] got[n],
        ) by {
            let m = place[n];
        }
    }
}

/// A value read as one is no list of one.
proof fn lemma_one_no_single(v: Value)
    ensures
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    if v is List && v->List_0.len() == 1 {
        lemma_one_no_single(v->List_0[0]);
    }
}

/// Of the numbers below `n`, those that only `g` is among.
proof fn lemma_only(n: nat, has: spec_fn(int) -> bool, g: int)
    requires
        forall|h: int| 0 <= h < n ==> (#[trigger] has(h) <==> h == g),
    ensures
        Seq::new(n, |h: int| h).filter(has) == if 0 <= g < n {
            seq![g]
        } else {
            Seq::<int>::empty()
        },
    decreases n,
{
    reveal_with_fuel(Seq::filter, 1);
    let all = Seq::new(n, |h: int| h);
    if n > 0 {
        assert(all.drop_last() =~= Seq::new((n - 1) as nat, |h: int| h));
        assert(has(n - 1) <==> n - 1 == g);
        lemma_only((n - 1) as nat, has, g);
        assert(all.filter(has) =~= if 0 <= g < n {
            seq![g]
        } else {
            Seq::<int>::empty()
        });
    } else {
        assert(all.filter(has) =~= Seq::<int>::empty());
    }
}

/// Values of which none is missing are all present.
proof fn lemma_all_present(of: Seq<Value>)
    requires
        forall|n: int| 0 <= n < of.len() ==> !(#[trigger] of[n] is Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|n: int| 0 <= n < less.len() implies !(#[trigger] less[n] is Missing) by {
            assert(less[n] == of[n]);
        }
        lemma_all_present(less);
        assert(present(of) =~= of);
    } else {
        assert(present(of) =~= of);
    }
}

/// A row of the window is in one group only, so what its groups give under a field is what
/// that group gives, read as one value.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_in_one_group(
    rows: Table,
    e: Env,
    partition: means::Keyed,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    i: int,
    g: int,
    k: int,
)
    requires
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, values), groups),
        0 <= i < rows.len(),
        0 <= g < groups.len(),
        groups[g].rows.contains(i),
        one(said[g][k]) != Value::List(Seq::empty()),
        one(said[g][k]) matches Value::List(items) ==> forall|n: int|
            0 <= n < items.len() ==> !(#[trigger] items[n] is Missing),
    ensures
        forall|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).rows.contains(i) ==> h == g,
        in_any_order(of_its_groups(groups, said, i, k), one(said[g][k])),
{
    let keys = keys_by(e, partition, values);
    let row = rows[i].row;
    lemma_whole_ways(ListKey::Whole, values(row));
    lemma_one_key(ones(values(row)));
    assert(keys(row).len() == 1);
    assert forall|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).rows.contains(i) implies h
        == g by {
        assert(has_key(keys(row), groups[h].values));
        assert(has_key(keys(row), groups[g].values));
        assert(as_keys(groups[h].values) == as_keys(groups[g].values));
    }
    let has = |h: int| groups[h].rows.contains(i);
    lemma_only(groups.len(), has, g);
    let mine = Seq::new(groups.len(), |h: int| h).filter(has).map_values(|h: int| said[h][k]);
    assert(mine =~= seq![said[g][k]]);
    let v = one(said[g][k]);
    let read = read_values(mine);
    assert(mine.drop_last() =~= Seq::<Value>::empty());
    assert(read_values(Seq::<Value>::empty()) =~= Seq::<Value>::empty()) by {
        reveal_with_fuel(read_values, 1);
    }
    assert(read =~= if v is Missing {
        Seq::<Value>::empty()
    } else {
        listed(v)
    }) by {
        reveal_with_fuel(read_values, 2);
    }
    lemma_all_present(read);
    assert(of_its_groups(groups, said, i, k) == read);
    lemma_one_no_single(said[g][k]);
    assert(shaped(read) == v);
    let places = Seq::new(read.len(), |n: int| n);
    assert(is_order(places, read.len()));
    assert(read =~= places.map_values(|n: int| read[n]));
    assert(reordered(read, read));
}

/// Whether one of the columns that a `map` sets has this name and reads as this value.
pub(super) open spec fn set_to(
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    name: Text,
    v: Value,
) -> bool {
    exists|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == name && one(vals[j]) == one(v)
}

/// Whether a column is the one of some of these names.
pub(super) open spec fn stands_under(names: Seq<Text>, s: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && doubled(#[trigger] names[k]) == s
}

/// The `map` after the window: a row reads like the input's row with the keys and then the
/// fields put on it, where it sets each field, sets each key or finds it there already, and
/// drops the columns of the aggregates.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_mapped(
    r: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    drop: means::Naming,
    by: Seq<Text>,
    own: Seq<Value>,
    gives: Seq<Text>,
    values: Seq<Value>,
)
    requires
        in_order(r),
        by.len() == own.len(),
        gives.len() == values.len(),
        set.len() == vals.len(),
        more.len() == said.len(),
        forall|i: int, j: int| 0 <= i < j < more.len() ==> #[trigger] more[i] != #[trigger] more[j],
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|i: int, j: int|
            0 <= i < j < by.len() ==> doubled(#[trigger] by[i]) != doubled(#[trigger] by[j]),
        forall|i: int, j: int|
            0 <= i < j < gives.len() ==> doubled(#[trigger] gives[i]) != doubled(
                #[trigger] gives[j],
            ),
        forall|b: int, k: int|
            0 <= b < by.len() && 0 <= k < gives.len() ==> doubled(#[trigger] by[b]) != doubled(
                #[trigger] gives[k],
            ),
        forall|k: int|
            0 <= k < gives.len() ==> set_to(set, vals, doubled(#[trigger] gives[k]), values[k]),
        forall|b: int|
            0 <= b < by.len() ==> set_to(set, vals, doubled(#[trigger] by[b]), own[b]) || {
                &&& forall|j: int| 0 <= j < set.len() ==> (#[trigger] set[j]).0 != doubled(by[b])
                &&& one(value_at(r, doubled(by[b]))) == one(own[b])
                &&& !drop.names.contains(doubled(by[b]))
            },
        forall|j: int|
            0 <= j < set.len() ==> stands_under(by, (#[trigger] set[j]).0) || stands_under(
                gives,
                set[j].0,
            ),
        drop.like.len() == 0,
        forall|i: int| 0 <= i < more.len() ==> drop.names.contains(#[trigger] more[i]),
        forall|s: Text| #[trigger]
            drop.names.contains(s) ==> value_at(r, s) is Missing && (forall|b: int|
                0 <= b < by.len() ==> doubled(#[trigger] by[b]) != s) && (forall|k: int|
                0 <= k < gives.len() ==> doubled(#[trigger] gives[k]) != s),
    ensures
        reads_alike(
            set_on(
                over(r, Seq::new(more.len(), |k: int| (more[k], said[k]))),
                set,
                None,
                drop,
                vals,
            ),
            put_all(put_all(r, by, own), gives, values),
            Seq::empty(),
        ),
{
    let beside = over(r, Seq::new(more.len(), |k: int| (more[k], said[k])));
    let mapped = set_on(beside, set, None, drop, vals);
    let meant = put_all(put_all(r, by, own), gives, values);
    let names = Seq::new(set.len(), |j: int| set[j].0);
    assert forall|s: Text| #[trigger]
        one(value_at(mapped, s)) == one(value_at(rendered(meant, Seq::empty()), s)) by {
        lemma_rendered_at(meant, Seq::empty(), s);
        assert(!is_key(Seq::empty(), s));
        lemma_over_at(r, more, said, s);
        lemma_based_at(beside, names, vals, drop.names, set, drop, s);
        lemma_put_all_at(r, by, own, s);
        lemma_put_all_at(put_all(r, by, own), gives, values, s);
        if exists|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == s {
            let j = choose|j: int| 0 <= j < set.len() && (#[trigger] set[j]).0 == s;
            assert(names[j] == s);
            assert(value_at(mapped, s) == vals[j]);
            if exists|k: int| 0 <= k < gives.len() && doubled(#[trigger] gives[k]) == s {
                let k = choose|k: int| 0 <= k < gives.len() && doubled(#[trigger] gives[k]) == s;
                assert(set_to(set, vals, doubled(gives[k]), values[k]));
                assert(value_at(meant, s) == values[k]);
            } else {
                assert(stands_under(by, set[j].0) || stands_under(gives, set[j].0));
                let b = choose|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == s;
                assert(set_to(set, vals, doubled(by[b]), own[b]));
                assert(value_at(meant, s) == own[b]);
            }
        } else {
            assert forall|j: int| 0 <= j < names.len() implies #[trigger] names[j] != s by {
                assert(set[j].0 != s);
            }
            assert forall|k: int| 0 <= k < gives.len() implies doubled(#[trigger] gives[k])
                != s by {
                assert(set_to(set, vals, doubled(gives[k]), values[k]));
            }
            if exists|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == s {
                let b = choose|b: int| 0 <= b < by.len() && doubled(#[trigger] by[b]) == s;
                assert(!set_to(set, vals, doubled(by[b]), own[b]));
                assert(!drop.names.contains(s));
                assert(value_at(meant, s) == own[b]);
                assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                    assert(drop.names.contains(more[i]));
                }
            } else if drop.names.contains(s) {
            } else {
                assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                    assert(drop.names.contains(more[i]));
                }
            }
        }
    }
}

/// The order of the rows that a `SORT` before put them in. A window gives its rows in any
/// order, `p`, and neither it nor the `map` after it touches the columns of the keys: so an
/// order that those allow of the rows given is one they allow of the rows that came in, and
/// `may`, which holds of the rows in each such order, holds of the rows the command is said of.
pub(super) proof fn lemma_window_turned(
    turns: Turns,
    may: spec_fn(Flow) -> bool,
    step: spec_fn(Flow, Flow) -> bool,
    before: Flow,
    after: Flow,
    p: Seq<int>,
)
    requires
        turned(turns, may)(before),
        is_order(p, before.rows.len()),
        after.rows.len() == before.rows.len(),
        forall|k: int|
            0 <= k < after.rows.len() ==> turn_values(turns)((#[trigger] after.rows[k]).row)
                == turn_values(turns)(before.rows[p[k]].row),
        forall|f: Seq<int>| #[trigger]
            is_order(f, after.rows.len()) ==> step(
                Flow { rows: in_turn(before.rows, Seq::new(f.len(), |k: int| p[f[k]])), ..before },
                Flow { rows: in_turn(after.rows, f), ..after },
            ),
    ensures
        turned(turns, then(may, step))(after),
{
    assert forall|f: Seq<int>| #[trigger] allowed(turns, after.rows, f) implies then(may, step)(
        Flow { rows: in_turn(after.rows, f), ..after },
    ) by {
        let n = before.rows.len();
        let g = Seq::new(f.len(), |k: int| p[f[k]]);
        assert(is_order(g, n)) by {
            assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] g[i]
                != #[trigger] g[j] by {
                assert(f[i] != f[j]);
                if f[i] < f[j] {
                    assert(p[f[i]] != p[f[j]]);
                } else {
                    assert(p[f[j]] != p[f[i]]);
                }
            }
        }
        assert forall|i: int, j: int| #![trigger g[i], g[j]] 0 <= i < j < g.len() implies !(stands(
            ways(turns),
            as_keys(turn_values(turns)(before.rows[g[i]].row)),
            as_keys(turn_values(turns)(before.rows[g[j]].row)),
            ways(turns).len(),
        ) is After) by {
            let (a, b) = (f[i], f[j]);
            assert(turn_values(turns)(after.rows[a].row) == turn_values(turns)(
                before.rows[p[a]].row,
            ));
            assert(turn_values(turns)(after.rows[b].row) == turn_values(turns)(
                before.rows[p[b]].row,
            ));
        }
        assert(allowed(turns, before.rows, g));
        let was = Flow { rows: in_turn(before.rows, g), ..before };
        assert(may(was));
        assert(step(was, Flow { rows: in_turn(after.rows, f), ..after }));
    }
}

/// The columns after are those before with each of `named` under its own name.
pub(super) open spec fn with_named(cols: Columns, after: Columns, named: Seq<Text>) -> bool {
    &&& after.open == cols.open
    &&& after.clock == cols.clock
    &&& forall|n: Text| #[trigger]
        named.contains(n) ==> after.known.contains_key(n) && after.known[n].stored == doubled(n)
    &&& forall|n: Text|
        !named.contains(n) ==> (#[trigger] after.known.contains_key(n) <==> cols.known.contains_key(
            n,
        ))
    &&& forall|n: Text|
        !named.contains(n) && cols.known.contains_key(n) ==> #[trigger] after.known[n]
            == cols.known[n]
}

/// Columns with such names are apart where those before were.
pub(super) proof fn lemma_window_apart(cols: Columns, after: Columns, named: Seq<Text>)
    requires
        apart(cols),
        with_named(cols, after, named),
    ensures
        apart(after),
{
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_doubled_one(a, b);
        assert(named.contains(a) ==> stored(after, a) == doubled(a));
        assert(named.contains(b) ==> stored(after, b) == doubled(b));
        assert(!named.contains(a) ==> stored(after, a) == stored(cols, a));
        assert(!named.contains(b) ==> stored(after, b) == stored(cols, b));
        if named.contains(a) && !named.contains(b) {
            assert(stored(cols, b) == doubled(a));
            lemma_stored_kinds(cols, b);
            lemma_sort_own(stored(cols, b));
            lemma_doubled_one(b, a);
        } else if named.contains(b) && !named.contains(a) {
            assert(stored(cols, a) == doubled(b));
            lemma_stored_kinds(cols, a);
            lemma_sort_own(stored(cols, a));
            lemma_doubled_one(a, b);
        }
    }
}

/// A column of a row with one more is that one, or one it had.
proof fn lemma_with_from(r: Record, name: Text, v: Value, at: int)
    requires
        0 <= at < with(r, name, v).len(),
    ensures
        with(r, name, v)[at].0 == name || r.contains(with(r, name, v)[at]),
    decreases r.len(),
{
    let made = with(r, name, v);
    if r.len() > 0 {
        let less = r.drop_last();
        if at < made.len() - 1 {
            match texts(r.last().0, name) {
                Order::Before => {
                    assert(made[at] == r[at]);
                },
                Order::Tied => {
                    assert(made[at] == r[at]);
                },
                Order::After => {
                    assert(made[at] == with(less, name, v)[at]);
                    lemma_with_from(less, name, v, at);
                    if less.contains(made[at]) {
                        let i = choose|i: int| 0 <= i < less.len() && less[i] == made[at];
                        assert(r[i] == made[at]);
                    }
                },
            }
        } else if texts(r.last().0, name) is After {
            assert(made[at] == r[r.len() - 1]);
        }
    }
}

/// A column of a row that others are put on, under none of their names, is one it had.
proof fn lemma_over_keeps(r: Record, added: Record, at: int)
    requires
        0 <= at < over(r, added).len(),
        forall|k: int| 0 <= k < added.len() ==> (#[trigger] added[k]).0 != over(r, added)[at].0,
    ensures
        r.contains(over(r, added)[at]),
    decreases added.len(),
{
    let made = over(r, added);
    if added.len() > 0 {
        let less = added.drop_last();
        let below = over(r, less);
        assert(added[added.len() - 1] == added.last());
        lemma_with_from(below, added.last().0, added.last().1, at);
        let i = choose|i: int| 0 <= i < below.len() && below[i] == made[at];
        assert forall|k: int| 0 <= k < less.len() implies (#[trigger] less[k]).0 != below[i].0 by {
            assert(less[k] == added[k]);
        }
        lemma_over_keeps(r, less, i);
    }
}

/// The row the window and its `map` leave is tidy where the row that came in was, and what is
/// set is flat.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_tidy(
    cols: Columns,
    after: Columns,
    named: Seq<Text>,
    r: Record,
    more: Seq<Text>,
    said: Seq<Value>,
    set: Seq<(Text, means::Term)>,
    vals: Seq<Value>,
    drop: means::Naming,
)
    requires
        apart(cols),
        with_named(cols, after, named),
        tidy_row(cols, r),
        set.len() == vals.len(),
        more.len() == said.len(),
        forall|i: int, j: int| 0 <= i < j < more.len() ==> #[trigger] more[i] != #[trigger] more[j],
        forall|i: int, j: int|
            0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0,
        forall|j: int|
            0 <= j < set.len() ==> exists|k: int|
                0 <= k < named.len() && doubled(#[trigger] named[k]) == (#[trigger] set[j]).0,
        forall|j: int| 0 <= j < vals.len() ==> flat(#[trigger] vals[j]),
        drop.like.len() == 0,
        forall|i: int| 0 <= i < more.len() ==> drop.names.contains(#[trigger] more[i]),
    ensures
        apart(after),
        tidy_row(
            after,
            set_on(
                over(r, Seq::new(more.len(), |k: int| (more[k], said[k]))),
                set,
                None,
                drop,
                vals,
            ),
        ),
{
    lemma_window_apart(cols, after, named);
    let added = Seq::new(more.len(), |k: int| (more[k], said[k]));
    let beside = over(r, added);
    let mapped = set_on(beside, set, None, drop, vals);
    let names = Seq::new(set.len(), |j: int| set[j].0);
    assert(flat_row(mapped)) by {
        let gone = |name: Text| drop.names.contains(name);
        lemma_staying_dropped(beside, drop);
        let left = less(beside, gone);
        let stays = |c: (Text, Value)| !gone(c.0);
        assert(left == beside.filter(stays));
        // What stays of the row beside the aggregates is the row's own, as they are dropped.
        assert forall|i: int| 0 <= i < left.len() implies flat((#[trigger] left[i]).1) by {
            assert(beside.filter(stays).contains(left[i]));
            beside.lemma_filter_contains_rev(stays, left[i]);
            beside.lemma_filter_pred(stays, i);
            let name = left[i].0;
            assert(!gone(name));
            let at = choose|at: int| 0 <= at < beside.len() && beside[at] == left[i];
            lemma_over_keeps(r, added, at);
        }
        let sets = Seq::new(set.len(), |k: int| (set[k].0, vals[k]));
        assert forall|k: int| 0 <= k < sets.len() implies flat((#[trigger] sets[k]).1) by {
            assert(flat(vals[k]));
        }
        lemma_over_flat(left, sets);
    }
    // A name that no column is set under reads as it came, but for those dropped.
    assert forall|s: Text|
        (forall|k: int| 0 <= k < named.len() ==> doubled(#[trigger] named[k]) != s) && value_at(
            r,
            s,
        ) is Missing implies #[trigger] value_at(mapped, s) is Missing by {
        lemma_over_at(r, more, said, s);
        lemma_based_at(beside, names, vals, drop.names, set, drop, s);
        assert forall|j: int| 0 <= j < names.len() implies #[trigger] names[j] != s by {
            let k = choose|k: int| 0 <= k < named.len() && doubled(#[trigger] named[k]) == set[j].0;
        }
        if !drop.names.contains(s) {
            assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] != s by {
                assert(drop.names.contains(more[i]));
            }
        }
    }
    assert(unmarked(mapped)) by {
        lemma_unmarked_names();
        assert forall|c: Text| marked(c) implies #[trigger] value_at(mapped, c) is Missing by {
            assert(value_at(r, c) is Missing);
        }
    }
    assert forall|name: Text|
        !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
        mapped,
        #[trigger] doubled(name),
    ) is Missing by {
        assert(!named.contains(name));
        assert(value_at(r, doubled(name)) is Missing);
        assert forall|k: int| 0 <= k < named.len() implies doubled(#[trigger] named[k]) != doubled(
            name,
        ) by {
            lemma_doubled_one(named[k], name);
        }
    }
}

/// What an aggregate says of some rows it says of others that it reads alike, each under a
/// number of its own.
pub(super) proof fn lemma_renamed_told(
    e: Env,
    a: means::Aggregate,
    rows: Table,
    next: Table,
    ids: Seq<int>,
    p: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    v: Value,
)
    requires
        value matches Some(read) ==> forall|n: int|
            0 <= n < ids.len() ==> read(next[#[trigger] ids[n]].row) == read(rows[p[ids[n]]].row),
        is_told(e, a, rows, ids.map_values(|k: int| p[k]), value, v),
    ensures
        is_told(e, a, next, ids, value, v),
{
    let old_ids = ids.map_values(|k: int| p[k]);
    let exact = choose|exact: Value| #[trigger]
        is_exactly(e, a, rows, old_ids, value, exact) && (v == exact || (a.estimate is Some
            && exists|site: Site| v == #[trigger] (e.estimates)(site, exact)));
    if let Some(read) = value {
        assert(pairs_of(rows, old_ids, read) =~= pairs_of(next, ids, read));
        lemma_renamed_read(a.each, rows, next, ids, p, read);
    }
    assert(is_exactly(e, a, next, ids, value, exact));
}

proof fn lemma_renamed_read(
    each: bool,
    rows: Table,
    next: Table,
    ids: Seq<int>,
    p: Seq<int>,
    read: spec_fn(Record) -> Value,
)
    requires
        forall|n: int|
            0 <= n < ids.len() ==> read(next[#[trigger] ids[n]].row) == read(rows[p[ids[n]]].row),
    ensures
        read_of(each, rows, ids.map_values(|k: int| p[k]), read) == read_of(each, next, ids, read),
    decreases ids.len(),
{
    let old_ids = ids.map_values(|k: int| p[k]);
    if ids.len() > 0 {
        let less = ids.drop_last();
        assert forall|n: int| 0 <= n < less.len() implies read(next[#[trigger] less[n]].row)
            == read(rows[p[less[n]]].row) by {
            assert(less[n] == ids[n]);
        }
        lemma_renamed_read(each, rows, next, less, p, read);
        assert(old_ids.drop_last() =~= less.map_values(|k: int| p[k]));
        assert(old_ids.last() == p[ids[ids.len() - 1]]);
    }
}

/// What one more is put to holds what it did, and that one.
proof fn lemma_pushed(of: Seq<int>, last: int, x: int)
    ensures
        of.push(last).contains(x) <==> of.contains(x) || x == last,
{
    let more = of.push(last);
    if more.contains(x) {
        let at = choose|at: int| 0 <= at < more.len() && more[at] == x;
        if at < of.len() {
            assert(of[at] == x);
        }
    }
    if of.contains(x) {
        let at = choose|at: int| 0 <= at < of.len() && of[at] == x;
        assert(more[at] == x);
    }
    assert(more[of.len() as int] == last);
}

/// Some of the numbers that go up go up too.
proof fn lemma_kept(of: Seq<int>, has: spec_fn(int) -> bool)
    requires
        rises(of),
    ensures
        rises(of.filter(has)),
        forall|x: int| #[trigger] of.filter(has).contains(x) <==> of.contains(x) && has(x),
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if of.len() > 0 {
        let less = of.drop_last();
        let last = of.last();
        assert(rises(less)) by {
            assert forall|i: int, j: int| 0 <= i < j < less.len() implies #[trigger] less[i]
                < #[trigger] less[j] by {
                assert(of[i] < of[j]);
            }
        }
        lemma_kept(less, has);
        let few = less.filter(has);
        assert(of =~= less.push(last));
        assert forall|n: int| 0 <= n < few.len() implies #[trigger] few[n] < last by {
            assert(few.contains(few[n]));
            assert(less.contains(few[n]));
            let at = choose|at: int| 0 <= at < less.len() && less[at] == few[n];
            assert(of[at] < of[of.len() - 1]);
        }
        let all = of.filter(has);
        assert(all =~= if has(last) {
            few.push(last)
        } else {
            few
        });
        assert forall|x: int| #[trigger] all.contains(x) <==> of.contains(x) && has(x) by {
            assert(of.contains(x) <==> less.contains(x) || x == last) by {
                lemma_pushed(less, last, x);
            }
            assert(few.contains(x) <==> less.contains(x) && has(x));
            if has(last) {
                lemma_pushed(few, last, x);
            }
        }
    } else {
        assert(of.filter(has) =~= Seq::<int>::empty());
    }
}

/// The groups of some rows are those of the rows put in another order, each of which reads
/// like the one it was: with the same keys, each row in the groups it was in, and each
/// aggregate says of a group what it said.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_carried(
    e: Env,
    rows: Table,
    next: Table,
    p: Seq<int>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
) -> (r: Seq<Group>)
    requires
        is_order(p, rows.len()),
        next.len() == rows.len(),
        forall|k: int|
            0 <= k < next.len() ==> keys((#[trigger] next[k]).row) == keys(rows[p[k]].row),
        is_grouped(rows, keys, groups),
    ensures
        is_grouped(next, keys, r),
        r.len() == groups.len(),
        forall|g: int|
            0 <= g < r.len() ==> as_keys((#[trigger] r[g]).values) == as_keys(groups[g].values),
        forall|g: int, k: int|
            0 <= g < r.len() ==> (#[trigger] r[g].rows.contains(k) <==> 0 <= k < next.len()
                && groups[g].rows.contains(p[k])),
        forall|
            g: int,
            a: means::Aggregate,
            value: Option<spec_fn(Record) -> Value>,
            only: Option<spec_fn(Record) -> bool>,
            v: Value,
        |
            #![trigger is_told(e, a, next, counted(next, r[g].rows, only), value, v)]
            0 <= g < r.len() && (value matches Some(read) ==> forall|k: int|
                0 <= k < next.len() ==> read((#[trigger] next[k]).row) == read(rows[p[k]].row)) && (
            only matches Some(says) ==> forall|k: int|
                0 <= k < next.len() ==> says((#[trigger] next[k]).row) == says(rows[p[k]].row))
                && is_told(e, a, rows, counted(rows, groups[g].rows, only), value, v) ==> is_told(
                e,
                a,
                next,
                counted(next, r[g].rows, only),
                value,
                v,
            ),
{
    let n = rows.len();
    let all = Seq::new(n, |k: int| k);
    assert(rises(all));
    let undo = lemma_turned_back(all, p);
    assert forall|j: int| 0 <= j < n implies #[trigger] p[undo[j]] == j by {
        assert(crate::told::orders::turned(crate::told::orders::turned(all, p), undo)[j] == all[j]);
    }
    let has = |g: int| |k: int| groups[g].rows.contains(p[k]);
    let mine = |g: int| all.filter(has(g));
    assert forall|g: int| 0 <= g < groups.len() implies rises(#[trigger] mine(g)) && mine(g).len()
        > 0 && (forall|k: int| #[trigger]
        mine(g).contains(k) <==> 0 <= k < n && groups[g].rows.contains(p[k])) && keys(
        next[mine(g)[0]].row,
    ).len() >= 0 by {
        lemma_kept(all, has(g));
        assert forall|k: int| #[trigger]
            mine(g).contains(k) <==> 0 <= k < n && groups[g].rows.contains(p[k]) by {
            if 0 <= k < n {
                assert(all[k] == k);
            }
        }
        assert(groups[g].rows.len() > 0);
        let j = groups[g].rows[0];
        assert(groups[g].rows.contains(j));
        assert(0 <= j < n);
        assert(mine(g).contains(undo[j]));
    }
    let picked = |g: int|
        choose|w: Seq<Value>|
            #![trigger as_keys(w)]
            keys(next[mine(g)[0]].row).contains(w) && as_keys(w) == as_keys(groups[g].values);
    let r = Seq::new(groups.len(), |g: int| Group { values: picked(g), rows: mine(g) });
    assert forall|g: int| 0 <= g < groups.len() implies keys(next[mine(g)[0]].row).contains(
        #[trigger] picked(g),
    ) && as_keys(picked(g)) == as_keys(groups[g].values) by {
        let m = mine(g)[0];
        assert(mine(g).contains(m));
        assert(groups[g].rows.contains(p[m]));
        assert(has_key(keys(rows[p[m]].row), groups[g].values));
        let of = keys(next[m].row);
        let at = choose|at: int|
            0 <= at < of.len() && as_keys(#[trigger] of[at]) == as_keys(groups[g].values);
        assert(of.contains(of[at]));
    }
    assert(is_grouped(next, keys, r)) by {
        assert forall|g: int, h: int| 0 <= g < h < r.len() implies as_keys((#[trigger] r[g]).values)
            != as_keys((#[trigger] r[h]).values) by {
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        }
        assert forall|g: int, i: int| 0 <= g < r.len() implies (#[trigger] r[g].rows.contains(i)
            <==> 0 <= i < next.len() && has_key(keys(next[i].row), r[g].values)) by {
            assert(mine(g).contains(i) <==> 0 <= i < n && groups[g].rows.contains(p[i]));
            if 0 <= i < n {
                assert(groups[g].rows.contains(p[i]) <==> has_key(
                    keys(rows[p[i]].row),
                    groups[g].values,
                ));
            }
        }
        assert forall|i: int, k: int|
            0 <= i < next.len() && 0 <= k < keys(next[i].row).len() implies in_a_group(
            r,
            #[trigger] keys(next[i].row)[k],
        ) by {
            assert(in_a_group(groups, keys(rows[p[i]].row)[k]));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                    keys(next[i].row)[k],
                );
            assert(as_keys(r[g].values) == as_keys(groups[g].values));
        }
        assert forall|g: int| 0 <= g < r.len() implies keys(
            next[(#[trigger] r[g]).rows[0]].row,
        ).contains(r[g].values) by {
            assert(r[g].values == picked(g));
        }
    }
    assert forall|g: int, k: int| 0 <= g < r.len() implies (#[trigger] r[g].rows.contains(k) <==> 0
        <= k < next.len() && groups[g].rows.contains(p[k])) by {
        assert(mine(g).contains(k) <==> 0 <= k < n && groups[g].rows.contains(p[k]));
    }
    assert forall|
        g: int,
        a: means::Aggregate,
        value: Option<spec_fn(Record) -> Value>,
        only: Option<spec_fn(Record) -> bool>,
        v: Value,
    |
        #![trigger is_told(e, a, next, counted(next, r[g].rows, only), value, v)]
        0 <= g < r.len() && (value matches Some(read) ==> forall|k: int|
            0 <= k < next.len() ==> read((#[trigger] next[k]).row) == read(rows[p[k]].row)) && (
        only matches Some(says) ==> forall|k: int|
            0 <= k < next.len() ==> says((#[trigger] next[k]).row) == says(rows[p[k]].row))
            && is_told(e, a, rows, counted(rows, groups[g].rows, only), value, v) implies is_told(
        e,
        a,
        next,
        counted(next, r[g].rows, only),
        value,
        v,
    ) by {
        let old_ids = counted(rows, groups[g].rows, only);
        let ids = counted(next, mine(g), only);
        assert(mine(g) == r[g].rows);
        let was = match only {
            None => |i: int| true,
            Some(says) => |i: int| says(rows[i].row),
        };
        let is = match only {
            None => |i: int| true,
            Some(says) => |i: int| says(next[i].row),
        };
        assert(rises(groups[g].rows));
        lemma_kept(groups[g].rows, was);
        lemma_kept(mine(g), is);
        assert(old_ids =~= groups[g].rows.filter(was)) by {
            if only is None {
                lemma_all_kept(groups[g].rows, was);
            }
        }
        assert(ids =~= mine(g).filter(is)) by {
            if only is None {
                lemma_all_kept(mine(g), is);
            }
        }
        let moved = ids.map_values(|k: int| p[k]);
        assert forall|k: int| 0 <= k < ids.len() implies 0 <= #[trigger] ids[k] < n by {
            assert(ids.contains(ids[k]));
            assert(mine(g).contains(ids[k]));
        }
        assert(moved.no_duplicates()) by {
            assert forall|i: int, j: int|
                0 <= i < moved.len() && 0 <= j < moved.len() && i != j implies moved[i]
                != moved[j] by {
                if i < j {
                    assert(ids[i] < ids[j]);
                } else {
                    assert(ids[j] < ids[i]);
                }
                assert(p[ids[i]] != p[ids[j]]) by {
                    if ids[i] < ids[j] {
                        assert(p[ids[i]] != p[ids[j]]);
                    } else {
                        assert(p[ids[j]] != p[ids[i]]);
                    }
                }
            }
        }
        assert(old_ids.no_duplicates()) by {
            assert forall|i: int, j: int|
                0 <= i < old_ids.len() && 0 <= j < old_ids.len() && i != j implies old_ids[i]
                != old_ids[j] by {
                if i < j {
                    assert(old_ids[i] < old_ids[j]);
                } else {
                    assert(old_ids[j] < old_ids[i]);
                }
            }
        }
        assert forall|j: int| #[trigger] old_ids.contains(j) <==> moved.contains(j) by {
            if old_ids.contains(j) {
                assert(groups[g].rows.contains(j) && was(j));
                let k = undo[j];
                assert(0 <= j < n);
                assert(p[k] == j);
                assert(mine(g).contains(k));
                assert(ids.contains(k));
                let at = choose|at: int| 0 <= at < ids.len() && ids[at] == k;
                assert(moved[at] == j);
            }
            if moved.contains(j) {
                let at = choose|at: int| 0 <= at < moved.len() && moved[at] == j;
                let k = ids[at];
                assert(ids.contains(k));
                assert(mine(g).contains(k) && is(k));
                assert(groups[g].rows.contains(j));
                assert(was(j));
            }
        }
        lemma_told_turned(e, a, rows, old_ids, moved, value, v);
        if let Some(read) = value {
            assert forall|k: int| 0 <= k < ids.len() implies read(next[#[trigger] ids[k]].row)
                == read(rows[p[ids[k]]].row) by {
                assert(0 <= ids[k] < n);
            }
        }
        lemma_renamed_told(e, a, rows, next, ids, p, value, v);
    }
    r
}

/// Where each is kept, all are.
proof fn lemma_all_kept(of: Seq<int>, has: spec_fn(int) -> bool)
    requires
        forall|x: int| #[trigger] has(x),
    ensures
        of.filter(has) == of,
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 1);
    if of.len() > 0 {
        lemma_all_kept(of.drop_last(), has);
        assert(has(of.last()));
        assert(of.filter(has) =~= of);
    } else {
        assert(of.filter(has) =~= of);
    }
}

/// What the written `window` and the `map` above it give: a row for each row that the window
/// reads, in some order, the row with what the aggregates say of a group of its keys put on
/// it, and then what the `map` sets of that.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_table(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    reads: Seq<Option<spec_fn(Record) -> Value>>,
    onlys: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    sets: spec_fn(Record) -> Seq<Value>,
    made: spec_fn(Record) -> bool,
) -> (r: (Seq<Group>, Seq<int>, Table, Seq<Seq<Value>>))
    requires
        computes_once(w.env),
        p matches means::Plan::Map { input, set, .. } && (forall|here: Scope, k: int|
            within(here, at) && made(here.row) && 0 <= k < set.len() ==> #[trigger] term_gives(
                w,
                set[k].1,
                here,
                sets(here.row)[k],
            )) && (*input matches means::Plan::Window {
            partition,
            order,
            frame,
            before,
            after,
            aggs,
            ..
        } && {
            &&& order == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& frame is All && before is None && after is None
            &&& taken(w.env, partition.list) is Whole
            &&& partition.missing matches Some(missing) ==> taken(w.env, missing) is Same
            &&& forall|here: Scope, k: int|
                within(here, at.part(0)) && good(here.row) && 0 <= k < partition.terms.len()
                    ==> #[trigger] term_gives(w, partition.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == partition.terms.len()
            &&& read_each(w, aggs, at.part(0), reads, onlys, good)
            &&& forall|k: int| 0 <= k < aggs.len() ==> is_of_group(#[trigger] aggs[k])
        }),
        table(w, *p->Map_input->Window_input, at.part(0).part(0)) matches Ok(rows) && (forall|
            i: int,
        |
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) && forall|
            groups: Seq<Group>,
            i: int,
            t: Tuple,
        |
            #![trigger is_of_groups(w.env, rows, p->Map_input->Window_aggs, reads, onlys, groups, i, t)]
            is_grouped(rows, keys_by(w.env, p->Map_input->Window_partition, values), groups) && 0
                <= i < rows.len() && is_of_groups(
                w.env,
                rows,
                p->Map_input->Window_aggs,
                reads,
                onlys,
                groups,
                i,
                t,
            ) ==> made(t.row),
    ensures
        table(w, *p->Map_input->Window_input, at.part(0).part(0)) is Ok,
        table(w, p, at) is Ok,
        table(w, p, at)->Ok_0.len() == table(
            w,
            *p->Map_input->Window_input,
            at.part(0).part(0),
        )->Ok_0.len(),
        is_grouped(
            table(w, *p->Map_input->Window_input, at.part(0).part(0))->Ok_0,
            keys_by(w.env, p->Map_input->Window_partition, values),
            r.0,
        ),
        is_order(r.1, table(w, p, at)->Ok_0.len()),
        r.2.len() == table(w, p, at)->Ok_0.len(),
        r.3.len() == r.0.len(),
        forall|k: int|
            #![trigger r.2[k]]
            0 <= k < r.2.len() ==> {
                &&& is_of_groups_told(
                    w.env,
                    table(w, *p->Map_input->Window_input, at.part(0).part(0))->Ok_0,
                    p->Map_input->Window_aggs,
                    reads,
                    onlys,
                    r.0,
                    r.3,
                    r.1[k],
                    r.2[k],
                )
                &&& table(w, p, at)->Ok_0[k] == Tuple {
                    row: set_on(r.2[k].row, p->Map_set, p->Map_keep, p->Map_drop, sets(r.2[k].row)),
                    ..r.2[k]
                }
            },
{
    let window = *p->Map_input;
    let rows = table(w, *window->Window_input, at.part(0).part(0))->Ok_0;
    lemma_window_each(w, window, at.part(0), values, reads, onlys, good);
    let out = table(w, window, at.part(0))->Ok_0;
    let (groups, which, said) = choose|groups: Seq<Group>, which: Seq<int>, said: Seq<Seq<Value>>|
        #![trigger groups.len(), which.len(), said.len()]
        {
            &&& said.len() == groups.len()
            &&& computes_once(w.env) ==> forall|k: int|
                0 <= k < rows.len() ==> is_of_groups_told(
                    w.env,
                    rows,
                    window->Window_aggs,
                    reads,
                    onlys,
                    groups,
                    said,
                    #[trigger] which[k],
                    out[k],
                )
            &&& is_grouped(rows, keys_by(w.env, window->Window_partition, values), groups)
            &&& is_order(which, rows.len())
            &&& forall|k: int|
                0 <= k < rows.len() ==> is_of_groups(
                    w.env,
                    rows,
                    window->Window_aggs,
                    reads,
                    onlys,
                    groups,
                    #[trigger] which[k],
                    out[k],
                )
        };
    assert forall|k: int| 0 <= k < out.len() implies made(#[trigger] out[k].row) by {
        assert(0 <= which[k] < rows.len());
        assert(is_of_groups(
            w.env,
            rows,
            window->Window_aggs,
            reads,
            onlys,
            groups,
            which[k],
            out[k],
        ));
    }
    lemma_map_on(w, p, at, sets, made);
    let done = table(w, p, at)->Ok_0;
    assert(done.len() == rows.len());
    assert forall|k: int| #![trigger out[k]] 0 <= k < out.len() implies is_of_groups_told(
        w.env,
        rows,
        window->Window_aggs,
        reads,
        onlys,
        groups,
        said,
        which[k],
        out[k],
    ) && done[k] == (Tuple {
        row: set_on(out[k].row, p->Map_set, p->Map_keep, p->Map_drop, sets(out[k].row)),
        ..out[k]
    }) by {
        assert(0 <= which[k] < rows.len());
    }
    (groups, which, out, said)
}

/// The columns of keys that are no lists are the same grouped and on each row.
proof fn lemma_single_grouped(t: Told, cols: Columns, by: Seq<Field>, to: Columns)
    requires
        single_keys(cols, by),
    ensures
        key_columns(t, cols, by, true, to) == key_columns(t, cols, by, false, to),
    decreases by.len(),
{
    if by.len() > 0 {
        let less = by.drop_last();
        assert(single_keys(cols, less)) by {
            assert forall|k: int| 0 <= k < less.len() implies single(
                cols,
                (#[trigger] less[k]).value,
            ) by {
                assert(less[k] == by[k]);
            }
        }
        lemma_single_grouped(t, cols, less, to);
        assert(single(cols, by[by.len() - 1].value));
    }
}

/// The columns that the lowering keeps are those after the `INLINE STATS`.
pub(super) proof fn lemma_window_columns(
    start: Lower<'_>,
    beside: Lower<'_>,
    of: Stats,
    keys: super::expr::Env,
    after: super::expr::Env,
    t: Told,
)
    requires
        t.text == start.text@,
        stats_ready(t, cols_of(start.env), of),
        single_keys(cols_of(start.env), of.by@),
        beside.aggs matches Some(a) && a.env == start.env && a.is_grouped == (of.by@.len() > 0),
        keys_proved(cols_of(start.env), of.by@) ==> cols_of(keys) == key_columns(
            t,
            cols_of(start.env),
            of.by@,
            true,
            cols_of(start.env),
        ),
        all_ready(beside, of.gives@) ==> forall|kc: Columns|
            types_kept(cols_of(start.env), kc, of.gives@) ==> cols_of(after)
                == #[trigger] given_columns(t, kc, of.gives@, true, cols_of(keys)),
    ensures
        cols_of(after) == given_columns(
            t,
            key_columns(t, cols_of(start.env), of.by@, false, cols_of(start.env)),
            of.gives@,
            single_keys(cols_of(start.env), of.by@),
            key_columns(t, cols_of(start.env), of.by@, false, cols_of(start.env)),
        ),
{
    let cols = cols_of(start.env);
    assert(keys_proved(cols, of.by@)) by {
        assert forall|k: int| 0 <= k < of.by@.len() implies proved((#[trigger] of.by@[k]).value)
            && typed(cols, of.by@[k].value) && !written_only(of.by@[k].value) by {
            assert(key_ready(t, cols, of.by@[k]));
        }
    }
    let kc = rows_cols(t, cols, of);
    assert forall|i: int| 0 <= i < of.gives@.len() implies made_ready(
        beside,
        #[trigger] of.gives@[i],
    ) && (reads_one(call_in(of.gives@[i].value)) ==> kept_beside(
        cols,
        kc,
        call_in(of.gives@[i].value),
    )) by {
        lemma_ready_of(t, cols, of, beside, i);
    }
    assert(types_kept(cols, kc, of.gives@));
    lemma_single_grouped(t, cols, of.by@, cols);
}

/// What the written `window` and the `map` above it are read as: a window over all the rows
/// of a partition by these keys, a null like another, with no order, then a `map` that sets
/// these terms and drops these columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_reads(
    window: Json,
    placed: Json,
    mapped: Json,
    r: Json,
    input: Json,
    keys: Seq<Term>,
    options: Seq<(Text, Json)>,
    order: SortBy,
    aggs: Seq<Aggregate>,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    p: means::Plan,
)
    requires
        options == if keys.len() == 0 {
            Seq::<(Text, Json)>::empty()
        } else {
            seq![("missing_key"@, MissingKey::Same.formal())]
        },
        order.0@.len() == 0,
        is_node(
            window,
            "window"@,
            seq![("input"@, input), ("partition"@, each(keys))] + options + seq![
                ("order"@, order.formal()),
            ] + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(aggs))],
        ),
        dressed(placed, window),
        is_node(
            mapped,
            "map"@,
            seq![("input"@, placed), ("set"@, each_pair(set)), ("drop"@, each(drop))],
        ),
        dressed(r, mapped),
        says_plan(r, p),
    ensures
        p matches means::Plan::Map { input: over, set: sets, keep, drop: gone } && keep is None
            && gone.like.len() == 0 && gone.names == drop.map_values(|n: String| n@) && sets.len()
            == set.len() && (forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            )) && (*over matches means::Plan::Window {
            input: below,
            partition,
            order: by,
            frame,
            before,
            after,
            aggs: made,
        } && {
            &&& says_plan(input, *below)
            &&& partition.terms.len() == keys.len()
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term(keys[k].formal(), #[trigger] partition.terms[k])
            &&& keys.len() == 0 ==> partition.missing is None
            &&& keys.len() > 0 ==> partition.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& partition.list == means::Choice::Set(ListKey::Whole)
            &&& by == means::Choice::Set(Seq::<means::OrderKey>::empty())
            &&& frame is All && before is None && after is None
            &&& made.len() == aggs.len()
            &&& forall|i: int|
                0 <= i < aggs.len() ==> says_aggregate(aggs[i].formal(), #[trigger] made[i])
        }),
{
    letters!["node" "map" "input" "set" "keep" "keep_like" "drop" "drop_like" "window" "partition"
        "order" "frame" "aggs" "missing_key" "list_key" "reset"];
    lemma_dressed_plan(r, mapped, p);
    let top = seq![("input"@, placed), ("set"@, each_pair(set)), ("drop"@, each(drop))];
    lemma_node(mapped, "map"@, top);
    assert(top[0].0 == "input"@ && top[1].0 == "set"@ && top[2].0 == "drop"@);
    assert(get(mapped, "keep"@) is None);
    assert(get(mapped, "keep_like"@) is None);
    assert(get(mapped, "drop_like"@) is None);
    lemma_map_says(mapped, p);
    let sets = p->Map_set;
    assert(each_pair(set)->List_0.len() == set.len());
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] sets[i]).0 == set[i].0@
        && says_term(set[i].1.formal(), sets[i].1) by {
        assert(each_pair(set)->List_0[i] == crate::made::pair(set[i]));
    }
    if let Some(names) = opentide_semantics::form::names(each(drop)) {
        assert forall|i: int| 0 <= i < drop.len() implies names[i] == #[trigger] drop[i]@ by {
            assert(each(drop)->List_0[i] == drop[i].formal());
        }
        assert(names =~= drop.map_values(|n: String| n@));
    }
    let over = *p->Map_input;
    lemma_dressed_plan(placed, window, over);
    let head = seq![("input"@, input), ("partition"@, each(keys))];
    let tail = seq![
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, each(aggs)),
    ];
    let members = head + options + tail;
    assert(members =~= head + options + seq![("order"@, order.formal())] + seq![
        ("frame"@, Frame::All.formal()),
    ] + seq![("aggs"@, each(aggs))]);
    lemma_node(window, "window"@, members);
    let n = options.len() as int;
    assert(members[0].0 == "input"@ && members[1].0 == "partition"@);
    assert(members[2 + n].0 == "order"@ && members[3 + n].0 == "frame"@ && members[4 + n].0
        == "aggs"@);
    assert(get(window, "list_key"@) is None);
    assert(get(window, "reset"@) is None);
    if keys.len() == 0 {
        assert(get(window, "missing_key"@) is None);
    } else {
        assert(members[2].0 == "missing_key"@);
    }
    lemma_window_says(window, over);
    lemma_frame(Frame::All, over->Window_frame);
    lemma_order(order, over->Window_order);
    assert(over->Window_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    if keys.len() > 0 {
        lemma_set::<MissingKey>(MissingKey::Same, over->Window_partition.missing->0);
    }
    let made = over->Window_aggs;
    assert(each(aggs)->List_0.len() == aggs.len());
    assert forall|i: int| 0 <= i < aggs.len() implies says_aggregate(
        aggs[i].formal(),
        #[trigger] made[i],
    ) by {
        assert(each(aggs)->List_0[i] == aggs[i].formal());
    }
    let terms = over->Window_partition.terms;
    assert(each(keys)->List_0.len() == keys.len());
    assert forall|k: int| 0 <= k < keys.len() implies says_term(
        keys[k].formal(),
        #[trigger] terms[k],
    ) by {
        assert(each(keys)->List_0[k] == keys[k].formal());
    }
}

/// The terms of the written nodes give what the lemmas above take, on rows as they came:
/// each key term the key's value, and each aggregate is read as that of its field. Not said
/// of rows that carry the columns of the aggregates, which the `map` reads its keys on.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_window_terms(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    lists: bool,
    made: Seq<Aggregate>,
    terms: Seq<Json>,
    partition: Seq<means::Term>,
    aggs: Seq<means::Aggregate>,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
) -> (r: (Seq<int>, Seq<Option<spec_fn(Record) -> Value>>, Seq<Option<spec_fn(Record) -> bool>>))
    requires
        keys_made(before, of, keys, lists),
        l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0),
        l.text@ == before.text@,
        made_wide(l, made, terms, of.gives@),
        terms.len() == of.gives@.len(),
        partition.len() == keys.len(),
        forall|k: int|
            0 <= k < keys.len() ==> says_term(keys[k].1.formal(), #[trigger] partition[k]),
        aggs.len() == made.len(),
        forall|k: int| 0 <= k < made.len() ==> says_aggregate(made[k].formal(), #[trigger] aggs[k]),
        is_read(h, w),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        singles(h.t, cols_of(before.env), rows),
        rows_ok(h.t, cols_of(before.env), of, rows),
    ensures
        r.1.len() == aggs.len(),
        r.2.len() == aggs.len(),
        r.0.len() == of.gives@.len(),
        exists|owner: Seq<int>| #[trigger] wide_so(l, made, terms, of.gives@, r.0, owner),
        forall|k: int| 0 <= k < aggs.len() ==> is_of_group(#[trigger] aggs[k]),
        read_each(w, aggs, at, r.1, r.2, among(rows)),
        forall|i: int|
            0 <= i < r.0.len() ==> is_of_field(
                h.t,
                cols_of(before.env),
                of,
                aggs,
                r.1,
                r.2,
                i,
                #[trigger] r.0[i],
            ),
        forall|here: Scope, k: int|
            within(here, at) && among(rows)(here.row) && 0 <= k < partition.len()
                ==> #[trigger] term_gives(
                w,
                partition[k],
                here,
                key_values(h.t, cols_of(before.env), of.by@)(here.row)[k],
            ),
        !lists ==> forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() ==> !(on(
                h.t,
                cols_of(before.env),
                rows[i].row,
                of.by@[k].value,
            ) is List),
{
    hide(is_read);
    hide(stats_row_ok);
    hide(wide_so);
    hide(value_of);
    hide(only_of);
    reveal(made_wide);
    let (t, cols) = (h.t, cols_of(before.env));
    let (place, owner) = choose|place: Seq<int>, owner: Seq<int>| #[trigger]
        wide_so(l, made, terms, of.gives@, place, owner);
    let reads = Seq::new(
        made.len(),
        |k: int| value_of(t, cols, call_in(of.gives@[owner[k]].value)),
    );
    let onlys = Seq::new(made.len(), |k: int| only_of(t, cols, of.gives@[owner[k]]));
    lemma_wide_reads(l, of, made, terms, place, owner, aggs, reads, onlys, h, w, at, rows);
    assert(place.len() == of.gives@.len()) by {
        reveal(wide_so);
    }
    assert forall|here: Scope, k: int|
        within(here, at) && among(rows)(here.row) && 0 <= k
            < partition.len() implies #[trigger] term_gives(
        w,
        partition[k],
        here,
        key_values(t, cols, of.by@)(here.row)[k],
    ) by {
        assert(key_made(before, keys[k], lists, of.by@[k]));
        assert(key_ready(t, cols, of.by@[k]));
        lemma_rows_key(t, cols, of, rows, k);
        assert(says_term(keys[k].1.formal(), partition[k]));
        lemma_key_reads(before, keys[k], lists, of.by@[k], h, w, partition[k], at, rows);
    }
    if !lists {
        assert forall|i: int, k: int|
            #![trigger rows[i], of.by@[k]]
            0 <= i < rows.len() && 0 <= k < of.by@.len() implies !(on(
            t,
            cols,
            rows[i].row,
            of.by@[k].value,
        ) is List) by {
            assert(key_made(before, keys[k], lists, of.by@[k]));
            assert(key_ready(t, cols, of.by@[k]));
            lemma_rows_key(t, cols, of, rows, k);
            assert(says_term(keys[k].1.formal(), partition[k]));
            lemma_key_reads(before, keys[k], lists, of.by@[k], h, w, partition[k], at, rows);
        }
    }
    (place, reads, onlys)
}

} // verus!
