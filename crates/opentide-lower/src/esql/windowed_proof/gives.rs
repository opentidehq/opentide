//! From the `window` and the `map` that the lowering writes for an `INLINE STATS` to what their
//! plan gives: the terms of the `map` are worth what [`windowed_proof`](super) takes on each
//! row with the aggregates beside it, and [`tables`](super::tables) has the rest.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: proved in #5242
use opentide_esql::reading::Stats;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::keys::Group;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over, value_at};
use vstd::prelude::*;

use super::super::columns_proof::{
    apart, flat_row, lemma_beside_reads, lemma_flat_reads, lemma_over_beside, lemma_sort_own,
    lemma_stored_kinds, named_turns, tidy, tidy_row,
};
use super::super::expr::Lower;
use super::super::fits::{cols_of, column_in, said_single, singles_hold};
use super::super::inline_proof::{
    agg_names, beside_row, covers_window, fields_told, inline_step, key_beside, keys_beside,
    lemma_window_group, lemma_window_reads, lemma_window_table, lemma_window_terms,
    lemma_window_turned, said_well, stats_minds_no_sort, window_ready, window_rows_ok,
};
use super::super::meaning::{Columns, read, stored};
use super::super::sorted_proof::{Turns, in_turn, sort_column, turn_values, turned};
use super::super::staged::{How, gives, gives_so, is_read, lemma_read_less, singles, then};
use super::super::stages::{Flow, Told, asked, on, single_keys, title};
use super::super::stats_made::{is_open, name_in, open_id, takes_name, written_call};
use super::super::stats_proof::order_name;
use super::super::stats_proof::{
    among, call_in, estimates_ok, flags, key_ready, key_values, keys_ok, orders_ok, shown,
    stats_ready, stats_row_ok,
};
use super::super::stats_whole::wide::{
    apart as names_differ, is_of_field, lemma_named_once, lemma_names_read, lemma_takes_gives,
    takes_column,
};
use super::super::stats_whole::{
    at_place, covers_stats, field_made, key_made, keys_made, lemma_key_reads, made_wide, rows_ok,
    terms_of, wide_so,
};
use super::super::unsorted_proof::lemma_beside_value;
use super::super::value::{Val, doubled};
use super::tables::{bare_row, comes_of, lemma_row_ready, lemma_window_step, names_of, row_given};
use super::{
    group_said, inline_cols, inline_names, is_window_map, lemma_window_kept, lemma_window_other,
    lemma_window_singles, row_ready, window_row, window_vals,
};
use crate::form::{Aggregate, Frame, Order, Term, Value as _};
use crate::made::nodes::{is_node, says_aggregate};
use crate::made::{dressed, each, each_pair, says_plan, says_term};
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_over_map};
use crate::told::gives as term_gives;
use crate::told::groups::each::beside::{is_beside, is_of_groups, is_of_groups_told};
use crate::told::groups::each::is_told;
use crate::told::groups::{counted, is_grouped, keys_by};
use crate::told::rows::{set_on, within};
use crate::words::{ListKey, MissingKey};

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// What is written ------------------------------------------------------------------------
/// Whether a key is its own column, so that the `map` has not to set it.
pub(in crate::esql) open spec fn is_own_column(key: (String, Term)) -> bool {
    column_in(key.1) == Some(key.0@) && get(key.1.formal(), "of"@) is None
}

/// Whether the `map` sets the keys at `picks` and then the outputs, and every other key is its
/// own column.
pub(in crate::esql) open spec fn set_made(
    set: Seq<(String, Term)>,
    keys: Seq<(String, Term)>,
    outputs: Seq<(String, Val)>,
    picks: Seq<int>,
) -> bool {
    &&& set.len() == picks.len() + outputs.len()
    &&& forall|i: int, j: int|
        0 <= i < j < picks.len() ==> #[trigger] picks[i] != #[trigger] picks[j]
    &&& forall|j: int|
        0 <= j < picks.len() ==> 0 <= #[trigger] picks[j] < keys.len() && set[j].0@
            == keys[picks[j]].0@ && set[j].1.formal() == keys[picks[j]].1.formal()
    &&& forall|n: int|
        0 <= n < outputs.len() ==> set[picks.len() + n].0@ == doubled((#[trigger] outputs[n]).0@)
            && set[picks.len() + n].1.formal() == outputs[n].1.term.formal()
    &&& forall|b: int|
        0 <= b < keys.len() ==> picks.contains(b) || is_own_column(#[trigger] keys[b])
}

/// Whether some names are those of these aggregates.
pub(in crate::esql) open spec fn are_names(names: Seq<String>, made: Seq<Aggregate>) -> bool {
    &&& names.len() == made.len()
    &&& forall|k: int|
        0 <= k < made.len() ==> name_in(made[k].formal()) == Some((#[trigger] names[k])@)
}

/// The `window` and the `map` above it, as they are written.
pub(in crate::esql) open spec fn window_nodes(
    window: Json,
    placed: Json,
    mapped: Json,
    r: Json,
    input: Json,
    parts: Seq<Term>,
    options: Seq<(Text, Json)>,
    order: Order,
    made: Seq<Aggregate>,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
) -> bool {
    &&& options == if parts.len() == 0 {
        Seq::<(Text, Json)>::empty()
    } else {
        seq![("missing_key"@, MissingKey::Same.formal())]
    }
    &&& order.0@.len() == 0
    &&& is_node(
        window,
        "window"@,
        seq![("input"@, input), ("partition"@, each(parts))] + options + seq![
            ("order"@, order.formal()),
        ] + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(made))],
    )
    &&& dressed(placed, window)
    &&& is_node(
        mapped,
        "map"@,
        seq![("input"@, placed), ("set"@, each_pair(set)), ("drop"@, each(drop))],
    )
    &&& dressed(r, mapped)
}

/// A term that is written as a column is read as that column.
proof fn lemma_own_read(j: Json, name: Text, x: means::Term)
    requires
        get(j, "field"@) == Some(Json::Str(name)),
        get(j, "of"@) is None,
        says_term(j, x),
    ensures
        x == means::Term::Field(name, None),
{
    let deep = crate::made::lemma_read_term(j, x);
    reveal(opentide_semantics::form::term_form);
}

// The rows with the aggregates beside them ------------------------------------------------
/// What an aggregate says stands in the column of its name.
proof fn lemma_beside_column(row: Record, aggs: Seq<means::Aggregate>, said: Seq<Value>, m: int)
    requires
        in_order(row),
        names_differ(aggs),
        said.len() == aggs.len(),
        0 <= m < aggs.len(),
    ensures
        column(Value::Map(beside_row(row, names_of(aggs), said)), aggs[m].name) == said[m],
{
    let more = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    let names = names_of(aggs);
    let beside = beside_row(row, names, said);
    assert(more =~= Seq::new(names.len(), |k: int| (names[k], said[k])));
    lemma_over_in_order(row, more);
    lemma_over_map(row, more);
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0 != (
    #[trigger] more[b]).0 by {
        assert(aggs[a].name != aggs[b].name);
    }
    lemma_named_once(more, m);
    assert(more[m].0 == aggs[m].name);
    assert(as_map(beside).contains_key(more[m].0) && as_map(beside)[more[m].0] == said[m]);
    lemma_column_there(beside, more[m].0);
}

/// A column that is said to hold no list holds none beside aggregates.
proof fn lemma_beside_singles(
    t: Told,
    cols: Columns,
    row: Record,
    names: Seq<Text>,
    said: Seq<Value>,
)
    requires
        apart(cols),
        flat_row(row),
        agg_names(names),
        said.len() == names.len(),
        singles_hold(asked(t, cols, row)),
    ensures
        singles_hold(asked(t, cols, beside_row(row, names, said))),
{
    let beside = beside_row(row, names, said);
    let added = Seq::new(names.len(), |k: int| (names[k], said[k]));
    assert forall|i: int| 0 <= i < added.len() implies "$agg."@.is_prefix_of(
        (#[trigger] added[i]).0,
    ) by {
        assert("$agg."@.is_prefix_of(names[i]));
    }
    lemma_over_beside(row, added);
    assert forall|name: Text| said_single(cols, name) implies !(#[trigger] read(
        asked(t, cols, beside),
        name,
    ) is List) by {
        let s = stored(cols, name);
        lemma_stored_kinds(cols, name);
        assert(!"$agg."@.is_prefix_of(s));
        assert forall|i: int| 0 <= i < names.len() implies #[trigger] names[i] != s by {
            assert("$agg."@.is_prefix_of(names[i]));
        }
        super::super::stats_named::inline::looked::lemma_over_at(row, names, said, s);
        lemma_beside_reads(beside, s);
        lemma_flat_reads(row, s);
        assert(!(read(asked(t, cols, row), name) is List));
    }
}

/// A key is worth the same on a row with the aggregates beside it, and its term gives that
/// there.
#[verifier::spinoff_prover]
proof fn lemma_mid_key(
    before: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    h: How,
    w: World,
    at: Scope,
    row: Record,
    names: Seq<Text>,
    said: Seq<Value>,
    b: int,
    x: means::Term,
)
    requires
        is_read(h, w),
        keys_made(before, of, keys, false),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        0 <= b < of.by@.len(),
        says_term(keys[b].1.formal(), x),
        apart(cols_of(before.env)),
        flat_row(row),
        keys_beside(h.t, cols_of(before.env), of, row),
        agg_names(names),
        said.len() == names.len(),
        singles_hold(asked(h.t, cols_of(before.env), row)),
        at.row == beside_row(row, names, said),
    ensures
        term_gives(w, x, at, key_values(h.t, cols_of(before.env), of.by@)(row)[b]),
        key_values(h.t, cols_of(before.env), of.by@)(beside_row(row, names, said))[b] == key_values(
            h.t,
            cols_of(before.env),
            of.by@,
        )(row)[b],
{
    hide(is_read);
    hide(singles_hold);
    hide(key_made);
    let (t, cols) = (h.t, cols_of(before.env));
    let beside = beside_row(row, names, said);
    let f = of.by@[b];
    let rows = seq![Tuple { row: beside, behind: Set::empty() }];
    lemma_beside_singles(t, cols, row, names, said);
    assert(key_beside(t, cols, f.value, row, beside));
    assert(key_ready(t, cols, f));
    assert(key_made(before, keys[b], false, f));
    assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] rows[k]).row == beside by {}
    lemma_key_reads(before, keys[b], false, f, h, w, x, at, rows);
    assert(rows[0].row == at.row);
    assert(among(rows)(at.row));
    assert(within(at, at));
    lemma_beside_value(t, cols, f.value, row, names, said);
}

/// What the terms of the `map` are worth of a row with the aggregates beside it.
pub(in crate::esql) open spec fn mid_sets(
    t: Told,
    cols: Columns,
    of: Stats,
    picks: Seq<int>,
    aggs: Seq<means::Aggregate>,
    place: Seq<int>,
) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        window_vals(
            key_values(t, cols, of.by@)(row),
            picks,
            Seq::new(
                of.gives@.len(),
                |n: int|
                    one(
                        shown(
                            call_in(of.gives@[n].value),
                            column(Value::Map(row), aggs[place[n]].name),
                        ),
                    ),
            ),
        )
}

/// Whether a record is one of these rows with what aggregates say beside it, a count where its
/// field compares it with 0.
pub(in crate::esql) open spec fn is_mid(
    of: Stats,
    rows: Table,
    names: Seq<Text>,
    place: Seq<int>,
) -> spec_fn(Record) -> bool {
    |row: Record|
        exists|i: int, said: Seq<Value>|
            {
                &&& 0 <= i < rows.len()
                &&& said.len() == names.len()
                &&& row == #[trigger] beside_row(rows[i].row, names, said)
                &&& counts_well(of, place, said)
            }
}

/// Whether what the field compares with 0 is a count.
pub(in crate::esql) open spec fn counts_well(of: Stats, place: Seq<int>, said: Seq<Value>) -> bool {
    forall|n: int|
        #![trigger place[n]]
        0 <= n < of.gives@.len() && flags(call_in(of.gives@[n].value)) ==> said[place[n]] is Int
}

/// The term of a field takes the column of its aggregate.
#[verifier::spinoff_prover]
proof fn lemma_output_takes(
    l: Lower<'_>,
    of: Stats,
    made: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    place: Seq<int>,
    owner: Seq<int>,
    t: Told,
    aggs: Seq<means::Aggregate>,
    rows: Table,
    n: int,
    x: means::Term,
)
    requires
        l.aggs is Some,
        stats_ready(t, cols_of(l.aggs->Some_0.env), of),
        estimates_ok(t, cols_of(l.aggs->Some_0.env), of, rows),
        wide_so(l, made, terms_of(outputs), of.gives@, place, owner),
        outputs.len() == of.gives@.len(),
        aggs.len() == made.len(),
        forall|k: int|
            0 <= k < made.len() ==> name_in(made[k].formal()) == Some((#[trigger] aggs[k]).name),
        0 <= n < of.gives@.len(),
        says_term(outputs[n].1.term.formal(), x),
    ensures
        takes_column(t.env, x, call_in(of.gives@[n].value), aggs[place[n]].name),
{
    hide(written_call);
    hide(stats_ready);
    let cols = cols_of(l.aggs->Some_0.env);
    let f = of.gives@[n];
    let m = place[n];
    assert(terms_of(outputs)[n] == outputs[n].1.term.formal());
    assert(at_place(l, made[m].formal(), terms_of(outputs)[n], f));
    let c = call_in(f.value);
    let name = choose|name: Text| #[trigger]
        field_made(l, made[m].formal(), name, f) && takes_name(
            terms_of(outputs)[n],
            c,
            name,
            open_id(*l.aggs->Some_0, c),
        );
    assert(aggs[m].name == name) by {
        reveal(written_call);
    }
    assert(says_term(terms_of(outputs)[n], x));
    if !flags(c) && x is Open {
        assert(is_open(*l.aggs->Some_0, c));
        assert(orders_ok(t, cols, of));
        assert(!crate::told::second(t.env, order_name(cols, c.args@[0])));
    }
}

/// A term of the `map` gives its value on such a row.
#[verifier::spinoff_prover]
proof fn lemma_mid_term(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    set: Seq<(String, Term)>,
    picks: Seq<int>,
    place: Seq<int>,
    owner: Seq<int>,
    aggs: Seq<means::Aggregate>,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
    j: int,
    x: means::Term,
)
    requires
        is_read(h, w),
        keys_made(before, of, keys, false),
        l.aggs matches Some(a) && a.env == before.env,
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        estimates_ok(h.t, cols_of(before.env), of, rows),
        wide_so(l, made, terms_of(outputs), of.gives@, place, owner),
        outputs.len() == of.gives@.len(),
        set_made(set, keys, outputs, picks),
        names_differ(aggs),
        agg_names(names_of(aggs)),
        aggs.len() == made.len(),
        forall|k: int|
            0 <= k < made.len() ==> name_in(made[k].formal()) == Some((#[trigger] aggs[k]).name),
        apart(cols_of(before.env)),
        forall|i: int|
            0 <= i < rows.len() ==> flat_row((#[trigger] rows[i]).row) && in_order(rows[i].row)
                && keys_beside(h.t, cols_of(before.env), of, rows[i].row) && singles_hold(
                asked(h.t, cols_of(before.env), rows[i].row),
            ),
        is_mid(of, rows, names_of(aggs), place)(at.row),
        0 <= j < set.len(),
        says_term(set[j].1.formal(), x),
    ensures
        term_gives(w, x, at, mid_sets(h.t, cols_of(before.env), of, picks, aggs, place)(at.row)[j]),
{
    hide(is_read);
    hide(singles_hold);
    hide(stats_ready);
    hide(keys_beside);
    hide(keys_made);
    hide(estimates_ok);
    hide(flat_row);
    let (t, cols) = (h.t, cols_of(before.env));
    let names = names_of(aggs);
    let (i, said) = choose|i: int, said: Seq<Value>|
        {
            &&& 0 <= i < rows.len()
            &&& said.len() == names.len()
            &&& at.row == #[trigger] beside_row(rows[i].row, names, said)
            &&& counts_well(of, place, said)
        };
    let row = rows[i].row;
    let k = picks.len() as int;
    assert(keys.len() == of.by@.len()) by {
        reveal(keys_made);
    }
    if j < k {
        lemma_mid_key(before, of, keys, h, w, at, row, names, said, picks[j], x);
    } else {
        let n = j - k;
        let _ = outputs[n];
        assert(set[k + n].1.formal() == outputs[n].1.term.formal());
        lemma_output_takes(l, of, made, outputs, place, owner, t, aggs, rows, n, x);
        assert(0 <= place[n] < made.len()) by {
            reveal(wide_so);
        }
        lemma_beside_column(row, aggs, said, place[n]);
        assert(t.env == w.env) by {
            reveal(is_read);
        }
        lemma_takes_gives(w, x, call_in(of.gives@[n].value), aggs[place[n]].name, at);
    }
}

} // verus!
