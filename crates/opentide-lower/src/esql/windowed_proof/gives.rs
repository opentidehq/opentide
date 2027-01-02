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
    lemma_no_aggregates, lemma_window_apart, lemma_window_group, lemma_window_reads,
    lemma_window_table, lemma_window_terms, lemma_window_turned, said_well, stats_minds_no_sort,
    window_ready, window_rows_ok,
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
    group_said, inline_cols, inline_names, is_window_map, lemma_inline_cols, lemma_window_kept,
    lemma_window_other, lemma_window_singles, row_ready, window_row, window_vals,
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
        l.aggs matches Some(a) && a.is_grouped == (of.by@.len() > 0),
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
        l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0),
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

// The rows that come in, and those that come out --------------------------------------------
/// What the plan below gives is what [`row_given`] asks of each row: its keys are no lists, and
/// a key that the `map` does not set is the row's own column.
#[verifier::spinoff_prover]
proof fn lemma_given(
    before: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    picks: Seq<int>,
    terms: Seq<means::Term>,
    h: How,
    w: World,
    at: Scope,
    rows: Table,
    i: int,
)
    requires
        0 <= i < rows.len(),
        keys_made(before, of, keys, false),
        h.t.text == before.text@,
        stats_ready(h.t, cols_of(before.env), of),
        terms.len() == keys.len(),
        forall|b: int| 0 <= b < keys.len() ==> says_term(keys[b].1.formal(), #[trigger] terms[b]),
        forall|b: int|
            0 <= b < keys.len() ==> picks.contains(b) || is_own_column(#[trigger] keys[b]),
        singles(h.t, cols_of(before.env), rows),
        rows_ok(h.t, cols_of(before.env), of, rows),
        window_rows_ok(h.t, cols_of(before.env), of, rows),
        tidy_row(cols_of(before.env), rows[i].row),
        forall|here: Scope, k: int|
            within(here, at) && among(rows)(here.row) && 0 <= k < terms.len()
                ==> #[trigger] term_gives(
                w,
                terms[k],
                here,
                key_values(h.t, cols_of(before.env), of.by@)(here.row)[k],
            ),
        forall|k: int|
            #![trigger of.by@[k]]
            0 <= k < of.by@.len() ==> !(on(
                h.t,
                cols_of(before.env),
                rows[i].row,
                of.by@[k].value,
            ) is List),
    ensures
        row_given(h.t, cols_of(before.env), of, rows[i].row, picks),
{
    hide(key_made);
    hide(stats_ready);
    hide(singles_hold);
    let (t, cols) = (h.t, cols_of(before.env));
    let row = rows[i].row;
    lemma_no_aggregates(cols, row);
    assert(singles_hold(asked(t, cols, rows[i].row)));
    assert(stats_row_ok(t, cols, of, rows, rows[i].row));
    assert forall|b: int| #![trigger of.by@[b]] 0 <= b < of.by@.len() implies picks.contains(b)
        || one(value_at(row, doubled(title(t, of.by@[b])->Some_0))) == one(
        on(t, cols, row, of.by@[b].value),
    ) by {
        if !picks.contains(b) {
            let name = keys[b].0@;
            assert(is_own_column(keys[b]));
            assert(key_made(before, keys[b], false, of.by@[b]));
            assert(name == doubled(title(t, of.by@[b])->Some_0)) by {
                reveal(key_made);
            }
            assert(says_term(keys[b].1.formal(), terms[b]));
            lemma_own_read(keys[b].1.formal(), name, terms[b]);
            let here = at.on(0, row);
            assert(within(here, at) && here.row == rows[i].row);
            assert(among(rows)(here.row));
            let v = key_values(t, cols, of.by@)(row)[b];
            assert(term_gives(w, terms[b], here, v));
            let own = one(column(Value::Map(row), name));
            crate::told::lemma_plain_gives(w, terms[b], here, own);
            assert(v == own) by {
                reveal(crate::told::gives);
                assert(crate::told::alike(here, here));
            }
            lemma_flat_reads(row, name);
            super::super::columns_proof::lemma_one_one(value_at(row, name));
        }
    }
}

/// One row that comes out.
#[verifier::spinoff_prover]
proof fn lemma_done(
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
    i: int,
    out: Tuple,
    done: Tuple,
) -> (g: int)
    requires
        t.env == e,
        apart(cols),
        stats_ready(t, cols, of),
        single_keys(cols, of.by@),
        rows_ok(t, cols, of, rows),
        0 <= i < rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> row_given(t, cols, of, (#[trigger] rows[k]).row, picks),
        keys_beside(t, cols, of, rows[i].row),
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
        names_differ(aggs),
        agg_names(names_of(aggs)),
        partition.missing == Some(means::Choice::Set(MissingKey::Same)) || of.by@.len() == 0
            && partition.missing is None,
        partition.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, partition, key_values(t, cols, of.by@)), groups),
        is_window_map(t, of, set, picks, drop, names_of(aggs)),
        is_of_groups_told(e, rows, aggs, reads, onlys, groups, said, i, out),
        done == (Tuple {
            row: set_on(
                out.row,
                set,
                None,
                drop,
                mid_sets(t, cols, of, picks, aggs, place)(out.row),
            ),
            ..out
        }),
    ensures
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
            i,
            g,
            done,
        ),
        apart(inline_cols(t, cols, of)),
        tidy_row(inline_cols(t, cols, of), done.row),
        singles_hold(asked(t, inline_cols(t, cols, of), done.row)),
        forall|s: Text|
            sort_column(s) ==> #[trigger] value_at(done.row, s) == value_at(rows[i].row, s),
{
    hide(stats_ready);
    hide(rows_ok);
    hide(is_told);
    hide(is_grouped);
    hide(said_well);
    hide(keys_beside);
    hide(single_keys);
    hide(singles_hold);
    hide(keys_ok);
    hide(is_window_map);
    hide(inline_cols);
    let names = names_of(aggs);
    let row = rows[i].row;
    let g = choose|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i)
            && crate::told::groups::each::beside::is_beside_told(
            e,
            rows,
            aggs,
            reads,
            onlys,
            groups[g].rows,
            i,
            out,
            said[g],
        );
    assert(row_given(t, cols, of, rows[i].row, picks));
    assert(group_said(e, rows, aggs, place, reads, onlys, groups[g].rows, said[g])) by {
        assert forall|n: int| #![trigger place[n]] 0 <= n < place.len() implies is_told(
            e,
            aggs[place[n]],
            rows,
            counted(rows, groups[g].rows, onlys[place[n]]),
            reads[place[n]],
            said[g][place[n]],
        ) by {
            assert(is_of_field(t, cols, of, aggs, reads, onlys, n, place[n]));
            let _ = said[g][place[n]];
        }
    }
    assert forall|n: int, k: int|
        #![trigger rows[n], of.by@[k]]
        0 <= n < rows.len() && 0 <= k < of.by@.len() implies !(on(
        t,
        cols,
        rows[n].row,
        of.by@[k].value,
    ) is List) by {
        assert(row_given(t, cols, of, rows[n].row, picks));
    }
    lemma_window_group(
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
        g,
        said[g],
    );
    let added = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[g][k]));
    assert(added =~= Seq::new(names.len(), |k: int| (names[k], said[g][k])));
    assert(out.row == beside_row(row, names, said[g]));
    let own = key_values(t, cols, of.by@)(row);
    let values = fields_told(of, place, said[g]);
    let sets = mid_sets(t, cols, of, picks, aggs, place)(out.row);
    assert(sets =~= window_vals(own, picks, values)) by {
        assert forall|j: int| 0 <= j < sets.len() implies #[trigger] sets[j] == window_vals(
            own,
            picks,
            values,
        )[j] by {
            if j < picks.len() {
                let b = picks[j];
                assert(0 <= b < of.by@.len()) by {
                    reveal(is_window_map);
                }
                let f = of.by@[b];
                assert(key_ready(t, cols, f)) by {
                    reveal(stats_ready);
                }
                assert(key_beside(t, cols, f.value, row, out.row)) by {
                    reveal(keys_beside);
                    assert(out.row == beside_row(row, names, said[g]));
                }
                lemma_beside_value(t, cols, f.value, row, names, said[g]);
            } else {
                let n = j - picks.len();
                assert(is_of_field(t, cols, of, aggs, reads, onlys, n, place[n]));
                lemma_beside_column(row, aggs, said[g], place[n]);
            }
        }
    }
    lemma_row_ready(t, cols, of, row, names, said[g], place, set, picks, drop);
    lemma_window_kept(t, cols, of, row, names, said[g], set, picks, drop, own, values);
    lemma_inline_cols(t, cols, of);
    lemma_window_apart(cols, inline_cols(t, cols, of), inline_names(t, of));
    lemma_window_singles(t, cols, of, row, names, said[g], set, picks, drop, own, values);
    assert(done.row == window_row(row, names, said[g], set, picks, drop, own, values));
    assert forall|s: Text| sort_column(s) implies #[trigger] value_at(done.row, s) == value_at(
        row,
        s,
    ) by {
        lemma_sort_own(s);
        assert forall|k: int| 0 <= k < inline_names(t, of).len() implies doubled(
            #[trigger] inline_names(t, of)[k],
        ) != s by {}
        lemma_window_other(t, cols, of, row, names, said[g], set, picks, drop, own, values, s);
    }
    g
}

/// The names that a `map` drops are those of the aggregates, and what it sets is what
/// [`is_window_map`] says.
#[verifier::spinoff_prover]
proof fn lemma_mapped(
    before: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    picks: Seq<int>,
    t: Told,
    aggs: Seq<means::Aggregate>,
    sets: Seq<(Text, means::Term)>,
    gone: means::Naming,
)
    requires
        keys_made(before, of, keys, false),
        t.text == before.text@,
        outputs.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < of.gives@.len() ==> #[trigger] title(t, of.gives@[n]) == Some(outputs[n].0@),
        set_made(set, keys, outputs, picks),
        are_names(drop, made),
        aggs.len() == made.len(),
        forall|k: int|
            0 <= k < made.len() ==> name_in(made[k].formal()) == Some((#[trigger] aggs[k]).name),
        sets.len() == set.len(),
        forall|j: int| 0 <= j < set.len() ==> (#[trigger] sets[j]).0 == set[j].0@,
        gone.like.len() == 0,
        gone.names == drop.map_values(|n: String| n@),
    ensures
        is_window_map(t, of, sets, picks, gone, names_of(aggs)),
{
    let names = names_of(aggs);
    assert forall|j: int| 0 <= j < picks.len() implies 0 <= #[trigger] picks[j] < of.by@.len()
        && sets[j].0 == doubled(title(t, of.by@[picks[j]])->Some_0) by {
        let b = picks[j];
        assert(key_made(before, keys[b], false, of.by@[b]));
        assert(title(t, of.by@[b]) is Some);
        assert(sets[j].0 == set[j].0@);
    }
    assert forall|n: int| 0 <= n < of.gives@.len() implies sets[picks.len() + n].0 == doubled(
        title(t, #[trigger] of.gives@[n])->Some_0,
    ) by {
        assert(title(t, of.gives@[n]) == Some(outputs[n].0@));
        assert(sets[picks.len() + n].0 == set[picks.len() + n].0@);
    }
    assert(gone.names =~= names) by {
        assert forall|k: int| 0 <= k < names.len() implies #[trigger] gone.names[k] == names[k] by {
            assert(name_in(made[k].formal()) == Some(drop[k]@));
            assert(name_in(made[k].formal()) == Some(aggs[k].name));
        }
    }
}

/// The columns of the sorts before are as they were.
proof fn lemma_turns_stay(turns: Turns, before: Record, after: Record)
    requires
        named_turns(turns),
        flat_row(before),
        flat_row(after),
        forall|s: Text| sort_column(s) ==> #[trigger] value_at(after, s) == value_at(before, s),
    ensures
        turn_values(turns)(after) == turn_values(turns)(before),
{
    assert forall|k: int| 0 <= k < turns.len() implies one(
        column(Value::Map(after), (#[trigger] turns[k]).0),
    ) == one(column(Value::Map(before), turns[k].0)) by {
        lemma_flat_reads(before, turns[k].0);
        lemma_flat_reads(after, turns[k].0);
    }
    assert(turn_values(turns)(after) =~= turn_values(turns)(before));
}

/// What the `window` makes of a row is a row of these, with the aggregates beside it.
#[verifier::spinoff_prover]
proof fn lemma_is_mid(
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
    picks: Seq<int>,
    groups: Seq<Group>,
    i: int,
    made: Tuple,
)
    requires
        t.env == e,
        stats_ready(t, cols, of),
        rows_ok(t, cols, of, rows),
        0 <= i < rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> row_given(t, cols, of, (#[trigger] rows[k]).row, picks),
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
        is_of_groups(e, rows, aggs, reads, onlys, groups, i, made),
    ensures
        is_mid(of, rows, names_of(aggs), place)(made.row),
{
    hide(stats_ready);
    hide(rows_ok);
    hide(is_told);
    hide(is_grouped);
    let names = names_of(aggs);
    let g = choose|g: int|
        0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(i) && is_beside(
            e,
            rows,
            aggs,
            reads,
            onlys,
            groups[g].rows,
            i,
            made,
        );
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                e,
                aggs[k],
                rows,
                counted(rows, groups[g].rows, onlys[k]),
                reads[k],
                #[trigger] said[k],
            )) && made.row == over(
            rows[i].row,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|n: int, k: int|
        #![trigger rows[n], of.by@[k]]
        0 <= n < rows.len() && 0 <= k < of.by@.len() implies !(on(
        t,
        cols,
        rows[n].row,
        of.by@[k].value,
    ) is List) by {
        assert(row_given(t, cols, of, rows[n].row, picks));
    }
    assert forall|n: int| #![trigger place[n]] 0 <= n < place.len() implies is_told(
        e,
        aggs[place[n]],
        rows,
        counted(rows, groups[g].rows, onlys[place[n]]),
        reads[place[n]],
        said[place[n]],
    ) by {
        assert(is_of_field(t, cols, of, aggs, reads, onlys, n, place[n]));
        let _ = said[place[n]];
    }
    lemma_window_group(t, cols, of, rows, e, partition, aggs, place, reads, onlys, groups, g, said);
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::new(
        names.len(),
        |k: int| (names[k], said[k]),
    ));
    assert(made.row == beside_row(rows[i].row, names, said));
    assert(counts_well(of, place, said)) by {
        assert forall|n: int|
            #![trigger place[n]]
            0 <= n < of.gives@.len() && flags(
                call_in(of.gives@[n].value),
            ) implies said[place[n]] is Int by {
            assert(said_well(cols, call_in(of.gives@[n].value), said[place[n]]));
        }
    }
}

/// What the plan of such an `INLINE STATS` gives, wherever it is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_window_read(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    picks: Seq<int>,
    parts: Seq<Term>,
    options: Seq<(Text, Json)>,
    order: Order,
    window: Json,
    placed: Json,
    mapped: Json,
    r: Json,
    input: Json,
    h: How,
    turns: Turns,
    may: spec_fn(Flow) -> bool,
    q: means::Plan,
    w: World,
    at: Scope,
)
    requires
        keys_made(before, of, keys, false),
        l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0),
        l.text@ == before.text@,
        made_wide(l, made, terms_of(outputs), of.gives@),
        outputs.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < of.gives@.len() ==> #[trigger] title(h.t, of.gives@[n]) == Some(outputs[n].0@),
        set_made(set, keys, outputs, picks),
        are_names(drop, made),
        parts.len() == keys.len(),
        forall|k: int| 0 <= k < keys.len() ==> (#[trigger] parts[k]).formal() == keys[k].1.formal(),
        window_nodes(window, placed, mapped, r, input, parts, options, order, made, set, drop),
        gives(input, h, cols_of(before.env), false, turned(turns, may)),
        tidy(input, h, cols_of(before.env)),
        window_ready(h, before, input, of),
        single_keys(cols_of(before.env), of.by@),
        named_turns(turns),
        says_plan(r, q),
        is_read(h, w),
    ensures
        table(w, q, at) matches Ok(done) && singles(
            h.t,
            inline_cols(h.t, cols_of(before.env), of),
            done,
        ) && turned(turns, then(may, inline_step(h.t, of)))(
            Flow { cols: inline_cols(h.t, cols_of(before.env), of), rows: done, series: false },
        ) && apart(inline_cols(h.t, cols_of(before.env), of)) && forall|k: int|
            0 <= k < done.len() ==> tidy_row(
                inline_cols(h.t, cols_of(before.env), of),
                (#[trigger] done[k]).row,
            ),
{
    hide(stats_ready);
    hide(rows_ok);
    hide(is_read);
    hide(keys_made);
    hide(wide_so);
    hide(row_given);
    hide(is_of_field);
    hide(is_told);
    hide(is_grouped);
    hide(keys_beside);
    hide(singles_hold);
    hide(single_keys);
    hide(stats_minds_no_sort);
    hide(is_window_map);
    hide(inline_cols);
    hide(tidy_row);
    hide(set_made);
    hide(are_names);
    hide(turned);
    hide(inline_step);
    hide(comes_of);
    hide(crate::told::groups::each::read_each);
    let (t, cols) = (h.t, cols_of(before.env));
    let e = w.env;
    assert(t.env == w.env) by {
        reveal(is_read);
    }
    lemma_window_reads(window, placed, mapped, r, input, parts, options, order, made, set, drop, q);
    let over = *q->Map_input;
    let below = *over->Window_input;
    let partition = over->Window_partition;
    let aggs = over->Window_aggs;
    let (sets, gone) = (q->Map_set, q->Map_drop);
    let under = at.part(0);
    assert(gives_so(below, h, w, under.part(0), cols, false, turned(turns, may))) by {
        reveal(gives);
    }
    let rows = table(w, below, under.part(0))->Ok_0;
    let first = Flow { cols, rows, series: false };
    assert(rows_ok(t, cols, of, rows)) by {
        reveal(covers_stats);
    }
    assert(window_rows_ok(t, cols, of, rows)) by {
        reveal(covers_window);
    }
    assert(apart(cols) && forall|i: int|
        0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row)) by {
        reveal(tidy);
    }
    assert(keys.len() == of.by@.len()) by {
        reveal(keys_made);
    }
    assert forall|k: int| 0 <= k < keys.len() implies says_term(
        keys[k].1.formal(),
        #[trigger] partition.terms[k],
    ) by {
        assert(says_term(parts[k].formal(), partition.terms[k]));
    }
    let (place, reads, onlys) = lemma_window_terms(
        before,
        l,
        of,
        keys,
        false,
        made,
        terms_of(outputs),
        partition.terms,
        aggs,
        h,
        w,
        under,
        rows,
    );
    let owner = choose|owner: Seq<int>| #[trigger]
        wide_so(l, made, terms_of(outputs), of.gives@, place, owner);
    assert(super::super::stats_made::names_apart(made)) by {
        reveal(wide_so);
    }
    lemma_names_read(made, aggs);
    let names = names_of(aggs);
    assert(agg_names(names)) by {
        assert forall|i: int| 0 <= i < names.len() implies "$agg."@.is_prefix_of(
            #[trigger] names[i],
        ) by {
            assert("$agg."@.is_prefix_of(aggs[i].name));
        }
        assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
            != #[trigger] names[j] by {
            assert(aggs[i].name != aggs[j].name);
        }
    }
    lemma_mapped(before, of, keys, made, outputs, set, drop, picks, t, aggs, sets, gone);
    assert forall|i: int| 0 <= i < rows.len() implies row_given(
        t,
        cols,
        of,
        (#[trigger] rows[i]).row,
        picks,
    ) by {
        assert forall|b: int| 0 <= b < keys.len() implies picks.contains(b) || is_own_column(
            #[trigger] keys[b],
        ) by {
            reveal(set_made);
        }
        lemma_given(before, of, keys, picks, partition.terms, h, w, under, rows, i);
    }
    let values = key_values(t, cols, of.by@);
    let good = among(rows);
    let worth = mid_sets(t, cols, of, picks, aggs, place);
    let mid = is_mid(of, rows, names, place);
    assert(estimates_ok(t, cols, of, rows)) by {
        reveal(rows_ok);
    }
    assert forall|i: int| 0 <= i < rows.len() implies flat_row((#[trigger] rows[i]).row)
        && in_order(rows[i].row) && keys_beside(t, cols, of, rows[i].row) && singles_hold(
        asked(t, cols, rows[i].row),
    ) by {}
    assert forall|here: Scope, k: int|
        within(here, at) && mid(here.row) && 0 <= k < sets.len() implies #[trigger] term_gives(
        w,
        sets[k].1,
        here,
        worth(here.row)[k],
    ) by {
        assert(says_term(set[k].1.formal(), sets[k].1));
        lemma_mid_term(
            before,
            l,
            of,
            keys,
            made,
            outputs,
            set,
            picks,
            place,
            owner,
            aggs,
            h,
            w,
            here,
            rows,
            k,
            sets[k].1,
        );
    }
    assert forall|groups: Seq<Group>, i: int, t2: Tuple|
        #![trigger is_of_groups(w.env, rows, aggs, reads, onlys, groups, i, t2)]
        is_grouped(rows, keys_by(w.env, partition, values), groups) && 0 <= i < rows.len()
            && is_of_groups(w.env, rows, aggs, reads, onlys, groups, i, t2) implies mid(t2.row) by {
        lemma_is_mid(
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
            picks,
            groups,
            i,
            t2,
        );
    }
    let (groups, which, out, said) = lemma_window_table(
        w,
        q,
        at,
        values,
        reads,
        onlys,
        good,
        worth,
        mid,
    );
    let done = table(w, q, at)->Ok_0;
    let after = inline_cols(t, cols, of);
    assert forall|k: int| #![trigger done[k]] 0 <= k < done.len() implies {
        &&& 0 <= which[k] < rows.len()
        &&& exists|g: int| #[trigger]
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
                sets,
                picks,
                gone,
                groups,
                said,
                which[k],
                g,
                done[k],
            )
        &&& apart(after)
        &&& tidy_row(after, done[k].row)
        &&& singles_hold(asked(t, after, done[k].row))
        &&& turn_values(turns)(done[k].row) == turn_values(turns)(rows[which[k]].row)
    } by {
        let _ = out[k];
        let i = which[k];
        assert(0 <= i < rows.len());
        let g = lemma_done(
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
            sets,
            picks,
            gone,
            groups,
            said,
            i,
            out[k],
            done[k],
        );
        assert(flat_row(rows[i].row) && flat_row(done[k].row)) by {
            assert(tidy_row(cols, rows[i].row) && tidy_row(after, done[k].row));
            reveal(tidy_row);
        }
        lemma_turns_stay(turns, rows[i].row, done[k].row);
    }
    let from = Seq::new(
        done.len(),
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
                    sets,
                    picks,
                    gone,
                    groups,
                    said,
                    which[k],
                    g,
                    done[k],
                ),
    );
    let last = Flow { cols: after, rows: done, series: false };
    assert forall|f: Seq<int>| #[trigger] is_order(f, last.rows.len()) implies inline_step(t, of)(
        Flow { rows: in_turn(first.rows, Seq::new(f.len(), |k: int| which[f[k]])), ..first },
        Flow { rows: in_turn(last.rows, f), ..last },
    ) by {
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
            sets,
            picks,
            gone,
            groups,
            said,
            which[k],
            from[k],
            done[k],
        ) by {}
        lemma_window_step(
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
            sets,
            picks,
            gone,
            groups,
            said,
            which,
            from,
            done,
            f,
        );
    }
    lemma_window_turned(turns, may, inline_step(t, of), first, last, which);
    assert(apart(after)) by {
        reveal(tidy);
        lemma_inline_cols(t, cols, of);
        lemma_window_apart(cols, inline_cols(t, cols, of), inline_names(t, of));
    }
}

/// What the plan of such an `INLINE STATS` gives, and that its rows are as every row is.
pub(in crate::esql) proof fn lemma_window_gives(
    before: Lower<'_>,
    l: Lower<'_>,
    of: Stats,
    keys: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    outputs: Seq<(String, Val)>,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    picks: Seq<int>,
    parts: Seq<Term>,
    options: Seq<(Text, Json)>,
    order: Order,
    window: Json,
    placed: Json,
    mapped: Json,
    r: Json,
    input: Json,
    h: How,
    more: How,
    turns: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        keys_made(before, of, keys, false),
        l.aggs matches Some(a) && a.env == before.env && a.is_grouped == (of.by@.len() > 0),
        l.text@ == before.text@,
        made_wide(l, made, terms_of(outputs), of.gives@),
        outputs.len() == of.gives@.len(),
        forall|n: int|
            0 <= n < of.gives@.len() ==> #[trigger] title(h.t, of.gives@[n]) == Some(outputs[n].0@),
        set_made(set, keys, outputs, picks),
        are_names(drop, made),
        parts.len() == keys.len(),
        forall|k: int| 0 <= k < keys.len() ==> (#[trigger] parts[k]).formal() == keys[k].1.formal(),
        window_nodes(window, placed, mapped, r, input, parts, options, order, made, set, drop),
        gives(input, h, cols_of(before.env), false, turned(turns, may)),
        tidy(input, h, cols_of(before.env)),
        window_ready(h, before, input, of),
        single_keys(cols_of(before.env), of.by@),
        named_turns(turns),
        more.t == h.t,
        h.named.is_prefix_of(more.named),
    ensures
        gives(
            r,
            more,
            inline_cols(h.t, cols_of(before.env), of),
            false,
            turned(turns, then(may, inline_step(h.t, of))),
        ),
        tidy(r, more, inline_cols(h.t, cols_of(before.env), of)),
{
    hide(inline_cols);
    hide(window_ready);
    hide(tidy_row);
    hide(apart);
    hide(turned);
    hide(is_read);
    let after = inline_cols(h.t, cols_of(before.env), of);
    assert forall|q: means::Plan, w: World, at: Scope|
        says_plan(r, q) && is_read(more, w) implies #[trigger] gives_so(
        q,
        more,
        w,
        at,
        after,
        false,
        turned(turns, then(may, inline_step(h.t, of))),
    ) by {
        lemma_read_less(h, more, w);
        lemma_window_read(
            before,
            l,
            of,
            keys,
            made,
            outputs,
            set,
            drop,
            picks,
            parts,
            options,
            order,
            window,
            placed,
            mapped,
            r,
            input,
            h,
            turns,
            may,
            q,
            w,
            at,
        );
    }
    reveal(gives);
    assert forall|q: means::Plan, w: World, at: Scope|
        #![trigger table(w, q, at)]
        says_plan(r, q) && is_read(more, w) implies (table(w, q, at) matches Ok(rows) ==> forall|
        i: int,
    |
        0 <= i < rows.len() ==> tidy_row(after, (#[trigger] rows[i]).row)) by {
        lemma_read_less(h, more, w);
        lemma_window_read(
            before,
            l,
            of,
            keys,
            made,
            outputs,
            set,
            drop,
            picks,
            parts,
            options,
            order,
            window,
            placed,
            mapped,
            r,
            input,
            h,
            turns,
            may,
            q,
            w,
            at,
        );
    }
    assert(apart(after)) by {
        reveal(tidy);
        assert(apart(cols_of(before.env)) && stats_ready(h.t, cols_of(before.env), of)) by {
            reveal(window_ready);
        }
        lemma_inline_cols(h.t, cols_of(before.env), of);
        lemma_window_apart(cols_of(before.env), after, inline_names(h.t, of));
    }
    reveal(tidy);
}

} // verus!
