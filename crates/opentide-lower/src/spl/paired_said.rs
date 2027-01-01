//! That a plan which pairs the rows of two tables gives what the meaning says of `join`.
//!
//! The theorem is [`lemma_paired`], which `paired` calls, and [`lemma_join`] says it in the
//! words of the meaning.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, paired};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, holds, one, over, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_left_row, lemma_one_twice, lemma_reads_itself, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::expression::{as_splunk_holds, asked};
#[cfg(verus_keep_ghost)]
use super::firsts::{first_each, whole_key};
#[cfg(verus_keep_ghost)]
use super::flattened::{
    flat_cols, flat_column, flat_from, flat_key, is_counted, is_taken, is_there, key_column,
    lists_named, stands_for,
};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_a_flow, lemma_asked, may_run,
    names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
#[cfg(verus_keep_ghost)]
use super::joined::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{
    Joining, flat, join_command, join_key, join_many, join_place, join_start, joined_cols,
    joined_field, joined_row, joining, made_in_some, partners, partners_of, same_field,
    same_fields, taken_rows, text_in_all,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, field_of, first_rows, internal};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{honest, keys_said, like};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Layout, can_hold, column_of, field, is_arrival, known_of, may_have, place_of, read,
};
#[cfg(verus_keep_ghost)]
use super::paired::{clash_of, is_joint, is_pairing, joined_column, times_apart};
#[cfg(verus_keep_ghost)]
use super::partners::{few_from, few_rows, is_key, key_texts, lemma_first_of_key, lemma_text_keys};
#[cfg(verus_keep_ghost)]
use super::plain::{Pipeline, Stage};
#[cfg(verus_keep_ghost)]
use super::shuffled::{
    Sides, becomes, before_it, joins, lemma_place, lemma_shuffled, side_by_side, sides, stands_at,
    with_partners,
};
#[cfg(verus_keep_ghost)]
use super::table::{Table, any_text, reads};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{each_equal, equal, is_node, lemma_join_says, lemma_set};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::applied::lemma_keys;
#[cfg(verus_keep_ghost)]
use crate::told::arranged::{arranged, lemma_order_has};
#[cfg(verus_keep_ghost)]
use crate::told::deduped::lemma_kept_alike;
#[cfg(verus_keep_ghost)]
use crate::told::joined::{is_pair, lemma_join_pairs, lemma_pair_columns};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_node, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::{Clash, JoinKind, MissingKey};

verus! {

// ---- What is said of the tables
/// Whether a table is what `join` gives of two, where no field of them holds a list of nothing
/// and the lowering knows the name of each column of the subsearch that holds a list.
pub(in crate::spl) open spec fn is_joined(
    s: Searched,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Joining,
    before: Flow,
    sub: Flow,
    after: Flow,
) -> bool {
    (forall|i: int| 0 <= i < before.rows.len() ==> is_there(#[trigger] before.rows[i])) && (forall|
        i: int,
    |
        0 <= i < sub.rows.len() ==> is_there(#[trigger] sub.rows[i]) && lists_named(
            s,
            sub.cols,
            listed,
            sub.rows[i],
        )) ==> joins_so(s, fields, how, before, sub, after)
}

/// What the meaning asks of a `join`.
pub(in crate::spl) open spec fn joins_so(
    s: Searched,
    fields: Seq<Text>,
    how: Joining,
    before: Flow,
    sub: Flow,
    after: Flow,
) -> bool {
    &&& joined_cols(before.cols, sub.cols, after)
    &&& after.rows.len() == join_start(s, before, sub, fields, how, before.rows.len() as int)
    &&& forall|n: int, k: int|
        0 <= n < before.rows.len() ==> joins_at(
            s,
            fields,
            how,
            before,
            sub,
            after,
            n,
            k,
            #[trigger] join_place(s, before, sub, fields, how, n, k),
        )
}

/// What it asks of the row at a place: that it is the `k`th of what the `n`th row becomes.
pub(in crate::spl) open spec fn joins_at(
    s: Searched,
    fields: Seq<Text>,
    how: Joining,
    before: Flow,
    sub: Flow,
    after: Flow,
    n: int,
    k: int,
    place: int,
) -> bool {
    let a = before.rows[n];
    let found = partners_of(s, before.cols, sub, fields, how.most, a);
    let row = after.rows[place];
    if 0 <= k < found.len() {
        joined_row(s, before.cols, sub.cols, fields, how.over, a, found[k], after.cols, row)
    } else {
        k == 0 && how.left ==> same_fields(before.cols, a, after.cols, row)
    }
}

/// The tables that `join` gives of two that are allowed.
pub(in crate::spl) open spec fn joined_from(
    whole: Whole,
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow, sub: Flow| #[trigger]
            x(g, before) && #[trigger] y(g, sub) && before.cols == a && sub.cols == b && is_joined(
                asks_of(g, whole),
                listed,
                fields,
                how.says(),
                before,
                sub,
                after,
            )
}

/// That is what `join` gives.
pub(in crate::spl) proof fn lemma_join(
    s: Searched,
    of: Stage,
    pipeline: Pipeline,
    fields: Vec<String>,
    how: Asked,
    before: Flow,
    sub: Flow,
    after: Flow,
)
    requires
        joining(of) == Some(how.says()),
        fields@.len() > 0 && keys_said(texts_of(fields@)),
        joins_so(s, texts_of(fields@), how.says(), before, sub, after),
    ensures
        join_command(s, of, Some(pipeline), fields, sub, false, before, after),
{
    let names = super::meaning::stages::rows::texts_of(fields@);
    assert(names =~= texts_of(fields@));
    let of_two = how.says();
    assert forall|n: int, k: int| 0 <= n < before.rows.len() implies joins_at(
        s,
        names,
        of_two,
        before,
        sub,
        after,
        n,
        k,
        #[trigger] join_place(s, before, sub, names, of_two, n, k),
    ) by {}
}

// ---- The keys
/// Whether a term is worth the key of a field on each row that `flattened` made.
pub(in crate::spl) open spec fn is_other_key(
    me: Lowering,
    right: Table,
    name: Text,
    term: Term,
) -> bool {
    forall|w: World, here: Scope| #[trigger]
        asked(me, right, on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row), w, here)
            ==> worth(
            w,
            term,
            here,
            flat_key(asks_of(ground(w), me.whole()), cols_of(right), here.row, name),
        )
}

/// The column that has the key of a field whose name begins with `_`.
pub(in crate::spl) proof fn lemma_read_key(me: Lowering, right: Table, name: Text, term: Term)
    requires
        internal(name),
        reads(term, key_column(name)),
    ensures
        is_other_key(me, right, name, term),
{
}

/// The key of any other.
pub(in crate::spl) proof fn lemma_field_key(me: Lowering, right: Table, name: Text, term: Term)
    requires
        !internal(name),
        is_key(me, right, name, term),
    ensures
        is_other_key(me, right, name, term),
{
}

/// The keys of a row that `flattened` made.
pub(in crate::spl) open spec fn flat_keys(
    s: Searched,
    cols: Layout,
    fields: Seq<Text>,
    row: Record,
) -> Seq<Value> {
    fields.map_values(|name: Text| flat_key(s, cols, row, name))
}

// ---- The columns of a pair
/// A row with the columns of another over it.
proof fn lemma_over_plain(row: Record, set: Record)
    requires
        is_plain_row(row),
        forall|i: int| 0 <= i < set.len() ==> is_flat(one((#[trigger] set[i]).1)),
    ensures
        is_plain_row(over(row, set)),
    decreases set.len(),
{
    if set.len() > 0 {
        let rest = set.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies is_flat(one((#[trigger] rest[i]).1)) by {
            assert(rest[i] == set[i]);
        }
        lemma_over_plain(row, rest);
        assert(set.last() == set[set.len() - 1]);
        lemma_written(over(row, rest), set.last().0, set.last().1);
    }
}

/// What a plain row has at a place.
proof fn lemma_plain_at(row: Record, i: int)
    requires
        is_plain_row(row),
        0 <= i < row.len(),
    ensures
        is_flat(one(row[i].1)),
{
    lemma_value_there(row, i);
}

/// The value of a column is the one at its place, the names going up.
proof fn lemma_value_there(row: Record, i: int)
    requires
        opentide_semantics::value::in_order(row),
        0 <= i < row.len(),
    ensures
        opentide_semantics::env::as_map(row).contains_key(row[i].0),
        opentide_semantics::env::as_map(row)[row[i].0] == row[i].1,
{
    lemma_place_of(row, i);
    lemma_keys(row, row[i].0);
}

/// A name that goes up stands once.
proof fn lemma_place_of(row: Record, i: int)
    requires
        opentide_semantics::value::in_order(row),
        0 <= i < row.len(),
    ensures
        opentide_semantics::value::place(row, row[i].0) == i,
    decreases row.len(),
{
    let m = row.len() - 1;
    assert(row.last() == row[m]);
    if i < m {
        let rest = row.drop_last();
        assert(rest[i] == row[i]);
        lemma_no_text_before(row[i].0);
        assert(opentide_semantics::value::texts(row[i].0, row[m].0) is Before);
        lemma_place_of(rest, i);
    }
}

/// A text does not come before itself.
proof fn lemma_no_text_before(a: Text)
    ensures
        !(opentide_semantics::value::texts(a, a) is Before),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_no_text_before(a.skip(1));
    }
}

/// The columns of two plain rows are a plain row.
proof fn lemma_merged_plain(row: Record, wins: Record)
    requires
        is_plain_row(row),
        is_plain_row(wins),
    ensures
        is_plain_row(merged(row, wins)),
{
    let keep = |c: (Text, Value)| !(value_at(wins, c.0) is Missing) || !holds(row, c.0);
    let set = wins.filter(keep);
    crate::told::applied::lemma_filter_in_order(wins, keep);
    assert forall|i: int| 0 <= i < set.len() implies is_flat(one((#[trigger] set[i]).1)) by {
        let q = choose|q: int| 0 <= q < wins.len() && #[trigger] wins[q] == set[i];
        lemma_plain_at(wins, q);
    }
    lemma_over_plain(row, set);
}

/// A column of a pair: the value of the row that wins, or the other's where that has none.
pub(in crate::spl) proof fn lemma_pair_cell(x: Record, y: Record, clash: Clash)
    requires
        is_plain_row(x),
        is_plain_row(y),
    ensures
        is_plain_row(paired(x, y, clash)),
        forall|name: Text| #[trigger]
            cell(paired(x, y, clash), name) == if clash is Right {
                if cell(y, name) is Missing {
                    cell(x, name)
                } else {
                    cell(y, name)
                }
            } else {
                if cell(x, name) is Missing {
                    cell(y, name)
                } else {
                    cell(x, name)
                }
            },
{
    let both = paired(x, y, clash);
    if clash is Right {
        lemma_merged_plain(x, y);
    } else {
        lemma_merged_plain(y, x);
    }
    assert forall|name: Text| #[trigger]
        cell(both, name) == if clash is Right {
            if cell(y, name) is Missing {
                cell(x, name)
            } else {
                cell(y, name)
            }
        } else {
            if cell(x, name) is Missing {
                cell(y, name)
            } else {
                cell(x, name)
            }
        } by {
        lemma_pair_columns(x, y, clash, name);
        lemma_cell_value(both, name);
        lemma_cell_value(x, name);
        lemma_cell_value(y, name);
    }
}

/// A cell is what is under its name.
proof fn lemma_cell_value(row: Record, name: Text)
    ensures
        cell(row, name) == value_at(row, name),
{
    lemma_keys(row, name);
    opentide_semantics::demand::lemma_place(row, name);
}

// ---- One row
/// What is known of the columns of two tables that are joined.
pub(in crate::spl) open spec fn can_join(a: Layout, b: Layout, r: Layout, to: Layout) -> bool {
    &&& times_apart(a, b)
    &&& flat_cols(a, b, r)
    &&& is_joint(a, r, to)
    &&& a.elements == Map::<Text, Text>::empty()
}

/// A column of the joined table holds what either row has there.
#[verifier::spinoff_prover]
proof fn lemma_holds_either(
    a: Layout,
    b: Layout,
    r: Layout,
    to: Layout,
    name: Text,
    v: Value,
    left: bool,
)
    requires
        can_join(a, b, r, to),
        to.known.contains_key(name),
        ({
            let from = if left {
                a
            } else {
                r
            };
            &&& from.known.contains_key(name) ==> can_hold(from.known[name], v)
            &&& !from.known.contains_key(name) ==> can_hold(any_text(), v)
            &&& may_have(from, name) || v is Missing
            &&& internal(name) && !left ==> v is Missing
            &&& name == "_time"@ && a.clock is Own ==> v is Missing
        }),
    ensures
        can_hold(to.known[name], v),
{
    super::flattened::lemma_internal_times();
    if !(v is Missing) {
        assert(to.known[name] == joined_column(a, r, name));
        if internal(name) {
            assert(!r.known.contains_key(name));
            assert(a.known.contains_key(name));
        } else {
            assert(known_of(a, name) == if a.known.contains_key(name) {
                a.known[name]
            } else {
                any_text()
            });
            assert(known_of(r, name) == if r.known.contains_key(name) {
                r.known[name]
            } else {
                any_text()
            });
            if r.known.contains_key(name) {
                assert(r.known[name] == flat_column(a, b, name));
            }
        }
    }
}

/// A row of the first table, alone or with a partner, is one of the joined table.
#[verifier::spinoff_prover]
proof fn lemma_row_of_both(
    g: Ground,
    of: Whole,
    a: Layout,
    b: Layout,
    r: Layout,
    to: Layout,
    x: Record,
    y: Record,
    row: Record,
)
    requires
        can_join(a, b, r, to),
        is_row(g, of, a, x),
        is_row(g, of, r, y),
        is_plain_row(row),
        cell(y, "$time"@) is Missing && cell(y, "$arrived"@) is Missing,
        cell(y, "_time"@) is Missing && cell(y, "_indextime"@) is Missing,
        forall|name: Text| internal(name) ==> #[trigger] at(y, column_of(name)) is Missing,
        forall|name: Text| #[trigger]
            cell(row, name) == cell(x, name) || cell(row, name) == cell(y, name),
        cell(row, "$time"@) == cell(x, "$time"@),
        cell(row, "$arrived"@) == cell(x, "$arrived"@),
    ensures
        is_row(g, of, to, row),
{
    let s = asks_of(g, of);
    let (ox, oy, on) = (on_row(s, a, x), on_row(s, r, y), on_row(s, to, row));
    super::flattened::lemma_internal_times();
    assert forall|name: Text| #[trigger]
        at(row, name) == at(x, name) || at(row, name) == at(y, name) by {
        lemma_reads_itself(row, name);
        lemma_reads_itself(x, name);
        lemma_reads_itself(y, name);
    }
    lemma_reads_itself(row, "$time"@);
    lemma_reads_itself(x, "$time"@);
    lemma_reads_itself(row, "$arrived"@);
    lemma_reads_itself(x, "$arrived"@);
    assert forall|name: Text| #[trigger] read(on, name) == at(row, name) by {}
    assert forall|name: Text| #[trigger] read(ox, name) == at(x, name) by {}
    assert forall|name: Text| #[trigger] read(oy, name) == at(y, name) by {}
    assert(is_arrival(to, "_indextime"@) == is_arrival(a, "_indextime"@));
    assert forall|name: Text| #[trigger] to.known.contains_key(name) implies can_hold(
        to.known[name],
        read(on, column_of(name)),
    ) by {
        let v = at(row, column_of(name));
        let left = v == at(x, column_of(name));
        assert(read(ox, column_of(name)) == at(x, column_of(name)));
        assert(read(oy, column_of(name)) == at(y, column_of(name)));
        lemma_reads_itself(x, "_time"@);
        lemma_holds_either(a, b, r, to, name, v, left);
    }
    assert forall|name: Text| !#[trigger] may_have(to, name) implies read(
        on,
        column_of(name),
    ) is Missing by {
        assert(!may_have(a, name));
        assert(!may_have(r, name));
        assert(read(ox, column_of(name)) is Missing);
        assert(read(oy, column_of(name)) is Missing);
        assert(at(row, column_of(name)) == at(x, column_of(name)) || at(row, column_of(name)) == at(
            y,
            column_of(name),
        ));
    }
    assert forall|name: Text| !to.known.contains_key(name) implies can_hold(
        any_text(),
        #[trigger] read(on, column_of(name)),
    ) by {
        assert(!a.known.contains_key(name) && !r.known.contains_key(name));
        assert(can_hold(any_text(), read(ox, column_of(name))));
        assert(can_hold(any_text(), read(oy, column_of(name))));
        assert(at(row, column_of(name)) == at(x, column_of(name)) || at(row, column_of(name)) == at(
            y,
            column_of(name),
        ));
    }
    assert forall|name: Text| is_flat(#[trigger] read(on, name)) by {
        assert(is_flat(read(ox, name)) && is_flat(read(oy, name)));
        assert(at(row, name) == at(x, name) || at(row, name) == at(y, name));
    }
    assert(laid_out(on));
    assert forall|name: Text| as_splunk_holds(#[trigger] field(on, name)) by {
        let place = place_of(to, name);
        assert(place_of(a, name) == place);
        assert(field(on, name) == at(row, place));
        assert(as_splunk_holds(field(ox, name)));
        assert(as_splunk_holds(field(oy, name)));
        assert(field(ox, name) == at(x, place));
        if name != "_time"@ && name != "_indextime"@ {
            assert(place == column_of(name));
            assert(place_of(r, name) == place);
            assert(field(oy, name) == at(y, place));
        } else {
            assert(at(y, "_time"@) is Missing) by {
                assert(at(y, column_of("_time"@)) is Missing);
            }
            assert(at(y, "_indextime"@) is Missing) by {
                assert(at(y, column_of("_indextime"@)) is Missing);
            }
        }
        assert(at(row, place) == at(x, place) || at(row, place) == at(y, place));
    }
    assert(super::flows::has_one_time(to, row)) by {
        assert(cell(row, "_time"@) == cell(x, "_time"@) || cell(row, "_time"@) == cell(
            y,
            "_time"@,
        ));
        assert(cell(row, "_indextime"@) == cell(x, "_indextime"@) || cell(row, "_indextime"@)
            == cell(y, "_indextime"@));
    }
}

/// A row with a partner is what the meaning says of it.
#[verifier::spinoff_prover]
proof fn lemma_joined_row(
    s: Searched,
    a: Layout,
    b: Layout,
    r: Layout,
    to: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    x: Record,
    sub: Record,
    y: Record,
)
    requires
        can_join(a, b, r, to),
        is_plain_row(x),
        is_plain_row(y),
        stands_for(s, b, listed, fields, sub, r, y),
        is_there(x) && is_there(sub) && lists_named(s, b, listed, sub),
    ensures
        joined_row(s, a, b, fields, how.over, x, sub, to, paired(x, y, clash_of(how))),
{
    let row = paired(x, y, clash_of(how));
    lemma_pair_cell(x, y, clash_of(how));
    super::flattened::lemma_internal_times();
    lemma_reads_itself(row, "$time"@);
    lemma_reads_itself(x, "$time"@);
    let late = place_of(a, "_indextime"@);
    assert(place_of(to, "_indextime"@) == late);
    lemma_reads_itself(row, late);
    lemma_reads_itself(x, late);
    assert(at(row, late) == at(x, late));
    assert forall|name: Text|
        name != "_time"@ && name != "_indextime"@ || name == "_time"@ && !(
        to.clock is Own) implies joined_field(
        s,
        a,
        b,
        fields,
        how.over,
        x,
        sub,
        name,
        #[trigger] at(row, column_of(name)),
    ) by {
        let c = column_of(name);
        let (mine, other) = (field_of(s, a, x, name), field_of(s, b, sub, name));
        lemma_reads_itself(row, c);
        lemma_reads_itself(x, c);
        lemma_reads_itself(y, c);
        assert(mine == at(x, c));
        assert(is_taken(name, other, at(y, c)));
        assert(at(y, c) is Missing ==> cell(y, c) is Missing);
        assert(at(x, c) is Missing ==> cell(x, c) is Missing);
        assert(one(Value::Missing) is Missing);
    }
}

// ---- The partners
/// The tests of two lists that say the same of the rows at each place keep the same places.
proof fn lemma_kept_places(
    a: Seq<Record>,
    b: Seq<Record>,
    f: spec_fn(Record) -> bool,
    h: spec_fn(Record) -> bool,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> f(#[trigger] a[i]) == h(b[i]),
    ensures
        a.filter(f).len() == b.filter(h).len(),
        forall|k: int|
            #![trigger a.filter(f)[k]]
            0 <= k < a.filter(f).len() ==> stands_there(a, b, a.filter(f)[k], b.filter(h)[k]),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let (p, q) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < p.len() implies f(#[trigger] p[i]) == h(q[i]) by {
            assert(p[i] == a[i] && q[i] == b[i]);
        }
        lemma_kept_places(p, q, f, h);
        let m = a.len() - 1;
        assert(a.last() == a[m] && b.last() == b[m]);
        assert forall|k: int|
            #![trigger a.filter(f)[k]]
            0 <= k < a.filter(f).len() implies stands_there(
            a,
            b,
            a.filter(f)[k],
            b.filter(h)[k],
        ) by {
            if k < p.filter(f).len() {
                assert(a.filter(f)[k] == p.filter(f)[k] && b.filter(h)[k] == q.filter(h)[k]);
                let i = choose|i: int|
                    0 <= i < p.len() && #[trigger] p[i] == p.filter(f)[k] && q[i] == q.filter(h)[k];
                assert(a[i] == p[i] && b[i] == q[i]);
            } else {
                assert(a[m] == a.filter(f)[k] && b[m] == b.filter(h)[k]);
            }
        }
    }
}

/// Whether two rows stand at one place of two lists.
spec fn stands_there(a: Seq<Record>, b: Seq<Record>, x: Record, y: Record) -> bool {
    exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == x && b[i] == y
}

/// The rows of a subsearch that are left have the partners of each row.
#[verifier::spinoff_prover]
proof fn lemma_few_partners(
    s: Searched,
    a: Layout,
    sub: Flow,
    fields: Seq<Text>,
    most: nat,
    x: Record,
)
    ensures
        few_rows(s, fields, most, sub).filter(|y: Record| partners(s, a, sub.cols, fields, x, y))
            == partners_of(s, a, sub, fields, most, x),
{
    hide(join_key);
    let all = taken_rows(sub);
    let meets = |y: Record| partners(s, a, sub.cols, fields, x, y);
    if most > 0 {
        let of = |row: Record| key_texts(s, sub.cols, fields, row);
        let key = |row: Record| whole_key(of(row));
        let mine = key_texts(s, a, fields, x);
        let k = as_keys(mine);
        let has = |row: Record| key(row) == Some(k);
        assert forall|y: Record| #[trigger] has(y) == meets(y) by {
            lemma_same_texts(s, a, sub.cols, fields, x, y);
        }
        lemma_first_of_key(all, key, most, k);
        let few = few_rows(s, fields, most, sub);
        assert(few == first_each(all, of, most));
        lemma_kept_alike(few, has, meets);
        lemma_kept_alike(all, has, meets);
        assert(has =~= meets);
        assert(few.filter(has) == first_rows(all.filter(has), most));
    }
}

/// Rows are partners where the texts of their keys are the same.
proof fn lemma_same_texts(
    s: Searched,
    a: Layout,
    b: Layout,
    fields: Seq<Text>,
    x: Record,
    y: Record,
)
    ensures
        partners(s, a, b, fields, x, y) <==> as_keys(key_texts(s, a, fields, x)) == as_keys(
            key_texts(s, b, fields, y),
        ),
        whole_key(key_texts(s, b, fields, y)) == Some(as_keys(key_texts(s, b, fields, y))),
{
    hide(join_key);
    let (p, q) = (key_texts(s, a, fields, x), key_texts(s, b, fields, y));
    lemma_text_keys(p, q);
    if partners(s, a, b, fields, x, y) {
        assert(p =~= q);
    }
    if p == q {
        assert forall|i: int| 0 <= i < fields.len() implies join_key(
            field_of(s, a, x, #[trigger] fields[i]),
        ) == join_key(field_of(s, b, y, fields[i])) by {
            assert(p[i] == q[i]);
        }
    }
}

/// Whether a row is one with the partner that a row of the subsearch is.
spec fn is_with(
    s: Searched,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    partner: Record,
    r: Layout,
    right: Seq<Record>,
    x: Record,
    made: Record,
) -> bool {
    exists|y: Record| #[trigger]
        stands_for(s, b, listed, fields, partner, r, y) && right.contains(y) && made == paired(
            x,
            y,
            clash_of(how),
        )
}

/// What the rows of the plan become, beside what the meaning says of them.
spec fn becomes_so(
    s: Searched,
    a: Layout,
    sub: Flow,
    r: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    sd: Sides,
    x: Record,
    right: Seq<Record>,
) -> bool {
    let found = partners_of(s, a, sub, fields, how.most as nat, x);
    let made = becomes(sd, x, right);
    &&& made.len() == join_many(found.len(), how.left)
    &&& forall|k: int|
        0 <= k < found.len() ==> is_with(
            s,
            sub.cols,
            listed,
            fields,
            how,
            #[trigger] found[k],
            r,
            right,
            x,
            made[k],
        )
    &&& forall|k: int| 0 <= k < found.len() ==> sub.rows.contains(#[trigger] found[k])
    &&& found.len() == 0 && how.left ==> made[0] == x
}

#[verifier::spinoff_prover]
proof fn lemma_becomes(
    s: Searched,
    a: Layout,
    sub: Flow,
    r: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    sd: Sides,
    x: Record,
    mid: Seq<Record>,
    right: Seq<Record>,
)
    requires
        sd == sides(
            |row: Record| key_texts(s, a, fields, row),
            |row: Record| flat_keys(s, r, fields, row),
            clash_of(how),
            how.left,
        ),
        mid == few_rows(s, fields, how.most as nat, sub),
        mid.len() == right.len(),
        forall|i: int|
            0 <= i < right.len() ==> stands_for(
                s,
                sub.cols,
                listed,
                fields,
                mid[i],
                r,
                #[trigger] right[i],
            ),
    ensures
        becomes_so(s, a, sub, r, listed, fields, how, sd, x, right),
{
    hide(join_key);
    hide(stands_for);
    let meets = |y: Record| partners(s, a, sub.cols, fields, x, y);
    let met = |y: Record| (sd.meet)(x, y);
    lemma_few_partners(s, a, sub, fields, how.most as nat, x);
    let found = partners_of(s, a, sub, fields, how.most as nat, x);
    assert(mid.filter(meets) == found);
    assert forall|i: int| 0 <= i < mid.len() implies meets(#[trigger] mid[i]) == met(right[i]) by {
        lemma_same_texts(s, a, sub.cols, fields, x, mid[i]);
        assert(stands_for(s, sub.cols, listed, fields, mid[i], r, right[i]));
        lemma_flat_keys(s, sub.cols, listed, fields, mid[i], r, right[i]);
    }
    lemma_kept_places(mid, right, meets, met);
    let made = becomes(sd, x, right);
    assert(with_partners(sd, x, right).len() == right.filter(met).len());
    assert forall|k: int| 0 <= k < found.len() implies is_with(
        s,
        sub.cols,
        listed,
        fields,
        how,
        #[trigger] found[k],
        r,
        right,
        x,
        made[k],
    ) by {
        let y = right.filter(met)[k];
        assert(stands_there(mid, right, mid.filter(meets)[k], y));
        let i = choose|i: int| 0 <= i < mid.len() && #[trigger] mid[i] == found[k] && right[i] == y;
        assert(right.contains(right[i]));
        assert(stands_for(s, sub.cols, listed, fields, mid[i], r, right[i]));
        assert(made[k] == (sd.both)(x, y));
    }
    let all = taken_rows(sub);
    assert forall|k: int| 0 <= k < found.len() implies sub.rows.contains(#[trigger] found[k]) by {
        let some = all.filter(meets);
        assert(found[k] == some[k]);
        assert(some.contains(some[k]));
        all.lemma_filter_contains_rev(meets, some[k]);
        let i = choose|i: int| 0 <= i < all.len() && all[i] == some[k];
        assert(sub.rows[i] == some[k]);
    }
    if found.len() == 0 {
        assert(with_partners(sd, x, right).len() == 0);
    } else {
        assert(made == with_partners(sd, x, right));
    }
    assert(made.len() == join_many(found.len(), how.left));
    assert(found.len() == 0 && how.left ==> made[0] == x);
}

/// The keys that a row has once it is flattened.
proof fn lemma_flat_keys(
    s: Searched,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    row: Record,
    r: Layout,
    made: Record,
)
    requires
        stands_for(s, b, listed, fields, row, r, made),
    ensures
        flat_keys(s, r, fields, made) == key_texts(s, b, fields, row),
{
    hide(join_key);
    assert forall|i: int| 0 <= i < fields.len() implies #[trigger] flat_keys(s, r, fields, made)[i]
        == key_texts(s, b, fields, row)[i] by {
        assert(flat_key(s, r, made, fields[i]) == Value::Str(
            join_key(field_of(s, b, row, fields[i])),
        ));
    }
    assert(flat_keys(s, r, fields, made) =~= key_texts(s, b, fields, row));
}

// ---- The tables
/// How many rows the first `n` become, beside what the meaning says.
proof fn lemma_starts(
    s: Searched,
    before: Flow,
    sub: Flow,
    r: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    sd: Sides,
    right: Seq<Record>,
    n: int,
)
    requires
        0 <= n <= before.rows.len(),
        forall|i: int|
            0 <= i < before.rows.len() ==> becomes_so(
                s,
                before.cols,
                sub,
                r,
                listed,
                fields,
                how,
                sd,
                #[trigger] before.rows[i],
                right,
            ),
    ensures
        before_it(sd, before.rows, right, n) == join_start(s, before, sub, fields, how.says(), n),
    decreases n,
{
    if n > 0 {
        lemma_starts(s, before, sub, r, listed, fields, how, sd, right, n - 1);
        assert(becomes_so(
            s,
            before.cols,
            sub,
            r,
            listed,
            fields,
            how,
            sd,
            before.rows[n - 1],
            right,
        ));
    }
}

/// What is said of the columns holds of all rows.
#[verifier::spinoff_prover]
proof fn lemma_joint_cols(g: Ground, of: Whole, a: Layout, b: Layout, r: Layout, after: Flow)
    requires
        can_join(a, b, r, after.cols),
        b.elements == Map::<Text, Text>::empty(),
        rows_in(g, of, after),
    ensures
        joined_cols(a, b, after),
{
    let (cols, both) = (after.cols, seq![a, b]);
    super::flattened::lemma_internal_times();
    assert(both[0] == a && both[1] == b);
    assert(cols == (Layout {
        known: cols.known,
        closed: a.closed && b.closed,
        arrival: is_arrival(a, "_indextime"@),
        ..a
    }));
    assert forall|name: Text| #[trigger] cols.known.contains_key(name) implies honest(
        cols.known[name],
        text_in_all(both, name),
        made_in_some(both, name),
        after.rows,
        column_of(name),
    ) by {
        let c = cols.known[name];
        assert(c == joined_column(a, r, name));
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            c,
            at(#[trigger] after.rows[i], column_of(name)),
        ) by {
            let row = after.rows[i];
            assert(is_row(g, of, cols, row));
            let on = on_row(asks_of(g, of), cols, row);
            assert(can_hold(on.cols.known[name], read(on, column_of(name))));
        }
        if r.known.contains_key(name) {
            assert(r.known[name] == flat_column(a, b, name));
        }
        if !internal(name) {
            assert(r.known.contains_key(name) == b.known.contains_key(name));
            assert(may_have(r, name) == may_have(b, name));
        }
        if c.evaluated {
            assert(known_of(both[0], name).evaluated || known_of(both[1], name).evaluated);
        }
        assert(may_have(a, name) || may_have(b, name));
    }
}

/// The row of a pair, or of one alone, and what is said of it.
#[verifier::spinoff_prover]
proof fn lemma_at_place(
    g: Ground,
    of: Whole,
    before: Flow,
    sub: Flow,
    r: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    sd: Sides,
    right: Seq<Record>,
    after: Flow,
    n: int,
    k: int,
)
    requires
        0 <= n < before.rows.len(),
        can_join(before.cols, sub.cols, r, after.cols),
        is_row(g, of, before.cols, before.rows[n]),
        forall|i: int| 0 <= i < right.len() ==> is_row(g, of, r, #[trigger] right[i]),
        becomes_so(
            asks_of(g, of),
            before.cols,
            sub,
            r,
            listed,
            fields,
            how,
            sd,
            before.rows[n],
            right,
        ),
        0 <= k < becomes(sd, before.rows[n], right).len(),
    ensures
        is_row(g, of, after.cols, becomes(sd, before.rows[n], right)[k]),
        ({
            let s = asks_of(g, of);
            let found = partners_of(s, before.cols, sub, fields, how.most as nat, before.rows[n]);
            let row = becomes(sd, before.rows[n], right)[k];
            if k < found.len() {
                is_there(before.rows[n]) && (forall|i: int|
                    0 <= i < sub.rows.len() ==> is_there(#[trigger] sub.rows[i]) && lists_named(
                        s,
                        sub.cols,
                        listed,
                        sub.rows[i],
                    )) ==> joined_row(
                    s,
                    before.cols,
                    sub.cols,
                    fields,
                    how.over,
                    before.rows[n],
                    found[k],
                    after.cols,
                    row,
                )
            } else {
                same_fields(before.cols, before.rows[n], after.cols, row)
            }
        }),
{
    let s = asks_of(g, of);
    let (a, b, to, x) = (before.cols, sub.cols, after.cols, before.rows[n]);
    let found = partners_of(s, a, sub, fields, how.most as nat, x);
    let row = becomes(sd, x, right)[k];
    if k < found.len() {
        assert(is_with(s, b, listed, fields, how, found[k], r, right, x, row));
        let y = choose|y: Record| #[trigger]
            stands_for(s, b, listed, fields, found[k], r, y) && right.contains(y) && row == paired(
                x,
                y,
                clash_of(how),
            );
        let i = choose|i: int| 0 <= i < right.len() && right[i] == y;
        assert(is_row(g, of, r, right[i]));
        lemma_pair_cell(x, y, clash_of(how));
        lemma_row_of_both(g, of, a, b, r, to, x, y, row);
        assert(sub.rows.contains(found[k]));
        let j = choose|j: int| 0 <= j < sub.rows.len() && sub.rows[j] == found[k];
        if is_there(x) && is_there(sub.rows[j]) && lists_named(s, b, listed, sub.rows[j]) {
            lemma_joined_row(s, a, b, r, to, listed, fields, how, x, found[k], y);
        }
    } else {
        assert(row == x);
        lemma_alone(g, of, a, b, r, to, x);
    }
}

/// A row without a partner.
#[verifier::spinoff_prover]
proof fn lemma_alone(g: Ground, of: Whole, a: Layout, b: Layout, r: Layout, to: Layout, x: Record)
    requires
        can_join(a, b, r, to),
        is_row(g, of, a, x),
    ensures
        is_row(g, of, to, x),
        same_fields(a, x, to, x),
{
    let s = asks_of(g, of);
    let (ox, on) = (on_row(s, a, x), on_row(s, to, x));
    super::flattened::lemma_internal_times();
    assert forall|name: Text| #[trigger] read(on, name) == read(ox, name) by {}
    assert(is_arrival(to, "_indextime"@) == is_arrival(a, "_indextime"@));
    assert forall|name: Text| #[trigger] place_of(to, name) == place_of(a, name) by {}
    assert forall|name: Text| #[trigger] to.known.contains_key(name) implies can_hold(
        to.known[name],
        read(on, column_of(name)),
    ) by {
        assert(read(ox, column_of(name)) == read(on, column_of(name)));
        assert(may_have(a, name) || read(ox, column_of(name)) is Missing);
        lemma_reads_itself(x, "_time"@);
        lemma_holds_either(a, b, r, to, name, read(ox, column_of(name)), true);
    }
    assert forall|name: Text| !#[trigger] may_have(to, name) implies read(
        on,
        column_of(name),
    ) is Missing by {
        assert(!may_have(a, name));
    }
    assert forall|name: Text| !to.known.contains_key(name) implies can_hold(
        any_text(),
        #[trigger] read(on, column_of(name)),
    ) by {
        assert(!a.known.contains_key(name));
        assert(can_hold(any_text(), read(ox, column_of(name))));
    }
    assert(laid_out(on));
    assert forall|name: Text| as_splunk_holds(#[trigger] field(on, name)) by {
        assert(field(on, name) == field(ox, name));
    }
    assert(same_field(a, x, to, x, "_time"@));
    assert(same_field(a, x, to, x, "_indextime"@));
}

/// The rows of both in one run.
#[verifier::spinoff_prover]
proof fn lemma_joined_run(
    me: Lowering,
    g: Ground,
    left: Table,
    right: Table,
    to: Table,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
    u: spec_fn(Ground, Record) -> Seq<Value>,
    v: spec_fn(Ground, Record) -> Seq<Value>,
    l: Tuples,
    r: Tuples,
    p: spec_fn(Record) -> Seq<Value>,
    q: spec_fn(Record) -> Seq<Value>,
)
    requires
        can_join(cols_of(left), b, cols_of(right), cols_of(to)),
        b.elements == Map::<Text, Text>::empty(),
        to.order is Unknown,
        p == (|row: Record| key_texts(asks_of(g, me.whole()), cols_of(left), fields, row)),
        q == (|row: Record| flat_keys(asks_of(g, me.whole()), cols_of(right), fields, row)),
        flowing(g, me.whole(), cols_of(left), left.order, u, x, l),
        flowing(
            g,
            me.whole(),
            cols_of(right),
            right.order,
            v,
            flat_from(
                me.whole(),
                b,
                listed,
                fields,
                few_from(me.whole(), b, fields, how.most as nat, y),
            ),
            r,
        ),
    ensures
        flowing(
            g,
            me.whole(),
            cols_of(to),
            to.order,
            u,
            joined_from(me.whole(), cols_of(left), b, listed, fields, how, x, y),
            joins(l, r, p, q, clash_of(how), how.left),
        ),
{
    hide(can_join);
    hide(is_row);
    hide(stands_for);
    hide(join_key);
    hide(joined_row);
    hide(same_fields);
    hide(is_there);
    hide(lists_named);
    hide(joined_cols);
    hide(becomes_so);
    let of = me.whole();
    let s = asks_of(g, of);
    let (ca, cr, cols) = (cols_of(left), cols_of(right), cols_of(to));
    let all = joins(l, r, p, q, clash_of(how), how.left);
    let few = few_from(of, b, fields, how.most as nat, y);
    let flat = flat_from(of, b, listed, fields, few);
    let first = lemma_a_flow(g, of, ca, left.order, u, x, l);
    let then = lemma_a_flow(g, of, cr, right.order, v, flat, r);
    let (before, made) = (flow_in(ca, l, first), flow_in(cr, r, then));
    assert(flat(g, made));
    let mid = choose|mid: Flow| #[trigger]
        few(g, mid) && mid.cols == b && made.rows.len() == mid.rows.len() && forall|i: int|
            0 <= i < made.rows.len() ==> stands_for(
                s,
                b,
                listed,
                fields,
                mid.rows[i],
                cr,
                #[trigger] made.rows[i],
            );
    let sub = choose|sub: Flow| #[trigger]
        y(g, sub) && sub.cols == b && mid.cols == b && mid.rows == few_rows(
            s,
            fields,
            how.most as nat,
            sub,
        );
    let sd = sides(p, q, clash_of(how), how.left);
    let found = lemma_shuffled(l, r, p, q, clash_of(how), how.left, first, then);
    let after = flow_in(cols, all, found);
    assert(after.rows == side_by_side(sd, before.rows, made.rows));
    lemma_place(sd, before.rows, made.rows);
    assert forall|i: int| 0 <= i < before.rows.len() implies is_row(
        g,
        of,
        ca,
        #[trigger] before.rows[i],
    ) by {
        assert(before.rows[i] == l[first[i]].row);
    }
    assert forall|i: int| 0 <= i < made.rows.len() implies is_row(
        g,
        of,
        cr,
        #[trigger] made.rows[i],
    ) by {
        assert(made.rows[i] == r[then[i]].row);
    }
    assert forall|i: int| 0 <= i < before.rows.len() implies becomes_so(
        s,
        ca,
        sub,
        cr,
        listed,
        fields,
        how,
        sd,
        #[trigger] before.rows[i],
        made.rows,
    ) by {
        lemma_becomes(s, ca, sub, cr, listed, fields, how, sd, before.rows[i], mid.rows, made.rows);
    }
    // Every row of the plan is what some row becomes.
    assert forall|j: int| 0 <= j < after.rows.len() implies is_row(
        g,
        of,
        cols,
        #[trigger] after.rows[j],
    ) by {
        let (n, k) = lemma_whence(sd, before.rows, made.rows, j);
        lemma_at_place(g, of, before, sub, cr, listed, fields, how, sd, made.rows, after, n, k);
    }
    assert forall|i: int| 0 <= i < all.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] all[i]).row,
    ) by {
        lemma_order_has(found, all.len(), i);
        let j = choose|j: int| 0 <= j < found.len() && found[j] == i;
        assert(after.rows[j] == all[i].row);
    }
    lemma_joint_cols(g, of, ca, b, cr, after);
    lemma_starts(s, before, sub, cr, listed, fields, how, sd, made.rows, before.rows.len() as int);
    let says = how.says();
    if (forall|i: int| 0 <= i < before.rows.len() ==> is_there(#[trigger] before.rows[i])) && (
    forall|i: int|
        0 <= i < sub.rows.len() ==> is_there(#[trigger] sub.rows[i]) && lists_named(
            s,
            sub.cols,
            listed,
            sub.rows[i],
        )) {
        assert forall|n: int, k: int| 0 <= n < before.rows.len() implies joins_at(
            s,
            fields,
            says,
            before,
            sub,
            after,
            n,
            k,
            #[trigger] join_place(s, before, sub, fields, says, n, k),
        ) by {
            lemma_starts(s, before, sub, cr, listed, fields, how, sd, made.rows, n);
            lemma_many(s, ca, sub, cr, listed, fields, how, sd, before.rows[n], made.rows);
            if 0 <= k < becomes(sd, before.rows[n], made.rows).len() {
                assert(stands_at(sd, before.rows, made.rows, n, k) == join_place(
                    s,
                    before,
                    sub,
                    fields,
                    says,
                    n,
                    k,
                ));
                lemma_at_place(
                    g,
                    of,
                    before,
                    sub,
                    cr,
                    listed,
                    fields,
                    how,
                    sd,
                    made.rows,
                    after,
                    n,
                    k,
                );
            }
        }
        assert(joins_so(s, fields, says, before, sub, after));
    }
    assert(x(g, before) && y(g, sub));
    assert(is_joined(s, listed, fields, says, before, sub, after));
    assert(may_run(g, to.order, u, all, found));
}

/// How many rows a row becomes.
proof fn lemma_many(
    s: Searched,
    a: Layout,
    sub: Flow,
    r: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    sd: Sides,
    x: Record,
    right: Seq<Record>,
)
    requires
        becomes_so(s, a, sub, r, listed, fields, how, sd, x, right),
    ensures
        becomes(sd, x, right).len() == join_many(
            partners_of(s, a, sub, fields, how.most as nat, x).len(),
            how.left,
        ),
{
}

/// Every place is that of some row's.
proof fn lemma_whence(sd: Sides, left: Seq<Record>, right: Seq<Record>, j: int) -> (whence: (
    int,
    int,
))
    requires
        0 <= j < side_by_side(sd, left, right).len(),
    ensures
        0 <= whence.0 < left.len(),
        0 <= whence.1 < becomes(sd, left[whence.0], right).len(),
        side_by_side(sd, left, right)[j] == becomes(sd, left[whence.0], right)[whence.1],
    decreases left.len(),
{
    let rest = left.drop_last();
    let n = side_by_side(sd, rest, right).len();
    if j < n {
        let r = lemma_whence(sd, rest, right, j);
        assert(rest[r.0] == left[r.0]);
        r
    } else {
        (left.len() - 1, j - n)
    }
}

// ---- The plan
/// What a plan of a `join` is read as.
#[verifier::spinoff_prover]
proof fn lemma_pairing_node(
    j: formal::Json,
    a: formal::Json,
    b: formal::Json,
    kind: JoinKind,
    clash: Clash,
    on: Seq<(Term, Term)>,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "join"@,
            seq![
                ("kind"@, kind.formal()),
                ("left"@, a),
                ("right"@, b),
                ("on"@, each_equal(on)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("clash"@, clash.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Join {
            kind: k,
            left,
            right,
            on: terms,
            missing,
            list,
            condition,
            names,
            clash: whose,
        } && {
            &&& k == kind
            &&& says_plan(a, *left) && says_plan(b, *right)
            &&& terms.len() == on.len()
            &&& forall|i: int|
                0 <= i < on.len() ==> says_term(on[i].0.formal(), (#[trigger] terms[i]).0)
                    && says_term(on[i].1.formal(), terms[i].1)
            &&& missing == Some(means::Choice::Set(MissingKey::Same))
            &&& list == means::Choice::Set(opentide_semantics::words::ListKey::Whole)
            &&& condition is None
            &&& names == Map::<Text, Text>::empty()
            &&& whose == means::Choice::Set(clash)
        },
{
    reveal_strlit("node");
    reveal_strlit("kind");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("on");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("where");
    reveal_strlit("names");
    reveal_strlit("clash");
    let of = seq![
        ("kind"@, kind.formal()),
        ("left"@, a),
        ("right"@, b),
        ("on"@, each_equal(on)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("clash"@, clash.formal()),
    ];
    assert("kind"@[0] == 'k' && "left"@[0] == 'l' && "right"@[0] == 'r' && "on"@[0] == 'o');
    assert("missing_key"@[0] == 'm' && "clash"@[0] == 'c' && "node"@[0] == 'n');
    assert("node"@.len() == 4 && "names"@.len() == 5 && "names"@[0] == 'n');
    assert("list_key"@.len() == 8 && "left"@.len() == 4 && "list_key"@[0] == 'l');
    assert("where"@[0] == 'w');
    lemma_node(j, "join"@, of);
    assert(of[0].0 == "kind"@ && of[1].0 == "left"@ && of[2].0 == "right"@);
    assert(of[3].0 == "on"@ && of[4].0 == "missing_key"@ && of[5].0 == "clash"@);
    lemma_join_says(j, p);
    kind.lemma_reads();
    lemma_set::<MissingKey>(MissingKey::Same, p->Join_missing->0);
    lemma_set::<Clash>(clash, p->Join_clash);
    let terms = p->Join_on;
    let written = each_equal(on)->List_0;
    assert forall|i: int| 0 <= i < on.len() implies says_term(
        on[i].0.formal(),
        (#[trigger] terms[i]).0,
    ) && says_term(on[i].1.formal(), terms[i].1) by {
        assert(written[i] == equal(on[i]));
        assert(equal(on[i])->List_0[0] == on[i].0.formal());
        assert(equal(on[i])->List_0[1] == on[i].1.formal());
    }
}

/// The theorem: the plan gives what the meaning says of `join`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_paired(
    me: Lowering,
    left: Table,
    right: Table,
    to: Table,
    on: Seq<(Term, Term)>,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    how: Asked,
    x: spec_fn(Ground, Flow) -> bool,
    y: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, left, x),
        flows(
            me,
            right,
            flat_from(
                me.whole(),
                b,
                listed,
                fields,
                few_from(me.whole(), b, fields, how.most as nat, y),
            ),
        ),
        times_apart(cols_of(left), b),
        flat_cols(cols_of(left), b, cols_of(right)),
        b.elements == Map::<Text, Text>::empty(),
        is_pairing(me, left, right, fields, how, to, on),
    ensures
        flows(me, to, joined_from(me.whole(), cols_of(left), b, listed, fields, how, x, y)),
{
    hide(flowing);
    hide(is_row);
    hide(flat_cols);
    hide(times_apart);
    hide(is_joint);
    hide(asked);
    reveal(flows);
    let (all, of) = (names(me), me.whole());
    let flat = flat_from(of, b, listed, fields, few_from(of, b, fields, how.most as nat, y));
    let u = choose|u: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, left.order, u) && table_of(
            left.plan.formal(),
            all,
            as_told(of, cols_of(left), left.order, u, x),
        );
    let v = choose|v: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, right.order, v) && table_of(
            right.plan.formal(),
            all,
            as_told(of, cols_of(right), right.order, v, flat),
        );
    let made = joined_from(of, cols_of(left), b, listed, fields, how, x, y);
    let more = as_told(of, cols_of(to), to.order, u, made);
    let kind = if how.left {
        JoinKind::Left
    } else {
        JoinKind::Inner
    };
    assert(can_join(cols_of(left), b, cols_of(right), cols_of(to)));
    assert(table_of(to.plan.formal(), all, more)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && more(ground(w), rows)) by {
            lemma_pairing_node(
                to.plan.formal(),
                left.plan.formal(),
                right.plan.formal(),
                kind,
                clash_of(how),
                on,
                p,
            );
            if let means::Plan::Join { left: one, right: two, .. } = p {
                lemma_table_of(
                    w,
                    left.plan.formal(),
                    *one,
                    at.part(0),
                    all,
                    as_told(of, cols_of(left), left.order, u, x),
                );
                lemma_table_of(
                    w,
                    right.plan.formal(),
                    *two,
                    at.part(1),
                    all,
                    as_told(of, cols_of(right), right.order, v, flat),
                );
                let l = gives_table(w, *one, at.part(0))->Ok_0;
                let r = gives_table(w, *two, at.part(1))->Ok_0;
                let g = ground(w);
                let s = asks_of(g, of);
                let q1 = |row: Record| key_texts(s, cols_of(left), fields, row);
                let q2 = |row: Record| flat_keys(s, cols_of(right), fields, row);
                lemma_pairs_given(me, left, right, fields, on, w, p, at, q1, q2);
                assert(flowing(g, of, cols_of(left), left.order, u, x, l));
                assert(flowing(g, of, cols_of(right), right.order, v, flat, r));
                lemma_all_rows(g, of, cols_of(left), left.order, u, x, l);
                lemma_all_rows(g, of, cols_of(right), right.order, v, flat, r);
                lemma_join_pairs(
                    w,
                    p,
                    at,
                    MissingKey::Same,
                    q1,
                    q2,
                    |row: Record| is_row(g, of, cols_of(left), row),
                    |row: Record| is_row(g, of, cols_of(right), row),
                );
                assert(gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(
                    joins(l, r, q1, q2, clash_of(how), how.left),
                ));
                lemma_joined_run(
                    me,
                    g,
                    left,
                    right,
                    to,
                    b,
                    listed,
                    fields,
                    how,
                    x,
                    y,
                    u,
                    v,
                    l,
                    r,
                    q1,
                    q2,
                );
            }
        }
    }
    assert(order_known(all, to.order, u));
}

/// Each row is one of its table.
proof fn lemma_all_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: super::table::Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
)
    requires
        flowing(g, of, cols, order, values, may, rows),
    ensures
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
{
}

/// The terms of the keys give the keys.
proof fn lemma_pairs_given(
    me: Lowering,
    left: Table,
    right: Table,
    fields: Seq<Text>,
    on: Seq<(Term, Term)>,
    w: World,
    p: means::Plan,
    at: Scope,
    q1: spec_fn(Record) -> Seq<Value>,
    q2: spec_fn(Record) -> Seq<Value>,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        has_plans(w, names(me)),
        on.len() == fields.len(),
        forall|k: int| 0 <= k < on.len() ==> is_key(me, left, fields[k], (#[trigger] on[k]).0),
        forall|k: int|
            0 <= k < on.len() ==> is_other_key(me, right, fields[k], (#[trigger] on[k]).1),
        p matches means::Plan::Join { on: terms, .. } && terms.len() == on.len() && forall|i: int|
            0 <= i < on.len() ==> says_term(on[i].0.formal(), (#[trigger] terms[i]).0) && says_term(
                on[i].1.formal(),
                terms[i].1,
            ),
        q1 == (|row: Record| key_texts(asks_of(ground(w), me.whole()), cols_of(left), fields, row)),
        q2 == (|row: Record|
            flat_keys(asks_of(ground(w), me.whole()), cols_of(right), fields, row)),
    ensures
        p matches means::Plan::Join { on: terms, .. } && {
            &&& forall|here: Scope, k: int|
                is_row(ground(w), me.whole(), cols_of(left), here.row) && 0 <= k < terms.len()
                    ==> #[trigger] gives(w, terms[k].0, here, q1(here.row)[k])
            &&& forall|here: Scope, k: int|
                is_row(ground(w), me.whole(), cols_of(right), here.row) && 0 <= k < terms.len()
                    ==> #[trigger] gives(w, terms[k].1, here, q2(here.row)[k])
        },
{
    hide(is_row);
    hide(asked);
    hide(join_key);
    let terms = p->Join_on;
    assert forall|here: Scope, k: int|
        is_row(ground(w), me.whole(), cols_of(left), here.row) && 0 <= k
            < terms.len() implies #[trigger] gives(w, terms[k].0, here, q1(here.row)[k]) by {
        lemma_asked(me, left, w, here);
        assert(is_key(me, left, fields[k], on[k].0));
        assert(worth(w, on[k].0, here, q1(here.row)[k]));
        assert(says_term(on[k].0.formal(), terms[k].0));
    }
    assert forall|here: Scope, k: int|
        is_row(ground(w), me.whole(), cols_of(right), here.row) && 0 <= k
            < terms.len() implies #[trigger] gives(w, terms[k].1, here, q2(here.row)[k]) by {
        lemma_asked(me, right, w, here);
        assert(is_other_key(me, right, fields[k], on[k].1));
        assert(worth(w, on[k].1, here, q2(here.row)[k]));
        assert(says_term(on[k].1.formal(), terms[k].1));
    }
}

} // verus!
