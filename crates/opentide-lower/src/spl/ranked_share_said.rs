//! What `top` and `rare` say of the share of each value, where there is no `by`.
//!
//! What is proved: of the rows that have every field, each with how many such rows there are
//! beside it, the groups with their count and the greatest of that number are the meaning's
//! `ranking`, where the share is the count times a hundred over the number ([`lemma_shares`]). A
//! row whose field has several values is one row of that number and a row of each value, as
//! Splunk has it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::number::{
    Operation, arithmetic, divide, doublings, down, int_value, nearest, nearest_size, number,
    operand, ratio, real_value, rounded,
};
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value, listed, one, two_to};
use opentide_semantics::words::{Half, Quotient};
use vstd::prelude::*;

use super::counted_flow::every_has;
use super::meaning::stages::rows::{at, field_of};
use super::meaning::stages::statistics::{
    Asked, Function, Of, Ranked, all_groups, cells_of, gives, grouped, groups_layout, has_all,
    has_keys, honest, is_number, members, names_of, only_has, ranked_names, ranking, ranks,
    rows_with, share_of, times_in, values_of,
};
use super::meaning::stages::{Flow, Searched};
use super::meaning::{Layout, can_hold, column_of, known_of, place_of, plain};
use super::ranked_said::{counts_all, is_counted, lemma_ranked_rows, picks, plainly};
use super::table::{Column, Kind};
use crate::told::doubles::{lemma_doublings, lemma_powers, lemma_two_to_above, lemma_two_to_add};

verus! {

// ---- The share
/// The share of a row of a group, as the module computes it.
pub open spec fn share_value(count: Value, total: Value) -> Value {
    divide(arithmetic(Operation::Multiply, count, Value::Int(100)), total, Quotient::Real)
}

/// A whole number of 64 bits over another has a double.
#[verifier::spinoff_prover]
proof fn lemma_has_double(n: nat, d: nat)
    requires
        n < two_to(63),
        d > 0,
    ensures
        real_value(n as int, d as int) is Real,
{
    let unit = two_to(1074);
    let units = n * unit;
    let p = doublings(units, d);
    let x = two_to(p);
    let low = two_to(52);
    assert(two_to(52) == 0x10_0000_0000_0000) by (compute);
    assert(two_to(53) == 2 * low) by (compute);
    lemma_two_to_above(1074);
    lemma_two_to_above(p);
    lemma_doublings(units, d);
    lemma_two_to_add(63, 1074);
    assert(units < two_to(1137)) by (nonlinear_arith)
        requires
            units == n * unit,
            n < two_to(63),
            unit > 0,
            two_to(1137) == two_to(63) * unit,
    ;
    if p >= 1086 {
        lemma_powers(1086, p);
        lemma_two_to_add(52, 1086);
        lemma_powers(1137, 1138);
        assert(low * (d * x) >= low * two_to(1086)) by (nonlinear_arith)
            requires
                x >= two_to(1086),
                d >= 1,
                low > 0,
        ;
        assert(false);
    }
    let by = d * x;
    assert(by > 0) by (nonlinear_arith)
        requires
            by == d * x,
            d > 0,
            x > 0,
    ;
    let r = rounded(units as int, by as int, Half::Even);
    let q = units as int / by as int;
    assert(q < 2 * low) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(units as int, by as int);
        assert(q < 2 * low) by (nonlinear_arith)
            requires
                units == by * q + units as int % by as int,
                units as int % by as int >= 0,
                units < (2 * low) * by,
                by > 0,
        ;
    }
    assert(r <= q + 1);
    assert(q >= 0) by {
        vstd::arithmetic::div_mod::lemma_div_pos_is_pos(units as int, by as int);
    }
    assert(p * low <= 1085 * low) by (nonlinear_arith)
        requires
            p <= 1085,
            low > 0,
    ;
    assert(nearest_size(n, d) < 2047 * low);
}

/// It is the share, where the count times a hundred has 64 bits.
#[verifier::spinoff_prover]
proof fn lemma_share_value(count: nat, total: nat)
    requires
        fits((count * 100) as int),
        total > 0,
    ensures
        share_value(Value::Int(count as int), Value::Int(total as int)) is Real,
        is_number(
            share_value(Value::Int(count as int), Value::Int(total as int)),
            share_of(count, total),
        ),
{
    hide(nearest);
    assert(two_to(63) == 0x8000_0000_0000_0000) by (compute);
    let (a, b) = (Value::Int(count as int), Value::Int(total as int));
    assert(one(a) == a && one(b) == b);
    assert(one(Value::Int(100)) == Value::Int(100));
    let part = Value::Int((count * 100) as int);
    assert(one(part) == part);
    assert(arithmetic(Operation::Multiply, a, Value::Int(100)) == part);
    lemma_has_double((count * 100) as nat, total);
    let (n, d) = ratio(part, b);
    assert(opentide_semantics::number::fraction(part) == ((count * 100) as int, 1int));
    assert(opentide_semantics::number::fraction(b) == (total as int, 1int));
    assert(((count * 100) as int) * 1 == count * 100 && 1 * (total as int) == total);
    assert(ratio(part, b) == (((count * 100) as int) * 1, 1 * (total as int)));
    assert(n == count * 100 && d == total);
    assert(operand(part) == Some(part) && operand(b) == Some(b));
    assert(divide(part, b, Quotient::Real) == real_value(n, d));
    let v = share_value(a, b);
    assert(v == real_value(n, d));
    assert(share_of(count, total) == (n, d));
}

// ---- The rows that have every field
/// What a field holds in a row, as a search reads it: no time.
pub(in crate::spl) open spec fn reads_bare(
    s: Searched,
    cols: Layout,
    fields: Seq<Text>,
    row: Record,
) -> bool {
    forall|j: int|
        0 <= j < fields.len() ==> {
            let v = field_of(s, cols, row, #[trigger] fields[j]);
            !(v is Time) && one(v) == v && super::looked_said::side(cols, row, fields[j]) == plain(
                v,
            )
        }
}

/// Whether a row has a value in each of some cells.
pub open spec fn all_valued(cells: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < cells.len() ==> values_of(#[trigger] cells[i]).len() > 0
}

/// That is what the filter asks.
pub(in crate::spl) proof fn lemma_all_valued(
    s: Searched,
    cols: Layout,
    fields: Seq<Text>,
    row: Record,
)
    requires
        reads_bare(s, cols, fields, row),
    ensures
        all_valued(cells_of(s, cols, fields)(row)) == super::looked_said::are_there(
            cols,
            row,
            fields,
        ),
{
    let cells = cells_of(s, cols, fields)(row);
    assert forall|j: int| 0 <= j < fields.len() implies (values_of(#[trigger] cells[j]).len() > 0)
        == crate::told::there(super::looked_said::side(cols, row, fields[j])) by {
        let v = field_of(s, cols, row, fields[j]);
        assert(cells[j] == v);
        assert(plain(v) == v);
        if let Value::List(items) = v {
            assert(listed(v) == items);
            if items.len() == 0 {
                assert(items =~= Seq::empty());
            }
        }
    }
    if all_valued(cells) {
        assert forall|j: int| 0 <= j < fields.len() implies crate::told::there(
            super::looked_said::side(cols, row, #[trigger] fields[j]),
        ) by {
            assert(values_of(cells[j]).len() > 0);
        }
    }
    if super::looked_said::are_there(cols, row, fields) {
        assert forall|j: int| 0 <= j < cells.len() implies values_of(#[trigger] cells[j]).len()
            > 0 by {
            assert(crate::told::there(super::looked_said::side(cols, row, fields[j])));
        }
    }
}

/// A row that lacks a field is in no group.
proof fn lemma_no_times(cells: Seq<Value>, k: Seq<Text>, i: int)
    requires
        cells.len() == k.len(),
        0 <= i < cells.len(),
        values_of(cells[i]).len() == 0,
    ensures
        times_in(cells, k, false) == 0,
    decreases k.len(),
{
    let n = cells.len() - 1;
    if i == n {
        reveal(Seq::filter);
        assert(times_in(cells, k, false) == times_in(cells.drop_last(), k.drop_last(), false) * 0);
    } else {
        assert(cells.drop_last()[i] == cells[i]);
        lemma_no_times(cells.drop_last(), k.drop_last(), i);
        let m = values_of(cells.last()).filter(
            |x: Value| super::meaning::terms::text_of(x) == Some(k.last()),
        ).len();
        assert(0 * m == 0) by (nonlinear_arith);
    }
}

/// Rows that have the same in their cells are as many of each key.
pub(in crate::spl) proof fn lemma_as_many(
    a: Seq<Record>,
    of_a: spec_fn(Record) -> Seq<Value>,
    b: Seq<Record>,
    of_b: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> of_a(#[trigger] a[i]) == of_b(b[i]),
    ensures
        members(a, of_a, k, false).len() == members(b, of_b, k, false).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies of_a(#[trigger] a.drop_last()[i])
            == of_b(b.drop_last()[i]) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_as_many(a.drop_last(), of_a, b.drop_last(), of_b, k);
        assert(of_a(a[a.len() - 1]) == of_b(b[b.len() - 1]));
    }
}

/// Without the rows that lack a field there are as many of each key.
proof fn lemma_valued_members(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
    k: Seq<Text>,
)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> cells(#[trigger] rows[i]).len() == k.len() && keep(rows[i])
                == all_valued(cells(rows[i])),
    ensures
        members(rows.filter(keep), cells, k, false).len() == members(rows, cells, k, false).len(),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let front = rows.drop_last();
        let last = rows.last();
        assert forall|i: int| 0 <= i < front.len() implies cells(#[trigger] front[i]).len()
            == k.len() && keep(front[i]) == all_valued(cells(front[i])) by {
            assert(front[i] == rows[i]);
        }
        lemma_valued_members(front, cells, keep, k);
        assert(last == rows[rows.len() - 1]);
        if keep(last) {
            let some = front.filter(keep).push(last);
            assert(some.drop_last() =~= front.filter(keep));
            assert(some.last() == last);
        } else {
            let i = choose|i: int|
                0 <= i < cells(last).len() && values_of(#[trigger] cells(last)[i]).len() == 0;
            lemma_no_times(cells(last), k, i);
        }
    }
}

/// Tests that agree on the rows that are there keep the same.
pub(in crate::spl) proof fn lemma_kept_same(
    rows: Seq<Record>,
    f: spec_fn(Record) -> bool,
    g: spec_fn(Record) -> bool,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> f(#[trigger] rows[i]) == g(rows[i]),
    ensures
        rows.filter(f) == rows.filter(g),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies f(#[trigger] front[i]) == g(
            front[i],
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_kept_same(front, f, g);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

/// How many they are is what a share is of.
proof fn lemma_whole(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    keep: spec_fn(Record) -> bool,
)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> keep(#[trigger] rows[i]) == all_valued(cells(rows[i])),
    ensures
        rows_with(rows, cells, Seq::empty()) == rows.filter(keep).len(),
{
    let valued = |row: Record|
        forall|i: int| 0 <= i < cells(row).len() ==> values_of(#[trigger] cells(row)[i]).len() > 0;
    assert forall|i: int| 0 <= i < rows.len() implies valued(#[trigger] rows[i]) == keep(
        rows[i],
    ) by {
        assert(keep(rows[i]) == all_valued(cells(rows[i])));
    }
    lemma_kept_same(rows, valued, keep);
    super::counted_rows::lemma_no_key_members(
        rows.filter(valued),
        |row: Record| cells(row).take(Seq::<Text>::empty().len() as int),
    );
}

// ---- The table
/// What the groups are asked: how many rows each has, and how many all are.
pub(in crate::spl) open spec fn part_asks(of: Ranked) -> Seq<Asked> {
    seq![
        counts_all(of, "count"@),
        Asked {
            name: of.percent,
            function: Function::Greatest,
            of: Of::Field(of.percent),
            text: of.percent,
        },
    ]
}

/// What every row has beside it: how many there are.
pub(in crate::spl) open spec fn all_asks(of: Ranked) -> Seq<Asked> {
    seq![Asked { name: of.percent, function: Function::Count, of: Of::Rows, text: "count"@ }]
}

/// Whether the rows of a table are those that have every field, in their order.
pub(in crate::spl) open spec fn have_rows(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
) -> bool {
    let there = before.rows.filter(
        |row: Record| super::looked_said::are_there(before.cols, row, of.fields),
    );
    &&& beside.rows.len() == there.len()
    &&& forall|i: int|
        0 <= i < there.len() ==> cells_of(s, before.cols, of.fields)(#[trigger] there[i])
            == cells_of(s, beside.cols, of.fields)(beside.rows[i])
}

/// Whether they are those, each with how many they are.
pub(in crate::spl) open spec fn have_all(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
) -> bool {
    let there = before.rows.filter(
        |row: Record| super::looked_said::are_there(before.cols, row, of.fields),
    );
    &&& have_rows(s, before, of, beside)
    &&& every_has(s, beside.cols, beside.rows, Of::Field(of.percent), there.len() as int)
}

/// Whether a record has this name.
pub open spec fn has_name(x: Record, n: Text) -> bool {
    exists|j: int| 0 <= j < x.len() && (#[trigger] x[j]).0 == n
}

/// Whether a row is another with its share.
pub open spec fn is_share_row(of: Ranked, was: Record, now: Record) -> bool {
    let p = column_of(of.percent);
    let x = super::meaning::stages::rows::shown(was);
    let y = super::meaning::stages::rows::shown(now);
    &&& super::cells::is_plain_row(now)
    &&& forall|n: Text| n != p ==> #[trigger] at(now, n) == at(was, n)
    &&& at(now, p) == one(share_value(at(was, column_of(of.count)), at(was, p)))
    &&& forall|k: int| 0 <= k < y.len() ==> #[trigger] has_name(x, y[k].0)
}

/// Whether each row of a table is one of another with its share.
pub open spec fn are_shared(of: Ranked, cut: Seq<Record>, after: Seq<Record>) -> bool {
    &&& after.len() == cut.len()
    &&& forall|i: int| 0 <= i < cut.len() ==> is_share_row(of, cut[i], #[trigger] after[i])
}

/// Whether the count of each group times a hundred has 64 bits.
pub(in crate::spl) open spec fn shares_fit(
    s: Searched,
    cols: Layout,
    of: Ranked,
    rows: Seq<Record>,
) -> bool {
    &&& forall|k: Seq<Text>|
        k.len() == (of.by + of.fields).len() ==> fits(
            (#[trigger] members(rows, cells_of(s, cols, of.by + of.fields), k, false).len()
                * 100) as int,
        )
    // With `by`, as many numbers of rows as can be counted, once the fields of `by` that hold
    // several values are opened, none of them a list within a list.
    &&& of.by.len() > 0 ==> super::opened_by::open_all(cols, of.by, rows, of.by.len()).len()
        <= super::counted_said::most_values()
    &&& super::opened_by::all_open(cols, of.by, rows)
}

/// What is known of the columns.
pub(in crate::spl) open spec fn shares_cols(
    before: Layout,
    beside: Layout,
    mid: Layout,
    of: Ranked,
) -> bool {
    &&& beside.elements == before.elements && beside.clock == before.clock
    &&& forall|j: int|
        0 <= j < of.fields.len() ==> known_of(beside, #[trigger] of.fields[j]) == known_of(
            before,
            of.fields[j],
        )
    &&& forall|n: Text| #[trigger] place_of(mid, n) == column_of(n)
    &&& known_of(mid, of.percent) == (Column { kind: Kind::Num, list: false, evaluated: false })
}

/// Each key has as many rows in the table with the number as in the one before.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_counts(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
    k: Seq<Text>,
)
    requires
        have_rows(s, before, of, beside),
        k.len() == of.fields.len(),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.fields,
                #[trigger] before.rows[i],
            ),
    ensures
        members(beside.rows, cells_of(s, beside.cols, of.fields), k, false).len() == members(
            before.rows,
            cells_of(s, before.cols, of.fields),
            k,
            false,
        ).len(),
{
    hide(reads_bare);
    hide(all_valued);
    hide(super::looked_said::are_there);
    let keep = |row: Record| super::looked_said::are_there(before.cols, row, of.fields);
    let (a, b) = (cells_of(s, before.cols, of.fields), cells_of(s, beside.cols, of.fields));
    let there = before.rows.filter(keep);
    assert forall|i: int| 0 <= i < before.rows.len() implies a(#[trigger] before.rows[i]).len()
        == k.len() && keep(before.rows[i]) == all_valued(a(before.rows[i])) by {
        lemma_all_valued(s, before.cols, of.fields, before.rows[i]);
    }
    lemma_valued_members(before.rows, a, keep, k);
    lemma_as_many(there, a, beside.rows, b, k);
}

/// The groups of the table with the number are those of the one before.
#[verifier::spinoff_prover]
proof fn lemma_groups(s: Searched, before: Flow, of: Ranked, beside: Flow, had: Seq<Seq<Text>>)
    requires
        have_rows(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.fields,
                #[trigger] before.rows[i],
            ),
        all_groups(beside.rows, cells_of(s, beside.cols, of.fields), of.fields.len(), false, had),
    ensures
        all_groups(before.rows, cells_of(s, before.cols, of.fields), of.fields.len(), false, had),
{
    hide(have_rows);
    hide(members);
    hide(reads_bare);
    let (a, b) = (cells_of(s, before.cols, of.fields), cells_of(s, beside.cols, of.fields));
    assert forall|k: Seq<Text>| #[trigger]
        had.contains(k) <==> k.len() == of.fields.len() && members(before.rows, a, k, false).len()
            > 0 by {
        if k.len() == of.fields.len() {
            lemma_counts(s, before, of, beside, k);
        }
    }
}

/// What is known of a row of a group.
pub(in crate::spl) open spec fn is_group_of(
    s: Searched,
    before: Flow,
    of: Ranked,
    cols: Layout,
    k: Seq<Text>,
    row: Record,
) -> bool {
    let count = members(before.rows, cells_of(s, before.cols, of.fields), k, false).len();
    &&& k.len() == of.fields.len() && count > 0
    &&& has_keys(cols, of.fields, k, row)
    &&& at(row, column_of(of.count)) == Value::Int(count as int)
    &&& only_has(cols, row, of.fields + seq![of.count, of.percent])
}

/// What a row of a group says of how many rows it has.
#[verifier::spinoff_prover]
proof fn lemma_group_number(
    s: Searched,
    before: Flow,
    of: Ranked,
    cols: Layout,
    k: Seq<Text>,
    row: Record,
)
    requires
        is_group_of(s, before, of, cols, k, row),
        place_of(cols, of.count) == column_of(of.count),
    ensures
        has_keys(cols, of.fields, k, row),
        k.len() == of.fields.len(),
        members(before.rows, cells_of(s, before.cols, of.fields), k, false).len() > 0,
        is_number(
            at(row, place_of(cols, of.count)),
            (members(before.rows, cells_of(s, before.cols, of.fields), k, false).len() as int, 1),
        ),
{
    hide(members);
    hide(cells_of);
    hide(has_keys);
    hide(only_has);
    hide(at);
    let n = members(before.rows, cells_of(s, before.cols, of.fields), k, false).len() as int;
    assert(n * 1 == n);
}

/// What a table of groups is, opened.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_opened(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
) -> (had: Seq<Seq<Text>>)
    requires
        by.len() > 0,
        grouped(s, cols, rows, cells, by, asks, plainly(), after),
    ensures
        had.len() == after.rows.len(),
        all_groups(rows, cells, by.len(), false, had),
        groups_layout(cols, by, names_of(asks), after),
        super::meaning::stages::statistics::asks_honest(cols, asks, after),
        forall|i: int|
            0 <= i < had.len() ==> {
                &&& has_keys(after.cols, by, had[i], #[trigger] after.rows[i])
                &&& only_has(after.cols, after.rows[i], by + names_of(asks))
                &&& has_all(
                    s,
                    cols,
                    members(rows, cells, had[i], false),
                    false,
                    asks,
                    after.cols,
                    after.rows[i],
                )
            },
{
    hide(members);
    hide(groups_layout);
    hide(super::meaning::stages::statistics::asks_honest);
    hide(has_keys);
    hide(only_has);
    hide(has_all);
    hide(all_groups);
    let had = choose|had: Seq<Seq<Text>>| #[trigger]
        all_groups(rows, cells, by.len(), false, had) && had.len() == after.rows.len() && forall|
            i: int,
        |
            0 <= i < had.len() ==> {
                &&& has_keys(after.cols, by, #[trigger] had[i], after.rows[i])
                &&& has_all(
                    s,
                    cols,
                    members(rows, cells, had[i], false),
                    false,
                    asks,
                    after.cols,
                    after.rows[i],
                )
            };
    assert forall|i: int| 0 <= i < had.len() implies {
        &&& has_keys(after.cols, by, had[i], #[trigger] after.rows[i])
        &&& only_has(after.cols, after.rows[i], by + names_of(asks))
        &&& has_all(
            s,
            cols,
            members(rows, cells, had[i], false),
            false,
            asks,
            after.cols,
            after.rows[i],
        )
    } by {
        assert(had[i] == had[i]);
    }
    had
}

/// A whole number that a count gives is how many rows there are.
#[verifier::spinoff_prover]
proof fn lemma_counted_rows(s: Searched, cols: Layout, rows: Seq<Record>, a: Asked, v: Value)
    requires
        gives(s, cols, rows, false, a, v),
        a.function is Count && a.of is Rows,
        v is Int,
    ensures
        v == Value::Int(rows.len() as int),
{
    hide(super::meaning::stages::statistics::held_in);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    assert(super::meaning::stages::statistics::counts_rows(s, cols, rows, a.of, v));
}

/// The count of a group is how many rows it has.
#[verifier::spinoff_prover]
proof fn lemma_part_count(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    of: Ranked,
    after: Layout,
    row: Record,
)
    requires
        has_all(s, cols, rows, false, part_asks(of), after, row),
        place_of(after, of.count) == column_of(of.count),
        at(row, column_of(of.count)) is Int,
    ensures
        at(row, column_of(of.count)) == Value::Int(rows.len() as int),
{
    hide(gives);
    hide(at);
    hide(place_of);
    hide(column_of);
    let a = part_asks(of)[0];
    assert(a == counts_all(of, "count"@));
    assert(gives(s, cols, rows, false, a, at(row, place_of(after, a.name))));
    lemma_counted_rows(s, cols, rows, a, at(row, place_of(after, a.name)));
}

/// Each row of the table of the groups is one of a group of the table before.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_grouped_rows(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
    mid: Flow,
) -> (had: Seq<Seq<Text>>)
    requires
        of.by.len() == 0,
        of.fields.len() > 0,
        shares_cols(before.cols, beside.cols, mid.cols, of),
        have_rows(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.fields,
                #[trigger] before.rows[i],
            ),
        grouped(
            s,
            beside.cols,
            beside.rows,
            cells_of(s, beside.cols, of.fields),
            of.fields,
            part_asks(of),
            plainly(),
            mid,
        ),
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
    ensures
        had.len() == mid.rows.len(),
        all_groups(before.rows, cells_of(s, before.cols, of.fields), of.fields.len(), false, had),
        forall|i: int|
            0 <= i < had.len() ==> is_group_of(
                s,
                before,
                of,
                mid.cols,
                had[i],
                #[trigger] mid.rows[i],
            ),
        groups_layout(beside.cols, of.fields, seq![of.count, of.percent], mid),
        honest(known_of(mid.cols, of.count), false, false, mid.rows, place_of(mid.cols, of.count)),
{
    hide(members);
    hide(reads_bare);
    hide(have_rows);
    hide(groups_layout);
    hide(honest);
    hide(has_keys);
    hide(only_has);
    hide(known_of);
    hide(grouped);
    hide(has_all);
    hide(cells_of);
    hide(is_counted);
    hide(super::meaning::stages::statistics::asks_honest);
    let (fields, cols) = (of.fields, mid.cols);
    let b = cells_of(s, beside.cols, fields);
    let asks = part_asks(of);
    assert(asks[0] == counts_all(of, "count"@) && asks[1].name == of.percent);
    assert(names_of(asks) =~= seq![of.count, of.percent]);
    let had = lemma_opened(s, beside.cols, beside.rows, b, fields, asks, mid);
    lemma_groups(s, before, of, beside, had);
    assert(place_of(cols, of.count) == column_of(of.count));
    assert forall|i: int| 0 <= i < had.len() implies is_group_of(
        s,
        before,
        of,
        cols,
        had[i],
        #[trigger] mid.rows[i],
    ) by {
        let (k, row) = (had[i], mid.rows[i]);
        assert(had.contains(k));
        assert(k.len() == fields.len());
        lemma_counts(s, before, of, beside, k);
        assert(at(row, column_of(of.count)) is Int) by {
            reveal(is_counted);
        }
        lemma_part_count(s, beside.cols, members(beside.rows, b, k, false), of, cols, row);
    }
    assert(honest(known_of(cols, of.count), false, false, mid.rows, place_of(cols, of.count))) by {
        reveal(super::meaning::stages::statistics::asks_honest);
        assert(asks[0].name == of.count);
    }
    had
}

/// A row with its share has no other column.
#[verifier::spinoff_prover]
proof fn lemma_shared_only(of: Ranked, cols: Layout, names: Seq<Text>, was: Record, now: Record)
    requires
        only_has(cols, was, names),
        is_share_row(of, was, now),
    ensures
        only_has(cols, now, names),
{
    hide(share_value);
    super::cells::lemma_shown(now);
    let x = super::meaning::stages::rows::shown(was);
    let y = super::meaning::stages::rows::shown(now);
    assert forall|i: int| 0 <= i < y.len() implies exists|j: int|
        0 <= j < names.len() && (#[trigger] y[i]).0 == place_of(cols, #[trigger] names[j]) by {
        assert(has_name(x, y[i].0));
        let m = choose|m: int| 0 <= m < x.len() && (#[trigger] x[m]).0 == y[i].0;
        let j = choose|j: int|
            0 <= j < names.len() && x[m].0 == place_of(cols, #[trigger] names[j]);
        assert(y[i].0 == place_of(cols, names[j]));
    }
}

/// It has the same keys.
#[verifier::spinoff_prover]
proof fn lemma_shared_keys(of: Ranked, cols: Layout, k: Seq<Text>, was: Record, now: Record)
    requires
        !of.fields.contains(of.percent),
        forall|n: Text| #[trigger] place_of(cols, n) == column_of(n),
        has_keys(cols, of.fields, k, was),
        is_share_row(of, was, now),
    ensures
        has_keys(cols, of.fields, k, now),
{
    hide(share_value);
    hide(super::meaning::stages::rows::shown);
    hide(super::meaning::terms::text_of);
    hide(place_of);
    hide(at);
    hide(column_of);
    assert forall|j: int| 0 <= j < of.fields.len() implies super::meaning::terms::text_of(
        at(now, place_of(cols, #[trigger] of.fields[j])),
    ) == Some(k[j]) by {
        super::cells::lemma_column_of(of.fields[j], of.percent);
        assert(of.fields.contains(of.fields[j]));
        assert(place_of(cols, of.fields[j]) == column_of(of.fields[j]));
        assert(at(now, column_of(of.fields[j])) == at(was, column_of(of.fields[j])));
    }
}

/// What a row with its share has, of a row of a group.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_shared_row(
    s: Searched,
    before: Flow,
    of: Ranked,
    cols: Layout,
    k: Seq<Text>,
    total: nat,
    was: Record,
    now: Record,
)
    requires
        of.count != of.percent,
        !of.fields.contains(of.percent),
        forall|n: Text| #[trigger] place_of(cols, n) == column_of(n),
        is_group_of(s, before, of, cols, k, was),
        at(was, column_of(of.percent)) == Value::Int(total as int),
        total > 0,
        fits(
            (members(before.rows, cells_of(s, before.cols, of.fields), k, false).len()
                * 100) as int,
        ),
        is_share_row(of, was, now),
    ensures
        ({
            let count = members(before.rows, cells_of(s, before.cols, of.fields), k, false).len();
            &&& only_has(cols, now, of.fields + seq![of.count, of.percent])
            &&& has_keys(cols, of.fields, k, now)
            &&& is_number(at(now, place_of(cols, of.count)), (count as int, 1))
            &&& is_number(at(now, place_of(cols, of.percent)), share_of(count, total))
            &&& at(now, column_of(of.percent)) is Real
        }),
{
    hide(members);
    hide(share_value);
    hide(share_of);
    hide(cells_of);
    hide(has_keys);
    hide(only_has);
    hide(super::meaning::stages::rows::shown);
    hide(place_of);
    hide(at);
    hide(column_of);
    hide(nearest);
    let p = column_of(of.percent);
    let count = members(before.rows, cells_of(s, before.cols, of.fields), k, false).len();
    lemma_shared_only(of, cols, of.fields + seq![of.count, of.percent], was, now);
    lemma_shared_keys(of, cols, k, was, now);
    super::cells::lemma_column_of(of.count, of.percent);
    lemma_share_value(count, total);
    let c = column_of(of.count);
    assert(place_of(cols, of.count) == c && place_of(cols, of.percent) == p);
    assert(at(now, c) == at(was, c));
    assert((count as int) * 1 == count);
    let v = share_value(Value::Int(count as int), Value::Int(total as int));
    assert(one(v) == v);
    assert(at(now, p) == v);
}

/// What a share is of is how many rows have every field.
#[verifier::spinoff_prover]
proof fn lemma_total(s: Searched, before: Flow, of: Ranked, beside: Flow)
    requires
        have_all(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.fields,
                #[trigger] before.rows[i],
            ),
    ensures
        rows_with(before.rows, cells_of(s, before.cols, of.fields), Seq::empty())
            == beside.rows.len(),
{
    hide(reads_bare);
    hide(rows_with);
    hide(all_valued);
    hide(super::looked_said::are_there);
    let a = cells_of(s, before.cols, of.fields);
    let keep = |row: Record| super::looked_said::are_there(before.cols, row, of.fields);
    assert forall|i: int| 0 <= i < before.rows.len() implies keep(#[trigger] before.rows[i])
        == all_valued(a(before.rows[i])) by {
        lemma_all_valued(s, before.cols, of.fields, before.rows[i]);
    }
    lemma_whole(before.rows, a, keep);
}

/// The groups with their shares are what `top` or `rare` gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_shares(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    beside: Flow,
    mid: Flow,
    found: Seq<int>,
    cut: Seq<Record>,
    after: Flow,
)
    requires
        of.by.len() == 0,
        of.fields.len() > 0,
        of.has_count && of.has_percent && of.count != of.percent,
        !of.fields.contains(of.percent),
        shares_cols(before.cols, beside.cols, mid.cols, of),
        have_all(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                of.fields,
                #[trigger] before.rows[i],
            ),
        forall|k: Seq<Text>|
            k.len() == of.fields.len() ==> fits(
                (#[trigger] members(
                    before.rows,
                    cells_of(s, before.cols, of.fields),
                    k,
                    false,
                ).len() * 100) as int,
            ),
        grouped(
            s,
            beside.cols,
            beside.rows,
            cells_of(s, beside.cols, of.fields),
            of.fields,
            part_asks(of),
            plainly(),
            mid,
        ),
        forall|i: int|
            0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]) && at(
                mid.rows[i],
                column_of(of.percent),
            ) == Value::Int(beside.rows.len() as int),
        picks(mid.cols, of, rare, mid.rows, found, cut),
        after.cols == mid.cols,
        are_shared(of, cut, after.rows),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(members);
    hide(picks);
    hide(ranks);
    hide(share_value);
    hide(share_of);
    hide(rows_with);
    hide(reads_bare);
    hide(have_all);
    hide(groups_layout);
    hide(honest);
    hide(is_counted);
    hide(has_keys);
    hide(only_has);
    hide(is_group_of);
    hide(is_share_row);
    hide(are_shared);
    hide(grouped);
    hide(cells_of);
    hide(known_of);
    let (fields, cols) = (of.fields, mid.cols);
    assert(of.by + fields =~= fields);
    let a = cells_of(s, before.cols, fields);
    let others = ranked_names(of);
    assert(others =~= seq![of.count, of.percent]);
    assert(have_rows(s, before, of, beside)) by {
        reveal(have_all);
    }
    let had = lemma_grouped_rows(s, before, of, beside, mid);
    assert(place_of(cols, of.count) == column_of(of.count));
    assert forall|i: int| 0 <= i < mid.rows.len() implies has_keys(
        cols,
        of.by + fields,
        had[i],
        #[trigger] mid.rows[i],
    ) && is_number(
        at(mid.rows[i], place_of(cols, of.count)),
        (members(before.rows, a, had[i], false).len() as int, 1),
    ) by {
        assert(is_group_of(s, before, of, cols, had[i], mid.rows[i]));
        lemma_group_number(s, before, of, cols, had[i], mid.rows[i]);
        assert(of.by + fields == fields);
        assert(a == cells_of(s, before.cols, of.fields));
    }
    let ks = lemma_ranked_rows(before.rows, a, cols, of, rare, had, mid.rows, found, cut);
    let total = beside.rows.len();
    lemma_total(s, before, of, beside);
    assert(after.rows.len() == cut.len()) by {
        reveal(are_shared);
    }
    assert forall|i: int| 0 <= i < ks.len() implies {
        let (k, row) = (#[trigger] ks[i], after.rows[i]);
        let count = members(before.rows, a, k, false).len();
        &&& only_has(cols, row, fields + others)
        &&& has_keys(cols, fields, k, row)
        &&& is_number(at(row, place_of(cols, of.count)), (count as int, 1))
        &&& is_number(
            at(row, place_of(cols, of.percent)),
            share_of(count, rows_with(before.rows, a, k.take(0))),
        )
        &&& at(row, column_of(of.percent)) is Real
    } by {
        let (k, row, was) = (ks[i], after.rows[i], cut[i]);
        let j = found[i];
        assert(was == mid.rows[j] && k == had[j]);
        assert(is_group_of(s, before, of, cols, k, was));
        assert(k.len() == fields.len() && members(before.rows, a, k, false).len() > 0) by {
            reveal(is_group_of);
        }
        assert(k.take(0) =~= Seq::<Text>::empty());
        assert(total > 0) by {
            reveal(members);
            assert(have_rows(s, before, of, beside)) by {
                reveal(have_all);
            }
            lemma_counts(s, before, of, beside, k);
        }
        assert(is_share_row(of, was, row)) by {
            reveal(are_shared);
        }
        lemma_shared_row(s, before, of, cols, k, total, was, row);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies at(
        #[trigger] after.rows[i],
        column_of(of.percent),
    ) is Real by {
        assert(ks[i] == ks[i]);
    }
    assert(opentide_semantics::env::is_order(found, mid.rows.len())) by {
        reveal(picks);
    }
    assert forall|i: int| 0 <= i < cut.len() implies #[trigger] cut[i] == mid.rows[found[i]] by {
        assert(ks[i] == ks[i]);
    }
    assert forall|i: int| 0 <= i < cut.len() implies mid.rows.contains(#[trigger] cut[i]) by {
        assert(ks[i] == ks[i]);
        assert(cut[i] == mid.rows[found[i]]);
    }
    lemma_layout(s, before, of, beside, mid, cut, after);
    assert(ranking(s, before, of, rare, after));
}

/// What is known of the columns is so.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_layout(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
    mid: Flow,
    cut: Seq<Record>,
    after: Flow,
)
    requires
        of.by.len() == 0,
        !of.fields.contains(of.percent),
        of.has_count && of.has_percent && of.count != of.percent,
        shares_cols(before.cols, beside.cols, mid.cols, of),
        groups_layout(beside.cols, of.fields, seq![of.count, of.percent], mid),
        honest(known_of(mid.cols, of.count), false, false, mid.rows, place_of(mid.cols, of.count)),
        forall|i: int| 0 <= i < cut.len() ==> mid.rows.contains(#[trigger] cut[i]),
        after.cols == mid.cols,
        are_shared(of, cut, after.rows),
        forall|i: int|
            0 <= i < after.rows.len() ==> at(
                #[trigger] after.rows[i],
                column_of(of.percent),
            ) is Real,
    ensures
        groups_layout(before.cols, of.fields, ranked_names(of), after),
        forall|i: int|
            0 <= i < ranked_names(of).len() ==> honest(
                known_of(after.cols, #[trigger] ranked_names(of)[i]),
                false,
                false,
                after.rows,
                place_of(after.cols, ranked_names(of)[i]),
            ),
{
    let cols = mid.cols;
    assert(ranked_names(of) =~= seq![of.count, of.percent]);
    assert forall|n: Text, text: bool, evaluated: bool|
        n != of.percent && #[trigger] honest(
            known_of(cols, n),
            text,
            evaluated,
            mid.rows,
            place_of(cols, n),
        ) implies honest(known_of(cols, n), text, evaluated, after.rows, place_of(cols, n)) by {
        let place = place_of(cols, n);
        assert forall|i: int| 0 <= i < cut.len() implies can_hold(
            known_of(cols, n),
            at(#[trigger] cut[i], place),
        ) by {
            let j = choose|j: int| 0 <= j < mid.rows.len() && mid.rows[j] == cut[i];
            assert(can_hold(known_of(cols, n), at(mid.rows[j], place)));
        }
        super::cells::lemma_column_of(n, of.percent);
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            known_of(cols, n),
            at(#[trigger] after.rows[i], place),
        ) by {
            assert(at(after.rows[i], place) == at(cut[i], place));
            assert(can_hold(known_of(cols, n), at(cut[i], place)));
        }
    }
    assert forall|i: int| 0 <= i < of.fields.len() implies honest(
        known_of(cols, #[trigger] of.fields[i]),
        known_of(before.cols, of.fields[i]).kind is Str,
        known_of(before.cols, of.fields[i]).evaluated,
        after.rows,
        place_of(cols, of.fields[i]),
    ) by {
        let n = of.fields[i];
        assert(of.fields.contains(n));
        assert(honest(
            known_of(cols, n),
            known_of(beside.cols, n).kind is Str,
            known_of(beside.cols, n).evaluated,
            mid.rows,
            place_of(cols, n),
        ));
    }
    assert(honest(
        known_of(cols, of.percent),
        false,
        false,
        after.rows,
        place_of(cols, of.percent),
    ));
}

} // verus!
