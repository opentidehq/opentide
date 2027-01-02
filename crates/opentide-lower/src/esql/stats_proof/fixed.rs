//! An aggregate of a constant that the query writes out: what the meaning says it gives is the
//! constant, or a product of it and the number of rows.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::aggregate::{mean, percentile, total};
use opentide_semantics::function::{different, sorted};
use opentide_semantics::number::{fraction, is_finite, nearest, real_value};
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, listed, one, texts};
use opentide_semantics::words::Method;
use vstd::prelude::*;

use super::super::meaning::{Columns, as_double, row_free};
use super::super::stages::{
    Told, aggregate_is, column_of_rows, compared_values, constant, folded, in_rank, is_extreme,
    moved_to_eval, on, read_values,
};
use super::super::stats_fixed::{fixed_value, fixes, is_sound, shown_fixed};
use super::{counts_rows, is_percent, lemma_percent_constant, lemma_percent_within, shown};
use crate::spl::expression::doubles::{lemma_same_double, lemma_same_nearest};
use crate::told::doubles::lemma_two_to_above;

verus! {

/// A text is no other than itself.
proof fn lemma_texts_same(a: Text)
    ensures
        texts(a, a) is Tied,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_texts_same(a.skip(1));
    }
}

/// A constant is the least and the greatest of itself.
proof fn lemma_own_extreme(v: Value, greatest: bool)
    requires
        v is Bool || v is Str || v is Int || v is Real,
    ensures
        is_extreme(seq![v], greatest, v),
{
    if let Value::Str(s) = v {
        lemma_texts_same(s);
    }
    assert(compared_values(v, v) is Tied);
    assert(seq![v][0] == v);
}

/// The values of a constant as of a column: none of null.
pub(in crate::esql) open spec fn own_values(x: Expr) -> Seq<Value> {
    let v = fixed_value(x)->0;
    if v is Missing {
        Seq::empty()
    } else {
        seq![v]
    }
}

/// What a constant is where it is read as the values of a column.
proof fn lemma_own_values(t: Told, x: Expr)
    requires
        fixed_value(x) is Some,
    ensures
        constant(t, x) == fixed_value(x)->0,
        read_values(seq![constant(t, x)]) == own_values(x),
        row_free(x) && !moved_to_eval(x),
{
    let v = fixed_value(x)->0;
    reveal_with_fuel(row_free, 2);
    reveal_with_fuel(one, 2);
    reveal_with_fuel(read_values, 2);
    assert(constant(t, x) == v);
    let all = seq![v];
    assert(all.drop_last() =~= Seq::empty());
    assert(read_values(all) =~= own_values(x));
}

/// The sum, the mean and each value between ranks of one number.
proof fn lemma_of_one(v: Value, p: Value)
    requires
        is_sound(v),
    ensures
        total(seq![v]) == v,
        mean(seq![v]) == as_double(v),
        percentile(seq![v], p, Method::Linear) == as_double(v),
{
    let all = seq![v];
    assert(all.drop_last() =~= Seq::empty());
    assert(all.last() == v && all[0] == v);
    reveal_with_fuel(opentide_semantics::aggregate::sum, 2);
    let (n, d) = fraction(v);
    if let Value::Real(r) = v {
        lemma_same_double(r);
    }
    assert(d > 0);
    assert(opentide_semantics::aggregate::sum(all) == (n, d)) by (nonlinear_arith)
        requires
            opentide_semantics::aggregate::sum(all) == (0 * d + n * 1, 1 * d),
    ;
    assert(d * 1 == d);
    let many = all.len() as int;
    assert(many == 1);
    let (u, w) = fraction(p);
    lemma_two_to_above(1074);
    assert(w > 0);
    let (x, y) = (u * (many - 1), 100 * w);
    assert(x == 0) by (nonlinear_arith)
        requires
            x == u * (many - 1),
            many == 1,
    ;
    assert(0int / y == 0) by (nonlinear_arith)
        requires
            y > 0,
    ;
    let low = opentide_semantics::number::down(x, y);
    assert(low == 0);
    let part = x - low * y;
    assert(low * y == 0) by (nonlinear_arith)
        requires
            low == 0,
    ;
    assert(part == 0);
    let k = d * y;
    assert(k > 0) by (nonlinear_arith)
        requires
            k == d * y,
            d > 0,
            y > 0,
    ;
    let (top, under) = (n * d * y + (n * d - n * d) * part, d * d * y);
    assert(top == k * n && under == k * d) by (nonlinear_arith)
        requires
            k == d * y,
            part == 0,
            top == n * d * y + (n * d - n * d) * part,
            under == d * d * y,
    ;
    lemma_same_nearest(n, d, k);
    assert(percentile(all, p, Method::Linear) == real_value(top, under));
    assert(real_value(k * n, k * d) == real_value(n, d));
}

/// What such an aggregate gives of some rows is what the meaning says.
pub(in crate::esql) proof fn lemma_fixed_is(t: Told, cols: Columns, c: Call, rows: Seq<Record>)
    requires
        fixes(c),
    ensures
        aggregate_is(t, cols, c, rows, shown_fixed(c, Value::Int(rows.len() as int))),
{
    letters!["count" "min" "max" "top" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg" "median_absolute_deviation"];
    let x = c.args@[0];
    let v = fixed_value(x)->0;
    let own = seq![v];
    lemma_own_values(t, x);
    if v is Missing {
        reveal_with_fuel(different, 2);
        if c.name@ == "count"@ {
            lemma_own_rows(t, cols, c, rows);
        }
        return;
    }
    lemma_own_extreme(v, false);
    lemma_own_extreme(v, true);
    assert(own.drop_last() =~= Seq::empty());
    reveal_with_fuel(different, 2);
    reveal_with_fuel(sorted, 2);
    assert(in_rank(own) =~= own);
    if is_sound(v) {
        lemma_of_one(v, Value::Int(50));
        if c.name@ == "percentile"@ {
            lemma_percent_constant(t, c.args@[1]);
            lemma_percent_within(c.args@[1]);
            lemma_of_one(v, constant(t, c.args@[1]));
        }
    }
}

/// What a constant is on each row.
proof fn lemma_own_rows(t: Told, cols: Columns, c: Call, rows: Seq<Record>)
    requires
        c.args@.len() > 0,
        fixed_value(c.args@[0]) is Some,
    ensures
        read_values(column_of_rows(t, cols, c, 0, rows)).len() == if fixed_value(
            c.args@[0],
        )->0 is Missing {
            0
        } else {
            rows.len()
        },
    decreases rows.len(),
{
    let each = column_of_rows(t, cols, c, 0, rows);
    reveal_with_fuel(one, 2);
    if rows.len() > 0 {
        let less = rows.drop_last();
        lemma_own_rows(t, cols, c, less);
        assert(each.drop_last() =~= column_of_rows(t, cols, c, 0, less));
        assert(each.last() == on(t, cols, rows.last(), c.args@[0]));
        assert(each.last() == fixed_value(c.args@[0])->0);
    }
}

/// What the column of a number of rows shows is what the meaning says of the constant.
pub(in crate::esql) proof fn lemma_rows_told(
    t: Told,
    cols: Columns,
    c: Call,
    rows: Seq<Record>,
    v: Value,
)
    requires
        counts_rows(c),
        c.args@.len() > 0,
        !(c.args@[0].says is Star),
        v == Value::Int(rows.len() as int),
    ensures
        aggregate_is(t, cols, c, rows, one(shown(c, v))),
{
    letters!["count" "min" "max" "top" "count_distinct" "sum" "avg" "median" "percentile" "weighted_avg" "median_absolute_deviation" "present" "absent"];
    reveal_with_fuel(one, 2);
    if fixes(c) {
        lemma_fixed_is(t, cols, c, rows);
        assert(!(shown(c, v) is List)) by {
            assert(!(fixed_value(c.args@[0])->0 is List));
        }
    } else {
        lemma_own_rows(t, cols, c, rows);
    }
}

} // verus!
