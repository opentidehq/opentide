//! `WEIGHTED_AVG(x, w)` written as `TO_DOUBLE(SUM(x * w)) / SUM(w)`: a `STATS` of what
//! `stats_weighed` writes gives what the one of the query does ([`lemma_command_out`],
//! [`lemma_inline_out`]), and its columns are the same ([`lemma_columns_out`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Expr, Field, Says, Sign};
use opentide_semantics::env::Table;
use opentide_semantics::keys::Group;
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

use super::meaning::{
    self, Columns, called, chain_type, chain_value, joined_type, operand_name, operate, row_free,
    type_of, value, whole_type, written_unsigned,
};
use super::stages::{
    Flow, Told, aggregate_is, asked, by_rows, call_is, column_of_rows, empties, field_is,
    given_columns, group_values, has_aggregate, inline_command, inline_row, inline_values,
    is_aggregate_call, is_folded, is_sum, is_weighted, key_columns, key_written, keyed_row,
    may_empty, maybe_over_constant, on, over_args, over_chain, over_chain_type, over_constant,
    over_single, over_type, over_types, over_value, read_values, reads_only, stats_command,
    stats_groups, title, titles, total_type, weighed, within as part_of,
};
use super::stats_over_proof::lemma_part_part;
use super::stats_over_proof::spine::{
    around, counts, lemma_called_alike, lemma_called_spread, lemma_cast_alike, lemma_negated_alike,
    lemma_no_other, lemma_spread_name, placed, spread, steady,
};
use super::value::Ty;

verus! {

// What is written ------------------------------------------------------------------
/// Whether an expression names a column that it computes of.
pub(crate) open spec fn reads_row(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Name(n) => n is Some,
        Says::Minus(x) => reads_row(*x),
        Says::Cast(x, _) => reads_row(*x),
        Says::Chain(first, rest) => reads_row(*first) || exists|i: int|
            0 <= i < rest@.len() && reads_row((#[trigger] rest@[i]).1),
        Says::Call(c) => !(c.kind is Aggregate) && exists|i: int|
            0 <= i < c.args@.len() && reads_row(#[trigger] c.args@[i]),
        _ => false,
    }
}

/// Then it is no constant.
proof fn lemma_reads_row(of: Expr)
    requires
        reads_row(of),
    ensures
        !row_free(of),
    decreases of,
{
    match of.says {
        Says::Minus(x) => lemma_reads_row(*x),
        Says::Cast(x, _) => lemma_reads_row(*x),
        Says::Chain(first, rest) => {
            if reads_row(*first) {
                lemma_reads_row(*first);
            } else {
                let i = choose|i: int| 0 <= i < rest@.len() && reads_row((#[trigger] rest@[i]).1);
                lemma_reads_row(rest@[i].1);
            }
        },
        Says::Call(c) => {
            let i = choose|i: int| 0 <= i < c.args@.len() && reads_row(#[trigger] c.args@[i]);
            lemma_reads_row(c.args@[i]);
        },
        _ => {},
    }
}

/// Whether an expression is a `WEIGHTED_AVG` of two that read the row.
pub(crate) open spec fn weighs(of: Expr) -> bool {
    of.says matches Says::Call(c) && c.kind is Aggregate && c.name@ == "weighted_avg"@
        && c.args@.len() == 2 && reads_row(c.args@[0]) && reads_row(c.args@[1])
}

/// The call that an expression is.
pub(crate) open spec fn call_in(of: Expr) -> Call {
    match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    }
}

/// Whether an expression is `SUM(x)`.
pub(crate) open spec fn is_sum_call(of: Expr, x: Expr) -> bool {
    of.says matches Says::Call(c) && c.kind is Aggregate && c.name@ == "sum"@ && c.args@ == seq![x]
}

/// Whether an expression is `x * w`.
pub(crate) open spec fn product_of(of: Expr, x: Expr, w: Expr) -> bool {
    of.says matches Says::Chain(first, rest) && *first == x && rest@ == seq![(Sign::Times, w)]
}

/// The two sums of a quotient, and the product that the first is of.
pub(crate) open spec fn above_in(to: Expr) -> Expr {
    match to.says {
        Says::Chain(first, _) => call_in(*first).args@[0],
        _ => arbitrary(),
    }
}

/// The other sum.
pub(crate) open spec fn below_in(to: Expr) -> Expr {
    match to.says {
        Says::Chain(_, rest) => rest@[0].1,
        _ => arbitrary(),
    }
}

/// Whether `to` is `TO_DOUBLE(SUM(x * w)) / SUM(w)`, written where `WEIGHTED_AVG(x, w)` is.
pub(crate) open spec fn quotient_of(of: Expr, to: Expr) -> bool {
    &&& placed(of, to)
    &&& of.says is Call
    &&& to.says matches Says::Chain(first, rest) && {
        let (x, w) = (call_in(of).args@[0], call_in(of).args@[1]);
        &&& first.at == of.at
        &&& first.says matches Says::Call(d) && d.kind is Scalar && d.name@ == "to_double"@
            && d.args@ == seq![above_in(to)]
        &&& above_in(to).at == of.at && is_sum_call(above_in(to), call_in(above_in(to)).args@[0])
        &&& product_of(call_in(above_in(to)).args@[0], x, w)
        &&& rest@ == seq![(Sign::Over, below_in(to))]
        &&& below_in(to).at == of.at && is_sum_call(below_in(to), w)
    }
}

/// Which quotient stands for which `WEIGHTED_AVG`.
pub(crate) type Swaps = Map<Expr, Expr>;

/// The calls that are followed: what one gives depends on the values of its arguments, and on
/// no more of how they are written than is the same.
pub(crate) open spec fn plain_call(c: Call) -> bool {
    &&& c.kind is Scalar
    &&& spread(c.name@) || around(c.name@) && forall|i: int|
        1 <= i < c.args@.len() ==> steady(#[trigger] c.args@[i])
}

/// The types that `::` converts to by the value alone.
pub(crate) open spec fn value_cast(name: Text) -> bool {
    meaning::cast_function(name) != "to_dateperiod"@ && meaning::cast_function(name)
        != "to_timeduration"@
}

/// Whether an expression is a call of a function of letter case, which a comparison reads past.
pub(crate) open spec fn cases(of: Expr) -> bool {
    of.says matches Says::Call(c) && (c.name@ == "to_lower"@ || c.name@ == "to_upper"@)
}

/// Whether `to` is an expression with a quotient in the place of each `WEIGHTED_AVG`.
pub(crate) open spec fn rewrote(e: Expr, to: Expr, f: Swaps) -> bool
    decreases e,
{
    if is_aggregate_call(e) {
        if weighs(e) {
            f.contains_key(e) && to == f[e] && quotient_of(e, to)
        } else {
            to == e
        }
    } else if steady(e) {
        to == e
    } else {
        placed(e, to) && counts(e) && match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                &&& plain_call(c) && d.name@ == c.name@ && d.kind == c.kind
                &&& c.args@.len() == d.args@.len()
                &&& forall|i: int|
                    0 <= i < c.args@.len() ==> rewrote(#[trigger] c.args@[i], d.args@[i], f)
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                &&& rewrote(*first, *start, f)
                &&& rest@.len() == more@.len()
                &&& forall|i: int|
                    0 <= i < rest@.len() ==> more@[i].0 == (#[trigger] rest@[i]).0 && rewrote(
                        rest@[i].1,
                        more@[i].1,
                        f,
                    )
            },
            (Says::Minus(x), Says::Minus(y)) => rewrote(*x, *y, f),
            (Says::Cast(x, n), Says::Cast(y, m)) => n@ == m@ && value_cast(n@) && rewrote(
                *x,
                *y,
                f,
            ),
            (Says::Compare(op, a, b), Says::Compare(also, c, d)) => {
                &&& also == op && !cases(*a) && !cases(*b)
                &&& rewrote(*a, *c, f) && rewrote(*b, *d, f)
            },
            _ => false,
        }
    }
}

/// Whether each quotient is one, and stands in the expression.
pub(crate) open spec fn swapped(f: Swaps, to: Expr) -> bool {
    forall|a: Expr| #[trigger]
        f.contains_key(a) ==> weighs(a) && quotient_of(a, f[a]) && part_of(f[a], to)
}

/// The same of some expressions.
pub(crate) open spec fn swapped_some(f: Swaps, to: Seq<Expr>) -> bool {
    forall|a: Expr| #[trigger]
        f.contains_key(a) ==> weighs(a) && quotient_of(a, f[a]) && exists|i: int|
            0 <= i < to.len() && part_of(f[a], #[trigger] to[i])
}

/// Whether each `WEIGHTED_AVG` stands at a place that was seen from the one at `from` on.
pub(crate) open spec fn dated(f: Swaps, seen: Seq<usize>, from: int) -> bool {
    forall|a: Expr| #[trigger]
        f.contains_key(a) ==> exists|i: int|
            from <= i < seen.len() && #[trigger] seen[i] == a.at.start
}

/// Whether no place was seen twice.
pub(crate) open spec fn unlike(seen: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < j < seen.len() ==> #[trigger] seen[i] != #[trigger] seen[j]
}

/// Whether each of some expressions is written so.
pub(crate) open spec fn out_all(
    of: Seq<Expr>,
    to: Seq<Expr>,
    f: Swaps,
    seen: Seq<usize>,
    from: int,
) -> bool {
    &&& of.len() == to.len()
    &&& forall|i: int| 0 <= i < of.len() ==> rewrote(#[trigger] of[i], to[i], f)
    &&& swapped_some(f, to) && dated(f, seen, from)
}

/// The expressions of the parts of a chain after the first.
pub(crate) open spec fn parts_of(of: Seq<(Sign, Expr)>) -> Seq<Expr> {
    of.map_values(|p: (Sign, Expr)| p.1)
}

/// The same of the parts of a chain after the first.
pub(crate) open spec fn out_rest(
    of: Seq<(Sign, Expr)>,
    to: Seq<(Sign, Expr)>,
    f: Swaps,
    seen: Seq<usize>,
    from: int,
) -> bool {
    &&& out_all(parts_of(of), parts_of(to), f, seen, from)
    &&& of.len() == to.len()
    &&& forall|i: int| 0 <= i < of.len() ==> to[i].0 == (#[trigger] of[i]).0
}

/// Whether some expressions are others as they are written here, for some quotients.
pub(crate) open spec fn is_out_all(
    of: Seq<Expr>,
    to: Seq<Expr>,
    seen: Seq<usize>,
    from: int,
) -> bool {
    exists|f: Swaps| #[trigger] out_all(of, to, f, seen, from)
}

/// The same of the parts of a chain after the first.
pub(crate) open spec fn is_out_rest(
    of: Seq<(Sign, Expr)>,
    to: Seq<(Sign, Expr)>,
    seen: Seq<usize>,
    from: int,
) -> bool {
    exists|f: Swaps| #[trigger] out_rest(of, to, f, seen, from)
}

/// Whether a `WEIGHTED_AVG` of two that read the row stands in an expression.
pub(crate) open spec fn weighs_in(e: Expr) -> bool
    decreases e,
{
    if is_aggregate_call(e) {
        weighs(e)
    } else {
        match e.says {
            Says::Minus(x) => weighs_in(*x),
            Says::Cast(x, _) => weighs_in(*x),
            Says::Compare(_, left, right) => weighs_in(*left) || weighs_in(*right),
            Says::Chain(first, rest) => weighs_in(*first) || exists|i: int|
                0 <= i < rest@.len() && weighs_in((#[trigger] rest@[i]).1),
            Says::Call(c) => exists|i: int|
                0 <= i < c.args@.len() && weighs_in(#[trigger] c.args@[i]),
            _ => false,
        }
    }
}

/// The places of each `WEIGHTED_AVG` of an expression, after those of `seen`. `None` where one
/// place is read twice, or a part is none that is followed: a condition, a span of time, or a
/// function that is not one of `plain_call`.
pub(crate) open spec fn places(e: Expr, seen: Seq<usize>) -> Option<Seq<usize>>
    decreases e, 0nat,
{
    if steady(e) {
        Some(seen)
    } else if is_aggregate_call(e) {
        if !weighs(e) {
            Some(seen)
        } else if seen.contains(e.at.start) {
            None
        } else {
            Some(seen.push(e.at.start))
        }
    } else if !counts(e) {
        None
    } else {
        match e.says {
            Says::Call(c) => if plain_call(c) {
                places_all(c.args@, c.args@.len(), seen)
            } else {
                None
            },
            Says::Chain(first, rest) => match places(*first, seen) {
                Some(more) => places_rest(rest@, rest@.len(), more),
                None => None,
            },
            Says::Minus(x) => places(*x, seen),
            Says::Cast(x, name) => if value_cast(name@) {
                places(*x, seen)
            } else {
                None
            },
            Says::Compare(_, left, right) => if cases(*left) || cases(*right) {
                None
            } else {
                match places(*left, seen) {
                    Some(more) => places(*right, more),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

/// The same of the first `n` of some expressions.
pub(crate) open spec fn places_all(of: Seq<Expr>, n: nat, seen: Seq<usize>) -> Option<Seq<usize>>
    decreases of, n,
{
    if n == 0 || n > of.len() {
        Some(seen)
    } else {
        match places_all(of, (n - 1) as nat, seen) {
            Some(more) => places(of[n - 1], more),
            None => None,
        }
    }
}

/// The same of the first `n` parts of a chain after the first.
pub(crate) open spec fn places_rest(of: Seq<(Sign, Expr)>, n: nat, seen: Seq<usize>) -> Option<
    Seq<usize>,
>
    decreases of, n,
{
    if n == 0 || n > of.len() {
        Some(seen)
    } else {
        match places_rest(of, (n - 1) as nat, seen) {
            Some(more) => places(of[n - 1].1, more),
            None => None,
        }
    }
}

/// Where a part is not followed or is read twice, the whole is not.
pub(crate) proof fn lemma_places_all(of: Seq<Expr>, n: nat, seen: Seq<usize>)
    requires
        0 < n <= of.len(),
    ensures
        places_all(of, n, seen) is None ==> places_all(of, of.len(), seen) is None,
        places_all(of, n, seen) == match places_all(of, (n - 1) as nat, seen) {
            Some(more) => places(of[n - 1], more),
            None => None,
        },
    decreases of.len() - n,
{
    if n < of.len() {
        lemma_places_all(of, n + 1, seen);
    }
}

/// The same of the parts of a chain after the first.
pub(crate) proof fn lemma_places_rest(of: Seq<(Sign, Expr)>, n: nat, seen: Seq<usize>)
    requires
        0 < n <= of.len(),
    ensures
        places_rest(of, n, seen) is None ==> places_rest(of, of.len(), seen) is None,
        places_rest(of, n, seen) == match places_rest(of, (n - 1) as nat, seen) {
            Some(more) => places(of[n - 1].1, more),
            None => None,
        },
    decreases of.len() - n,
{
    if n < of.len() {
        lemma_places_rest(of, n + 1, seen);
    }
}

/// Whether a `WEIGHTED_AVG` of two that read the row has to be written as its quotient.
pub(crate) open spec fn must_weigh(e: Expr) -> bool {
    weighs_in(e) && places(e, Seq::empty()) is Some
}

/// One that stands alone has to be.
proof fn lemma_must_weigh(e: Expr)
    requires
        weighs(e),
    ensures
        must_weigh(e),
{
}

/// Whether a field is another as it is written here: its value with a quotient in the place of
/// each `WEIGHTED_AVG` where that has to be, and else the same.
pub(crate) open spec fn field_out(of: Field, to: Field) -> bool {
    if must_weigh(of.value) {
        &&& to.at == of.at && to.name == of.name && to.only == of.only && to.is_filter
            == of.is_filter
        &&& exists|f: Swaps| #[trigger] rewrote(of.value, to.value, f) && swapped(f, to.value)
    } else {
        to == of
    }
}

/// The same of each field of a `STATS`.
pub(crate) open spec fn written_out(of: Seq<Field>, to: Seq<Field>) -> bool {
    &&& of.len() == to.len()
    &&& forall|i: int| 0 <= i < of.len() ==> field_out(#[trigger] of[i], to[i])
}

// How it is written ----------------------------------------------------------------
/// The types that are no spans of time.
pub(crate) proof fn lemma_value_cast(name: Text)
    ensures
        name != "date_period"@ && name != "time_duration"@ && name != "dateperiod"@ && name
            != "timeduration"@ <==> value_cast(name),
{
    letters!["date_period" "time_duration" "dateperiod" "timeduration" "to_dateperiod"
        "to_timeduration" "to_" "to_boolean" "to_integer" "to_string" "to_datetime" "to_geopoint"
        "to_geoshape" "to_cartesianpoint" "to_cartesianshape" "bool" "boolean" "int" "integer"
        "keyword" "string" "date" "datetime" "geo_point" "geo_shape" "cartesian_point"
        "cartesian_shape"];
    assert("dateperiod"@.len() == 10 && "timeduration"@.len() == 12);
    assert("bool"@.len() == 4 && "boolean"@.len() == 7 && "int"@.len() == 3 && "integer"@.len()
        == 7);
    assert("keyword"@.len() == 7 && "string"@.len() == 6 && "date"@.len() == 4);
    assert("datetime"@.len() == 8 && "geo_point"@.len() == 9 && "geo_shape"@.len() == 9);
    assert("cartesian_point"@.len() == 15 && "cartesian_shape"@.len() == 15);
    assert("date_period"@.len() == 11 && "time_duration"@.len() == 13);
    assert("to_"@ + "dateperiod"@ =~= "to_dateperiod"@);
    assert("to_"@ + "timeduration"@ =~= "to_timeduration"@);
    let made = "to_"@ + name;
    assert(made.skip(3) =~= name);
    assert("to_dateperiod"@.skip(3) =~= "dateperiod"@);
    assert("to_timeduration"@.skip(3) =~= "timeduration"@);
    assert("to_boolean"@.len() == 10 && "to_integer"@.len() == 10 && "to_string"@.len() == 9);
    assert("to_datetime"@.len() == 11 && "to_geopoint"@.len() == 11 && "to_geoshape"@.len() == 11);
    assert("to_cartesianpoint"@.len() == 17 && "to_cartesianshape"@.len() == 17);
    assert("to_dateperiod"@.len() == 13 && "to_timeduration"@.len() == 15);
}

/// More quotients change nothing of what is written.
proof fn lemma_more(e: Expr, to: Expr, f: Swaps, g: Swaps)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> g.contains_key(a) && g[a] == f[a],
    ensures
        rewrote(e, to, g),
    decreases e,
{
    if !is_aggregate_call(e) && !steady(e) {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                assert forall|i: int| 0 <= i < c.args@.len() implies rewrote(
                    #[trigger] c.args@[i],
                    d.args@[i],
                    g,
                ) by {
                    lemma_more(c.args@[i], d.args@[i], f, g);
                }
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                lemma_more(*first, *start, f, g);
                assert forall|i: int| 0 <= i < rest@.len() implies more@[i].0 == (
                #[trigger] rest@[i]).0 && rewrote(rest@[i].1, more@[i].1, g) by {
                    lemma_more(rest@[i].1, more@[i].1, f, g);
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_more(*x, *y, f, g),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_more(*x, *y, f, g),
            (Says::Compare(_, a, b), Says::Compare(_, c, d)) => {
                lemma_more(*a, *c, f, g);
                lemma_more(*b, *d, f, g);
            },
            _ => {},
        }
    }
}

/// One quotient.
pub(crate) proof fn lemma_one_swap(e: Expr, to: Expr, had: Seq<usize>, seen: Seq<usize>)
    requires
        weighs(e),
        quotient_of(e, to),
        seen == had.push(e.at.start),
    ensures
        exists|f: Swaps| #[trigger]
            rewrote(e, to, f) && swapped(f, to) && dated(f, seen, had.len() as int),
{
    let f = Map::<Expr, Expr>::empty().insert(e, to);
    assert(part_of(to, to));
    assert(seen[had.len() as int] == e.at.start);
    assert(rewrote(e, to, f) && swapped(f, to) && dated(f, seen, had.len() as int));
}

/// Two that share no place are one.
proof fn lemma_union(f: Swaps, g: Swaps, from: int, mid: Seq<usize>, seen: Seq<usize>)
    requires
        0 <= from <= mid.len() <= seen.len(),
        unlike(seen),
        forall|i: int| 0 <= i < mid.len() ==> #[trigger] seen[i] == mid[i],
        dated(f, mid, from),
        dated(g, seen, mid.len() as int),
    ensures
        dated(f.union_prefer_right(g), seen, from),
        forall|a: Expr| #[trigger]
            f.contains_key(a) ==> f.union_prefer_right(g).contains_key(a) && f.union_prefer_right(
                g,
            )[a] == f[a],
        forall|a: Expr| #[trigger]
            g.contains_key(a) ==> f.union_prefer_right(g).contains_key(a) && f.union_prefer_right(
                g,
            )[a] == g[a],
        forall|a: Expr| #[trigger]
            f.union_prefer_right(g).contains_key(a) ==> f.contains_key(a) || g.contains_key(a),
{
    let h = f.union_prefer_right(g);
    assert forall|a: Expr| #[trigger] f.contains_key(a) implies !g.contains_key(a) by {
        if g.contains_key(a) {
            let i = choose|i: int| from <= i < mid.len() && #[trigger] mid[i] == a.at.start;
            let j = choose|j: int| mid.len() <= j < seen.len() && #[trigger] seen[j] == a.at.start;
            assert(seen[i] == mid[i]);
        }
    }
    assert forall|a: Expr| #[trigger] h.contains_key(a) implies exists|i: int|
        from <= i < seen.len() && #[trigger] seen[i] == a.at.start by {
        if f.contains_key(a) {
            let i = choose|i: int| from <= i < mid.len() && #[trigger] mid[i] == a.at.start;
            assert(seen[i] == a.at.start);
        } else {
            assert(g.contains_key(a));
        }
    }
}

/// One more.
pub(crate) proof fn lemma_join(
    of: Seq<Expr>,
    to: Seq<Expr>,
    f: Swaps,
    e: Expr,
    made: Expr,
    g: Swaps,
    from: int,
    mid: Seq<usize>,
    seen: Seq<usize>,
)
    requires
        0 <= from <= mid.len() <= seen.len(),
        unlike(seen),
        forall|i: int| 0 <= i < mid.len() ==> #[trigger] seen[i] == mid[i],
        out_all(of, to, f, mid, from),
        rewrote(e, made, g) && swapped(g, made) && dated(g, seen, mid.len() as int),
    ensures
        out_all(of.push(e), to.push(made), f.union_prefer_right(g), seen, from),
{
    let h = f.union_prefer_right(g);
    let (all, more) = (of.push(e), to.push(made));
    lemma_union(f, g, from, mid, seen);
    assert forall|i: int| 0 <= i < all.len() implies rewrote(#[trigger] all[i], more[i], h) by {
        if i < of.len() {
            assert(all[i] == of[i] && more[i] == to[i]);
            lemma_more(of[i], to[i], f, h);
        } else {
            lemma_more(e, made, g, h);
        }
    }
    assert forall|a: Expr| #[trigger] h.contains_key(a) implies weighs(a) && quotient_of(a, h[a])
        && exists|i: int| 0 <= i < more.len() && part_of(h[a], #[trigger] more[i]) by {
        if g.contains_key(a) {
            assert(more[to.len() as int] == made);
        } else {
            assert(f.contains_key(a));
            let i = choose|i: int| 0 <= i < to.len() && part_of(f[a], #[trigger] to[i]);
            assert(more[i] == to[i]);
        }
    }
}

/// What is written in the parts is written in the whole.
pub(crate) proof fn lemma_out_more(e: Expr, says: Says, f: Swaps, seen: Seq<usize>, from: int)
    requires
        !is_aggregate_call(e) && !steady(e) && counts(e),
        dated(f, seen, from),
        match (e.says, says) {
            (Says::Call(c), Says::Call(d)) => plain_call(c) && d.name@ == c.name@ && d.kind
                == c.kind && out_all(c.args@, d.args@, f, seen, from),
            (Says::Minus(x), Says::Minus(y)) => rewrote(*x, *y, f) && swapped(f, *y),
            (Says::Cast(x, n), Says::Cast(y, m)) => n@ == m@ && value_cast(n@) && rewrote(*x, *y, f)
                && swapped(f, *y),
            _ => false,
        },
    ensures
        forall|to: Expr| #[trigger]
            placed(e, to) && to.says == says ==> rewrote(e, to, f) && swapped(f, to),
{
    assert forall|to: Expr| #[trigger] placed(e, to) && to.says == says implies rewrote(e, to, f)
        && swapped(f, to) by {
        assert forall|a: Expr| #[trigger] f.contains_key(a) implies weighs(a) && quotient_of(
            a,
            f[a],
        ) && part_of(f[a], to) by {
            match says {
                Says::Call(d) => {
                    let i = choose|i: int|
                        0 <= i < d.args@.len() && part_of(f[a], #[trigger] d.args@[i]);
                    assert(part_of(f[a], d.args@[i]));
                },
                _ => {},
            }
        }
    }
}

/// The same of a chain.
pub(crate) proof fn lemma_join_rest(
    e: Expr,
    says: Says,
    f: Swaps,
    g: Swaps,
    from: int,
    mid: Seq<usize>,
    seen: Seq<usize>,
)
    requires
        0 <= from <= mid.len() <= seen.len(),
        unlike(seen),
        forall|i: int| 0 <= i < mid.len() ==> #[trigger] seen[i] == mid[i],
        !steady(e) && counts(e),
        dated(f, mid, from),
        match (e.says, says) {
            (Says::Chain(first, rest), Says::Chain(start, more)) => rewrote(*first, *start, f)
                && swapped(f, *start) && out_rest(rest@, more@, g, seen, mid.len() as int),
            _ => false,
        },
    ensures
        ({
            let h = f.union_prefer_right(g);
            dated(h, seen, from) && forall|to: Expr| #[trigger]
                placed(e, to) && to.says == says ==> rewrote(e, to, h) && swapped(h, to)
        }),
{
    let h = f.union_prefer_right(g);
    lemma_union(f, g, from, mid, seen);
    match (e.says, says) {
        (Says::Chain(first, rest), Says::Chain(start, more)) => {
            lemma_more(*first, *start, f, h);
            assert forall|i: int| 0 <= i < rest@.len() implies more@[i].0 == (#[trigger] rest@[i]).0
                && rewrote(rest@[i].1, more@[i].1, h) by {
                assert(parts_of(rest@)[i] == rest@[i].1 && parts_of(more@)[i] == more@[i].1);
                lemma_more(rest@[i].1, more@[i].1, g, h);
            }
            assert forall|to: Expr| #[trigger] placed(e, to) && to.says == says implies rewrote(
                e,
                to,
                h,
            ) && swapped(h, to) by {
                assert forall|a: Expr| #[trigger] h.contains_key(a) implies weighs(a)
                    && quotient_of(a, h[a]) && part_of(h[a], to) by {
                    if g.contains_key(a) {
                        let i = choose|i: int|
                            0 <= i < parts_of(more@).len() && part_of(
                                g[a],
                                #[trigger] parts_of(more@)[i],
                            );
                        assert(part_of(g[a], more@[i].1));
                    } else {
                        assert(f.contains_key(a));
                    }
                }
            }
        },
        _ => {},
    }
}

/// The same of a comparison.
pub(crate) proof fn lemma_join_sides(
    e: Expr,
    says: Says,
    f: Swaps,
    g: Swaps,
    from: int,
    mid: Seq<usize>,
    seen: Seq<usize>,
)
    requires
        0 <= from <= mid.len() <= seen.len(),
        unlike(seen),
        forall|i: int| 0 <= i < mid.len() ==> #[trigger] seen[i] == mid[i],
        !steady(e) && counts(e),
        dated(f, mid, from) && dated(g, seen, mid.len() as int),
        match (e.says, says) {
            (Says::Compare(op, a, b), Says::Compare(also, c, d)) => {
                &&& also == op && !cases(*a) && !cases(*b)
                &&& rewrote(*a, *c, f) && swapped(f, *c)
                &&& rewrote(*b, *d, g) && swapped(g, *d)
            },
            _ => false,
        },
    ensures
        ({
            let h = f.union_prefer_right(g);
            dated(h, seen, from) && forall|to: Expr| #[trigger]
                placed(e, to) && to.says == says ==> rewrote(e, to, h) && swapped(h, to)
        }),
{
    let h = f.union_prefer_right(g);
    lemma_union(f, g, from, mid, seen);
    match (e.says, says) {
        (Says::Compare(_, a, b), Says::Compare(_, c, d)) => {
            lemma_more(*a, *c, f, h);
            lemma_more(*b, *d, g, h);
            assert forall|to: Expr| #[trigger] placed(e, to) && to.says == says implies rewrote(
                e,
                to,
                h,
            ) && swapped(h, to) by {
                assert forall|x: Expr| #[trigger] h.contains_key(x) implies weighs(x)
                    && quotient_of(x, h[x]) && part_of(h[x], to) by {
                    if g.contains_key(x) {
                        assert(part_of(g[x], *d));
                    } else {
                        assert(f.contains_key(x) && part_of(f[x], *c));
                    }
                }
            }
        },
        _ => {},
    }
}

// What it gives --------------------------------------------------------------------
/// The parts of a quotient stand in it.
proof fn lemma_quotient_parts(of: Expr, to: Expr)
    requires
        quotient_of(of, to),
    ensures
        part_of(above_in(to), to) && part_of(below_in(to), to),
        part_of(call_in(of).args@[0], to) && part_of(call_in(of).args@[1], to),
        part_of(call_in(above_in(to)).args@[0], to),
        has_aggregate(to),
        match to.says {
            Says::Chain(first, _) => has_aggregate(*first),
            _ => false,
        },
{
    let (above, below) = (above_in(to), below_in(to));
    let product = call_in(above).args@[0];
    let (x, w) = (call_in(of).args@[0], call_in(of).args@[1]);
    match (to.says, product.says) {
        (Says::Chain(first, rest), Says::Chain(a, more)) => {
            assert(part_of(above, above) && part_of(below, below) && part_of(product, product));
            assert(part_of(x, x) && part_of(w, w));
            assert(call_in(*first).args@[0] == above);
            assert(part_of(above, *first));
            assert(rest@[0].1 == below);
            assert(more@[0].1 == w);
            assert(part_of(x, product) && part_of(w, product));
            assert(part_of(product, above));
            assert(is_aggregate_call(above));
            assert(part_of(above, to));
            assert(has_aggregate(*first));
            assert(has_aggregate(to));
            lemma_part_part(product, above, to);
            lemma_part_part(x, product, to);
            lemma_part_part(w, product, to);
        },
        _ => {},
    }
}

/// An aggregate of the query is one of what is written, or has a quotient there.
proof fn lemma_part_kept(e: Expr, to: Expr, f: Swaps, a: Expr)
    requires
        rewrote(e, to, f),
        part_of(a, e),
        is_aggregate_call(a),
    ensures
        f.contains_key(a) || part_of(a, to),
    decreases e,
{
    if is_aggregate_call(e) {
        if weighs(e) && a != e {
            lemma_quotient_parts(e, to);
            let c = call_in(e);
            let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
            lemma_part_part(a, c.args@[i], to);
        }
    } else if !steady(e) {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
                lemma_part_kept(c.args@[i], d.args@[i], f, a);
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                if part_of(a, *first) {
                    lemma_part_kept(*first, *start, f, a);
                } else {
                    let i = choose|i: int|
                        0 <= i < rest@.len() && part_of(a, (#[trigger] rest@[i]).1);
                    lemma_part_kept(rest@[i].1, more@[i].1, f, a);
                    assert(part_of(a, more@[i].1) ==> part_of(a, to));
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_part_kept(*x, *y, f, a),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_part_kept(*x, *y, f, a),
            (Says::Compare(_, left, right), Says::Compare(_, start, end)) => {
                if part_of(a, *left) {
                    lemma_part_kept(*left, *start, f, a);
                } else {
                    lemma_part_kept(*right, *end, f, a);
                }
            },
            _ => {},
        }
    }
}

/// What is written has no other aggregates than those of the query and sums.
proof fn lemma_part_back(e: Expr, to: Expr, f: Swaps, a: Expr)
    requires
        rewrote(e, to, f),
        part_of(a, to),
        is_aggregate_call(a),
    ensures
        part_of(a, e) || call_in(a).name@ == "sum"@,
    decreases e,
{
    if is_aggregate_call(e) {
        if weighs(e) {
            let c = call_in(e);
            let (above, below) = (above_in(to), below_in(to));
            let product = call_in(above).args@[0];
            match (to.says, product.says) {
                (Says::Chain(first, rest), Says::Chain(x, more)) => {
                    assert(a != to && a != *first);
                    if part_of(a, *first) {
                        assert(call_in(*first).args@[0] == above && part_of(a, above));
                        if a != above {
                            assert(part_of(a, product) && a != product);
                            if part_of(a, *x) {
                                assert(part_of(a, c.args@[0]));
                            } else {
                                assert(more@[0].1 == c.args@[1]);
                                assert(part_of(a, c.args@[1]));
                            }
                        }
                    } else {
                        assert(part_of(a, rest@[0].1) && rest@[0].1 == below);
                        if a != below {
                            assert(call_in(below).args@[0] == c.args@[1]);
                            assert(part_of(a, c.args@[1]));
                        }
                    }
                },
                _ => {},
            }
        }
    } else if !steady(e) {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                let i = choose|i: int| 0 <= i < d.args@.len() && part_of(a, #[trigger] d.args@[i]);
                lemma_part_back(c.args@[i], d.args@[i], f, a);
                assert(part_of(a, c.args@[i]) ==> part_of(a, e));
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                if part_of(a, *start) {
                    lemma_part_back(*first, *start, f, a);
                } else {
                    let i = choose|i: int|
                        0 <= i < more@.len() && part_of(a, (#[trigger] more@[i]).1);
                    lemma_part_back(rest@[i].1, more@[i].1, f, a);
                    assert(part_of(a, rest@[i].1) ==> part_of(a, e));
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_part_back(*x, *y, f, a),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_part_back(*x, *y, f, a),
            (Says::Compare(_, left, right), Says::Compare(_, start, end)) => {
                if part_of(a, *start) {
                    lemma_part_back(*left, *start, f, a);
                } else {
                    lemma_part_back(*right, *end, f, a);
                }
            },
            _ => {},
        }
    }
}

/// The types of a product, and of a weight.
spec fn types_in(cols: Columns, a: Expr) -> (Ty, Ty) {
    let (x, w) = (call_in(a).args@[0], call_in(a).args@[1]);
    (joined_type(type_of(cols, x), type_of(cols, w)), type_of(cols, w))
}

/// What each aggregate of the query says, once those of what is written have said theirs.
spec fn said_of(t: Told, cols: Columns, f: Swaps, said: spec_fn(Expr) -> Value) -> spec_fn(
    Expr,
) -> Value {
    |a: Expr|
        if f.contains_key(a) {
            weighed(
                asked(t, cols, Seq::empty()),
                said(above_in(f[a])),
                types_in(cols, a).0,
                said(below_in(f[a])),
                types_in(cols, a).1,
            )
        } else {
            said(a)
        }
}

/// The type and the value of a product.
proof fn lemma_product(t: Told, cols: Columns, r: Record, of: Expr, x: Expr, w: Expr)
    requires
        product_of(of, x, w),
    ensures
        type_of(cols, of) == joined_type(type_of(cols, x), type_of(cols, w)),
        on(t, cols, r, of) == meaning::unsigned_floor(
            written_unsigned(x) || written_unsigned(w),
            operate(
                asked(t, cols, r),
                Sign::Times,
                on(t, cols, r, x),
                type_of(cols, x),
                operand_name(cols, x),
                on(t, cols, r, w),
                type_of(cols, w),
                operand_name(cols, w),
            ),
        ),
{
    let q = asked(t, cols, r);
    reveal_with_fuel(chain_type, 2);
    reveal_with_fuel(chain_value, 2);
    assert(type_of(cols, of) == chain_type(cols, of, 1));
    match of.says {
        Says::Chain(first, rest) => {
            assert(rest@[0] == (Sign::Times, w));
            assert(meaning::unsigned_after(*first, rest@, 1) == (written_unsigned(x)
                || written_unsigned(w))) by {
                if written_unsigned(w) {
                    assert(written_unsigned(rest@[0].1));
                }
            }
            assert(chain_value(q, of, 0) == value(q, x));
            assert(chain_type(cols, of, 0) == type_of(cols, x));
            assert(value(q, of) == chain_value(q, of, 1));
        },
        _ => {},
    }
}

/// The two sums of some rows say the `WEIGHTED_AVG` of them.
proof fn lemma_call_out(
    t: Told,
    cols: Columns,
    a: Expr,
    to: Expr,
    rows: Seq<Record>,
    said: spec_fn(Expr) -> Value,
)
    requires
        weighs(a),
        quotient_of(a, to),
        call_is(t, cols, above_in(to), rows, said(above_in(to))),
        call_is(t, cols, below_in(to), rows, said(below_in(to))),
    ensures
        call_is(
            t,
            cols,
            a,
            rows,
            weighed(
                asked(t, cols, Seq::empty()),
                said(above_in(to)),
                types_in(cols, a).0,
                said(below_in(to)),
                types_in(cols, a).1,
            ),
        ),
{
    letters!["weighted_avg" "sum" "count" "present" "absent" "avg" "std_dev" "variance" "median"
        "percentile" "count_distinct" "median_absolute_deviation" "min" "max" "values" "sample" "top"
        "first" "last" "earliest" "latest"];
    let c = call_in(a);
    let (x, w) = (c.args@[0], c.args@[1]);
    let (above, below) = (call_in(above_in(to)), call_in(below_in(to)));
    let product = above.args@[0];
    let (p, s) = (said(above_in(to)), said(below_in(to)));
    let both = joined_type(type_of(cols, x), type_of(cols, w));
    lemma_reads_row(x);
    lemma_reads_row(w);
    assert(!row_free(product)) by {
        match product.says {
            Says::Chain(first, _) => assert(!row_free(*first)),
            _ => {},
        }
    }
    assert(!(x.says is Star) && !(w.says is Star) && !(product.says is Star));
    let products = rows.map_values(
        |r: Record|
            meaning::unsigned_floor(
                written_unsigned(x) || written_unsigned(w),
                operate(
                    asked(t, cols, r),
                    Sign::Times,
                    on(t, cols, r, x),
                    type_of(cols, x),
                    operand_name(cols, x),
                    on(t, cols, r, w),
                    type_of(cols, w),
                    operand_name(cols, w),
                ),
            ),
    );
    let weights = rows.map_values(|r: Record| on(t, cols, r, w));
    lemma_product(t, cols, Seq::empty(), product, x, w);
    assert(column_of_rows(t, cols, above, 0, rows) =~= products) by {
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] column_of_rows(
            t,
            cols,
            above,
            0,
            rows,
        )[i] == products[i] by {
            lemma_product(t, cols, rows[i], product, x, w);
        }
    }
    assert(column_of_rows(t, cols, below, 0, rows) =~= weights);
    assert(by_rows(t, cols, above, rows, p));
    assert(by_rows(t, cols, below, rows, s));
    assert(is_sum(read_values(products), whole_type(both), p));
    assert(is_sum(read_values(weights), whole_type(type_of(cols, w)), s));
    let v = weighed(asked(t, cols, Seq::empty()), p, both, s, type_of(cols, w));
    assert(is_weighted(t, cols, x, w, rows, v));
    assert(!is_folded(w));
    assert(by_rows(t, cols, c, rows, v));
    assert(aggregate_is(t, cols, c, rows, v));
}

/// A quotient of two values does not read the row.
proof fn lemma_over_row(q: meaning::Asked, r: meaning::Asked, a: Value, b: Value, tb: Ty)
    requires
        q.env == r.env,
    ensures
        operate(q, Sign::Over, a, Ty::Double, "?"@, b, tb, "?"@) == operate(
            r,
            Sign::Over,
            a,
            Ty::Double,
            "?"@,
            b,
            tb,
            "?"@,
        ),
{
    reveal(operate);
}

/// What stands at one place is written as one key.
proof fn lemma_same_key(t: Told, by: Seq<Field>, e: Expr, to: Expr)
    requires
        e.at == to.at,
    ensures
        key_written(t, by, e) == key_written(t, by, to),
    decreases by.len(),
{
    if by.len() > 0 {
        lemma_same_key(t, by.drop_last(), e, to);
    }
}

/// What `TO_DOUBLE` gives is its row's.
proof fn lemma_to_double(
    q: meaning::Asked,
    d: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
)
    requires
        d.name@ == "to_double"@ && !(d.kind is Aggregate),
        types.len() > 0,
    ensures
        called(q, d, args, types, ids) == ({
            let way = meaning::row_with("to_double"@, types[0]);
            meaning::of_row(q, way.0, way.1, args)
        }),
{
    hide(meaning::has_row);
    reveal(called);
    letters!["to_double" "abs" "mv_sum"];
    lemma_spread_name("to_double"@);
}

/// The type of a `SUM`.
proof fn lemma_sum_type(cols: Columns, of: Expr, x: Expr)
    requires
        is_sum_call(of, x),
    ensures
        over_type(cols, of) == total_type(type_of(cols, x)),
{
    letters!["sum" "count" "count_distinct" "avg" "median" "percentile" "std_dev" "variance"
        "weighted_avg" "median_absolute_deviation"];
    assert(call_in(of).args@[0] == x);
}

/// The type of a `WEIGHTED_AVG` of two that read the row.
proof fn lemma_weighed_type(cols: Columns, a: Expr)
    requires
        weighs(a),
    ensures
        over_type(cols, a) == joined_type(Ty::Double, total_type(types_in(cols, a).1)),
{
    letters!["weighted_avg" "count" "count_distinct"];
    lemma_reads_row(call_in(a).args@[1]);
}

/// The type and the value of a call's only argument.
proof fn lemma_one_argument(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    x: Expr,
)
    requires
        e.says matches Says::Call(c) && c.args@ == seq![x],
    ensures
        over_types(cols, e, 1) =~= seq![over_type(cols, x)],
        over_args(t, cols, row, by, said, e, 1) =~= seq![over_value(t, cols, row, by, said, x)],
{
    assert(over_types(cols, e, 0) =~= Seq::<Ty>::empty());
    assert(over_args(t, cols, row, by, said, e, 0) =~= Seq::<Value>::empty());
    assert(call_in(e).args@[0] == x);
}

/// The type and the value of a quotient of two.
proof fn lemma_one_step(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    a: Expr,
    b: Expr,
)
    requires
        e.says matches Says::Chain(first, rest) && *first == a && rest@ == seq![(Sign::Over, b)],
    ensures
        over_chain_type(cols, e, 1) == joined_type(over_type(cols, a), over_type(cols, b)),
        over_chain(t, cols, row, by, said, e, 1) == operate(
            asked(t, cols, row),
            Sign::Over,
            over_value(t, cols, row, by, said, a),
            over_type(cols, a),
            "?"@,
            over_value(t, cols, row, by, said, b),
            over_type(cols, b),
            operand_name(cols, b),
        ),
{
    assert(over_chain_type(cols, e, 0) == over_type(cols, a));
    assert(over_chain(t, cols, row, by, said, e, 0) == over_value(t, cols, row, by, said, a));
    match e.says {
        Says::Chain(_, rest) => {
            assert(rest@[0] == (Sign::Over, b));
        },
        _ => {},
    }
}

/// The first side of a quotient, `TO_DOUBLE(SUM(x * w))`.
#[verifier::spinoff_prover]
proof fn lemma_first_side(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    first: Expr,
    above: Expr,
    both: Ty,
)
    requires
        first.says matches Says::Call(d) && d.kind is Scalar && d.name@ == "to_double"@ && d.args@
            == seq![above],
        is_aggregate_call(above),
        over_type(cols, above) == total_type(both),
    ensures
        over_type(cols, first) == Ty::Double,
        key_written(t, by, first) is None && key_written(t, by, above) is None ==> over_value(
            t,
            cols,
            row,
            by,
            said,
            first,
        ) == ({
            let way = meaning::row_with("to_double"@, total_type(both));
            meaning::of_row(asked(t, cols, row), way.0, way.1, seq![said(above)])
        }),
{
    hide(over_type);
    hide(over_value);
    let d = call_in(first);
    let q = asked(t, cols, row);
    let types = over_types(cols, first, 1);
    lemma_one_argument(t, cols, row, by, said, first, above);
    assert(types =~= seq![over_type(cols, above)]);
    lemma_call_value(t, cols, row, by, said, first);
    assert(meaning::call_of("to_double"@, types) == Ty::Double) by {
        letters!["to_double"];
    }
    if key_written(t, by, first) is None && key_written(t, by, above) is None {
        assert(has_aggregate(first)) by {
            assert(part_of(above, above));
            assert(part_of(above, first));
        }
        assert("to_double"@ != "case"@) by {
            letters!["to_double" "case"];
        }
        let args = over_args(t, cols, row, by, said, first, 1);
        assert(over_value(t, cols, row, by, said, above) == said(above)) by {
            reveal(over_value);
        }
        assert(args =~= seq![said(above)]);
        lemma_to_double(q, d, args, types, meaning::argument_ids(q, d));
    }
}

/// An aggregate is no column.
proof fn lemma_operand_less(cols: Columns, of: Expr)
    requires
        is_aggregate_call(of),
    ensures
        operand_name(cols, of) == "?"@,
{
}

/// A quotient computes with aggregates.
proof fn lemma_quotient_over(t: Told, by: Seq<Field>, a: Expr, to: Expr)
    requires
        weighs(a),
        quotient_of(a, to),
        key_written(t, by, a) is None,
    ensures
        computes_on(t, by, to),
{
    lemma_quotient_parts(a, to);
    lemma_same_key(t, by, a, to);
    let below = below_in(to);
    assert(part_of(below, below));
    assert(part_of(below, to));
}

/// The type of a quotient, and its value.
#[verifier::spinoff_prover]
proof fn lemma_quotient(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    a: Expr,
    to: Expr,
)
    requires
        weighs(a),
        quotient_of(a, to),
    ensures
        over_type(cols, to) == over_type(cols, a),
        key_written(t, by, a) is None ==> over_value(t, cols, row, by, said, to) == weighed(
            asked(t, cols, Seq::empty()),
            said(above_in(to)),
            types_in(cols, a).0,
            said(below_in(to)),
            types_in(cols, a).1,
        ),
{
    hide(over_type);
    hide(over_value);
    hide(joined_type);
    let (above, below) = (above_in(to), below_in(to));
    let product = call_in(above).args@[0];
    let (x, w) = (call_in(a).args@[0], call_in(a).args@[1]);
    let (both, each) = types_in(cols, a);
    let q = asked(t, cols, row);
    lemma_quotient_parts(a, to);
    lemma_product(t, cols, row, product, x, w);
    lemma_sum_type(cols, above, product);
    lemma_sum_type(cols, below, w);
    match to.says {
        Says::Chain(first, rest) => {
            assert(rest@[0] == (Sign::Over, below));
            assert(call_in(*first).args@[0] == above);
            lemma_first_side(t, cols, row, by, said, *first, above, both);
            lemma_chain_over(t, cols, row, by, said, to);
            assert(rest@ =~= seq![(Sign::Over, below)]);
            lemma_one_step(t, cols, row, by, said, to, *first, below);
            assert(over_type(cols, to) == joined_type(Ty::Double, over_type(cols, below)));
            lemma_weighed_type(cols, a);
            if key_written(t, by, a) is None {
                lemma_same_key(t, by, a, to);
                lemma_same_key(t, by, a, *first);
                lemma_same_key(t, by, a, above);
                lemma_same_key(t, by, a, below);
                lemma_operand_less(cols, below);
                lemma_quotient_over(t, by, a, to);
                assert(over_value(t, cols, row, by, said, below) == said(below)) by {
                    reveal(over_value);
                }
                let way = meaning::row_with("to_double"@, total_type(both));
                lemma_over_row(
                    q,
                    asked(t, cols, Seq::empty()),
                    meaning::of_row(q, way.0, way.1, seq![said(above)]),
                    said(below),
                    total_type(each),
                );
            }
        },
        _ => {},
    }
}

/// What is no constant, and what is written for it, computes with an aggregate, and is no name.
proof fn lemma_has_both(e: Expr, to: Expr, f: Swaps)
    requires
        rewrote(e, to, f),
        !steady(e),
    ensures
        has_aggregate(e) && has_aggregate(to),
        !(e.says is Name) && !(to.says is Name),
    decreases e,
{
    if is_aggregate_call(e) {
        assert(part_of(e, e));
        if weighs(e) {
            lemma_quotient_parts(e, to);
        }
    } else {
        let (x, y) = match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && !steady(#[trigger] c.args@[i]);
                (c.args@[i], d.args@[i])
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => if !steady(*first) {
                (*first, *start)
            } else {
                let i = choose|i: int| 0 <= i < rest@.len() && !steady((#[trigger] rest@[i]).1);
                (rest@[i].1, more@[i].1)
            },
            (Says::Minus(x), Says::Minus(y)) => (*x, *y),
            (Says::Cast(x, _), Says::Cast(y, _)) => (*x, *y),
            (Says::Compare(_, a, b), Says::Compare(_, c, d)) => if !steady(*a) {
                (*a, *c)
            } else {
                (*b, *d)
            },
            _ => arbitrary(),
        };
        assert(part_of(x, e) && part_of(y, to)) by {
            assert(part_of(x, x) && part_of(y, y));
        }
        assert(rewrote(x, y, f));
        lemma_has_both(x, y, f);
        let a = choose|a: Expr| #[trigger] part_of(a, x) && is_aggregate_call(a);
        let b = choose|b: Expr| #[trigger] part_of(b, y) && is_aggregate_call(b);
        lemma_part_part(a, x, e);
        lemma_part_part(b, y, to);
    }
}

/// What is not written as a key, and computes with aggregates.
spec fn computes_on(t: Told, by: Seq<Field>, e: Expr) -> bool {
    key_written(t, by, e) is None && !is_aggregate_call(e) && has_aggregate(e)
}

/// The value of a call over aggregates, and its type.
proof fn lemma_call_value(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
)
    requires
        e.says is Call && !(call_in(e).kind is Aggregate),
    ensures
        over_type(cols, e) == meaning::call_of(
            call_in(e).name@,
            over_types(cols, e, call_in(e).args@.len()),
        ),
        computes_on(t, by, e) && call_in(e).name@ != "case"@ ==> over_value(
            t,
            cols,
            row,
            by,
            said,
            e,
        ) == called(
            asked(t, cols, row),
            call_in(e),
            over_args(t, cols, row, by, said, e, call_in(e).args@.len()),
            over_types(cols, e, call_in(e).args@.len()),
            meaning::argument_ids(asked(t, cols, row), call_in(e)),
        ),
{
}

/// How many steps a chain has after its first part.
spec fn steps_in(e: Expr) -> nat {
    match e.says {
        Says::Chain(_, rest) => rest@.len(),
        _ => 0,
    }
}

/// The value of a chain over aggregates, and its type.
proof fn lemma_chain_over(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
)
    requires
        e.says is Chain,
    ensures
        over_type(cols, e) == over_chain_type(cols, e, steps_in(e)),
        computes_on(t, by, e) ==> over_value(t, cols, row, by, said, e) == over_chain(
            t,
            cols,
            row,
            by,
            said,
            e,
            steps_in(e),
        ),
{
}

/// What is written as a key is that key.
proof fn lemma_key_value(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    a: spec_fn(Expr) -> Value,
    b: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
)
    requires
        key_written(t, by, e) is Some,
        key_written(t, by, to) == key_written(t, by, e),
    ensures
        over_value(t, cols, row, by, a, e) == over_value(t, cols, row, by, b, to),
{
}

/// Whether an expression gives, and is of the type, that what is written for it does.
spec fn same_over(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
) -> bool {
    &&& over_type(cols, e) == over_type(cols, to)
    &&& over_value(t, cols, row, by, said_of(t, cols, f, said), e) == over_value(
        t,
        cols,
        row,
        by,
        said,
        to,
    )
    &&& operand_name(cols, e) == operand_name(cols, to)
}

/// An expression over aggregates gives, and is of the type, that what is written for it does.
#[verifier::spinoff_prover]
proof fn lemma_over_out(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
    ensures
        same_over(t, cols, row, by, said, e, to, f),
    decreases e, 2nat, 0nat,
{
    hide(over_type);
    hide(said_of);
    if steady(e) {
        lemma_steady_out(t, cols, row, by, said, said_of(t, cols, f, said), e);
    } else if is_aggregate_call(e) {
        lemma_leaf_out(t, cols, row, by, said, e, to, f);
    } else {
        lemma_has_both(e, to, f);
        lemma_same_key(t, by, e, to);
        if key_written(t, by, e) is Some {
            lemma_key_value(t, cols, row, by, said_of(t, cols, f, said), said, e, to);
        }
        match e.says {
            Says::Call(_) => lemma_call_same(t, cols, row, by, said, e, to, f),
            Says::Chain(_, _) => lemma_chain_same(t, cols, row, by, said, e, to, f),
            Says::Compare(..) => lemma_sides_same(t, cols, row, by, said, e, to, f),
            _ => lemma_one_same(t, cols, row, by, said, e, to, f),
        }
    }
}

/// An aggregate.
#[verifier::spinoff_prover]
proof fn lemma_leaf_out(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        is_aggregate_call(e),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
    ensures
        same_over(t, cols, row, by, said, e, to, f),
{
    let all = said_of(t, cols, f, said);
    if weighs(e) {
        lemma_quotient(t, cols, row, by, said, e, to);
        lemma_same_key(t, by, e, to);
        if key_written(t, by, e) is Some {
            lemma_key_value(t, cols, row, by, all, said, e, to);
        } else {
            assert(over_value(t, cols, row, by, all, e) == all(e));
        }
    } else {
        assert(all(e) == said(e));
    }
}

/// A call.
#[verifier::spinoff_prover]
proof fn lemma_call_same(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        e.says is Call && !is_aggregate_call(e) && !steady(e),
        has_aggregate(e) && has_aggregate(to),
        key_written(t, by, e) == key_written(t, by, to),
    ensures
        over_type(cols, e) == over_type(cols, to),
        operand_name(cols, e) == operand_name(cols, to),
        key_written(t, by, e) is None ==> over_value(t, cols, row, by, said_of(t, cols, f, said), e)
            == over_value(t, cols, row, by, said, to),
    decreases e, 1nat, 0nat,
{
    hide(over_value);
    hide(over_type);
    hide(over_args);
    hide(over_types);
    hide(said_of);
    let q = asked(t, cols, row);
    let (c, d) = (call_in(e), call_in(to));
    let n = c.args@.len();
    assert(to.says is Call && plain_call(c) && d.name@ == c.name@ && d.kind == c.kind
        && d.args@.len() == n);
    assert(forall|i: int| 0 <= i < n ==> rewrote(#[trigger] c.args@[i], d.args@[i], f));
    lemma_args_out(t, cols, row, by, said, e, to, f, n);
    lemma_call_value(t, cols, row, by, said_of(t, cols, f, said), e);
    lemma_call_value(t, cols, row, by, said, to);
    let args = over_args(t, cols, row, by, said, to, n);
    let types = over_types(cols, to, n);
    if spread(c.name@) {
        lemma_spread_name(c.name@);
        lemma_called_spread(
            q,
            q,
            c,
            d,
            args,
            types,
            meaning::argument_ids(q, c),
            meaning::argument_ids(q, d),
        );
    } else {
        lemma_no_other(c.name@);
        assert forall|i: int| 1 <= i < n implies d.args@[i] == #[trigger] c.args@[i] by {
            assert(steady(c.args@[i]) && rewrote(c.args@[i], d.args@[i], f));
        }
        lemma_called_alike(
            q,
            q,
            c,
            d,
            args,
            types,
            meaning::argument_ids(q, c),
            meaning::argument_ids(q, d),
        );
    }
}

/// A chain.
#[verifier::spinoff_prover]
proof fn lemma_chain_same(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        e.says is Chain,
        has_aggregate(e) && has_aggregate(to),
        key_written(t, by, e) == key_written(t, by, to),
    ensures
        over_type(cols, e) == over_type(cols, to),
        operand_name(cols, e) == operand_name(cols, to),
        key_written(t, by, e) is None ==> over_value(t, cols, row, by, said_of(t, cols, f, said), e)
            == over_value(t, cols, row, by, said, to),
    decreases e, 1nat, 0nat,
{
    hide(over_value);
    hide(over_type);
    hide(over_chain);
    hide(over_chain_type);
    hide(said_of);
    assert(to.says is Chain && steps_in(to) == steps_in(e) && !steady(e));
    lemma_chain_out(t, cols, row, by, said, e, to, f, steps_in(e));
    lemma_chain_over(t, cols, row, by, said_of(t, cols, f, said), e);
    lemma_chain_over(t, cols, row, by, said, to);
}

/// `-x` and `x::type`.
#[verifier::spinoff_prover]
proof fn lemma_one_same(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        e.says is Minus || e.says is Cast,
        !steady(e),
        has_aggregate(e) && has_aggregate(to),
        key_written(t, by, e) == key_written(t, by, to),
    ensures
        over_type(cols, e) == over_type(cols, to),
        operand_name(cols, e) == operand_name(cols, to),
        key_written(t, by, e) is None ==> over_value(t, cols, row, by, said_of(t, cols, f, said), e)
            == over_value(t, cols, row, by, said, to),
    decreases e, 1nat, 0nat,
{
    hide(said_of);
    hide(meaning::cast_of);
    let q = asked(t, cols, row);
    match (e.says, to.says) {
        (Says::Minus(x), Says::Minus(y)) => {
            lemma_over_out(t, cols, row, by, said, *x, *y, f);
        },
        (Says::Cast(x, name), Says::Cast(y, _)) => {
            lemma_over_out(t, cols, row, by, said, *x, *y, f);
            lemma_cast_alike(
                q,
                q,
                e,
                to,
                name@,
                over_type(cols, *x),
                over_value(t, cols, row, by, said, *y),
            );
        },
        _ => {},
    }
}

/// A side of a comparison is the same text, or none, and is read by the same type.
proof fn lemma_side_out(q: meaning::Asked, e: Expr, to: Expr, f: Swaps)
    requires
        rewrote(e, to, f),
        !cases(e),
    ensures
        meaning::text_literal(e) == meaning::text_literal(to),
        meaning::mapping_id(q, e) == meaning::mapping_id(q, to),
        !meaning::is_casing(e) && !meaning::is_casing(to),
{
    if !steady(e) {
        lemma_has_both(e, to, f);
    }
}

/// A comparison.
#[verifier::spinoff_prover]
proof fn lemma_sides_same(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        e.says is Compare && !steady(e),
        has_aggregate(e) && has_aggregate(to),
        key_written(t, by, e) == key_written(t, by, to),
    ensures
        over_type(cols, e) == over_type(cols, to),
        operand_name(cols, e) == operand_name(cols, to),
        key_written(t, by, e) is None ==> over_value(t, cols, row, by, said_of(t, cols, f, said), e)
            == over_value(t, cols, row, by, said, to),
    decreases e, 1nat, 0nat,
{
    hide(said_of);
    let q = asked(t, cols, row);
    match (e.says, to.says) {
        (Says::Compare(_, a, b), Says::Compare(_, c, d)) => {
            lemma_over_out(t, cols, row, by, said, *a, *c, f);
            lemma_over_out(t, cols, row, by, said, *b, *d, f);
            lemma_side_out(q, *a, *c, f);
            lemma_side_out(q, *b, *d, f);
        },
        _ => {},
    }
}

/// A constant gives the same whatever the aggregates say.
proof fn lemma_steady_out(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    a: spec_fn(Expr) -> Value,
    b: spec_fn(Expr) -> Value,
    e: Expr,
)
    requires
        steady(e),
    ensures
        over_value(t, cols, row, by, a, e) == over_value(t, cols, row, by, b, e),
{
    assert(!has_aggregate(e)) by {
        reveal_with_fuel(part_of, 3);
    }
}

/// The arguments of a call.
#[verifier::spinoff_prover]
proof fn lemma_args_out(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
    n: nat,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        !is_aggregate_call(e) && !steady(e),
        e.says matches Says::Call(c) && n <= c.args@.len(),
    ensures
        over_types(cols, e, n) == over_types(cols, to, n),
        over_args(t, cols, row, by, said_of(t, cols, f, said), e, n) == over_args(
            t,
            cols,
            row,
            by,
            said,
            to,
            n,
        ),
        over_args(t, cols, row, by, said, to, n).len() == n,
    decreases e, 0nat, n,
{
    if n > 0 {
        lemma_args_out(t, cols, row, by, said, e, to, f, (n - 1) as nat);
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                lemma_over_out(t, cols, row, by, said, c.args@[n - 1], d.args@[n - 1], f);
            },
            _ => {},
        }
    }
}

/// The steps of a chain.
#[verifier::spinoff_prover]
proof fn lemma_chain_out(
    t: Told,
    cols: Columns,
    row: Record,
    by: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    f: Swaps,
    n: nat,
)
    requires
        rewrote(e, to, f),
        forall|a: Expr| #[trigger] f.contains_key(a) ==> weighs(a),
        !is_aggregate_call(e) && !steady(e),
        e.says matches Says::Chain(_, rest) && n <= rest@.len(),
    ensures
        over_chain_type(cols, e, n) == over_chain_type(cols, to, n),
        over_chain(t, cols, row, by, said_of(t, cols, f, said), e, n) == over_chain(
            t,
            cols,
            row,
            by,
            said,
            to,
            n,
        ),
    decreases e, 0nat, n,
{
    match (e.says, to.says) {
        (Says::Chain(first, rest), Says::Chain(start, more)) => {
            if n > 0 {
                lemma_chain_out(t, cols, row, by, said, e, to, f, (n - 1) as nat);
                assert(more@[n - 1].0 == rest@[n - 1].0);
                lemma_over_out(t, cols, row, by, said, rest@[n - 1].1, more@[n - 1].1, f);
            } else {
                lemma_over_out(t, cols, row, by, said, *first, *start, f);
            }
        },
        _ => {},
    }
}

/// A field gives of a group what the one that is written for it does.
#[verifier::spinoff_prover]
proof fn lemma_field_out(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    of: Field,
    to: Field,
    members: Seq<Record>,
    key_row: Record,
    v: Value,
)
    requires
        field_out(of, to),
        field_is(t, cols, by, to, members, key_row, v),
    ensures
        field_is(t, cols, by, of, members, key_row, v),
{
    if to != of {
        let f = choose|f: Swaps| #[trigger] rewrote(of.value, to.value, f) && swapped(f, to.value);
        let reads = |r: Record|
            match to.only {
                Some(condition) => reads_only(asked(t, cols, r), to.is_filter, condition),
                None => true,
            };
        let read = members.filter(reads);
        assert(read == members.filter(
            |r: Record|
                match of.only {
                    Some(condition) => reads_only(asked(t, cols, r), of.is_filter, condition),
                    None => true,
                },
        ));
        let said = choose|said: spec_fn(Expr) -> Value|
            {
                &&& forall|a: Expr|
                    #![trigger said(a)]
                    part_of(a, to.value) && is_aggregate_call(a) ==> call_is(
                        t,
                        cols,
                        a,
                        read,
                        said(a),
                    )
                &&& v == #[trigger] over_value(t, cols, key_row, by, said, to.value)
            };
        let all = said_of(t, cols, f, said);
        assert forall|a: Expr|
            #![trigger all(a)]
            part_of(a, of.value) && is_aggregate_call(a) implies call_is(
            t,
            cols,
            a,
            read,
            all(a),
        ) by {
            if f.contains_key(a) {
                let out = f[a];
                lemma_quotient_parts(a, out);
                lemma_part_part(above_in(out), out, to.value);
                lemma_part_part(below_in(out), out, to.value);
                assert(call_is(t, cols, above_in(out), read, said(above_in(out))));
                assert(call_is(t, cols, below_in(out), read, said(below_in(out))));
                lemma_call_out(t, cols, a, out, read, said);
            } else {
                lemma_part_kept(of.value, to.value, f, a);
                assert(call_is(t, cols, a, read, said(a)));
            }
        }
        lemma_over_out(t, cols, key_row, by, said, of.value, to.value, f);
        assert(v == over_value(t, cols, key_row, by, all, of.value));
    }
}

/// The names are the same.
pub(crate) proof fn lemma_titles_out(t: Told, of: Seq<Field>, to: Seq<Field>)
    requires
        written_out(of, to),
    ensures
        titles(t, of) == titles(t, to),
        forall|i: int| 0 <= i < of.len() ==> title(t, #[trigger] of[i]) == title(t, to[i]),
{
    assert forall|i: int| 0 <= i < of.len() implies title(t, #[trigger] of[i]) == title(
        t,
        to[i],
    ) by {
        assert(field_out(of[i], to[i]));
    }
    assert(titles(t, of) =~= titles(t, to));
}

/// The columns are the same.
pub(crate) proof fn lemma_columns_out(
    t: Told,
    cols: Columns,
    of: Seq<Field>,
    to: Seq<Field>,
    alone: bool,
    had: Columns,
)
    requires
        written_out(of, to),
    ensures
        given_columns(t, cols, of, alone, had) == given_columns(t, cols, to, alone, had),
    decreases of.len(),
{
    if of.len() > 0 {
        let (a, b) = (of.last(), to.last());
        assert(written_out(of.drop_last(), to.drop_last())) by {
            assert forall|i: int| 0 <= i < of.len() - 1 implies field_out(
                #[trigger] of.drop_last()[i],
                to.drop_last()[i],
            ) by {
                assert(field_out(of[i], to[i]));
            }
        }
        lemma_columns_out(t, cols, of.drop_last(), to.drop_last(), alone, had);
        assert(field_out(of[of.len() - 1], to[to.len() - 1]));
        if b != a {
            let f = choose|f: Swaps| #[trigger] rewrote(a.value, b.value, f) && swapped(f, b.value);
            lemma_over_out(
                t,
                cols,
                Seq::empty(),
                Seq::empty(),
                |e: Expr| Value::Missing,
                a.value,
                b.value,
                f,
            );
            assert(over_single(cols, a.value) == over_single(cols, b.value)) by {
                letters!["weighted_avg"];
            }
        }
    }
}

/// The groups are the same: neither has an aggregate of a constant that the other lacks.
proof fn lemma_groups_out(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    of: Seq<Field>,
    to: Seq<Field>,
    groups: Seq<Group>,
)
    requires
        written_out(of, to),
    ensures
        stats_groups(t, cols, rows, by, of, groups) == stats_groups(t, cols, rows, by, to, groups),
{
    letters!["sum" "weighted_avg" "present" "absent" "values" "sample" "first" "last" "earliest"
        "latest" "std_dev" "variance" "st_centroid_agg" "st_extent_agg" "top"];
    assert forall|i: int, a: Expr|
        0 <= i < of.len() && (empties(t, a) || may_empty(t, a)) implies part_of(
        a,
        (#[trigger] of[i]).value,
    ) == #[trigger] part_of(a, to[i].value) by {
        assert(field_out(of[i], to[i]));
        if of[i] != to[i] {
            let f = choose|f: Swaps| #[trigger]
                rewrote(of[i].value, to[i].value, f) && swapped(f, to[i].value);
            if part_of(a, of[i].value) {
                lemma_part_kept(of[i].value, to[i].value, f, a);
            }
            if part_of(a, to[i].value) {
                lemma_part_back(of[i].value, to[i].value, f, a);
            }
        }
    }
    assert(over_constant(t, of) == over_constant(t, to)) by {
        if over_constant(t, of) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < of.len() && part_of(a, (#[trigger] of[i]).value) && #[trigger] empties(
                    t,
                    a,
                );
            assert(part_of(a, to[i].value));
        }
        if over_constant(t, to) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < to.len() && part_of(a, (#[trigger] to[i]).value) && #[trigger] empties(
                    t,
                    a,
                );
            assert(part_of(a, of[i].value));
        }
    }
    assert(maybe_over_constant(t, of) == maybe_over_constant(t, to)) by {
        if maybe_over_constant(t, of) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < of.len() && part_of(a, (#[trigger] of[i]).value) && #[trigger] may_empty(
                    t,
                    a,
                );
            assert(part_of(a, to[i].value));
        }
        if maybe_over_constant(t, to) {
            let (i, a) = choose|i: int, a: Expr|
                0 <= i < to.len() && part_of(a, (#[trigger] to[i]).value) && #[trigger] may_empty(
                    t,
                    a,
                );
            assert(part_of(a, of[i].value));
        }
    }
}

/// The values of a group are those that the query asks for.
proof fn lemma_values_out(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    of: Seq<Field>,
    to: Seq<Field>,
    group: Group,
    values: Seq<Value>,
)
    requires
        written_out(of, to),
        group_values(t, cols, rows, by, to, group, values),
    ensures
        group_values(t, cols, rows, by, of, group, values),
{
    let members = group.rows.map_values(|i: int| keyed_row(t, cols, rows, by, rows[i].row));
    let keyed_cols = key_columns(t, cols, by, false, cols);
    let key_row = super::stages::put_all(Seq::empty(), titles(t, by), group.values);
    assert forall|i: int| 0 <= i < of.len() implies field_is(
        t,
        keyed_cols,
        by,
        of[i],
        members,
        key_row,
        #[trigger] values[i],
    ) by {
        assert(field_out(of[i], to[i]));
        lemma_field_out(t, keyed_cols, by, of[i], to[i], members, key_row, values[i]);
    }
}

/// A `STATS` of what is written is the one of the query.
pub(crate) proof fn lemma_command_out(
    t: Told,
    by: Seq<Field>,
    of: Seq<Field>,
    to: Seq<Field>,
    before: Flow,
    after: Flow,
)
    requires
        written_out(of, to),
        stats_command(t, by, to, before, after),
    ensures
        stats_command(t, by, of, before, after),
{
    lemma_titles_out(t, of, to);
    lemma_columns_out(
        t,
        key_columns(t, before.cols, by, false, before.cols),
        of,
        to,
        true,
        key_columns(t, before.cols, by, true, super::stages::closed(Map::empty())),
    );
    let groups = choose|groups: Seq<Group>|
        {
            &&& #[trigger] stats_groups(t, before.cols, before.rows, by, to, groups)
            &&& after.rows.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> row_of(
                    t,
                    by,
                    to,
                    before,
                    groups[g],
                    #[trigger] after.rows[g],
                )
        };
    lemma_groups_out(t, before.cols, before.rows, by, of, to, groups);
    assert forall|g: int| 0 <= g < groups.len() implies row_of(
        t,
        by,
        of,
        before,
        groups[g],
        #[trigger] after.rows[g],
    ) by {
        assert(row_of(t, by, to, before, groups[g], after.rows[g]));
        let values = choose|values: Seq<Value>|
            {
                &&& #[trigger] group_values(t, before.cols, before.rows, by, to, groups[g], values)
                &&& after.rows[g].row == super::stages::put_all(
                    super::stages::put_all(Seq::empty(), titles(t, by), groups[g].values),
                    titles(t, to),
                    values,
                )
            };
        lemma_values_out(t, before.cols, before.rows, by, of, to, groups[g], values);
    }
    assert(stats_groups(t, before.cols, before.rows, by, of, groups));
}

/// What [`stats_command`] says of the row of a group.
spec fn row_of(
    t: Told,
    by: Seq<Field>,
    gives: Seq<Field>,
    before: Flow,
    group: Group,
    row: opentide_semantics::env::Tuple,
) -> bool {
    &&& row.behind == opentide_semantics::env::behind(
        opentide_semantics::keys::those(before.rows, group.rows),
    )
    &&& exists|values: Seq<Value>|
        {
            &&& #[trigger] group_values(t, before.cols, before.rows, by, gives, group, values)
            &&& row.row == super::stages::put_all(
                super::stages::put_all(Seq::empty(), titles(t, by), group.values),
                titles(t, gives),
                values,
            )
        }
}

/// An `INLINE STATS` of what is written is the one of the query.
pub(crate) proof fn lemma_inline_out(
    t: Told,
    by: Seq<Field>,
    of: Seq<Field>,
    to: Seq<Field>,
    before: Flow,
    after: Flow,
)
    requires
        written_out(of, to),
        inline_command(t, by, to, before, after),
    ensures
        inline_command(t, by, of, before, after),
{
    lemma_titles_out(t, of, to);
    lemma_columns_out(
        t,
        key_columns(t, before.cols, by, false, before.cols),
        of,
        to,
        super::stages::single_keys(before.cols, by),
        key_columns(t, before.cols, by, false, before.cols),
    );
    let (groups, said) = choose|groups: Seq<Group>, said: Seq<Seq<Value>>|
        {
            &&& #[trigger] stats_groups(t, before.cols, before.rows, by, to, groups)
            &&& #[trigger] said.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() && groups[g].rows.len() > 0 ==> group_values(
                    t,
                    before.cols,
                    before.rows,
                    by,
                    to,
                    groups[g],
                    #[trigger] said[g],
                )
            &&& forall|i: int|
                0 <= i < after.rows.len() ==> inline_row(
                    t,
                    by,
                    to,
                    before,
                    groups,
                    said,
                    i,
                    #[trigger] after.rows[i],
                )
        };
    lemma_groups_out(t, before.cols, before.rows, by, of, to, groups);
    assert forall|g: int| 0 <= g < groups.len() && groups[g].rows.len() > 0 implies group_values(
        t,
        before.cols,
        before.rows,
        by,
        of,
        groups[g],
        #[trigger] said[g],
    ) by {
        lemma_values_out(t, before.cols, before.rows, by, of, to, groups[g], said[g]);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies inline_row(
        t,
        by,
        of,
        before,
        groups,
        said,
        i,
        #[trigger] after.rows[i],
    ) by {
        assert(inline_row(t, by, to, before, groups, said, i, after.rows[i]));
        let values = choose|values: Seq<Value>| #[trigger]
            inline_values(by, to, groups, said, i, values) && after.rows[i].row
                == super::stages::put_all(
                keyed_row(t, before.cols, before.rows, by, before.rows[i].row),
                titles(t, to),
                values,
            );
        assert(inline_values(by, of, groups, said, i, values));
    }
    assert(stats_groups(t, before.cols, before.rows, by, of, groups));
    assert(said.len() == groups.len());
}

} // verus!
