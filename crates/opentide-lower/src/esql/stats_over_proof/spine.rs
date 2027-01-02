//! The expression around the aggregates of a field of `STATS`: what it is once each of them is
//! a column, and that it is then worth what the `STATS` says ([`lemma_spine`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Call, Compare, Expr, Field, Says, Sign};
use opentide_semantics::value::{Record, Text, Value, one};
use vstd::prelude::*;

use super::super::meaning::{
    self, Asked, Columns, called, chain_type, chain_value, is_value_argument, read, row_free,
    type_of, value, written, written_whole,
};
use super::super::stages::{
    Told, has_aggregate, is_aggregate_call, key_written, over_args, over_case, over_chain,
    over_chain_type, over_single, over_type, over_types, over_value, plain_literal,
    within as part_of,
};
use super::super::value::Ty;

verus! {

// What is split --------------------------------------------------------------------
/// Which columns hold which aggregates.
pub(crate) type Leaf = spec_fn(Text, Expr) -> bool;

/// Whether an expression is a constant that the query writes as one: a literal, `null`, or `-`
/// before a number.
pub(crate) open spec fn steady(e: Expr) -> bool {
    plain_literal(e) || e.says is Null || match e.says {
        Says::Minus(x) => x.says is Number,
        _ => false,
    }
}

/// Whether a part of an expression is more than a constant.
pub(crate) open spec fn counts(e: Expr) -> bool {
    match e.says {
        Says::Call(c) => exists|i: int| 0 <= i < c.args@.len() && !steady(#[trigger] c.args@[i]),
        Says::Chain(first, rest) => !steady(*first) || exists|i: int|
            0 <= i < rest@.len() && !steady((#[trigger] rest@[i]).1),
        Says::Minus(x) => !steady(*x),
        Says::Cast(x, _) => !steady(*x),
        Says::Not(x) => !steady(*x),
        Says::IsNull(x, _) => !steady(*x),
        Says::Compare(_, left, right) => !steady(*left) || !steady(*right),
        Says::All(parts) => exists|i: int| 0 <= i < parts@.len() && !steady(#[trigger] parts@[i]),
        Says::Any(parts) => exists|i: int| 0 <= i < parts@.len() && !steady(#[trigger] parts@[i]),
        _ => false,
    }
}

/// Whether an expression is an aggregate, or computes with some: each part of it is so or a
/// constant.
pub(crate) open spec fn has_spine(e: Expr) -> bool
    decreases e,
{
    is_aggregate_call(e) || !steady(e) && counts(e) && match e.says {
        Says::Call(c) => c.kind is Scalar && forall|i: int|
            0 <= i < c.args@.len() ==> steady(#[trigger] c.args@[i]) || has_spine(c.args@[i]),
        Says::Chain(first, rest) => (steady(*first) || has_spine(*first)) && forall|i: int|
            0 <= i < rest@.len() ==> steady((#[trigger] rest@[i]).1) || has_spine(rest@[i].1),
        Says::Minus(x) => has_spine(*x),
        Says::Cast(x, _) => has_spine(*x),
        Says::Not(x) => has_spine(*x),
        Says::IsNull(x, _) => has_spine(*x),
        Says::Compare(_, left, right) => (steady(*left) || has_spine(*left)) && (steady(*right)
            || has_spine(*right)),
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> steady(#[trigger] parts@[i]) || has_spine(parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> steady(#[trigger] parts@[i]) || has_spine(parts@[i]),
        _ => false,
    }
}

/// Whether an expression with columns in it stands where the other does.
pub(crate) open spec fn placed(e: Expr, to: Expr) -> bool {
    to.at == e.at && to.outer == e.outer && to.has_parameter == e.has_parameter && to.has_name
}

/// Whether `to` is an expression with a column in the place of each aggregate, one that holds
/// it.
pub(crate) open spec fn spined(e: Expr, to: Expr, leaf: Leaf) -> bool
    decreases e,
{
    if is_aggregate_call(e) {
        placed(e, to) && (to.says matches Says::Name(Some(n)) && leaf(n@, e))
    } else if steady(e) {
        to == e
    } else {
        placed(e, to) && counts(e) && match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                &&& c.kind is Scalar && d.name@ == c.name@ && d.kind == c.kind
                &&& c.args@.len() == d.args@.len()
                &&& forall|i: int|
                    0 <= i < c.args@.len() ==> spined(#[trigger] c.args@[i], d.args@[i], leaf)
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                &&& spined(*first, *start, leaf)
                &&& rest@.len() == more@.len()
                &&& forall|i: int|
                    0 <= i < rest@.len() ==> more@[i].0 == (#[trigger] rest@[i]).0 && spined(
                        rest@[i].1,
                        more@[i].1,
                        leaf,
                    )
            },
            (Says::Minus(x), Says::Minus(y)) => spined(*x, *y, leaf),
            (Says::Cast(x, n), Says::Cast(y, m)) => n@ == m@ && spined(*x, *y, leaf),
            (Says::Not(x), Says::Not(y)) => spined(*x, *y, leaf),
            (Says::IsNull(x, a), Says::IsNull(y, b)) => a == b && spined(*x, *y, leaf),
            (Says::Compare(o, a, b), Says::Compare(p, c, d)) => o == p && spined(*a, *c, leaf)
                && spined(*b, *d, leaf),
            (Says::All(parts), Says::All(made)) => parts@.len() == made@.len() && forall|i: int|
                0 <= i < parts@.len() ==> spined(#[trigger] parts@[i], made@[i], leaf),
            (Says::Any(parts), Says::Any(made)) => parts@.len() == made@.len() && forall|i: int|
                0 <= i < parts@.len() ==> spined(#[trigger] parts@[i], made@[i], leaf),
            _ => false,
        }
    }
}

/// With more columns it is so too.
pub(crate) proof fn lemma_leaf_more(e: Expr, to: Expr, leaf: Leaf, more: Leaf)
    requires
        spined(e, to, leaf),
        forall|n: Text, a: Expr| #[trigger] leaf(n, a) ==> more(n, a),
    ensures
        spined(e, to, more),
    decreases e,
{
    if !is_aggregate_call(e) && !steady(e) {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                assert forall|i: int| 0 <= i < c.args@.len() implies spined(
                    #[trigger] c.args@[i],
                    d.args@[i],
                    more,
                ) by {
                    lemma_leaf_more(c.args@[i], d.args@[i], leaf, more);
                }
            },
            (Says::Chain(first, rest), Says::Chain(start, parts)) => {
                lemma_leaf_more(*first, *start, leaf, more);
                assert forall|i: int| 0 <= i < rest@.len() implies parts@[i].0 == (
                #[trigger] rest@[i]).0 && spined(rest@[i].1, parts@[i].1, more) by {
                    lemma_leaf_more(rest@[i].1, parts@[i].1, leaf, more);
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_leaf_more(*x, *y, leaf, more),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_leaf_more(*x, *y, leaf, more),
            (Says::Not(x), Says::Not(y)) => lemma_leaf_more(*x, *y, leaf, more),
            (Says::IsNull(x, _), Says::IsNull(y, _)) => lemma_leaf_more(*x, *y, leaf, more),
            (Says::Compare(_, a, b), Says::Compare(_, c, d)) => {
                lemma_leaf_more(*a, *c, leaf, more);
                lemma_leaf_more(*b, *d, leaf, more);
            },
            (Says::All(parts), Says::All(made)) => {
                assert forall|i: int| 0 <= i < parts@.len() implies spined(
                    #[trigger] parts@[i],
                    made@[i],
                    more,
                ) by {
                    lemma_leaf_more(parts@[i], made@[i], leaf, more);
                }
            },
            (Says::Any(parts), Says::Any(made)) => {
                assert forall|i: int| 0 <= i < parts@.len() implies spined(
                    #[trigger] parts@[i],
                    made@[i],
                    more,
                ) by {
                    lemma_leaf_more(parts@[i], made@[i], leaf, more);
                }
            },
            _ => {},
        }
    }
}

// How often an aggregate stands in an expression ------------------------------------
/// How many of the aggregates that an expression computes with are this one, which holds the
/// place where it stands.
pub(crate) open spec fn times(e: Expr, a: Expr) -> nat
    decreases e, 1nat, 0nat,
{
    if is_aggregate_call(e) {
        if a == e {
            1
        } else {
            0
        }
    } else if steady(e) {
        0
    } else {
        match e.says {
            Says::Call(c) => times_upto(e, c.args@.len(), a),
            Says::All(parts) => times_upto(e, parts@.len(), a),
            Says::Any(parts) => times_upto(e, parts@.len(), a),
            Says::Chain(first, rest) => times(*first, a) + times_upto(e, rest@.len(), a),
            Says::Compare(_, left, right) => times(*left, a) + times(*right, a),
            Says::Minus(x) => times(*x, a),
            Says::Cast(x, _) => times(*x, a),
            Says::Not(x) => times(*x, a),
            Says::IsNull(x, _) => times(*x, a),
            _ => 0,
        }
    }
}

/// The same of its first `n` parts.
pub(crate) open spec fn times_upto(e: Expr, n: nat, a: Expr) -> nat
    decreases e, 0nat, n,
{
    if n == 0 {
        0
    } else {
        let before = times_upto(e, (n - 1) as nat, a);
        match e.says {
            Says::Call(c) => if n <= c.args@.len() {
                before + times(c.args@[n - 1], a)
            } else {
                before
            },
            Says::All(parts) => if n <= parts@.len() {
                before + times(parts@[n - 1], a)
            } else {
                before
            },
            Says::Any(parts) => if n <= parts@.len() {
                before + times(parts@[n - 1], a)
            } else {
                before
            },
            Says::Chain(_, rest) => if n <= rest@.len() {
                before + times(rest@[n - 1].1, a)
            } else {
                before
            },
            _ => before,
        }
    }
}

/// The same of the first `n` of some expressions.
pub(crate) open spec fn times_all(of: Seq<Expr>, n: nat, a: Expr) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        times_all(of, (n - 1) as nat, a) + times(of[n - 1], a)
    }
}

/// The same of the parts of a chain after the first.
pub(crate) open spec fn times_rest(of: Seq<(Sign, Expr)>, n: nat, a: Expr) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        times_rest(of, (n - 1) as nat, a) + times(of[n - 1].1, a)
    }
}

/// The parts of an expression, counted from the list that they are.
pub(crate) proof fn lemma_times_parts(e: Expr, of: Seq<Expr>, n: nat, a: Expr)
    requires
        n <= of.len(),
        match e.says {
            Says::Call(c) => c.args@ == of,
            Says::All(parts) => parts@ == of,
            Says::Any(parts) => parts@ == of,
            _ => false,
        },
    ensures
        times_upto(e, n, a) == times_all(of, n, a),
    decreases n,
{
    if n > 0 {
        lemma_times_parts(e, of, (n - 1) as nat, a);
    }
}

/// The same of a chain.
pub(crate) proof fn lemma_times_chain(e: Expr, of: Seq<(Sign, Expr)>, n: nat, a: Expr)
    requires
        n <= of.len(),
        e.says matches Says::Chain(_, rest) && rest@ == of,
    ensures
        times_upto(e, n, a) == times_rest(of, n, a),
    decreases n,
{
    if n > 0 {
        lemma_times_chain(e, of, (n - 1) as nat, a);
    }
}

// What is proved -------------------------------------------------------------------
/// The functions that may stand around aggregates and read some of their arguments as the
/// query writes them, which are constants: all after the first.
pub(crate) open spec fn around(name: Text) -> bool {
    ||| name == "mv_slice"@ || name == "mv_dedupe"@ || name == "mv_sum"@ || name == "mv_count"@
    ||| name == "mv_avg"@ || name == "mv_concat"@ || name == "round"@ || name == "ceil"@
    ||| name == "floor"@ || name == "abs"@
}

/// The functions that may stand around aggregates and give the same of the same values,
/// whatever their arguments are written as.
pub(crate) open spec fn spread(name: Text) -> bool {
    ||| name == "coalesce"@ || name == "concat"@ || name == "length"@ || name == "pow"@
    ||| name == "sqrt"@ || name == "log10"@ || name == "exp"@ || name == "signum"@
    ||| name == "mv_append"@ || name == "mv_first"@ || name == "mv_last"@ || name == "to_string"@
    ||| name == "to_long"@ || name == "to_integer"@ || name == "to_double"@
    ||| name == "to_boolean"@
}

/// An aggregate beside another value in a comparison has a type that the query says: where only
/// the mapping does, what opens is named by the column.
pub(crate) open spec fn typed_beside(cols: Columns, e: Expr) -> bool {
    is_aggregate_call(e) ==> !(over_type(cols, e) is Unknown)
}

/// The same of one operator of arithmetic. Of them only `/` opens, and not where one side is a
/// `double`.
#[verifier::opaque]
pub(crate) open spec fn step_told(cols: Columns, e: Expr, i: int) -> bool {
    let (sign, next) = rest_in(e)[i];
    sign is Over && !(over_chain_type(cols, e, i as nat) is Double) && !(over_type(
        cols,
        next,
    ) is Double) ==> typed_beside(cols, next) && (i == 0 ==> typed_beside(cols, first_in(e)))
}

/// What the proof asks of an expression around aggregates: no part is written as a key, none is
/// an `unsigned_long`, and its functions are those that are proved here. `NOT`, `AND`, `OR` and
/// `IS NULL` of aggregates are lowered so too, and not proved.
pub(crate) open spec fn spine_ok(t: Told, cols: Columns, by: Seq<Field>, e: Expr) -> bool
    decreases e,
{
    &&& key_written(t, by, e) is None
    &&& steady(e) ==> !meaning::written_unsigned(e)
    &&& !is_aggregate_call(e) && !steady(e) ==> match e.says {
        Says::Call(c) => {
            &&& spread(c.name@) || c.name@ == "case"@ || around(c.name@) && c.args@.len() > 0
                && !steady(c.args@[0]) && forall|i: int|
                1 <= i < c.args@.len() ==> steady(#[trigger] c.args@[i])
            &&& forall|i: int|
                0 <= i < c.args@.len() ==> spine_ok(t, cols, by, #[trigger] c.args@[i])
        },
        Says::Chain(first, rest) => {
            &&& spine_ok(t, cols, by, *first)
            &&& forall|i: int|
                0 <= i < rest@.len() ==> spine_ok(t, cols, by, (#[trigger] rest@[i]).1)
                    && step_told(cols, e, i)
        },
        Says::Minus(x) => spine_ok(t, cols, by, *x),
        Says::Cast(x, name) => {
            &&& name@ != "unsigned_long"@ && name@ != "date_period"@ && name@ != "time_duration"@
            &&& meaning::cast_function(name@) != "to_dateperiod"@ && meaning::cast_function(name@)
                != "to_timeduration"@
            &&& spine_ok(t, cols, by, *x)
        },
        Says::Compare(_, left, right) => {
            &&& spine_ok(t, cols, by, *left) && typed_beside(cols, *left) && !(left.says is Bool)
            &&& spine_ok(t, cols, by, *right) && typed_beside(cols, *right) && !(right.says is Bool)
            &&& !meaning::is_casing(*left) && !meaning::is_casing(*right)
        },
        _ => false,
    }
}

/// What the columns hold, as an expression over them reads it.
pub(crate) open spec fn holds_leaves(
    cols: Columns,
    said: spec_fn(Expr) -> Value,
    leaf: Leaf,
    r: Asked,
) -> bool {
    forall|n: Text, a: Expr| #[trigger]
        leaf(n, a) ==> read(r, n) == said(a) && r.cols.known.contains_key(n) && r.cols.known[n].ty
            == over_type(cols, a)
}

/// Whether the expression over the columns is worth what the `STATS` says.
#[verifier::opaque]
pub(crate) open spec fn is_worth(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
) -> bool {
    &&& over_value(t, cols, key_row, by, said, e) == value(r, to)
    &&& over_type(cols, e) == type_of(r.cols, to)
    &&& is_value_argument(to) && !meaning::written_unsigned(to)
    &&& steady(e) ==> to == e
    &&& !steady(e) ==> has_aggregate(e) && !row_free(to)
    &&& to.says is Name ==> is_aggregate_call(e)
}

// The functions ---------------------------------------------------------------------
/// A call of [`around`] of the same values gives the same whatever row and columns it stands
/// on, and whatever its first argument is written as.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_called_alike(
    q: Asked,
    r: Asked,
    c: Call,
    d: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
    others: Seq<Text>,
)
    requires
        around(c.name@),
        d.name@ == c.name@,
        d.kind == c.kind,
        c.args@.len() == d.args@.len(),
        args.len() == c.args@.len(),
        forall|i: int| 1 <= i < c.args@.len() ==> d.args@[i] == #[trigger] c.args@[i],
        q.env == r.env && q.own == r.own && q.now == r.now,
    ensures
        called(q, c, args, types, ids) == called(r, d, args, types, others),
{
    reveal(called);
    letters!["mv_slice" "mv_dedupe" "mv_sum" "mv_count" "mv_avg" "mv_concat" "round" "ceil" "floor"
        "abs" "mv_min" "mv_max"];
    assert(written(c, 1) == written(d, 1));
    assert(written(c, 2) == written(d, 2));
    assert(written_whole(c, 1) == written_whole(d, 1));
    assert(written_whole(c, 2) == written_whole(d, 2));
    lemma_no_other(c.name@);
    assert(c.args@.len() < 3 ==> args.len() < 3);
}

/// A name of [`around`] is no other function that `called` tells from the rest.
pub(crate) proof fn lemma_no_other(name: Text)
    requires
        around(name),
    ensures
        name != "mv_min"@ && name != "mv_max"@ && name != "coalesce"@ && !meaning::clamps(name),
        name != "log"@ && name != "greatest"@ && name != "least"@ && name != "substring"@,
        name != "locate"@ && name != "replace"@ && name != "hash"@ && name != "field_extract"@,
        name != "date_diff"@ && name != "date_extract"@ && name != "date_format"@,
        name != "date_parse"@ && name != "date_trunc"@ && name != "bucket"@ && name != "tbucket"@,
        name != "day_name"@ && name != "month_name"@ && name != "mv_union"@ && name != "mv_sort"@,
        name != "to_dateperiod"@ && name != "to_timeduration"@ && name != "case"@,
        name != "to_unsigned_long"@,
        !meaning::is_full_text(name),
        name.len() > 0 && name[0] != '?',
{
    letters!["mv_slice" "mv_dedupe" "mv_sum" "mv_count" "mv_avg" "mv_concat" "round" "ceil" "floor"
        "abs" "mv_min" "mv_max" "coalesce" "clamp" "clamp_max" "clamp_min" "log" "greatest" "least"
        "substring" "locate" "replace" "hash" "field_extract" "date_diff" "date_extract"
        "date_format" "date_parse" "date_trunc" "bucket" "tbucket" "day_name" "month_name"
        "mv_union" "mv_sort" "to_dateperiod" "to_timeduration" "to_unsigned_long" "case" "match" "match_phrase" "kql"
        "qstr"];
    assert(name[0] == 'm' || name[0] == 'r' || name[0] == 'c' || name[0] == 'f' || name[0] == 'a');
    assert(name[0] == 'c' ==> name.len() == 4 && name[1] == 'e');
    assert(name[0] == 'f' ==> name[1] == 'l');
    assert(name[0] == 'r' ==> name[1] == 'o');
    assert(name[0] == 'm' ==> name[1] == 'v' && name[3] != 'm');
    assert(name[0] == 'm' ==> name[3] != 'u' && (name[3] == 's' ==> name[4] != 'o'));
}

/// A name of [`spread`] is a function with a row of the profile, and none of those that `called`
/// asks for more than the values.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_spread_name(name: Text)
    requires
        spread(name),
    ensures
        meaning::has_row(name) && !meaning::rounds(name) && name != "mv_min"@ && name != "mv_max"@,
        name != "cidr_match"@ && name != "case"@ && name != "to_unsigned_long"@,
        !meaning::is_full_text(name),
        name.len() > 0 && name[0] != '?',
{
    letters!["coalesce" "concat" "length" "pow" "sqrt" "log10" "exp" "signum" "mv_append" "mv_first"
        "mv_last" "to_string" "to_long" "to_integer" "to_double" "to_boolean" "ceil" "floor" "round"
        "mv_min" "mv_max" "cidr_match" "case" "to_unsigned_long" "match" "match_phrase" "kql" "qstr"];
}

/// The same of a call of [`spread`], whatever its arguments are written as.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_called_spread(
    q: Asked,
    r: Asked,
    c: Call,
    d: Call,
    args: Seq<Value>,
    types: Seq<Ty>,
    ids: Seq<Text>,
    others: Seq<Text>,
)
    requires
        spread(c.name@),
        d.name@ == c.name@,
        d.kind == c.kind,
        q.env == r.env && q.own == r.own && q.now == r.now,
    ensures
        called(q, c, args, types, ids) == called(r, d, args, types, others),
{
    hide(meaning::has_row);
    reveal(called);
    lemma_spread_name(c.name@);
}

// The parts ---------------------------------------------------------------------------
/// The call that an expression is.
pub(crate) open spec fn call_of(e: Expr) -> Call {
    match e.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    }
}

/// A constant is worth the same on every row.
#[verifier::spinoff_prover]
proof fn lemma_steady(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    r: Asked,
)
    requires
        steady(e),
        key_written(t, by, e) is None,
        !meaning::written_unsigned(e),
    ensures
        is_worth(t, cols, by, row, said, e, e, r),
        !is_aggregate_call(e),
{
    reveal(is_worth);
    reveal_with_fuel(value, 2);
    reveal_with_fuel(type_of, 2);
    reveal_with_fuel(over_type, 2);
    reveal_with_fuel(part_of, 2);
    assert(!has_aggregate(e)) by {
        assert forall|a: Expr| #[trigger] part_of(a, e) implies !is_aggregate_call(a) by {
            if a != e {
                assert(e.says is Minus);
            }
        }
    }
}

/// What [`is_worth`] says of the value and the type.
proof fn lemma_worth_read(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    requires
        is_worth(t, cols, by, key_row, said, e, to, r),
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
{
    hide(over_value);
    hide(value);
    hide(over_type);
    hide(type_of);
    reveal(is_worth);
}

/// The values and the types of the arguments of a call.
#[verifier::spinoff_prover]
proof fn lemma_call_args(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    n: nat,
)
    requires
        e.says is Call && to.says is Call,
        n <= call_of(e).args@.len() == call_of(to).args@.len(),
        forall|i: int|
            0 <= i < call_of(e).args@.len() ==> is_worth(
                t,
                cols,
                by,
                key_row,
                said,
                #[trigger] call_of(e).args@[i],
                call_of(to).args@[i],
                r,
            ),
    ensures
        over_args(t, cols, key_row, by, said, e, n) == meaning::values_to(r, to, n),
        over_types(cols, e, n) == meaning::types_to(r.cols, to, n),
        over_types(cols, e, n).len() == n,
        over_args(t, cols, key_row, by, said, e, n).len() == n,
        forall|i: int|
            0 <= i < n ==> #[trigger] over_types(cols, e, n)[i] == type_of(
                r.cols,
                call_of(to).args@[i],
            ),
    decreases n,
{
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_call_args(t, cols, by, key_row, said, e, to, r, before);
        let c = call_of(e);
        let d = call_of(to);
        let last = n - 1;
        assert(is_worth(t, cols, by, key_row, said, c.args@[last], d.args@[last], r));
        lemma_worth_read(t, cols, by, key_row, said, c.args@[last], d.args@[last], r);
        assert(meaning::value_at(r, to, last) == value(r, d.args@[last]));
        assert(meaning::type_at(r.cols, to, last) == type_of(r.cols, d.args@[last]));
    }
}

/// `CASE` from an argument on.
#[verifier::spinoff_prover]
proof fn lemma_case(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    i: nat,
)
    requires
        e.says is Call && to.says is Call,
        call_of(e).args@.len() == call_of(to).args@.len(),
        over_type(cols, e) == type_of(r.cols, to),
        forall|i: int|
            0 <= i < call_of(e).args@.len() ==> is_worth(
                t,
                cols,
                by,
                key_row,
                said,
                #[trigger] call_of(e).args@[i],
                call_of(to).args@[i],
                r,
            ),
    ensures
        over_case(t, cols, key_row, by, said, e, i) == meaning::case_from(r, to, i),
    decreases call_of(e).args@.len() - i,
{
    let c = call_of(e);
    let d = call_of(to);
    if i < c.args@.len() {
        assert(is_worth(t, cols, by, key_row, said, c.args@[i as int], d.args@[i as int], r));
        if i + 1 < c.args@.len() {
            assert(is_worth(
                t,
                cols,
                by,
                key_row,
                said,
                c.args@[i as int + 1],
                d.args@[i as int + 1],
                r,
            ));
            lemma_case(t, cols, by, key_row, said, e, to, r, i + 2);
        }
        reveal(is_worth);
    }
}

/// A call, once its arguments are so.
#[verifier::spinoff_prover]
proof fn lemma_worth_call(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    leaf: Leaf,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        e.says is Call && !is_aggregate_call(e) && spined(e, to, leaf) && spine_ok(t, cols, by, e),
        to.says is Call,
        forall|i: int|
            0 <= i < call_of(e).args@.len() ==> is_worth(
                t,
                cols,
                by,
                key_row,
                said,
                #[trigger] call_of(e).args@[i],
                call_of(to).args@[i],
                r,
            ),
    ensures
        is_worth(t, cols, by, key_row, said, e, to, r),
{
    hide(spread);
    hide(around);
    let q = super::super::stages::asked(t, cols, key_row);
    let c = call_of(e);
    let d = call_of(to);
    let n = c.args@.len();
    lemma_call_args(t, cols, by, key_row, said, e, to, r, n);
    let args = over_args(t, cols, key_row, by, said, e, n);
    let types = over_types(cols, e, n);
    assert(over_type(cols, e) == type_of(r.cols, to));
    let k = choose|i: int| 0 <= i < n && !steady(#[trigger] c.args@[i]);
    assert(is_worth(t, cols, by, key_row, said, c.args@[k], d.args@[k], r));
    assert(has_aggregate(e) && !row_free(to)) by {
        reveal(is_worth);
        let a = choose|a: Expr| #[trigger] part_of(a, c.args@[k]) && is_aggregate_call(a);
        assert(part_of(a, e));
        assert(!row_free(d.args@[k]));
    }
    assert(over_value(t, cols, key_row, by, said, e) == value(r, to) && !meaning::written_unsigned(
        to,
    )) by {
        if c.name@ == "case"@ {
            lemma_case(t, cols, by, key_row, said, e, to, r, 0);
            letters!["case" "to_unsigned_long"];
        } else {
            let given = meaning::argument_types(r, d);
            assert(types =~= given) by {
                reveal(is_worth);
                assert forall|i: int| 0 <= i < types.len() implies types[i]
                    == #[trigger] given[i] by {
                    assert(is_worth(t, cols, by, key_row, said, c.args@[i], d.args@[i], r));
                    assert(is_value_argument(d.args@[i]));
                    assert(written(d, i) == Some(d.args@[i]));
                }
            }
            if spread(c.name@) {
                lemma_spread_name(c.name@);
                lemma_called_spread(
                    q,
                    r,
                    c,
                    d,
                    args,
                    types,
                    meaning::argument_ids(q, c),
                    meaning::argument_ids(r, d),
                );
            } else {
                lemma_no_other(c.name@);
                assert forall|i: int| 1 <= i < c.args@.len() implies d.args@[i]
                    == #[trigger] c.args@[i] by {
                    assert(is_worth(t, cols, by, key_row, said, c.args@[i], d.args@[i], r));
                    reveal(is_worth);
                }
                lemma_called_alike(
                    q,
                    r,
                    c,
                    d,
                    args,
                    types,
                    meaning::argument_ids(q, c),
                    meaning::argument_ids(r, d),
                );
            }
            assert(value(r, to) == meaning::call_value(r, to, meaning::values_to(r, to, n)));
        }
    }
    reveal(is_worth);
}

/// The parts of a chain: the first, and the others after their signs.
pub(crate) open spec fn first_in(of: Expr) -> Expr {
    match of.says {
        Says::Chain(first, _) => *first,
        _ => arbitrary(),
    }
}

/// The parts of a chain after the first.
pub(crate) open spec fn rest_in(of: Expr) -> Seq<(opentide_esql::reading::Sign, Expr)> {
    match of.says {
        Says::Chain(_, rest) => rest@,
        _ => arbitrary(),
    }
}

/// The steps of a chain.
#[verifier::spinoff_prover]
proof fn lemma_chain(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    n: nat,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        e.says is Chain && to.says is Chain,
        n <= rest_in(e).len() == rest_in(to).len(),
        is_worth(t, cols, by, key_row, said, first_in(e), first_in(to), r),
        forall|i: int|
            0 <= i < rest_in(e).len() ==> {
                &&& !(rest_in(e)[i].1.says is Name)
                &&& rest_in(to)[i].0 == (#[trigger] rest_in(e)[i]).0
                &&& step_told(cols, e, i)
                &&& is_worth(t, cols, by, key_row, said, rest_in(e)[i].1, rest_in(to)[i].1, r)
            },
    ensures
        over_chain(t, cols, key_row, by, said, e, n) == chain_value(r, to, n),
        over_chain_type(cols, e, n) == chain_type(r.cols, to, n),
        !meaning::unsigned_after(first_in(to), rest_in(to), n),
    decreases n,
{
    hide(over_value);
    hide(value);
    hide(type_of);
    hide(over_type);
    lemma_chain_more(t, cols, by, key_row, said, e, to, r, n);
    if n > 0 {
        let before = (n - 1) as nat;
        lemma_chain(t, cols, by, key_row, said, e, to, r, before);
        lemma_chain_more(t, cols, by, key_row, said, e, to, r, before);
        let (part, next) = (rest_in(e)[n - 1], rest_in(to)[n - 1]);
        assert(step_told(cols, e, before as int));
        reveal(step_told);
        lemma_worth_told(t, cols, by, key_row, said, part.1, next.1, r);
        assert(!meaning::unsigned_after(first_in(to), rest_in(to), n)) by {
            assert forall|i: int| 0 <= i < n implies !meaning::written_unsigned(
                (#[trigger] rest_in(to)[i]).1,
            ) by {
                if i < before {
                    assert(!meaning::unsigned_after(first_in(to), rest_in(to), before));
                }
            }
        }
        let first = if before == 0 {
            meaning::operand_name(r.cols, first_in(to))
        } else {
            "?"@
        };
        lemma_worth_told(t, cols, by, key_row, said, first_in(e), first_in(to), r);
        assert(rest_in(e)[n - 1] == part && rest_in(to)[n - 1] == next);
        assert(over_chain(t, cols, key_row, by, said, e, n) == meaning::operate(
            super::super::stages::asked(t, cols, key_row),
            part.0,
            over_chain(t, cols, key_row, by, said, e, before),
            over_chain_type(cols, e, before),
            "?"@,
            over_value(t, cols, key_row, by, said, part.1),
            over_type(cols, part.1),
            meaning::operand_name(cols, part.1),
        ));
        lemma_operate_alike(
            super::super::stages::asked(t, cols, key_row),
            r,
            part.0,
            chain_value(r, to, before),
            chain_type(r.cols, to, before),
            value(r, next.1),
            type_of(r.cols, next.1),
            "?"@,
            meaning::operand_name(cols, part.1),
            first,
            meaning::operand_name(r.cols, next.1),
        );
        let made = meaning::operate(
            r,
            next.0,
            chain_value(r, to, before),
            chain_type(r.cols, to, before),
            first,
            value(r, next.1),
            type_of(r.cols, next.1),
            meaning::operand_name(r.cols, next.1),
        );
        assert(meaning::unsigned_floor(false, made) == made);
        assert(chain_value(r, to, n) == meaning::unsigned_floor(
            meaning::unsigned_after(first_in(to), rest_in(to), n),
            made,
        ));
    } else {
        lemma_worth_told(t, cols, by, key_row, said, first_in(e), first_in(to), r);
    }
}

/// How the steps of a chain come from those before.
proof fn lemma_chain_more(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    n: nat,
)
    requires
        e.says is Chain && to.says is Chain,
        n <= rest_in(e).len() == rest_in(to).len(),
    ensures
        n == 0 ==> {
            &&& over_chain(t, cols, key_row, by, said, e, n) == over_value(
                t,
                cols,
                key_row,
                by,
                said,
                first_in(e),
            )
            &&& chain_value(r, to, n) == value(r, first_in(to))
            &&& over_chain_type(cols, e, n) == over_type(cols, first_in(e))
            &&& chain_type(r.cols, to, n) == type_of(r.cols, first_in(to))
        },
        n > 0 ==> {
            let before = (n - 1) as nat;
            let (part, next) = (rest_in(e)[n - 1], rest_in(to)[n - 1]);
            &&& over_chain(t, cols, key_row, by, said, e, n) == meaning::operate(
                super::super::stages::asked(t, cols, key_row),
                part.0,
                over_chain(t, cols, key_row, by, said, e, before),
                over_chain_type(cols, e, before),
                "?"@,
                over_value(t, cols, key_row, by, said, part.1),
                over_type(cols, part.1),
                meaning::operand_name(cols, part.1),
            )
            &&& chain_value(r, to, n) == meaning::unsigned_floor(
                meaning::unsigned_after(first_in(to), rest_in(to), n),
                meaning::operate(
                    r,
                    next.0,
                    chain_value(r, to, before),
                    chain_type(r.cols, to, before),
                    if before == 0 {
                        meaning::operand_name(r.cols, first_in(to))
                    } else {
                        "?"@
                    },
                    value(r, next.1),
                    type_of(r.cols, next.1),
                    meaning::operand_name(r.cols, next.1),
                ),
            )
            &&& over_chain_type(cols, e, n) == meaning::joined_type(
                over_chain_type(cols, e, before),
                over_type(cols, part.1),
            )
            &&& chain_type(r.cols, to, n) == meaning::joined_type(
                chain_type(r.cols, to, before),
                type_of(r.cols, next.1),
            )
        },
{
}

/// What a part is worth, and the name of its type where only the mapping says it.
proof fn lemma_worth_told(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    requires
        is_worth(t, cols, by, key_row, said, e, to, r),
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
        !meaning::written_unsigned(to),
        typed_beside(cols, e) && over_type(cols, e) is Unknown ==> meaning::operand_name(r.cols, to)
            == "?"@ && (!(e.says is Name) ==> meaning::operand_name(cols, e) == "?"@),
{
    hide(over_value);
    hide(value);
    hide(type_of);
    hide(over_type);
    reveal(is_worth);
}

/// What a chain asks of one of its parts.
proof fn lemma_beside(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    requires
        is_worth(t, cols, by, key_row, said, e, to, r),
        typed_beside(cols, e),
    ensures
        over_value(t, cols, key_row, by, said, e) == value(r, to),
        over_type(cols, e) == type_of(r.cols, to),
        !meaning::written_unsigned(to),
        over_type(cols, e) is Unknown ==> meaning::operand_name(r.cols, to) == "?"@
            && meaning::mapping_id(r, to) == "esql:mapping"@,
        over_type(cols, e) is Unknown && !(e.says is Name) ==> meaning::operand_name(cols, e)
            == "?"@,
{
    hide(over_value);
    hide(value);
    hide(type_of);
    hide(over_type);
    reveal(is_worth);
}

/// What an operator gives goes by the names of its operands only where their types are open.
proof fn lemma_operate_alike(
    q: Asked,
    r: Asked,
    sign: opentide_esql::reading::Sign,
    a: Value,
    ta: Ty,
    b: Value,
    tb: Ty,
    name_a: Text,
    name_b: Text,
    other_a: Text,
    other_b: Text,
)
    requires
        q.env == r.env && q.own == r.own && q.now == r.now,
        sign is Over && !(ta is Double) && !(tb is Double) ==> (ta is Unknown ==> name_a == other_a)
            && (tb is Unknown ==> name_b == other_b),
    ensures
        meaning::operate(q, sign, a, ta, name_a, b, tb, name_b) == meaning::operate(
            r,
            sign,
            a,
            ta,
            other_a,
            b,
            tb,
            other_b,
        ),
{
    reveal(meaning::operate);
    if sign is Over {
        assert(meaning::quotient(q.env, ta, tb, name_a, name_b) == meaning::quotient(
            r.env,
            ta,
            tb,
            other_a,
            other_b,
        ));
    }
}

/// A chain, once its parts are so.
#[verifier::spinoff_prover]
proof fn lemma_worth_chain(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    leaf: Leaf,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        e.says is Chain && spined(e, to, leaf) && spine_ok(t, cols, by, e),
        to.says is Chain,
        is_worth(t, cols, by, key_row, said, first_in(e), first_in(to), r),
        forall|i: int|
            0 <= i < rest_in(e).len() ==> is_worth(
                t,
                cols,
                by,
                key_row,
                said,
                (#[trigger] rest_in(e)[i]).1,
                rest_in(to)[i].1,
                r,
            ),
    ensures
        is_worth(t, cols, by, key_row, said, e, to, r),
{
    let (rest, more) = (rest_in(e), rest_in(to));
    let n = rest.len();
    assert forall|i: int| 0 <= i < n implies !((#[trigger] rest[i]).1.says is Name) && more[i].0
        == rest[i].0 && step_told(cols, e, i) by {
        assert(spined(rest[i].1, more[i].1, leaf));
    }
    lemma_chain(t, cols, by, key_row, said, e, to, r, n);
    reveal(is_worth);
    assert(!meaning::written_unsigned(to));
    if !steady(first_in(e)) {
        let a = choose|a: Expr| #[trigger] part_of(a, first_in(e)) && is_aggregate_call(a);
        assert(part_of(a, e));
    } else {
        let k = choose|i: int| 0 <= i < n && !steady((#[trigger] rest[i]).1);
        let a = choose|a: Expr| #[trigger] part_of(a, rest[k].1) && is_aggregate_call(a);
        assert(part_of(a, e));
        assert(!row_free(more[k].1));
    }
}

/// `==`, `<` and the like, once its sides are so.
#[verifier::spinoff_prover]
proof fn lemma_worth_compare(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    leaf: Leaf,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        spined(e, to, leaf) && spine_ok(t, cols, by, e),
        e.says matches Says::Compare(_, a, b) && to.says matches Says::Compare(_, c, d) && is_worth(
            t,
            cols,
            by,
            key_row,
            said,
            *a,
            *c,
            r,
        ) && is_worth(t, cols, by, key_row, said, *b, *d, r),
    ensures
        is_worth(t, cols, by, key_row, said, e, to, r),
{
    hide(spined);
    hide(spine_ok);
    reveal(is_worth);
    let (op, a, b) = match e.says {
        Says::Compare(op, a, b) => (op, *a, *b),
        _ => arbitrary(),
    };
    let (c, d) = match to.says {
        Says::Compare(_, c, d) => (*c, *d),
        _ => arbitrary(),
    };
    assert(typed_beside(cols, a) && typed_beside(cols, b) && !(a.says is Bool) && !(b.says is Bool)
        && !meaning::is_casing(a) && !meaning::is_casing(b) && key_written(t, by, e) is None
        && spine_ok(t, cols, by, a) && spine_ok(t, cols, by, b)) by {
        reveal(spine_ok);
    }
    assert(spined(a, c, leaf) && spined(b, d, leaf) && !is_aggregate_call(e) && to.says == (
    Says::Compare(op, Box::new(c), Box::new(d))) && (!steady(a) || !steady(b))) by {
        reveal(spined);
    }
    lemma_side(t, cols, by, a, c, leaf);
    lemma_side(t, cols, by, b, d, leaf);
    assert(has_aggregate(e) && !row_free(to)) by {
        if !steady(a) {
            let x = choose|x: Expr| #[trigger] part_of(x, a) && is_aggregate_call(x);
            assert(part_of(x, e));
        } else {
            let x = choose|x: Expr| #[trigger] part_of(x, b) && is_aggregate_call(x);
            assert(part_of(x, e));
        }
    }
    lemma_no_fold(r, a, c);
    lemma_no_fold(r, b, d);
    lemma_beside(t, cols, by, key_row, said, a, c, r);
    lemma_beside(t, cols, by, key_row, said, b, d, r);
    lemma_compared_sides(
        super::super::stages::asked(t, cols, key_row),
        r,
        op,
        a,
        b,
        c,
        d,
        value(r, c),
        value(r, d),
        over_type(cols, a),
        over_type(cols, b),
    );
}

/// A comparison of two sides of the same values and types.
#[verifier::spinoff_prover]
proof fn lemma_compared_sides(
    q: Asked,
    r: Asked,
    op: opentide_esql::reading::Compare,
    a: Expr,
    b: Expr,
    c: Expr,
    d: Expr,
    x: Value,
    y: Value,
    ta: Ty,
    tb: Ty,
)
    requires
        q.env == r.env && q.own == r.own,
        meaning::text_literal(a) == meaning::text_literal(c),
        meaning::text_literal(b) == meaning::text_literal(d),
        !meaning::is_casing(c) && !meaning::is_casing(d),
        ta == type_of(r.cols, c) && tb == type_of(r.cols, d),
        ta is Unknown ==> meaning::mapping_id(q, a) == meaning::mapping_id(r, c),
        tb is Unknown ==> meaning::mapping_id(q, b) == meaning::mapping_id(r, d),
    ensures
        meaning::negate_if(
            op is Ne,
            meaning::compared(
                q,
                op,
                x,
                ta,
                meaning::text_literal(a),
                y,
                tb,
                meaning::text_literal(b),
                meaning::order_id(q, a, b),
            ),
        ) == meaning::comparison(r, op, c, d, x, y, meaning::uncased(r, c), meaning::uncased(r, d)),
{
    hide(type_of);
    hide(meaning::uncased);
    hide(meaning::meet);
    hide(meaning::converted);
    hide(meaning::beside_unknown);
    hide(meaning::asks_outright);
    reveal(meaning::comparison);
    reveal(meaning::compared);
    assert forall|m: Value, n: Value| #[trigger]
        meaning::meet(q, op, m, n) == meaning::meet(r, op, m, n) by {
        reveal(meaning::meet);
    }
}

/// A constant side of a comparison is no truth, and a side that reads a column does not fold.
proof fn lemma_no_fold(r: Asked, e: Expr, to: Expr)
    requires
        steady(e) ==> to == e,
        !(e.says is Bool),
        !steady(e) ==> !row_free(to),
    ensures
        !meaning::folds(r, to, true) && !meaning::folds(r, to, false),
{
    if steady(e) {
        reveal_with_fuel(value, 2);
    }
}

/// What a side of a comparison is written as.
proof fn lemma_side(t: Told, cols: Columns, by: Seq<Field>, e: Expr, to: Expr, leaf: Leaf)
    requires
        spined(e, to, leaf),
        spine_ok(t, cols, by, e),
    ensures
        meaning::text_literal(e) == meaning::text_literal(to),
        !meaning::is_casing(to),
{
    if let Says::Call(c) = e.says {
        if !is_aggregate_call(e) {
            lemma_no_casing(c.name@);
        }
    }
}

/// No function around aggregates is one of letter case.
proof fn lemma_no_casing(name: Text)
    requires
        spread(name) || name == "case"@ || around(name),
    ensures
        name != "to_lower"@ && name != "to_upper"@,
{
    letters!["to_lower" "to_upper" "mv_slice" "mv_dedupe" "mv_sum" "mv_count" "mv_avg" "mv_concat"
        "round" "ceil" "floor" "abs" "coalesce" "concat" "length" "pow" "sqrt" "log10" "exp"
        "signum" "mv_append" "mv_first" "mv_last" "to_string" "to_long" "to_integer" "to_double"
        "to_boolean" "case"];
    assert(name.len() != 8 || name[3] != 'l' && name[3] != 'u' || name[0] != 't');
}

/// `-x` and `x::type`, once `x` is so.
#[verifier::spinoff_prover]
proof fn lemma_worth_one(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
    leaf: Leaf,
)
    requires
        r.env == t.env && r.own == t.own && r.now == t.now,
        spined(e, to, leaf) && spine_ok(t, cols, by, e) && !steady(e),
        match (e.says, to.says) {
            (Says::Minus(x), Says::Minus(y)) => is_worth(t, cols, by, key_row, said, *x, *y, r),
            (Says::Cast(x, _), Says::Cast(y, _)) => is_worth(t, cols, by, key_row, said, *x, *y, r),
            _ => false,
        },
    ensures
        is_worth(t, cols, by, key_row, said, e, to, r),
{
    hide(spine_ok);
    hide(over_type);
    hide(type_of);
    hide(over_value);
    hide(value);
    hide(meaning::cast_type);
    hide(meaning::has_row);
    assert(key_written(t, by, e) is None) by {
        reveal(spine_ok);
    }
    assert(!is_aggregate_call(e));
    let (x, y) = match (e.says, to.says) {
        (Says::Minus(x), Says::Minus(y)) => (*x, *y),
        (Says::Cast(x, _), Says::Cast(y, _)) => (*x, *y),
        _ => arbitrary(),
    };
    assert(is_worth(t, cols, by, key_row, said, x, y, r));
    assert(!steady(x) || e.says is Cast);
    lemma_steady_part(t, cols, by, e, leaf, to);
    reveal(is_worth);
    let a = choose|a: Expr| #[trigger] part_of(a, x) && is_aggregate_call(a);
    assert(part_of(a, e));
    let q = super::super::stages::asked(t, cols, key_row);
    let v = value(r, y);
    if let Says::Cast(_, name) = e.says {
        assert(name@ != "unsigned_long"@ && meaning::cast_function(name@) != "to_dateperiod"@
            && meaning::cast_function(name@) != "to_timeduration"@) by {
            reveal(spine_ok);
        }
        lemma_cast_alike(q, r, e, to, name@, over_type(cols, x), v);
    } else {
        lemma_negated_alike(q, r, over_type(cols, x), v);
    }
    lemma_one_unfold(t, cols, by, key_row, said, e, to, r);
}

/// What `-` or `::` stands at.
spec fn one_in(of: Expr) -> Expr {
    match of.says {
        Says::Minus(x) => *x,
        Says::Cast(x, _) => *x,
        _ => arbitrary(),
    }
}

/// The type after `::`.
spec fn cast_in(of: Expr) -> Text {
    match of.says {
        Says::Cast(_, name) => name@,
        _ => arbitrary(),
    }
}

/// How the value and the type of `-x` and `x::type` come from those of `x`.
proof fn lemma_one_unfold(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    r: Asked,
)
    ensures
        (e.says matches Says::Minus(x) && to.says matches Says::Minus(y) && key_written(
            t,
            by,
            e,
        ) is None && has_aggregate(e) && !(y.says is Number)) ==> {
            let (x, y) = (one_in(e), one_in(to));
            &&& over_value(t, cols, key_row, by, said, e) == meaning::negated(
                super::super::stages::asked(t, cols, key_row),
                over_type(cols, x),
                over_value(t, cols, key_row, by, said, x),
            )
            &&& value(r, to) == meaning::negated(r, type_of(r.cols, y), value(r, y))
            &&& over_type(cols, e) == over_type(cols, x)
            &&& type_of(r.cols, to) == type_of(r.cols, y)
        },
        (e.says is Cast && to.says is Cast && key_written(t, by, e) is None && has_aggregate(e))
            ==> {
            let (x, y) = (one_in(e), one_in(to));
            let (n, m) = (cast_in(e), cast_in(to));
            &&& over_value(t, cols, key_row, by, said, e) == meaning::cast_of(
                super::super::stages::asked(t, cols, key_row),
                e,
                n,
                over_type(cols, x),
                over_value(t, cols, key_row, by, said, x),
            )
            &&& value(r, to) == meaning::cast_of(r, to, m, type_of(r.cols, y), value(r, y))
            &&& over_type(cols, e) == meaning::cast_type(n, over_type(cols, x))
            &&& type_of(r.cols, to) == meaning::cast_type(m, type_of(r.cols, y))
        },
{
    hide(meaning::cast_type);
    hide(meaning::cast_of);
    assert(has_aggregate(e) && !is_aggregate_call(e) || true);
}

/// `x::type` of one value, whatever `x` is written as.
pub(crate) proof fn lemma_cast_alike(
    q: Asked,
    r: Asked,
    e: Expr,
    to: Expr,
    name: Text,
    from: Ty,
    v: Value,
)
    requires
        q.env == r.env && q.own == r.own && q.now == r.now,
        meaning::cast_function(name) != "to_dateperiod"@ && meaning::cast_function(name)
            != "to_timeduration"@,
    ensures
        meaning::cast_of(q, e, name, from, v) == meaning::cast_of(r, to, name, from, v),
{
    hide(meaning::cast_function);
    hide(meaning::has_row);
}

/// `-x` of one value.
pub(crate) proof fn lemma_negated_alike(q: Asked, r: Asked, from: Ty, v: Value)
    requires
        q.env == r.env && q.own == r.own && q.now == r.now,
    ensures
        meaning::negated(q, from, v) == meaning::negated(r, from, v),
{
    reveal(meaning::negated);
}

/// What `-` or `::` stands at is no constant.
proof fn lemma_steady_part(t: Told, cols: Columns, by: Seq<Field>, e: Expr, leaf: Leaf, to: Expr)
    requires
        spined(e, to, leaf),
        !steady(e),
        !is_aggregate_call(e),
    ensures
        match e.says {
            Says::Minus(x) => !steady(*x),
            Says::Cast(x, _) => !steady(*x),
            _ => true,
        },
{
}

// The whole -------------------------------------------------------------------------
/// The expression of the query over what its aggregates give is the one that reads the columns
/// of the aggregates.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_spine(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    key_row: Record,
    said: spec_fn(Expr) -> Value,
    e: Expr,
    to: Expr,
    leaf: Leaf,
    r: Asked,
)
    requires
        spined(e, to, leaf),
        spine_ok(t, cols, by, e),
        r.env == t.env && r.own == t.own && r.now == t.now,
        holds_leaves(cols, said, leaf, r),
    ensures
        is_worth(t, cols, by, key_row, said, e, to, r),
    decreases e,
{
    if is_aggregate_call(e) {
        reveal(is_worth);
        assert(part_of(e, e));
        let n = match to.says {
            Says::Name(Some(n)) => n@,
            _ => arbitrary(),
        };
        assert(leaf(n, e));
    } else if steady(e) {
        lemma_steady(t, cols, by, key_row, said, e, r);
    } else {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                assert forall|i: int| 0 <= i < call_of(e).args@.len() implies is_worth(
                    t,
                    cols,
                    by,
                    key_row,
                    said,
                    #[trigger] call_of(e).args@[i],
                    call_of(to).args@[i],
                    r,
                ) by {
                    lemma_spine(t, cols, by, key_row, said, c.args@[i], d.args@[i], leaf, r);
                }
                lemma_worth_call(t, cols, by, key_row, said, e, to, r, leaf);
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                lemma_spine(t, cols, by, key_row, said, *first, *start, leaf, r);
                assert forall|i: int| 0 <= i < rest_in(e).len() implies is_worth(
                    t,
                    cols,
                    by,
                    key_row,
                    said,
                    (#[trigger] rest_in(e)[i]).1,
                    rest_in(to)[i].1,
                    r,
                ) by {
                    lemma_spine(t, cols, by, key_row, said, rest@[i].1, more@[i].1, leaf, r);
                }
                lemma_worth_chain(t, cols, by, key_row, said, e, to, r, leaf);
            },
            (Says::Minus(x), Says::Minus(y)) => {
                lemma_spine(t, cols, by, key_row, said, *x, *y, leaf, r);
                lemma_worth_one(t, cols, by, key_row, said, e, to, r, leaf);
            },
            (Says::Cast(x, _), Says::Cast(y, _)) => {
                lemma_spine(t, cols, by, key_row, said, *x, *y, leaf, r);
                lemma_worth_one(t, cols, by, key_row, said, e, to, r, leaf);
            },
            (Says::Compare(_, a, b), Says::Compare(_, c, d)) => {
                lemma_spine(t, cols, by, key_row, said, *a, *c, leaf, r);
                lemma_spine(t, cols, by, key_row, said, *b, *d, leaf, r);
                lemma_worth_compare(t, cols, by, key_row, said, e, to, r, leaf);
            },
            _ => {},
        }
    }
}

/// Each aggregate in an expression is one that a column holds.
pub(crate) proof fn lemma_spine_parts(e: Expr, to: Expr, leaf: Leaf, a: Expr)
    requires
        spined(e, to, leaf),
        part_of(a, e),
        is_aggregate_call(a),
    ensures
        exists|n: Text, x: Expr| #[trigger] leaf(n, x) && part_of(a, x),
    decreases e,
{
    if is_aggregate_call(e) {
        let n = match to.says {
            Says::Name(Some(n)) => n@,
            _ => arbitrary(),
        };
        assert(leaf(n, e));
    } else if steady(e) {
        reveal_with_fuel(part_of, 2);
        assert(a == e || e.says is Minus);
    } else {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && part_of(a, #[trigger] c.args@[i]);
                lemma_spine_parts(c.args@[i], d.args@[i], leaf, a);
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                if part_of(a, *first) {
                    lemma_spine_parts(*first, *start, leaf, a);
                } else {
                    let i = choose|i: int|
                        0 <= i < rest@.len() && part_of(a, (#[trigger] rest@[i]).1);
                    lemma_spine_parts(rest@[i].1, more@[i].1, leaf, a);
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_spine_parts(*x, *y, leaf, a),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_spine_parts(*x, *y, leaf, a),
            (Says::Not(x), Says::Not(y)) => lemma_spine_parts(*x, *y, leaf, a),
            (Says::IsNull(x, _), Says::IsNull(y, _)) => lemma_spine_parts(*x, *y, leaf, a),
            (Says::Compare(_, x, y), Says::Compare(_, v, w)) => {
                if part_of(a, *x) {
                    lemma_spine_parts(*x, *v, leaf, a);
                } else {
                    lemma_spine_parts(*y, *w, leaf, a);
                }
            },
            (Says::All(parts), Says::All(made)) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(a, #[trigger] parts@[i]);
                lemma_spine_parts(parts@[i], made@[i], leaf, a);
            },
            (Says::Any(parts), Says::Any(made)) => {
                let i = choose|i: int| 0 <= i < parts@.len() && part_of(a, #[trigger] parts@[i]);
                lemma_spine_parts(parts@[i], made@[i], leaf, a);
            },
            _ => {},
        }
    }
}

/// An aggregate that a column holds is a part of the expression.
pub(crate) proof fn lemma_spine_leaves(e: Expr, to: Expr, none: Leaf)
    requires
        spined(e, to, none),
        forall|n: Text, a: Expr| !#[trigger] none(n, a),
    ensures
        steady(e),
    decreases e,
{
    if !is_aggregate_call(e) && !steady(e) {
        match (e.says, to.says) {
            (Says::Call(c), Says::Call(d)) => {
                let i = choose|i: int| 0 <= i < c.args@.len() && !steady(#[trigger] c.args@[i]);
                lemma_spine_leaves(c.args@[i], d.args@[i], none);
            },
            (Says::Chain(first, rest), Says::Chain(start, more)) => {
                if !steady(*first) {
                    lemma_spine_leaves(*first, *start, none);
                } else {
                    let i = choose|i: int| 0 <= i < rest@.len() && !steady((#[trigger] rest@[i]).1);
                    lemma_spine_leaves(rest@[i].1, more@[i].1, none);
                }
            },
            (Says::Minus(x), Says::Minus(y)) => lemma_spine_leaves(*x, *y, none),
            (Says::Cast(x, _), Says::Cast(y, _)) => lemma_spine_leaves(*x, *y, none),
            (Says::Not(x), Says::Not(y)) => lemma_spine_leaves(*x, *y, none),
            (Says::IsNull(x, _), Says::IsNull(y, _)) => lemma_spine_leaves(*x, *y, none),
            (Says::Compare(_, x, y), Says::Compare(_, v, w)) => {
                if !steady(*x) {
                    lemma_spine_leaves(*x, *v, none);
                } else {
                    lemma_spine_leaves(*y, *w, none);
                }
            },
            (Says::All(parts), Says::All(made)) => {
                let i = choose|i: int| 0 <= i < parts@.len() && !steady(#[trigger] parts@[i]);
                lemma_spine_leaves(parts@[i], made@[i], none);
            },
            (Says::Any(parts), Says::Any(made)) => {
                let i = choose|i: int| 0 <= i < parts@.len() && !steady(#[trigger] parts@[i]);
                lemma_spine_leaves(parts@[i], made@[i], none);
            },
            _ => {},
        }
    }
}

} // verus!
