//! `summarize` and the aggregates: Microsoft's pages of each, the profile
//! ("`summarize` without `by` gives one row of no input: counts and sums 0,
//! `avg` NaN, lists empty, strings \"\", the rest null. With `by` it gives
//! none"; "aggregates skip a null, keys keep it as a value of its own") and
//! the measured cases.
//!
//! An aggregate is asked of the rows of its group ([`Asked::group`]); an
//! expression around aggregates (`toreal(sum(n)) / count()`) is asked of the
//! group as any expression is.
//!
//! # Known differences
//!
//! - Past 64 bits a `long` sum wraps round in Kusto, where a module may give
//!   null: both are allowed.
//! - `dcount` and the percentiles are estimates: the exact value is allowed,
//!   and what the environment estimates of it. Kusto takes a fraction's rank as
//!   a double (`percentile(i, 0.8)` of 125 values is the first, not the
//!   second).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Argument, Call, Does, Expr, Gives, Item, Of, Says, Stage, Stands};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::{anything, either};
#[cfg(verus_keep_ghost)]
use super::super::{
    Asked, Members, Tabled, constant, found, kept_as, own_function, shown, test, type_of, value,
};
#[cfg(verus_keep_ghost)]
use super::named::{
    apart, argument_name, column_n, first_names, free_number, last_number, name_by, untyped,
};
#[cfg(verus_keep_ghost)]
use super::on_row;
#[cfg(verus_keep_ghost)]
use super::rows::{
    boxed, has_column, in_any_order, in_order_of, names_of, number_text, refused_table, set_column,
    set_value, then, with_rows,
};
#[cfg(verus_keep_ghost)]
use crate::form::Constant;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{deviation, mean, percentile, total, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Fate, Reply, Site, Stop, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, extreme, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::reply;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{fraction, is_finite, nearest};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, key, keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Method, OfOne, OnFailure, Over};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ which calls
/// Whether a function of KQL is an aggregate of its group.
#[verifier::opaque]
pub(in crate::kql) open spec fn is_aggregate(name: Text) -> bool {
    one_valued(name) || several_valued(name) || boxed_aggregate(name)
}

/// Whether an expression is an aggregate's call with nothing around it.
pub(in crate::kql) open spec fn is_bare(e: Expr) -> bool {
    e.says matches Says::Call(c) && own_function(c) is None && is_aggregate(c.name@)
}

/// The aggregates that give one value, which this module says.
pub(in crate::kql) open spec fn one_valued(name: Text) -> bool {
    name == "count"@ || name == "countif"@ || name == "sum"@ || name == "sumif"@ || name == "avg"@
        || name == "avgif"@ || name == "min"@ || name == "minif"@ || name == "max"@ || name
        == "maxif"@ || name == "dcount"@ || name == "dcountif"@ || name == "count_distinct"@ || name
        == "count_distinctif"@ || name == "make_list"@ || name == "makelist"@ || name
        == "make_list_if"@ || name == "make_set"@ || name == "makeset"@ || name == "make_set_if"@
        || name == "stdev"@ || name == "stdevif"@ || name == "stdevp"@ || name == "variance"@
        || name == "varianceif"@ || name == "variancep"@ || name == "variancepif"@ || name
        == "percentile"@ || name == "anyif"@ || name == "take_anyif"@
}

/// The aggregates that may give several columns.
pub(in crate::kql) open spec fn several_valued(name: Text) -> bool {
    name == "arg_max"@ || name == "arg_min"@ || name == "argmax"@ || name == "argmin"@ || name
        == "take_any"@ || name == "any"@ || name == "percentiles"@
}

/// The aggregates whose value the profile leaves to a box.
#[verifier::opaque]
pub(in crate::kql) open spec fn boxed_aggregate(name: Text) -> bool {
    name == "hll_merge"@ || name == "binary_all_and"@ || name == "binary_all_or"@ || name
        == "binary_all_xor"@ || name == "buildschema"@ || name == "make_bag"@ || name
        == "make_bag_if"@ || name == "make_dictionary"@ || name == "make_list_with_nulls"@ || name
        == "hll"@ || name == "hll_if"@ || name == "percentilesw"@ || name == "percentilesw_array"@
        || name == "tdigest"@ || name == "tdigest_merge"@ || name == "covariance"@ || name
        == "covarianceif"@ || name == "covariancep"@ || name == "covariancepif"@ || name
        == "percentilew"@ || name == "percentiles_array"@
}

// ------------------------------------------------------------------ what an aggregate reads
/// What an aggregate's argument is asked of, at a row of its group.
pub(in crate::kql) open spec fn member(q: Asked, row: Record) -> Asked {
    Asked { row, group: None, ..q }
}

/// Whether `fates` are the outcomes of the argument with this number at each
/// row of the group.
#[verifier::opaque]
pub(in crate::kql) open spec fn values_at(
    q: Asked,
    e: Expr,
    k: int,
    fates: Seq<Fate<Value>>,
) -> bool
    decreases e, 0nat, 0nat,
{
    match (q.group, e.says) {
        (Some(Members { of: rows, .. }), Says::Call(c)) => {
            &&& fates.len() == rows.len()
            &&& 0 <= k < c.args@.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> match c.args@[k] {
                    Argument::Of(a) => value(member(q, rows[i]), a)(#[trigger] fates[i]),
                    Argument::Named(_, Some(a), _) => value(member(q, rows[i]), a)(
                        #[trigger] fates[i],
                    ),
                    _ => false,
                }
        },
        _ => false,
    }
}

/// The same of an argument that is a test.
#[verifier::opaque]
pub(in crate::kql) open spec fn tests_at(q: Asked, e: Expr, k: int, fates: Seq<Fate<Truth>>) -> bool
    decreases e, 0nat, 0nat,
{
    match (q.group, e.says) {
        (Some(Members { of: rows, .. }), Says::Call(c)) => {
            &&& fates.len() == rows.len()
            &&& 0 <= k < c.args@.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> match c.args@[k] {
                    Argument::Of(a) => test(member(q, rows[i]), a)(#[trigger] fates[i]),
                    _ => false,
                }
        },
        _ => false,
    }
}

/// The type of an aggregate's first argument, at no row in particular.
#[verifier::opaque]
pub(in crate::kql) open spec fn first_type(q: Asked, e: Expr) -> Type
    decreases e, 0nat, 0nat,
{
    match e.says {
        Says::Call(c) => if c.args@.len() > 0 {
            match c.args@[0] {
                Argument::Of(a) => type_of(member(q, Seq::empty()), a),
                _ => Type::Unknown,
            }
        } else {
            Type::Unknown
        },
        _ => Type::Unknown,
    }
}

/// The first stop of some outcomes.
pub(in crate::kql) open spec fn stop_of<T>(fates: Seq<Fate<T>>) -> Option<Stop> {
    if exists|i: int| 0 <= i < fates.len() && (#[trigger] fates[i]) is Err {
        let i = choose|i: int|
            0 <= i < fates.len() && (#[trigger] fates[i]) is Err && forall|k: int|
                0 <= k < i ==> (#[trigger] fates[k]) is Ok;
        Some(fates[i]->Err_0)
    } else {
        None
    }
}

// ------------------------------------------------------------------ the values of a group
/// The numbers below another, in turn.
pub(in crate::kql) open spec fn places(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// Whether a test is true of the row with a number: of each where there is none.
pub(in crate::kql) open spec fn keeps(ps: Option<Seq<Fate<Truth>>>) -> spec_fn(int) -> bool {
    |i: int|
        match ps {
            Some(ps) => ps[i] == Ok::<Truth, Stop>(Truth::True),
            None => true,
        }
}

/// The rows a test keeps, by their numbers: all where there is none.
pub(in crate::kql) open spec fn kept_rows(n: nat, ps: Option<Seq<Fate<Truth>>>) -> Seq<int> {
    places(n).filter(keeps(ps))
}

/// The values at those rows that are not null: "aggregates skip a null".
pub(in crate::kql) open spec fn present_at(xs: Seq<Fate<Value>>, rows: Seq<int>) -> Seq<Value> {
    rows.map_values(|i: int| xs[i]->Ok_0).filter(|v: Value| !(v is Missing))
}

/// The same without the empty texts, which `min`, `max` and `take_any` pass
/// over, as measured.
pub(in crate::kql) open spec fn filled_at(xs: Seq<Fate<Value>>, rows: Seq<int>) -> Seq<Value> {
    present_at(xs, rows).filter(|v: Value| v != Value::Str(Seq::empty()))
}

/// What an aggregate of strings gives of no value: "a `string` is never
/// null".
pub(in crate::kql) open spec fn none_of(ty: Type) -> Value {
    if ty == Type::Str {
        Value::Str(Seq::empty())
    } else {
        Value::Missing
    }
}

/// The sum of whole numbers, exactly; none where one is no whole number.
pub(in crate::kql) open spec fn whole_sum(values: Seq<Value>) -> Option<int> {
    if forall|i: int| 0 <= i < values.len() ==> (#[trigger] values[i]) is Int {
        Some(opentide_semantics::aggregate::sum(values).0)
    } else {
        None
    }
}

/// The sum of reals as Kusto makes it, one after another in the order that it reads them: each
/// time the nearest double, and an infinity once the sum is past the greatest, where it stays.
pub(in crate::kql) open spec fn added(values: Seq<Value>) -> Value
    decreases values.len(),
{
    if values.len() == 0 {
        Value::Real(0)
    } else {
        let before = added(values.drop_last());
        match before {
            Value::Real(bits) if is_finite(bits) => {
                let ((n, d), (m, e)) = (fraction(before), fraction(values.last()));
                match nearest(n * e + m * d, d * e) {
                    Some(bits) => Value::Real(bits),
                    None => infinity(n * e + m * d < 0),
                }
            },
            _ => before,
        }
    }
}

/// An infinity: the one below every number, or the one above.
pub(in crate::kql) open spec fn infinity(below: bool) -> Value {
    Value::Real(
        if below {
            0xFFF0_0000_0000_0000u64
        } else {
            0x7FF0_0000_0000_0000u64
        },
    )
}

/// Whether an argument is `*`, with no parentheses around it.
pub(in crate::kql) open spec fn arg_star(a: Argument) -> bool {
    match a {
        Argument::Star(_) => true,
        Argument::Of(e) => e.says is Star && e.at == e.outer,
        _ => false,
    }
}

/// A sum of whole numbers wrapped round to 64 bits, as KQL's `long` does.
pub(in crate::kql) open spec fn wrapped(n: int) -> int {
    let m = 0x1_0000_0000_0000_0000int;
    let r = (n + 0x8000_0000_0000_0000int) % m;
    r - 0x8000_0000_0000_0000int
}

/// The exact value of a count or a sum, and what the environment estimates
/// of it ("`dcount` … an estimate").
pub(in crate::kql) open spec fn estimated(q: Asked, exact: Value) -> Comes {
    |f: Fate<Value>|
        f == Ok::<Value, Stop>(exact) || exists|site: Site| #[trigger]
            (q.env.estimates)(site, exact) == f->Ok_0 && f is Ok
}

/// A spread, which is 0 where there is none.
pub(in crate::kql) open spec fn or_zero(v: Value) -> Value {
    if v is Missing {
        Value::Int(0)
    } else {
        v
    }
}

/// The values in order, for a percentile: "nearest rank".
pub(in crate::kql) open spec fn in_order(values: Seq<Value>) -> Seq<Value> {
    sorted(values, |a: Value, b: Value| keys(key(a), key(b)))
}

/// A NaN: what `avg` gives of no value.
pub(in crate::kql) open spec fn nan() -> Value {
    Value::Real(0x7FF8_0000_0000_0000u64)
}

/// What an aggregate that gives one value comes to, of outcomes `xs` of its
/// first argument and `ps` of its test, at each row of a group of `n` rows.
#[verifier::opaque]
pub(in crate::kql) open spec fn one_value(
    q: Asked,
    name: Text,
    n: nat,
    ty: Type,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
) -> Comes {
    let rows = kept_rows(n, ps);
    let values = present_at(xs, rows);
    let cut = |v: Seq<Value>|
        match limit {
            Some(k) => if k >= 0 && k < v.len() {
                v.take(k)
            } else {
                v
            },
            None => v,
        };
    if name == "count"@ {
        just(Value::Int(n as int))
    } else if name == "countif"@ {
        just(Value::Int(rows.len() as int))
    } else if name == "sum"@ || name == "sumif"@ {
        let t = total(values);
        if values.len() == 0 && ty == Type::Span {
            // A sum of no timespan is no time at all, as measured.
            just(Value::Duration(0))
        } else if ty == Type::Real {
            // Known difference (#5624): a module rounds the exact sum once, and gives null past
            // the greatest double.
            either(just(t), just(added(values)))
        } else {
            // Known difference (#5624): a module gives null past 64 bits, where KQL wraps round.
            // It counts a length of time in nanoseconds and KQL in 100 of them, so a sum past
            // 106,751 days is null, where KQL still has it.
            match (t, whole_sum(values)) {
                (Value::Missing, Some(whole)) => either(just(t), just(Value::Int(wrapped(whole)))),
                _ => just(t),
            }
        }
    } else if name == "avg"@ || name == "avgif"@ {
        // Known difference (#5624): a module rounds the exact mean once, and that of times and
        // lengths of time to a nanosecond, where Kusto adds doubles, which may come to an
        // infinity, and cuts to 100 nanoseconds.
        just(
            if values.len() > 0 {
                mean(values)
            } else if ty == Type::Span || ty == Type::Time {
                Value::Missing
            } else {
                nan()
            },
        )
    } else if name == "min"@ || name == "minif"@ || name == "max"@ || name == "maxif"@ {
        // The empty text is the least, so that the greatest is the same with it or without.
        let of = if ty == Type::Str && (name == "min"@ || name == "minif"@) {
            filled_at(xs, rows)
        } else {
            values
        };
        just(
            if of.len() == 0 {
                none_of(ty)
            } else {
                extreme(of, name == "max"@ || name == "maxif"@)
            },
        )
    } else if name == "dcount"@ || name == "dcountif"@ {
        estimated(q, Value::Int(different(values).len() as int))
    } else if name == "count_distinct"@ || name == "count_distinctif"@ {
        just(Value::Int(different(values).len() as int))
    } else if name == "make_list"@ || name == "makelist"@ || name == "make_list_if"@ {
        just(Value::List(cut(values)))
    } else if name == "make_set"@ || name == "makeset"@ || name == "make_set_if"@ {
        just(Value::List(cut(different(values))))
    } else if name == "stdev"@ || name == "stdevif"@ || name == "stdevp"@ {
        let over = if name == "stdevp"@ {
            Over::Population
        } else {
            Over::Sample
        };
        // Of none and of one it is 0, as measured. Known difference (#5624): a module rounds the
        // root of the exact variance once, and gives 0 past the greatest double, where Kusto gives
        // NaN.
        just(
            or_zero(
                if values.len() == 0 {
                    Value::Missing
                } else {
                    deviation(values, over, OfOne::Zero)
                },
            ),
        )
    } else if name == "variance"@ || name == "varianceif"@ || name == "variancep"@ || name
        == "variancepif"@ {
        let over = if name == "variancep"@ || name == "variancepif"@ {
            Over::Population
        } else {
            Over::Sample
        };
        // The same. Known difference (#5624): Kusto adds doubles, and rounds a variance to ten
        // digits after the point.
        just(
            or_zero(
                if values.len() == 0 {
                    Value::Missing
                } else {
                    variance(values, over, OfOne::Zero)
                },
            ),
        )
    } else if name == "percentile"@ {
        match p {
            Some(p) => if values.len() == 0 {
                just(Value::Missing)
            } else {
                estimated(q, percentile(in_order(values), p, Method::Nearest))
            },
            None => anything(),
        }
    } else if name == "anyif"@ || name == "take_anyif"@ || name == "take_any"@ || name == "any"@ {
        any_of_values(filled_at(xs, rows), present_at(xs, rows), ty)
    } else {
        aggregate_box(q, name)
    }
}

/// "`take_any`" of one value: one that is not null nor empty, where there is
/// one, which the engine picks.
pub(in crate::kql) open spec fn any_of_values(
    filled: Seq<Value>,
    present: Seq<Value>,
    ty: Type,
) -> Comes {
    |f: Fate<Value>|
        if filled.len() > 0 {
            f matches Ok(v) && filled.contains(v)
        } else if present.len() > 0 {
            f matches Ok(v) && present.contains(v)
        } else {
            f == Ok::<Value, Stop>(none_of(ty))
        }
}

/// What a box of an aggregate gives: whatever the environment answers for a
/// call of its name.
pub(in crate::kql) open spec fn aggregate_box(q: Asked, name: Text) -> Comes {
    |f: Fate<Value>|
        exists|ask: Ask|
            #![trigger reply(q.env, ask)]
            ask.call.name == name && f == match reply(q.env, ask) {
                Reply::Gives(v) => Ok::<Value, Stop>(v),
                Reply::Fails(OnFailure::Missing) => Ok::<Value, Stop>(Value::Missing),
                Reply::Fails(OnFailure::Drop) => Err::<Value, Stop>(Stop::Row),
                Reply::Fails(OnFailure::Fail) => Err::<Value, Stop>(Stop::Run),
            }
}

/// Whether an aggregate's last argument is a test: `countif(p)`, `sumif(x,
/// p)`, ….
pub(in crate::kql) open spec fn test_place(name: Text, args: nat) -> Option<int> {
    if name == "countif"@ && args == 1 {
        Some(0)
    } else if (name == "sumif"@ || name == "avgif"@ || name == "minif"@ || name == "maxif"@ || name
        == "dcountif"@ || name == "count_distinctif"@ || name == "stdevif"@ || name == "varianceif"@
        || name == "variancepif"@ || name == "anyif"@ || name == "take_anyif"@) && args == 2 {
        Some(1)
    } else if (name == "make_list_if"@ || name == "make_set_if"@) && (args == 2 || args == 3) {
        Some(1)
    } else {
        None
    }
}

/// Which argument says how many values a list or a set holds at most, where one does.
pub(in crate::kql) open spec fn limit_place(name: Text, args: nat) -> Option<int> {
    if (name == "make_list"@ || name == "makelist"@ || name == "make_set"@ || name == "makeset"@)
        && args == 2 {
        Some(1)
    } else if (name == "make_list_if"@ || name == "make_set_if"@) && args == 3 {
        Some(2)
    } else {
        None
    }
}

/// How many values a list or a set holds where no argument says so: "the default and max value
/// is 1048576", and "the deprecated version has a default limit of 128", as measured.
pub(in crate::kql) open spec fn most_values(name: Text) -> Option<int> {
    if name == "make_list"@ || name == "make_set"@ || name == "make_list_if"@ || name
        == "make_set_if"@ {
        Some(1048576)
    } else if name == "makelist"@ || name == "makeset"@ {
        Some(128)
    } else {
        None
    }
}

/// How many values a call of an aggregate holds at most, where it holds any.
#[verifier::opaque]
pub(in crate::kql) open spec fn limit_of(q: Asked, c: Call) -> Option<int> {
    match limit_place(c.name@, c.args@.len()) {
        Some(k) => match c.args@[k] {
            Argument::Of(a) => match constant(member(q, Seq::empty()), a) {
                Some(Value::Int(k)) => Some(k),
                _ => None,
            },
            _ => None,
        },
        None => most_values(c.name@),
    }
}

/// What an aggregate call that gives one value comes to, asked of its group.
pub(in crate::kql) open spec fn aggregate(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 2nat, 1nat,
{
    match (q.group, e.says) {
        (Some(Members { of: rows, .. }), Says::Call(c)) => {
            let name = c.name@;
            let args = c.args@.len();
            let n = rows.len();
            if boxed_aggregate(name) {
                aggregate_box(q, name)
            } else if name == "count"@ && args == 0 {
                just(Value::Int(n as int))
            } else {
                let tested = test_place(name, args);
                let limit = limit_of(q, c);
                let p = if name == "percentile"@ && args == 2 {
                    match c.args@[1] {
                        Argument::Of(a) => constant(member(q, Seq::empty()), a),
                        _ => None,
                    }
                } else {
                    None
                };
                let reads = name != "countif"@;
                |f: Fate<Value>|
                    exists|xs: Seq<Fate<Value>>, ps: Seq<Fate<Truth>>| #[trigger]
                        of_each_row(n, xs, ps) && aggregated_of(
                            q,
                            e,
                            n,
                            reads,
                            tested,
                            limit,
                            p,
                            xs,
                            ps,
                            f,
                        )
            }
        },
        // An aggregate outside `summarize`: Kusto refuses it.
        _ => anything(),
    }
}

/// The same where the engine picks the order of the rows for each aggregate.
pub(in crate::kql) open spec fn in_any_turn(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 2nat, 2nat,
{
    match q.group {
        Some(Members { of: rows, .. }) => |f: Fate<Value>|
            exists|order: Seq<int>| #[trigger]
                is_order(order, rows.len()) && aggregate(
                    Asked {
                        group: Some(Members { of: in_order_of(rows, order), free: false }),
                        ..q
                    },
                    e,
                )(f),
        None => anything(),
    }
}

/// Whether there is an outcome of the value and one of the test for each row.
pub(in crate::kql) open spec fn of_each_row(
    n: nat,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
) -> bool {
    xs.len() == n && ps.len() == n
}

/// Whether `f` is what an aggregate gives of outcomes `xs` of its value and
/// `ps` of its test at each row; the first stop stops it.
#[verifier::opaque]
pub(in crate::kql) open spec fn aggregated_of(
    q: Asked,
    e: Expr,
    n: nat,
    reads: bool,
    tested: Option<int>,
    limit: Option<int>,
    p: Option<Value>,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
    f: Fate<Value>,
) -> bool
    decreases e, 0nat, 2nat, 0nat,
{
    &&& if reads {
        values_at(q, e, 0, xs)
    } else {
        xs == Seq::new(n, |i: int| Ok::<Value, Stop>(Value::Missing))
    }
    &&& match tested {
        Some(k) => tests_at(q, e, k, ps),
        None => ps.len() == n,
    }
    &&& match (stop_of(xs), stop_of(ps)) {
        (Some(stop), _) => f == Err::<Value, Stop>(stop),
        (None, Some(stop)) => f == Err::<Value, Stop>(stop),
        (None, None) => of_outcomes(
            q,
            e,
            n,
            xs,
            if tested is Some {
                Some(ps)
            } else {
                None
            },
            limit,
            p,
        )(f),
    }
}

/// What an aggregate gives of outcomes none of which is a stop.
#[verifier::opaque]
pub(in crate::kql) open spec fn of_outcomes(
    q: Asked,
    e: Expr,
    n: nat,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
) -> Comes
    decreases e, 0nat, 1nat,
{
    let name = match e.says {
        Says::Call(c) => c.name@,
        _ => Seq::empty(),
    };
    one_value(q, name, n, first_type(q, e), xs, ps, limit, p)
}

// ------------------------------------------------------------------ several columns
/// The columns of a table, for `*`.
pub(in crate::kql) open spec fn all_names(t: Tabled) -> Seq<Text> {
    names_of(t.columns)
}

/// What a column of an aggregate that gives several is: a column of the
/// table, or the argument with this number.
pub(in crate::kql) ghost enum Gets {
    Column(Text),
    Arg(int),
}

/// Whether one of the first `n` arguments is this column, by its name.
pub(in crate::kql) open spec fn says_column(c: Call, name: Text, n: int) -> bool {
    exists|i: int|
        0 <= i < n && i < c.args@.len() && column_argument(#[trigger] c.args@[i]) == Some(name)
}

/// The column that an argument is, also under another name: `c`, `y=c`. A
/// conversion to the type the column has, `tolong(c)` of a `long`, is that
/// column too, as measured; this does not say it, and no theorem reaches it.
pub(in crate::kql) open spec fn column_argument(a: Argument) -> Option<Text> {
    match a {
        Argument::Of(e) => match e.says {
            Says::Name(n) => Some(n.text@),
            _ => None,
        },
        Argument::Named(_, Some(e), _) => match e.says {
            Says::Name(n) => Some(n.text@),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a key of a `summarize` is this column, under any name: `*` leaves
/// it out (`by b`, `by z=s`), and not one that a key only reads (`by
/// strcat(s, "1")`), as measured.
pub(in crate::kql) open spec fn is_key(keys: Seq<Item>, name: Text) -> bool {
    exists|j: int| 0 <= j < keys.len() && key_column(#[trigger] keys[j]) == Some(name)
}

/// The column that a key is.
pub(in crate::kql) open spec fn key_column(it: Item) -> Option<Text> {
    match super::item_expr(it) {
        Some(e) => match e.says {
            Says::Name(n) => Some(n.text@),
            _ => None,
        },
        None => None,
    }
}

/// Whether one of the first `n` arguments is `*`.
pub(in crate::kql) open spec fn has_star(c: Call, n: int) -> bool {
    exists|i: int| 0 <= i < n && i < c.args@.len() && arg_star(#[trigger] c.args@[i])
}

/// Whether the name of a column is one of the engine's own, as the `$table` of `search`: `*`
/// leaves such a column out, as measured.
pub(in crate::kql) open spec fn is_internal(name: Text) -> bool {
    name.len() > 0 && name[0] == '$'
}

/// Whether the argument with number `n - 1` is a column that gives nothing beside a `*`, as
/// measured: a key, or one that is given already. What a row is picked by is always given.
pub(in crate::kql) open spec fn is_given(
    t: Tabled,
    keys: Seq<Item>,
    c: Call,
    x: Text,
    n: nat,
) -> bool {
    &&& has_star(c, c.args@.len() as int)
    &&& !(n == 1 && picks_a_row(c.name@))
    &&& has_column(t.columns, x)
    &&& is_key(keys, x) || says_column(c, x, n - 1) || (has_star(c, n - 1) && !is_internal(x))
}

/// What the first `n` arguments of `arg_max(e, a, b)` or `take_any(a, b)`
/// give, in turn: each its own column, and `*` every column of the table that
/// is no key and that no argument before it is. Beside a `*` each column is given once.
pub(in crate::kql) open spec fn gets_of(t: Tabled, keys: Seq<Item>, c: Call, n: nat) -> Seq<Gets>
    decreases n,
{
    if 0 < n <= c.args@.len() {
        let done = gets_of(t, keys, c, (n - 1) as nat);
        let a = c.args@[n - 1];
        if arg_star(a) {
            done + all_names(t).filter(
                |x: Text|
                    !is_key(keys, x) && !says_column(c, x, n - 1) && !has_star(c, n - 1)
                        && !is_internal(x),
            ).map_values(|x: Text| Gets::Column(x))
        } else {
            match column_argument(a) {
                Some(x) => if is_given(t, keys, c, x, n) {
                    done
                } else {
                    done.push(Gets::Arg(n - 1))
                },
                None => done.push(Gets::Arg(n - 1)),
            }
        }
    } else {
        Seq::empty()
    }
}

/// Whether an aggregate gives the row of the greatest or the least value.
pub(in crate::kql) open spec fn picks_a_row(name: Text) -> bool {
    name == "arg_max"@ || name == "arg_min"@ || name == "argmax"@ || name == "argmin"@
}

/// The name of an aggregate's first argument, or nothing.
pub(in crate::kql) open spec fn first_name(t: Tabled, c: Call) -> Text {
    match argument_name(t.columns, c, 0) {
        Some(x) => x,
        None => Seq::empty(),
    }
}

/// A character of a number in the name of its column: what no name has is `_`.
pub(in crate::kql) open spec fn in_a_name(c: char) -> char {
    if 'a' <= c <= 'z' || 'A' <= c <= 'Z' || '0' <= c <= '9' {
        c
    } else {
        '_'
    }
}

/// The digits of a percentile in the name of its column, as measured: `50` of `50` and of
/// `0x32`, `90_5` of `90.5`, `2e_1` of `2e-1`, `5` of `real(5)`. One that is no `long` and no
/// `real` has its argument's number: `arg_1` of `int(50)`, `decimal(50)` and `40+10`.
pub(in crate::kql) open spec fn percent_name(c: Call, i: int) -> Text {
    if 0 <= i < c.args@.len() {
        match c.args@[i] {
            Argument::Of(a) => percent_text(a, i),
            _ => "arg_"@ + number_text(i as nat),
        }
    } else {
        Seq::empty()
    }
}

/// The same of the argument. One that a `let` names is what that one says.
pub(in crate::kql) open spec fn percent_text(a: Expr, i: int) -> Text {
    let says = match a.says {
        Says::Name(n) => match n.stands {
            Stands::Let(l) => match l.of {
                Of::Value(v) => v.says,
                _ => a.says,
            },
            _ => a.says,
        },
        _ => a.says,
    };
    match says {
        Says::Literal(l) => match l.value {
            Some((Constant::Int(n), Type::Long)) => if n >= 0 {
                number_text(n as nat)
            } else {
                "arg_"@ + number_text(i as nat)
            },
            Some((Constant::Real(_), _)) => if l.key@.len() > 0 {
                l.key@.map_values(|c: char| in_a_name(c))
            } else {
                "arg_"@ + number_text(i as nat)
            },
            _ => "arg_"@ + number_text(i as nat),
        },
        _ => "arg_"@ + number_text(i as nat),
    }
}

/// The names of the columns an aggregate gives, before they are numbered
/// apart, as measured: `arg_max(e, a)` gives `e` and `a`, one that no name is
/// made of `max_` and `max_e_arg1` by its place; `take_any(a, b)` `a` and `b`
/// or `any_arg0`, `any(a, b)` `any_a` and `any_b`; `percentiles(x, 50, 90)`
/// `percentile_x_50` and `percentile_x_90`; `argmax(e, a)` `max_e` and `max_e_a`.
pub(in crate::kql) open spec fn agg_names(t: Tabled, keys: Seq<Item>, c: Call) -> Seq<Text> {
    let name = c.name@;
    if name == "percentiles"@ {
        Seq::new(
            (c.args@.len() - 1) as nat,
            |i: int| "percentile_"@ + shown(first_name(t, c)) + "_"@ + percent_name(c, i + 1),
        )
    } else {
        let gets = gets_of(t, keys, c, c.args@.len());
        Seq::new(gets.len(), |m: int| gets_name(t, c, gets[m], m))
    }
}

/// The name of the column at this place of an aggregate that gives several.
pub(in crate::kql) open spec fn gets_name(t: Tabled, c: Call, get: Gets, m: int) -> Text {
    let name = c.name@;
    let own = match get {
        Gets::Column(x) => Some(x),
        Gets::Arg(i) => argument_name(t.columns, c, i),
    };
    let most = if name == "arg_max"@ || name == "argmax"@ {
        "max_"@
    } else {
        "min_"@
    };
    let older = name == "argmax"@ || name == "argmin"@;
    if picks_a_row(name) {
        match own {
            Some(x) => if !older {
                x
            } else if m == 0 {
                most + shown(x)
            } else {
                most + shown(first_name(t, c)) + "_"@ + shown(x)
            },
            None => if m == 0 {
                most
            } else {
                most + shown(first_name(t, c)) + "_arg"@ + number_text(m as nat)
            },
        }
    } else {
        match own {
            Some(x) => if name == "any"@ {
                "any_"@ + shown(x)
            } else {
                x
            },
            None => "any_arg"@ + number_text(m as nat),
        }
    }
}

/// Whether `v` is what an aggregate that picks this row gives at a place: the
/// row's column, or what the argument comes to at the row.
pub(in crate::kql) open spec fn gets_value(
    q: Asked,
    t: Tabled,
    e: Expr,
    row: Record,
    get: Gets,
    v: Fate<Value>,
) -> bool
    decreases e, 0nat, 0nat,
{
    match get {
        Gets::Column(x) => v == Ok::<Value, Stop>(super::cell(t, row, x)),
        Gets::Arg(i) => match e.says {
            Says::Call(c) => 0 <= i < c.args@.len() && match c.args@[i] {
                Argument::Of(a) => value(member(q, row), a)(v),
                Argument::Named(_, Some(a), _) => value(member(q, row), a)(v),
                _ => false,
            },
            _ => false,
        },
    }
}

/// Whether `ys` are what an aggregate that picks this row gives, and `f` those
/// values or their first stop.
pub(in crate::kql) open spec fn picked_row(
    q: Asked,
    t: Tabled,
    e: Expr,
    row: Record,
    gets: Seq<Gets>,
    ys: Seq<Fate<Value>>,
    f: Fate<Seq<Value>>,
) -> bool
    decreases e, 0nat, 1nat,
{
    &&& ys.len() == gets.len()
    &&& forall|m: int| 0 <= m < gets.len() ==> gets_value(q, t, e, row, gets[m], #[trigger] ys[m])
    &&& f == match stop_of(ys) {
        Some(stop) => Err::<Seq<Value>, Stop>(stop),
        None => Ok::<Seq<Value>, Stop>(ys.map_values(|y: Fate<Value>| y->Ok_0)),
    }
}

/// What an aggregate that picks a row gives of no row: `""` for a `string`,
/// else null.
pub(in crate::kql) open spec fn none_picked(q: Asked, t: Tabled, e: Expr, gets: Seq<Gets>) -> Seq<
    Value,
> {
    gets.map_values(
        |get: Gets|
            none_of(
                match get {
                    Gets::Column(x) => match found(t.columns, x) {
                        Some(ty) => ty,
                        None => Type::Unknown,
                    },
                    Gets::Arg(i) => match e.says {
                        Says::Call(c) => if 0 <= i < c.args@.len() {
                            match c.args@[i] {
                                Argument::Of(a) => type_of(member(q, Seq::empty()), a),
                                Argument::Named(_, Some(a), _) => type_of(
                                    member(q, Seq::empty()),
                                    a,
                                ),
                                _ => Type::Unknown,
                            }
                        } else {
                            Type::Unknown
                        },
                        _ => Type::Unknown,
                    },
                },
            ),
    )
}

/// Whether a value is greater than another, or less.
pub(in crate::kql) open spec fn better(a: Value, b: Value, greatest: bool) -> bool {
    if greatest {
        keys(key(a), key(b)) is After
    } else {
        keys(key(a), key(b)) is Before
    }
}

/// Whether a place is that of a row of some, beside what an aggregate gives at it.
pub(in crate::kql) open spec fn at_a_row(rows: Seq<Record>, i: int, ys: Seq<Fate<Value>>) -> bool {
    0 <= i < rows.len()
}

/// Whether `f` is what an aggregate of several columns gives of a group:
/// `arg_max(e, …)` the row with the greatest `e` (ties the engine picks; rows
/// whose `e` is null count only where each is), `take_any(a, b)` one row's, `percentiles`
/// one value for each.
pub(in crate::kql) open spec fn several_of(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    e: Expr,
    xs: Seq<Fate<Value>>,
    f: Fate<Seq<Value>>,
) -> bool
    decreases e, 0nat, 2nat,
{
    match (q.group, e.says) {
        (Some(Members { of: rows, .. }), Says::Call(c)) => {
            let name = c.name@;
            let gets = gets_of(t, keys, c, c.args@.len());
            if name == "percentiles"@ {
                values_at(q, e, 0, xs) && match stop_of(xs) {
                    Some(stop) => f == Err::<Seq<Value>, Stop>(stop),
                    None => {
                        let values = present_at(xs, kept_rows(rows.len(), None));
                        f matches Ok(got) && got.len() == c.args@.len() - 1 && forall|i: int|
                            0 <= i < got.len() ==> match c.args@[i + 1] {
                                Argument::Of(a) => match constant(member(q, Seq::empty()), a) {
                                    Some(p) => if values.len() == 0 {
                                        got[i] == Value::Missing
                                    } else {
                                        estimated(
                                            q,
                                            percentile(in_order(values), p, Method::Nearest),
                                        )(Ok(#[trigger] got[i]))
                                    },
                                    // "A constant that specifies the percentile".
                                    None => true,
                                },
                                _ => true,
                            }
                    },
                }
            } else if picks_a_row(name) {
                values_at(q, e, 0, xs) && match stop_of(xs) {
                    Some(stop) => f == Err::<Seq<Value>, Stop>(stop),
                    None => {
                        let greatest = name == "arg_max"@ || name == "argmax"@;
                        let counted = Seq::new(rows.len(), |i: int| i).filter(
                            |i: int| !(xs[i]->Ok_0 is Missing),
                        );
                        if rows.len() == 0 {
                            f == Ok::<Seq<Value>, Stop>(none_picked(q, t, e, gets))
                        } else if counted.len() == 0 {
                            // As measured: a row without one is taken where each is without.
                            exists|i: int, ys: Seq<Fate<Value>>| #[trigger]
                                at_a_row(rows, i, ys) && picked_row(q, t, e, rows[i], gets, ys, f)
                                    && ys.len() > 0 && ys[0] == xs[i]
                        } else {
                            exists|i: int, ys: Seq<Fate<Value>>| #[trigger]
                                at_a_row(rows, i, ys) && counted.contains(i) && (forall|j: int|
                                 #[trigger]
                                    counted.contains(j) ==> !better(
                                        xs[j]->Ok_0,
                                        xs[i]->Ok_0,
                                        greatest,
                                    )) && picked_row(q, t, e, rows[i], gets, ys, f) && ys.len() > 0
                                    && ys[0] == xs[i]
                        }
                    },
                }
            } else {
                // `take_any(a, b)`, `take_any(*)`: one row's values, which the
                // engine picks.
                xs.len() == 0 && (rows.len() == 0 ==> f == Ok::<Seq<Value>, Stop>(
                    none_picked(q, t, e, gets),
                )) && (rows.len() > 0 ==> exists|i: int, ys: Seq<Fate<Value>>| #[trigger]
                    at_a_row(rows, i, ys) && picked_row(q, t, e, rows[i], gets, ys, f))
            }
        },
        _ => false,
    }
}

/// Whether an aggregate call gives several columns here.
pub(in crate::kql) open spec fn gives_several(e: Expr) -> bool {
    match e.says {
        Says::Call(c) => (c.name@ == "arg_max"@ || c.name@ == "arg_min"@ || c.name@ == "argmax"@
            || c.name@ == "argmin"@ || c.name@ == "percentiles"@) || ((c.name@ == "take_any"@
            || c.name@ == "any"@) && (c.args@.len() != 1 || exists|i: int|
            0 <= i < c.args@.len() && arg_star(#[trigger] c.args@[i]))),
        _ => false,
    }
}

// ------------------------------------------------------------------ summarize
/// The keys of a `summarize`.
pub(in crate::kql) open spec fn keys_of(s: Stage) -> Seq<Item> {
    match s.is {
        Does::Summarize(_, keys) => keys@,
        _ => Seq::empty(),
    }
}

/// Its aggregates.
pub(in crate::kql) open spec fn aggregates_of(s: Stage) -> Seq<Item> {
    match s.is {
        Does::Summarize(aggs, _) => aggs@,
        _ => Seq::empty(),
    }
}

/// What an aggregate that gives one value writes before the name of its first
/// argument, by the vendor's table of result names, as measured: `make_set(n)`
/// is `set_n`, `tdigest_merge(x)` `merge_tdigests_x`.
pub(in crate::kql) open spec fn result_prefix(name: Text) -> Text {
    if name == "make_set"@ || name == "makeset"@ || name == "make_set_if"@ {
        "set_"@
    } else if name == "make_list"@ || name == "makelist"@ || name == "make_list_if"@ || name
        == "make_list_with_nulls"@ {
        "list_"@
    } else if name == "make_bag"@ || name == "make_bag_if"@ {
        "bag_"@
    } else if name == "make_dictionary"@ {
        "dictionary_"@
    } else if name == "buildschema"@ {
        "schema_"@
    } else if name == "tdigest_merge"@ || name == "merge_tdigest"@ {
        "merge_tdigests_"@
    } else if name == "percentiles_array"@ {
        "percentiles_"@
    } else {
        name + "_"@
    }
}

/// The name of an aggregate that gives one value: `count_`, `sum_n`,
/// `set_n` of `make_set(n)`, `sum_` of an argument that nothing names;
/// `take_any(s)` and `binary_all_and(n)` have their argument's own name.
pub(in crate::kql) open spec fn one_name(t: Tabled, c: Call) -> Text {
    let name = c.name@;
    let of = first_name(t, c);
    let named = argument_name(t.columns, c, 0) is Some;
    if name == "take_any"@ {
        if named {
            of
        } else {
            "any_arg0"@
        }
    } else if name == "take_anyif"@ {
        if named {
            of
        } else {
            "anyif_arg0"@
        }
    } else if (name == "binary_all_and"@ || name == "binary_all_or"@ || name == "binary_all_xor"@)
        && named {
        of
    } else if name == "percentile"@ && c.args@.len() == 2 {
        "percentile_"@ + shown(of) + "_"@ + percent_name(c, 1)
    } else if (name == "covariance"@ || name == "covariancep"@ || name == "covarianceif"@ || name
        == "covariancepif"@) && c.args@.len() > 1 {
        name + "_"@ + shown(of) + "_"@ + match argument_name(t.columns, c, 1) {
            Some(x) => shown(x),
            None => Seq::empty(),
        }
    } else {
        result_prefix(name) + shown(of)
    }
}

/// Whether an aggregate item is no call of an aggregate and has no name: it is
/// the next `ColumnN` (`sum(i)+1`).
pub(in crate::kql) open spec fn is_nameless_aggregate(it: Item) -> bool {
    match it.gives {
        Gives::Unnamed(e) => match e.says {
            Says::Call(c) => !is_aggregate(c.name@),
            _ => true,
        },
        _ => false,
    }
}

/// The number of the last `ColumnN` among the first `n` aggregates, of `start`
/// among the keys: each takes the next that no column of the input has.
pub(in crate::kql) open spec fn aggregate_number(
    t: Tabled,
    aggs: Seq<Item>,
    start: nat,
    n: nat,
) -> nat
    decreases n,
{
    if 0 < n <= aggs.len() {
        let before = aggregate_number(t, aggs, start, (n - 1) as nat);
        if is_nameless_aggregate(aggs[n - 1]) {
            free_number(t.columns, before + 1, t.columns.len() + 1)
        } else {
            before
        }
    } else {
        start
    }
}

/// The names the first `n` aggregates give, before they are numbered apart.
pub(in crate::kql) open spec fn aggregate_names(
    t: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    n: nat,
) -> Seq<Seq<Text>>
    decreases n,
{
    if 0 < n <= aggs.len() {
        let done = aggregate_names(t, keys, aggs, (n - 1) as nat);
        let start = last_number(t.columns, t.columns, keys, 0, keys.len());
        done.push(
            match aggs[n - 1].gives {
                Gives::Named(name, Some(e)) => if gives_several(e) {
                    match e.says {
                        Says::Call(c) => seq![name@] + agg_names(t, keys, c).drop_first(),
                        _ => seq![name@],
                    }
                } else {
                    seq![name@]
                },
                Gives::Unnamed(e) => match e.says {
                    Says::Call(c) => if gives_several(e) {
                        agg_names(t, keys, c)
                    } else if is_aggregate(c.name@) {
                        seq![one_name(t, c)]
                    } else {
                        seq![column_n(aggregate_number(t, aggs, start, n))]
                    },
                    _ => seq![column_n(aggregate_number(t, aggs, start, n))],
                },
                // `(x, y) = arg_max(i, *)`: the first columns by these names.
                Gives::Several(names, of) => {
                    let said = names@.map_values(|x: String| x@);
                    match of {
                        Some(e) => match e.says {
                            Says::Call(c) => if gives_several(e) && said.len() <= agg_names(
                                t,
                                keys,
                                c,
                            ).len() {
                                said + agg_names(t, keys, c).skip(said.len() as int)
                            } else {
                                said
                            },
                            _ => said,
                        },
                        None => said,
                    }
                },
                Gives::Named(name, None) => seq![name@],
            },
        )
    } else {
        Seq::empty()
    }
}

/// Whether `ks` are outcomes of the keys at each row.
pub(in crate::kql) open spec fn keys_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    ks: Seq<Seq<Fate<Value>>>,
) -> bool
    decreases s, 0nat, 0nat,
{
    match s.is {
        Does::Summarize(_, keys) => {
            &&& ks.len() == rows.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] ks[i]).len() == keys@.len() && forall|j: int|
                    0 <= j < keys@.len() ==> match keys@[j].gives {
                        Gives::Named(_, Some(e)) => value(on_row(q, t, rows[i]), e)(
                            #[trigger] ks[i][j],
                        ),
                        Gives::Unnamed(e) => value(on_row(q, t, rows[i]), e)(#[trigger] ks[i][j]),
                        _ => false,
                    }
        },
        _ => false,
    }
}

/// Whether two rows' keys are one: "keys keep a null as a value of its own".
pub(in crate::kql) open spec fn same_keys(a: Seq<Fate<Value>>, b: Seq<Fate<Value>>) -> bool {
    a.len() == b.len() && forall|j: int|
        #![trigger a[j]]
        #![trigger b[j]]
        0 <= j < a.len() ==> key(a[j]->Ok_0) == key(b[j]->Ok_0)
}

/// Whether some group has this row.
pub(in crate::kql) open spec fn in_a_group(groups: Seq<Seq<int>>, i: int) -> bool {
    exists|g: int, k: int|
        0 <= g < groups.len() && 0 <= k < groups[g].len() && #[trigger] groups[g][k] == i
}

/// Whether `groups` are the rows of each different key, each group in the
/// rows' order; of no key, all rows are one group, also of no rows.
pub(in crate::kql) open spec fn is_grouping(
    ks: Seq<Seq<Fate<Value>>>,
    keyed: bool,
    groups: Seq<Seq<int>>,
) -> bool {
    let n = ks.len();
    if !keyed {
        groups == seq![Seq::new(n, |i: int| i)]
    } else {
        &&& forall|g: int| 0 <= g < groups.len() ==> (#[trigger] groups[g]).len() > 0
        &&& forall|g: int, k: int|
            0 <= g < groups.len() && 0 <= k < groups[g].len() ==> 0 <= #[trigger] groups[g][k] < n
        &&& forall|g: int, k: int, m: int|
            0 <= g < groups.len() && 0 <= k < m < groups[g].len() ==> #[trigger] groups[g][k]
                < #[trigger] groups[g][m] && same_keys(ks[groups[g][k]], ks[groups[g][m]])
        &&& forall|g: int, h: int|
            0 <= g < h < groups.len() ==> !same_keys(
                ks[(#[trigger] groups[g])[0]],
                ks[(#[trigger] groups[h])[0]],
            )
        &&& forall|i: int| 0 <= i < n ==> #[trigger] in_a_group(groups, i)
    }
}

/// What a group is asked of.
pub(in crate::kql) open spec fn of_group(q: Asked, t: Tabled, rows: Seq<Record>) -> Asked {
    Asked { group: Some(Members { of: rows, free: false }), ..on_row(q, t, Seq::empty()) }
}

/// What an expression around aggregates is asked of, at some row.
pub(in crate::kql) open spec fn of_members(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    r: Record,
) -> Asked {
    Asked { group: Some(Members { of: rows, free: !t.sorted }), ..on_row(q, t, r) }
}

/// The one column of an aggregate: an outcome of its value.
pub(in crate::kql) open spec fn one_of(may: Comes, vs: Fate<Seq<Value>>) -> bool {
    exists|v: Fate<Value>| #[trigger]
        may(v) && vs == match v {
            Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
        }
}

/// What an aggregate of one value may give a group. "If the input to the `summarize` operator
/// isn't sorted, the order of elements in the resulting array is undefined": each aggregate
/// reads the rows in an order that the engine picks then, else as they come. Nothing says that two
/// lists of one `summarize` have the same order, so two that differ are allowed.
pub(in crate::kql) open spec fn in_some_order(
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    e: Expr,
) -> Comes
    decreases e, 3nat, 0nat,
{
    |f: Fate<Value>|
        exists|order: Seq<int>| #[trigger]
            is_order(order, rows.len()) && (!t.sorted || order == places(rows.len())) && value(
                of_group(q, t, in_order_of(rows, order)),
                e,
            )(f)
}

/// What an expression around aggregates may give a group: each aggregate in it reads the rows
/// in an order as in [`in_some_order`], and the rest of it is asked at some row. Kusto refuses
/// a name outside an aggregate, a key's too, so the row says nothing.
pub(in crate::kql) open spec fn around(q: Asked, t: Tabled, rows: Seq<Record>, e: Expr) -> Comes
    decreases e, 3nat, 0nat,
{
    |f: Fate<Value>| exists|r: Record| value(#[trigger] of_members(q, t, rows, r), e)(f)
}

/// Whether `vs` are what the aggregate with this number gives a group: the
/// values of the columns it gives.
pub(in crate::kql) open spec fn aggregate_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    k: int,
    xs: Seq<Fate<Value>>,
    vs: Fate<Seq<Value>>,
) -> bool
    decreases s, 1nat, 0nat,
{
    match s.is {
        Does::Summarize(aggs, _) => 0 <= k < aggs@.len() && match aggs@[k].gives {
            Gives::Named(_, Some(e)) => if gives_several(e) {
                several_of(of_group(q, t, rows), t, keys_of(s), e, xs, vs)
            } else if is_bare(e) {
                one_of(in_some_order(q, t, rows, e), vs)
            } else {
                one_of(around(q, t, rows, e), vs)
            },
            Gives::Unnamed(e) => if gives_several(e) {
                several_of(of_group(q, t, rows), t, keys_of(s), e, xs, vs)
            } else if is_bare(e) {
                one_of(in_some_order(q, t, rows, e), vs)
            } else {
                one_of(around(q, t, rows, e), vs)
            },
            Gives::Several(_, Some(e)) => several_of(
                of_group(q, t, rows),
                t,
                keys_of(s),
                e,
                xs,
                vs,
            ),
            _ => false,
        },
        _ => false,
    }
}

/// A row of a `summarize`: its keys, then its aggregates' columns.
pub(in crate::kql) open spec fn summary_row(names: Seq<Text>, values: Seq<Value>, n: nat) -> Record
    decreases n,
{
    if 0 < n <= names.len() && n <= values.len() {
        set_value(
            Map::empty(),
            summary_row(names, values, (n - 1) as nat),
            names[n - 1],
            values[n - 1],
        )
    } else {
        Seq::empty()
    }
}

/// The rows of a table with these numbers.
pub(in crate::kql) open spec fn rows_at(rows: Seq<Record>, members: Seq<int>) -> Seq<Record> {
    members.map_values(|i: int| rows[i])
}

/// The row of each group: its keys, which its first row has, then what its aggregates give.
pub(in crate::kql) open spec fn rows_of(
    names: Seq<Text>,
    width: nat,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
) -> Seq<Record> {
    Seq::new(
        groups.len(),
        |g: int|
            summary_row(
                names,
                (if groups[g].len() > 0 {
                    ks[groups[g][0]].map_values(|v: Fate<Value>| v->Ok_0)
                } else {
                    Seq::new(width, |j: int| Value::Missing)
                }) + vs[g].map_values(|v: Fate<Seq<Value>>| v->Ok_0).flatten(),
                names.len(),
            ),
    )
}

/// Whether some aggregate gives the row that it picks: `arg_max`, `arg_min` and `take_any` of
/// several columns. Of such a row an absent text reads as "".
pub(in crate::kql) open spec fn gives_the_row(aggs: Seq<Item>) -> bool {
    exists|k: int| 0 <= k < aggs.len() && gives_a_row(#[trigger] aggs[k])
}

/// The same of one.
pub(in crate::kql) open spec fn gives_a_row(it: Item) -> bool {
    match super::item_expr(it) {
        Some(e) => match e.says {
            Says::Call(c) => gives_several(e) && c.name@ != "percentiles"@,
            _ => false,
        },
        None => false,
    }
}

/// The columns by which the rows of a `summarize` are read.
pub(in crate::kql) open spec fn shown_as(q: Asked, t: Tabled, s: Stage) -> Tabled
    decreases s, 1nat, 2nat,
{
    Tabled { columns: summary_columns(q, t, s), open: false, stored: Map::empty(), ..t }
}

/// Whether rows show in each column what others do. A row that `*` takes whole is the row that
/// the table had: a column that is null there may be absent, as it is in every row of a table, and
/// what the table does not declare may be there, which no query can name.
pub(in crate::kql) open spec fn shown_alike(
    u: Tabled,
    out: Seq<Record>,
    made: Seq<Record>,
) -> bool {
    &&& out.len() == made.len()
    &&& forall|g: int| 0 <= g < out.len() ==> shows_alike(u, #[trigger] out[g], made[g])
}

/// The same of one row.
pub(in crate::kql) open spec fn shows_alike(u: Tabled, a: Record, b: Record) -> bool {
    &&& opentide_semantics::value::in_order(a)
    &&& forall|c: int|
        0 <= c < u.columns.len() ==> super::cell(u, a, (#[trigger] u.columns[c]).0) == super::cell(
            u,
            b,
            u.columns[c].0,
        )
}

/// Whether `f` is what a `summarize` gives of these rows: one row of each
/// group, with what each aggregate gives it.
pub(in crate::kql) open spec fn summary_of(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    names: Seq<Text>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
    f: Fate<Seq<Record>>,
) -> bool
    decreases s, 2nat, 0nat,
{
    let keys = keys_of(s);
    let aggs = aggregates_of(s);
    &&& keys_at(q, t, s, rows, ks)
    &&& match stop_of(ks.flatten()) {
        Some(stop) => f == Err::<Seq<Record>, Stop>(stop),
        None => {
            &&& is_grouping(ks, keys.len() > 0, groups)
            &&& vs.len() == groups.len()
            &&& xs.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> (#[trigger] vs[g]).len() == aggs.len() && xs[g].len()
                    == aggs.len() && forall|k: int|
                    0 <= k < aggs.len() ==> aggregate_at(
                        q,
                        t,
                        s,
                        rows_at(rows, groups[g]),
                        k,
                        xs[g][k],
                        #[trigger] vs[g][k],
                    )
            &&& match stop_of(vs.flatten()) {
                Some(stop) => f == Err::<Seq<Record>, Stop>(stop),
                None => {
                    let made = rows_of(names, keys.len(), ks, groups, vs);
                    if gives_the_row(aggs) {
                        f matches Ok(out) && shown_alike(shown_as(q, t, s), out, made)
                    } else {
                        f == Ok::<Seq<Record>, Stop>(made)
                    }
                },
            }
        },
    }
}

/// The types of the first `n` keys.
pub(in crate::kql) open spec fn key_types(q: Asked, t: Tabled, s: Stage, n: nat) -> Seq<Type>
    decreases s, 0nat, n,
{
    match s.is {
        Does::Summarize(_, keys) => if 0 < n <= keys@.len() {
            key_types(q, t, s, (n - 1) as nat).push(
                match keys@[n - 1].gives {
                    Gives::Named(_, Some(e)) => type_of(on_row(q, t, Seq::empty()), e),
                    Gives::Unnamed(e) => type_of(on_row(q, t, Seq::empty()), e),
                    _ => Type::Unknown,
                },
            )
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The type of an aggregate that gives one value, where its page says one.
/// `ty` is that of its first argument: "`sum` … of `int`" is a `long`, the least and the greatest
/// of a type are of that type.
#[verifier::opaque]
pub(in crate::kql) open spec fn aggregate_type(name: Text, ty: Type) -> Type {
    if name == "count"@ || name == "countif"@ || name == "dcount"@ || name == "dcountif"@ || name
        == "count_distinct"@ || name == "count_distinctif"@ {
        Type::Long
    } else if name == "avg"@ || name == "avgif"@ {
        // The mean of times is a time, as measured.
        if ty == Type::Time || ty == Type::Span {
            ty
        } else {
            Type::Real
        }
    } else if name == "anyif"@ || name == "take_anyif"@ || name == "any"@ || name == "take_any"@ {
        ty
    } else if name == "stdev"@ || name == "stdevif"@ || name == "stdevp"@ || name == "variance"@
        || name == "varianceif"@ || name == "variancep"@ || name == "variancepif"@ {
        Type::Real
    } else if name == "make_list"@ || name == "makelist"@ || name == "make_list_if"@ || name
        == "make_set"@ || name == "makeset"@ || name == "make_set_if"@ {
        Type::Dyn
    } else if name == "sum"@ || name == "sumif"@ || name == "percentile"@ {
        // Of an `int` a `long`, as measured.
        if ty == Type::Int {
            Type::Long
        } else {
            ty
        }
    } else if name == "min"@ || name == "minif"@ || name == "max"@ || name == "maxif"@ {
        ty
    } else {
        Type::Unknown
    }
}

/// The types of the columns of an aggregate that gives a row's: of a column
/// that it takes, its own.
pub(in crate::kql) open spec fn several_types(t: Tabled, keys: Seq<Item>, c: Call) -> Seq<Type> {
    gets_of(t, keys, c, c.args@.len()).map_values(
        |get: Gets|
            {
                let of = match get {
                    Gets::Column(x) => Some(x),
                    Gets::Arg(i) => column_argument(c.args@[i]),
                };
                match of {
                    Some(x) => match found(t.columns, x) {
                        Some(ty) => ty,
                        None => Type::Unknown,
                    },
                    None => Type::Unknown,
                }
            },
    )
}

/// The types of the columns of the first `n` aggregates: of a column an
/// aggregate takes, its own.
#[verifier::opaque]
pub(in crate::kql) open spec fn aggregate_types(q: Asked, t: Tabled, s: Stage, n: nat) -> Seq<Type>
    decreases s, 0nat, n,
{
    match s.is {
        Does::Summarize(aggs, keys) => if 0 < n <= aggs@.len() {
            let done = aggregate_types(q, t, s, (n - 1) as nat);
            done + match aggs@[n - 1].gives {
                Gives::Named(_, Some(e)) => types_given(q, t, keys@, e),
                Gives::Unnamed(e) => types_given(q, t, keys@, e),
                Gives::Several(_, Some(e)) => types_given(q, t, keys@, e),
                _ => seq![Type::Unknown],
            }
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The types of the columns of one aggregate.
#[verifier::opaque]
pub(in crate::kql) open spec fn types_given(q: Asked, t: Tabled, keys: Seq<Item>, e: Expr) -> Seq<
    Type,
>
    decreases e, 3nat, 0nat,
{
    match e.says {
        Says::Call(c) => if c.name@ == "percentiles"@ {
            // Each column has the type of one `percentile(x, p)`, as measured.
            Seq::new(
                (c.args@.len() - 1) as nat,
                |i: int| aggregate_type("percentile"@, first_type(of_group(q, t, Seq::empty()), e)),
            )
        } else if gives_several(e) {
            several_types(t, keys, c)
        } else if is_bare(e) {
            seq![aggregate_type(c.name@, first_type(of_group(q, t, Seq::empty()), e))]
        } else {
            seq![type_of(of_group(q, t, Seq::empty()), e)]
        },
        _ => seq![type_of(of_group(q, t, Seq::empty()), e)],
    }
}

/// The names of the columns of a `summarize`: its keys', then its
/// aggregates', numbered apart. Its `ColumnN` count the columns of its input
/// (`extend Column1=1 | summarize count() by i+1` is `Column2`), as measured:
/// the vendor's published grammar says otherwise.
pub(in crate::kql) open spec fn summary_names(before: Tabled, s: Stage) -> Seq<Text> {
    let keys = keys_of(s);
    let aggs = aggregates_of(s);
    let names = first_names(before.columns, before.columns, keys, keys.len()) + aggregate_names(
        before,
        keys,
        aggs,
        aggs.len(),
    ).flatten();
    apart(names, names.len())
}

/// Whether no key of a `summarize` is `(a, b) = …`.
pub(in crate::kql) open spec fn keyed_plainly(s: Stage) -> bool {
    forall|j: int| 0 <= j < keys_of(s).len() ==> !((#[trigger] keys_of(s)[j]).gives is Several)
}

/// Names with their types, in turn.
pub(in crate::kql) open spec fn with_types(names: Seq<Text>, types: Seq<Type>) -> Seq<
    (Text, Type),
> {
    Seq::new(
        names.len(),
        |i: int|
            (
                names[i],
                if i < types.len() {
                    types[i]
                } else {
                    Type::Unknown
                },
            ),
    )
}

/// The columns of a `summarize`, with their types.
pub(in crate::kql) open spec fn summary_columns(q: Asked, before: Tabled, s: Stage) -> Seq<
    (Text, Type),
>
    decreases s, 1nat, 1nat,
{
    let names = summary_names(before, s);
    let types = key_types(q, before, s, keys_of(s).len()) + aggregate_types(
        q,
        before,
        s,
        aggregates_of(s).len(),
    );
    with_types(names, types)
}

/// Whether there are keys for each row, and aggregates for each group.
pub(in crate::kql) open spec fn of_as_many(
    rows: Seq<Record>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
) -> bool {
    ks.len() == rows.len() && xs.len() == groups.len() && vs.len() == groups.len()
}

/// What a `summarize` may give of rows, under these names.
pub(in crate::kql) open spec fn summaries(
    q: Asked,
    before: Tabled,
    s: Stage,
    names: Seq<Text>,
) -> spec_fn(Seq<Record>) -> super::rows::Rows
    decreases s, 2nat, 1nat,
{
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            exists|
                ks: Seq<Seq<Fate<Value>>>,
                groups: Seq<Seq<int>>,
                xs: Seq<Seq<Seq<Fate<Value>>>>,
                vs: Seq<Seq<Fate<Seq<Value>>>>,
            | #[trigger]
                of_as_many(rows, ks, groups, xs, vs) && summary_of(
                    q,
                    before,
                    s,
                    rows,
                    names,
                    ks,
                    groups,
                    xs,
                    vs,
                    f,
                )
}

/// "`summarize`": a row of each group of rows of one key, in every order;
/// without keys one row, also of no rows.
pub(in crate::kql) open spec fn summarized(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 3nat, 0nat,
{
    match s.is {
        Does::Summarize(aggs, keys) => {
            let names = summary_names(before, s);
            if !keyed_plainly(s) {
                // Kusto refuses `(a, b) = …` among the keys.
                refused_table(before)
            } else {
                Tabled {
                    columns: summary_columns(q, before, s),
                    open: false,
                    stored: Map::empty(),
                    may: in_any_order(then(before.may, summaries(q, before, s, names))),
                    given: before.given,
                    untold: before.untold,
                    sorted: false,
                    beside: before.beside,
                }
            }
        },
        _ => before,
    }
}

} // verus!
