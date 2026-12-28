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
//!   and what the environment estimates of it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Argument, Does, Expr, Gives, Item, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::{anything, either};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, constant, found, kept_as, test, type_of, value};
#[cfg(verus_keep_ghost)]
use super::joined::numbered;
#[cfg(verus_keep_ghost)]
use super::rows::{
    boxed, has_column, in_any_order, names_of, number_text, refused_table, set_column, set_value,
    then, with_rows,
};
#[cfg(verus_keep_ghost)]
use super::{fresh, name_by, on_row};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, just};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{deviation, mean, percentile, total, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Fate, Reply, Site, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, extreme, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::reply;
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
pub(in crate::kql) open spec fn boxed_aggregate(name: Text) -> bool {
    name == "hll_merge"@ || name == "binary_all_and"@ || name == "binary_all_or"@ || name
        == "binary_all_xor"@ || name == "buildschema"@ || name == "make_bag"@ || name
        == "make_bag_if"@ || name == "make_list_with_nulls"@ || name == "hll"@ || name == "hll_if"@
        || name == "percentilesw"@ || name == "percentilesw_array"@ || name == "tdigest"@ || name
        == "tdigest_merge"@ || name == "covariance"@ || name == "covarianceif"@ || name
        == "covariancep"@ || name == "covariancepif"@ || name == "percentilew"@ || name
        == "percentiles_array"@
}

// ------------------------------------------------------------------ what an aggregate reads
/// What an aggregate's argument is asked of, at a row of its group.
pub(in crate::kql) open spec fn member(q: Asked, row: Record) -> Asked {
    Asked { row, group: None, ..q }
}

/// Whether `fates` are the outcomes of the argument with this number at each
/// row of the group.
pub(in crate::kql) open spec fn values_at(
    q: Asked,
    e: Expr,
    k: int,
    fates: Seq<Fate<Value>>,
) -> bool
    decreases e, 0nat, 0nat,
{
    match (q.group, e.says) {
        (Some(rows), Says::Call(c)) => {
            &&& fates.len() == rows.len()
            &&& 0 <= k < c.args@.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> match c.args@[k] {
                    Argument::Of(a) => value(member(q, rows[i]), a)(#[trigger] fates[i]),
                    _ => false,
                }
        },
        _ => false,
    }
}

/// The same of an argument that is a test.
pub(in crate::kql) open spec fn tests_at(q: Asked, e: Expr, k: int, fates: Seq<Fate<Truth>>) -> bool
    decreases e, 0nat, 0nat,
{
    match (q.group, e.says) {
        (Some(rows), Says::Call(c)) => {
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
pub(in crate::kql) open spec fn first_type(q: Asked, e: Expr) -> Type {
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
/// The rows a test keeps, by their numbers: all where there is none.
pub(in crate::kql) open spec fn kept_rows(n: nat, ps: Option<Seq<Fate<Truth>>>) -> Seq<int> {
    Seq::new(n, |i: int| i).filter(
        |i: int|
            match ps {
                Some(ps) => ps[i] == Ok::<Truth, Stop>(Truth::True),
                None => true,
            },
    )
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
        match (t, whole_sum(values)) {
            (Value::Missing, Some(whole)) => either(just(t), just(Value::Int(wrapped(whole)))),
            _ => just(t),
        }
    } else if name == "avg"@ || name == "avgif"@ {
        just(
            if values.len() == 0 {
                nan()
            } else {
                mean(values)
            },
        )
    } else if name == "min"@ || name == "minif"@ || name == "max"@ || name == "maxif"@ {
        let of = if ty == Type::Str {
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
        // What a sample of one gives no page says.
        either(
            just(deviation(values, over, OfOne::Zero)),
            just(deviation(values, over, OfOne::Missing)),
        )
    } else if name == "variance"@ || name == "varianceif"@ || name == "variancep"@ || name
        == "variancepif"@ {
        let over = if name == "variancep"@ || name == "variancepif"@ {
            Over::Population
        } else {
            Over::Sample
        };
        either(
            just(variance(values, over, OfOne::Zero)),
            just(variance(values, over, OfOne::Missing)),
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

/// What an aggregate call that gives one value comes to, asked of its group.
pub(in crate::kql) open spec fn aggregate(q: Asked, e: Expr) -> Comes
    decreases e, 0nat, 2nat,
{
    match (q.group, e.says) {
        (Some(rows), Says::Call(c)) => {
            let name = c.name@;
            let args = c.args@.len();
            let n = rows.len();
            if boxed_aggregate(name) {
                aggregate_box(q, name)
            } else if name == "count"@ && args == 0 {
                just(Value::Int(n as int))
            } else {
                let tested = test_place(name, args);
                let limit = if (name == "make_list"@ || name == "makelist"@ || name == "make_set"@
                    || name == "makeset"@) && args == 2 {
                    match constant(
                        member(q, Seq::empty()),
                        match c.args@[1] {
                            Argument::Of(a) => a,
                            _ => e,
                        },
                    ) {
                        Some(Value::Int(k)) => Some(k),
                        _ => None,
                    }
                } else if (name == "make_list_if"@ || name == "make_set_if"@) && args == 3 {
                    match c.args@[2] {
                        Argument::Of(a) => match constant(member(q, Seq::empty()), a) {
                            Some(Value::Int(k)) => Some(k),
                            _ => None,
                        },
                        _ => None,
                    }
                } else {
                    None
                };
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
                        aggregated_of(q, e, n, reads, tested, limit, p, xs, ps, f)
            }
        },
        // An aggregate outside `summarize`: Kusto refuses it.
        _ => anything(),
    }
}

/// Whether `f` is what an aggregate gives of outcomes `xs` of its value and
/// `ps` of its test at each row; the first stop stops it.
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
    decreases e, 0nat, 1nat,
{
    let name = match e.says {
        Says::Call(c) => c.name@,
        _ => Seq::empty(),
    };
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
        (None, None) => one_value(
            q,
            name,
            n,
            first_type(q, e),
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

// ------------------------------------------------------------------ several columns
/// The columns of a table, for `*`.
pub(in crate::kql) open spec fn all_names(t: Tabled) -> Seq<Text> {
    names_of(t.columns)
}

/// The names of the columns an aggregate gives, before they are numbered
/// apart: `arg_max(e, a, b)` gives `e`, `a` and `b` (with `*` every column),
/// `take_any(a, b)` `a` and `b`, `percentiles(x, 50, 90)` `percentile_x_50`
/// and `percentile_x_90`; one that gives a value its name.
pub(in crate::kql) open spec fn agg_names(t: Tabled, c: super::super::super::tree::Call) -> Seq<
    Text,
> {
    let name = c.name@;
    let arg_name = |i: int|
        if 0 <= i < c.args@.len() {
            match c.args@[i] {
                Argument::Of(a) => match name_by(a) {
                    Some(x) => x,
                    None => "arg"@ + number_text(i as nat),
                },
                _ => "arg"@ + number_text(i as nat),
            }
        } else {
            Seq::empty()
        };
    let has_star = exists|i: int| 0 <= i < c.args@.len() && arg_star(#[trigger] c.args@[i]);
    if name == "percentiles"@ {
        Seq::new(
            (c.args@.len() - 1) as nat,
            |i: int|
                "percentile_"@ + arg_name(0) + "_"@ + match c.args@[i + 1] {
                    Argument::Of(a) => match a.says {
                        Says::Literal(l) => l.key@,
                        _ => number_text((i + 1) as nat),
                    },
                    _ => number_text((i + 1) as nat),
                },
        )
    } else if name == "arg_max"@ || name == "arg_min"@ || name == "argmax"@ || name == "argmin"@ {
        seq![arg_name(0)] + if has_star {
            all_names(t).filter(|x: Text| x != arg_name(0))
        } else {
            Seq::new((c.args@.len() - 1) as nat, |i: int| arg_name(i + 1))
        }
    } else if has_star {
        all_names(t)
    } else if c.args@.len() == 1 {
        seq![
            if name == "take_any"@ {
                match c.args@[0] {
                    Argument::Of(a) => match name_by(a) {
                        Some(x) => x,
                        None => "any_arg0"@,
                    },
                    _ => "any_arg0"@,
                }
            } else {
                "any_"@ + arg_name(0)
            },
        ]
    } else {
        Seq::new(c.args@.len(), |i: int| arg_name(i))
    }
}

/// The values of the columns of a row, by their names.
pub(in crate::kql) open spec fn row_values(t: Tabled, row: Record, names: Seq<Text>) -> Seq<Value> {
    names.map_values(
        |x: Text|
            {
                let v = column(Value::Map(row), kept_as(t.stored, x));
                if v is Missing && found(t.columns, x) == Some(Type::Str) {
                    Value::Str(Seq::empty())
                } else {
                    v
                }
            },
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

/// Whether `f` is what an aggregate of several columns gives of a group:
/// `arg_max(e, …)` the row with the greatest `e` (ties the engine picks; rows
/// whose `e` is null do not count), `take_any(a, b)` one row's, `percentiles`
/// one value for each.
pub(in crate::kql) open spec fn several_of(
    q: Asked,
    t: Tabled,
    e: Expr,
    xs: Seq<Fate<Value>>,
    f: Fate<Seq<Value>>,
) -> bool
    decreases e, 0nat, 2nat,
{
    match (q.group, e.says) {
        (Some(rows), Says::Call(c)) => {
            let name = c.name@;
            let names = agg_names(t, c);
            if name == "percentiles"@ {
                values_at(q, e, 0, xs) && match stop_of(xs) {
                    Some(stop) => f == Err::<Seq<Value>, Stop>(stop),
                    None => {
                        let values = present_at(xs, kept_rows(rows.len(), None));
                        f matches Ok(got) && got.len() == names.len() && forall|i: int|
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
                                    None => true,
                                },
                                _ => true,
                            }
                    },
                }
            } else if name == "arg_max"@ || name == "arg_min"@ || name == "argmax"@ || name
                == "argmin"@ {
                values_at(q, e, 0, xs) && match stop_of(xs) {
                    Some(stop) => f == Err::<Seq<Value>, Stop>(stop),
                    None => {
                        let greatest = name == "arg_max"@ || name == "argmax"@;
                        let counted = Seq::new(rows.len(), |i: int| i).filter(
                            |i: int| !(xs[i]->Ok_0 is Missing),
                        );
                        if counted.len() == 0 {
                            f == Ok::<Seq<Value>, Stop>(
                                names.map_values(
                                    |x: Text|
                                        none_of(
                                            match found(t.columns, x) {
                                                Some(ty) => ty,
                                                None => Type::Unknown,
                                            },
                                        ),
                                ),
                            )
                        } else {
                            exists|i: int| #[trigger]
                                counted.contains(i) && (forall|j: int| #[trigger]
                                    counted.contains(j) ==> !better(
                                        xs[j]->Ok_0,
                                        xs[i]->Ok_0,
                                        greatest,
                                    )) && f == Ok::<Seq<Value>, Stop>(
                                    seq![xs[i]->Ok_0] + row_values(t, rows[i], names.drop_first()),
                                )
                        }
                    },
                }
            } else {
                // `take_any(a, b)`, `take_any(*)`: one row's values, which the
                // engine picks.
                xs.len() == 0 && (rows.len() == 0 ==> f == Ok::<Seq<Value>, Stop>(
                    names.map_values(
                        |x: Text|
                            none_of(
                                match found(t.columns, x) {
                                    Some(ty) => ty,
                                    None => Type::Unknown,
                                },
                            ),
                    ),
                )) && (rows.len() > 0 ==> exists|i: int|
                    0 <= i < rows.len() && f == Ok::<Seq<Value>, Stop>(
                        row_values(t, #[trigger] rows[i], names),
                    ))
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

/// The names of the first `n` keys: each its own, its expression's, or the
/// next `ColumnN` that no column has, as measured (`by n+1` after a `by
/// n+1` is `Column2`).
pub(in crate::kql) open spec fn key_names(t: Tabled, keys: Seq<Item>, n: nat) -> Seq<Text>
    decreases n,
{
    if 0 < n <= keys.len() {
        let done = key_names(t, keys, (n - 1) as nat);
        let taken = t.columns + done.map_values(|x: Text| (x, Type::Unknown));
        done.push(
            match keys[n - 1].gives {
                Gives::Named(name, _) => name@,
                Gives::Unnamed(e) => match name_by(e) {
                    Some(x) => x,
                    None => fresh(taken, 1, taken.len() + 1),
                },
                Gives::Several(..) => Seq::empty(),
            },
        )
    } else {
        Seq::empty()
    }
}

/// The name of an aggregate that gives one value: `count_`, `sum_n`,
/// `set_n` of `make_set(n)`, `list_n` of `make_list(n)`, as measured.
pub(in crate::kql) open spec fn one_name(c: super::super::super::tree::Call) -> Text {
    let name = c.name@;
    let of = if c.args@.len() > 0 {
        match c.args@[0] {
            Argument::Of(a) => match name_by(a) {
                Some(x) => x,
                None => Seq::empty(),
            },
            _ => Seq::empty(),
        }
    } else {
        Seq::empty()
    };
    if name == "make_set"@ || name == "makeset"@ || name == "make_set_if"@ {
        "set_"@ + of
    } else if name == "make_list"@ || name == "makelist"@ || name == "make_list_if"@ {
        "list_"@ + of
    } else if name == "take_anyif"@ {
        of
    } else if name == "percentile"@ && c.args@.len() == 2 {
        "percentile_"@ + of + "_"@ + match c.args@[1] {
            Argument::Of(a) => match a.says {
                Says::Literal(l) => l.key@,
                _ => Seq::empty(),
            },
            _ => Seq::empty(),
        }
    } else if name == "countif"@ {
        "countif_"@
    } else {
        name + "_"@ + of
    }
}

/// The names the first `n` aggregates give, before they are numbered apart.
pub(in crate::kql) open spec fn aggregate_names(
    t: Tabled,
    aggs: Seq<Item>,
    taken: Seq<(Text, Type)>,
    n: nat,
) -> Seq<Seq<Text>>
    decreases n,
{
    if 0 < n <= aggs.len() {
        let done = aggregate_names(t, aggs, taken, (n - 1) as nat);
        let all = taken + done.flatten().map_values(|x: Text| (x, Type::Unknown));
        done.push(
            match aggs[n - 1].gives {
                Gives::Named(name, Some(e)) => if gives_several(e) {
                    match e.says {
                        Says::Call(c) => seq![name@] + agg_names(t, c).drop_first(),
                        _ => seq![name@],
                    }
                } else {
                    seq![name@]
                },
                Gives::Unnamed(e) => match e.says {
                    Says::Call(c) => if gives_several(e) {
                        agg_names(t, c)
                    } else if is_aggregate(c.name@) {
                        seq![one_name(c)]
                    } else {
                        seq![fresh(all, 1, all.len() + 1)]
                    },
                    _ => seq![fresh(all, 1, all.len() + 1)],
                },
                Gives::Several(names, _) => names@.map_values(|x: String| x@),
                Gives::Named(name, None) => seq![name@],
            },
        )
    } else {
        Seq::empty()
    }
}

/// Some names numbered apart: one that is taken before it gets the first
/// number free (`s1`), as measured (`summarize s=arg_max(i, *) by b`).
pub(in crate::kql) open spec fn apart(names: Seq<Text>, n: nat) -> Seq<Text>
    decreases n,
{
    if 0 < n <= names.len() {
        let done = apart(names, (n - 1) as nat);
        let taken = done.map_values(|x: Text| (x, Type::Unknown));
        done.push(
            if has_column(taken, names[n - 1]) {
                numbered(taken, names[n - 1], 1, taken.len() + 1)
            } else {
                names[n - 1]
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
        0 <= j < a.len() ==> key(#[trigger] a[j]->Ok_0) == key(b[j]->Ok_0)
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
    Asked { group: Some(rows), ..on_row(q, t, Seq::empty()) }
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
                several_of(of_group(q, t, rows), t, e, xs, vs)
            } else {
                exists|v: Fate<Value>| #[trigger]
                    value(of_group(q, t, rows), e)(v) && vs == match v {
                        Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
                        Err(stop) => Err::<Seq<Value>, Stop>(stop),
                    }
            },
            Gives::Unnamed(e) => if gives_several(e) {
                several_of(of_group(q, t, rows), t, e, xs, vs)
            } else {
                exists|v: Fate<Value>| #[trigger]
                    value(of_group(q, t, rows), e)(v) && vs == match v {
                        Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
                        Err(stop) => Err::<Seq<Value>, Stop>(stop),
                    }
            },
            Gives::Several(_, Some(e)) => several_of(of_group(q, t, rows), t, e, xs, vs),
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
                        groups[g].map_values(|i: int| rows[i]),
                        k,
                        xs[g][k],
                        #[trigger] vs[g][k],
                    )
            &&& match stop_of(vs.flatten()) {
                Some(stop) => f == Err::<Seq<Record>, Stop>(stop),
                None => f == Ok::<Seq<Record>, Stop>(
                    Seq::new(
                        groups.len(),
                        |g: int|
                            summary_row(
                                names,
                                (if groups[g].len() > 0 {
                                    ks[groups[g][0]].map_values(|v: Fate<Value>| v->Ok_0)
                                } else {
                                    Seq::new(keys.len(), |j: int| Value::Missing)
                                }) + vs[g].map_values(|v: Fate<Seq<Value>>| v->Ok_0).flatten(),
                                names.len(),
                            ),
                    ),
                ),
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
pub(in crate::kql) open spec fn aggregate_type(name: Text) -> Type {
    if name == "count"@ || name == "countif"@ || name == "dcount"@ || name == "dcountif"@ || name
        == "count_distinct"@ || name == "count_distinctif"@ {
        Type::Long
    } else if name == "avg"@ || name == "avgif"@ || name == "stdev"@ || name == "stdevif"@ || name
        == "stdevp"@ || name == "variance"@ || name == "varianceif"@ || name == "variancep"@ || name
        == "variancepif"@ {
        Type::Real
    } else if name == "make_list"@ || name == "makelist"@ || name == "make_list_if"@ || name
        == "make_set"@ || name == "makeset"@ || name == "make_set_if"@ {
        Type::Dyn
    } else {
        Type::Unknown
    }
}

/// The types of the columns of the first `n` aggregates: of a column an
/// aggregate takes, its own.
pub(in crate::kql) open spec fn aggregate_types(t: Tabled, aggs: Seq<Item>, n: nat) -> Seq<Type>
    decreases n,
{
    if 0 < n <= aggs.len() {
        let done = aggregate_types(t, aggs, (n - 1) as nat);
        let e = match aggs[n - 1].gives {
            Gives::Named(_, e) => e,
            Gives::Unnamed(e) => Some(e),
            Gives::Several(_, e) => e,
        };
        done + match e {
            Some(e) => match e.says {
                Says::Call(c) => if gives_several(e) {
                    agg_names(t, c).map_values(
                        |x: Text|
                            match found(t.columns, x) {
                                Some(ty) => ty,
                                None => Type::Unknown,
                            },
                    )
                } else {
                    seq![aggregate_type(c.name@)]
                },
                _ => seq![Type::Unknown],
            },
            None => seq![Type::Unknown],
        }
    } else {
        Seq::empty()
    }
}

/// The names of the columns of a `summarize`: its keys', then its
/// aggregates', numbered apart.
pub(in crate::kql) open spec fn summary_names(before: Tabled, s: Stage) -> Seq<Text> {
    let keys = keys_of(s);
    let aggs = aggregates_of(s);
    let knames = key_names(before, keys, keys.len());
    let anames = aggregate_names(
        before,
        aggs,
        knames.map_values(|x: Text| (x, Type::Unknown)),
        aggs.len(),
    );
    apart(knames + anames.flatten(), (knames + anames.flatten()).len())
}

/// Whether no key of a `summarize` is `(a, b) = …`.
pub(in crate::kql) open spec fn keyed_plainly(s: Stage) -> bool {
    forall|j: int| 0 <= j < keys_of(s).len() ==> !((#[trigger] keys_of(s)[j]).gives is Several)
}

/// The columns of a `summarize`, with their types.
pub(in crate::kql) open spec fn summary_columns(q: Asked, before: Tabled, s: Stage) -> Seq<
    (Text, Type),
>
    decreases s, 1nat, 1nat,
{
    let names = summary_names(before, s);
    let types = key_types(q, before, s, keys_of(s).len()) + aggregate_types(
        before,
        aggregates_of(s),
        aggregates_of(s).len(),
    );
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
                    may: in_any_order(
                        then(
                            before.may,
                            |rows: Seq<Record>|
                                |f: Fate<Seq<Record>>|
                                    exists|
                                        ks: Seq<Seq<Fate<Value>>>,
                                        groups: Seq<Seq<int>>,
                                        xs: Seq<Seq<Seq<Fate<Value>>>>,
                                        vs: Seq<Seq<Fate<Seq<Value>>>>,
                                    | #[trigger]
                                        summary_of(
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
                                        ),
                        ),
                    ),
                    given: before.given,
                }
            }
        },
        _ => before,
    }
}

} // verus!
