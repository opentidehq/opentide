//! What a module's aggregate gives of a group is what KQL's may give of it (#5243): each reads
//! the rows in an order that the engine picks, where nothing says their order.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::aggregate::{
    aggregated, deviation, mean, percentile, summed, total, variance,
};
use opentide_semantics::env::{Env, Fate, Site, Stop, Table as Tuples, is_order};
use opentide_semantics::function::{different, extreme, present};
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Value, key, keys, one};
use opentide_semantics::words::{Method, OfOne, Over};
use vstd::prelude::*;

use super::super::extended::item_value;
use super::super::meaning::tables::grouped::{
    aggregate, aggregate_type, aggregated_of, any_of_values, boxed_aggregate, estimated,
    first_type, gives_several, in_order, in_some_order, is_aggregate, keeps, kept_rows, limit_of,
    limit_place, member, most_values, none_of, of_each_row, of_group, of_outcomes, one_value,
    or_zero, places, present_at, rows_at, stop_of, test_place, tests_at, values_at,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{reads_freely, in_order_of};
use super::super::meaning::{
    self, Asked, Members, Tabled, constant, number_type, test, type_of, value,
};
use super::super::staged::bare_rows;
use super::super::tabular::asks::Which;
use super::super::tree::{Argument, Call, Expr, Item, Says};
use super::super::types::Type;
use super::asked::*;
use super::summed::ask_says;
use super::*;
use crate::told::groups::{counted, is_given, is_said};
use crate::told::outcomes::{Comes, just};

verus! {

// ------------------------------------------------------------------ the names
/// What the meaning says by the name of such a call.
pub(super) proof fn lemma_by_name(c: Call, which: Which, tests: bool)
    requires
        which_of(c.name@) == Some((which, tests)),
    ensures
        is_aggregate(c.name@),
        !boxed_aggregate(c.name@),
        (c.name@ == "count"@) == (which is Rows && !tests),
        (c.name@ == "countif"@) == (which is Rows && tests),
        (c.name@ == "percentile"@) == (which is Percentile),
        said_of(c, which, tests) is Some ==> test_place(c.name@, c.args@.len()) == if tests {
            Some(before_test(which))
        } else {
            None
        },
        said_of(c, which, tests) is Some ==> limit_place(c.name@, c.args@.len()) == if collects(
            which,
        ) && c.args@.len() == before_limit(which, tests) + 1 {
            Some(before_limit(which, tests))
        } else {
            None
        },
        collects(which) ==> most_values(c.name@) == Some(most_held(c.name@) as int),
        !collects(which) ==> most_values(c.name@) is None,
        forall|ty: Type| #[trigger] aggregate_type(c.name@, ty) == result_type(which, ty),
{
    reveal(is_aggregate);
    reveal(aggregate_type);
    reveal(which_of);
    reveal(one_value);
    reveal(boxed_aggregate);
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
        "max" "maxif" "avg" "avgif" "stdev" "stdevif" "stdevp" "variance" "varianceif" "variancep"
        "variancepif" "percentile" "anyif" "take_anyif" "any"
        "take_any"];
    letters!["hll_merge" "binary_all_and" "binary_all_or" "binary_all_xor" "buildschema" "make_bag"
        "make_bag_if" "make_dictionary" "make_list_with_nulls" "hll" "hll_if" "percentilesw"
        "percentilesw_array" "tdigest" "tdigest_merge" "covariance" "covarianceif" "covariancep"
        "covariancepif" "percentilew" "percentiles_array"];
}

/// None of them gives several columns.
pub(super) proof fn lemma_gives_one_column(e: Expr)
    requires
        said(e) is Some,
    ensures
        !gives_several(e),
{
    reveal(which_of);
    reveal(one_value);
    reveal(boxed_aggregate);
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
        "max" "maxif"];
    letters!["avg" "avgif" "stdev" "stdevif" "stdevp" "variance" "varianceif" "variancep" "variancepif"
        "take_anyif" "anyif" "percentile" "any" "take_any"];
    letters!["arg_max" "arg_min" "argmax" "argmin" "percentiles" "take_any" "any"];
}

/// So many values of some, or all where there are no more.
spec fn at_most(of: Seq<Value>, most: nat) -> Seq<Value> {
    if most < of.len() {
        of.take(most as int)
    } else {
        of
    }
}

/// A spread of some values, of each of them or of a sample.
spec fn spread_of(which: Which, values: Seq<Value>) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else if which is Stdev || which is StdevAll {
        deviation(values, over_of(which), OfOne::Zero)
    } else {
        variance(values, over_of(which), OfOne::Zero)
    }
}

/// What such an aggregate gives of some values that are not null, of the rows it reads.
pub(in crate::kql) closed spec fn gives_of(
    q: Asked,
    which: Which,
    ty: Type,
    many: nat,
    values: Seq<Value>,
    most: Beside,
    v: Value,
) -> bool {
    match which {
        Which::Rows => v == Value::Int(many as int),
        Which::Distinct => v == Value::Int(different(values).len() as int),
        Which::Near => estimated(q, Value::Int(different(values).len() as int))(Ok(v)),
        Which::List => v == Value::List(at_most(values, most.many())),
        Which::Set => v == Value::List(at_most(different(values), most.many())),
        Which::Sum => v == if ty == Type::Span && values.len() == 0 {
            Value::Duration(0)
        } else {
            total(values)
        },
        Which::Avg => if values.len() == 0 {
            !number_type(ty) && v is Missing
        } else {
            v == mean(values)
        },
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => v == or_zero(
            spread_of(which, values),
        ),
        Which::Percentile => if values.len() == 0 {
            v is Missing
        } else {
            most.percent() is Some && estimated(
                q,
                percentile(in_order(values), most.percent()->0, Method::Nearest),
            )(Ok(v))
        },
        Which::Any => any_of_values(
            values.filter(|v: Value| v != Value::Str(Seq::empty())),
            values,
            ty,
        )(Ok(v)),
        Which::Min => v == if ty == Type::Str {
            least_text(values.filter(|v: Value| v != Value::Str(Seq::empty())))
        } else {
            extreme(values, false)
        },
        Which::Max => v == if ty == Type::Str && values.len() == 0 {
            Value::Str(Seq::empty())
        } else {
            extreme(values, true)
        },
    }
}

/// The least of some texts, which is the empty one where there is none.
spec fn least_text(of: Seq<Value>) -> Value {
    if of.len() == 0 {
        Value::Str(Seq::empty())
    } else {
        extreme(of, false)
    }
}

/// KQL's meaning allows that.
proof fn lemma_one_value(
    q: Asked,
    name: Text,
    which: Which,
    tests: bool,
    n: nat,
    ty: Type,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    most: Beside,
    v: Value,
)
    requires
        which_of(name) == Some((which, tests)),
        which is Rows ==> tests,
        which is Rows || fits_type(which, ty),
        gives_of(q, which, ty, kept_rows(n, ps).len(), present_at(xs, kept_rows(n, ps)), most, v),
    ensures
        one_value(q, name, n, ty, xs, ps, Some(most.many() as int), most.percent())(Ok(v)),
        !collects(which) ==> one_value(q, name, n, ty, xs, ps, None, most.percent())(Ok(v)),
{
    reveal(which_of);
    reveal(one_value);
    reveal(boxed_aggregate);
    letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif" "make_list"
        "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum" "sumif" "min" "minif"
        "max" "maxif" "percentile"];
    letters!["avg" "avgif" "stdev" "stdevif" "stdevp" "variance" "varianceif" "variancep" "variancepif"
        "take_anyif" "anyif" "any" "take_any"];
}

// ------------------------------------------------------------------ what the module gives
/// Whether a sum takes a value.
spec fn is_summed(v: Value) -> bool {
    v is Int || v is Real || v is Duration || v is Time
}

/// What a sum, a mean or a spread of values gives is one value, and no text.
proof fn lemma_no_word(values: Seq<Value>, over: Over)
    ensures
        ({
            let plain = |v: Value| !(v is List) && !(v is Str) && one(v) == v;
            &&& plain(total(values))
            &&& plain(mean(values))
            &&& plain(deviation(values, over, OfOne::Zero))
            &&& plain(variance(values, over, OfOne::Zero))
        }),
{
}

/// Values that a sum takes are what it sums.
proof fn lemma_summed(of: Seq<Value>)
    requires
        forall|i: int| 0 <= i < of.len() ==> is_summed(#[trigger] of[i]),
    ensures
        summed(of) == of,
{
    let read = of.map_values(
        |v: Value|
            match opentide_semantics::number::operand(v) {
                Some(v) => v,
                None => Value::Missing,
            },
    );
    assert(read =~= of);
    lemma_all_stay(of, |v: Value| !(v is Missing));
}

/// A filter that holds of each takes none away.
proof fn lemma_all_stay<T>(of: Seq<T>, stays: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> stays(#[trigger] of[i]),
    ensures
        of.filter(stays) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies stays(#[trigger] less[i]) by {
            assert(less[i] == of[i]);
        }
        lemma_all_stay(less, stays);
        assert(stays(of[of.len() - 1]));
        assert(less.push(of.last()) =~= of);
    }
}

/// What a filter leaves are some of them, each of which it holds of.
proof fn lemma_some_stay<T>(of: Seq<T>, stays: spec_fn(T) -> bool)
    ensures
        forall|i: int|
            0 <= i < of.filter(stays).len() ==> stays(#[trigger] of.filter(stays)[i])
                && of.contains(of.filter(stays)[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_some_stay(less, stays);
        assert forall|i: int| 0 <= i < of.filter(stays).len() implies stays(
            #[trigger] of.filter(stays)[i],
        ) && of.contains(of.filter(stays)[i]) by {
            if i < less.filter(stays).len() {
                assert(of.filter(stays)[i] == less.filter(stays)[i]);
                let k = choose|k: int| 0 <= k < less.len() && less[k] == less.filter(stays)[i];
                assert(less.contains(less.filter(stays)[i]));
                assert(of[k] == of.filter(stays)[i]);
            } else {
                assert(of[of.len() - 1] == of.filter(stays)[i]);
            }
        }
    }
}

/// What a module's aggregate gives of the values it reads.
proof fn lemma_exact(
    q: Asked,
    a: means_as::Aggregate,
    ask: Said,
    made: Made,
    got: Seq<Value>,
    every: Seq<Value>,
    exact: Value,
    v: Value,
)
    requires
        is_asked(ask),
        is_read(a, ask, made),
        every == got.map_values(|v: Value| read_as(ask.which, made_ty(made), v)),
        !(ask.which is Rows),
        adds(ask.which) ==> forall|i: int|
            0 <= i < every.len() ==> ((#[trigger] every[i]) is Missing || is_summed(every[i])),
        ask.which is Any ==> forall|i: int|
            0 <= i < every.len() ==> one(#[trigger] every[i]) == every[i] && every[i] != Value::Str(
                Seq::empty(),
            ),
        is_mean(ask.which, made_ty(made)) ==> got.len() > 0 && !(got[0] is Missing),
        ask.which is Percentile ==> guesses_no_null(q.env),
        exact == aggregated(q.env, a, every, present(every)),
        v == exact || (a.estimate is Some && exists|site: Site| #[trigger]
            (q.env.estimates)(site, exact) == v),
    ensures
        gives_of(
            q,
            ask.which,
            made_ty(made),
            got.len(),
            present(got),
            ask.most,
            finished(ask.which, made_ty(made), v),
        ),
        is_ready(ask.which, made_ty(made), v),
{
    if skips(ask.which, made_ty(made)) {
        lemma_passed(got);
    } else {
        assert(every =~= got);
    }
    let (which, ty) = (ask.which, made_ty(made));
    let read = present(every);
    if adds(which) {
        lemma_some_stay(every, |v: Value| !(v is Missing));
        assert forall|i: int| 0 <= i < read.len() implies is_summed(#[trigger] read[i]) by {
            assert(every.contains(read[i]));
        }
        lemma_summed(read);
        lemma_no_word(read, over_of(which));
        if is_mean(which, ty) {
            reveal(Seq::filter);
            lemma_first_there(got);
        }
        if which is Sum && read.len() == 0 {
            assert(total(read) == Value::Int(0)) by {
                assert(opentide_semantics::aggregate::sum(read) == (0int, 1int));
            }
        }
    }
    if collects(which) {
        let values = if which is List {
            read
        } else {
            different(read)
        };
        assert(opentide_semantics::env::taken_if(q.env, a.max) == Some(ask.most.many()));
        assert(exact == Value::List(at_most(values, ask.most.many()))) by {
            if values.len() == 0 {
                assert(values =~= Seq::empty());
            }
        }
    }
    if which is Any {
        lemma_any_there(got, every, ty, v);
    }
    if which is Percentile && read.len() > 0 {
        assert((|a: Value, b: Value| keys(key(a), key(b))) =~= (|x: Value, y: Value|
            keys(key(x), key(y))));
        assert(exact == percentile(in_order(read), ask.most.percent()->0, Method::Nearest));
    }
    if which is Near || which is Percentile {
        let f = Ok::<Value, Stop>(v);
        if v != exact {
            let site = choose|site: Site| #[trigger] (q.env.estimates)(site, exact) == v;
            assert((q.env.estimates)(site, exact) == f->Ok_0);
        }
    }
}

/// Any of the values that a module reads is one that KQL's may give.
proof fn lemma_any_there(got: Seq<Value>, every: Seq<Value>, ty: Type, v: Value)
    requires
        every == got.map_values(|v: Value| read_as(Which::Any, ty, v)),
        forall|i: int|
            0 <= i < every.len() ==> one(#[trigger] every[i]) == every[i] && every[i] != Value::Str(
                Seq::empty(),
            ),
        if present(every).len() == 0 {
            v is Missing
        } else {
            present(every).contains(v)
        },
    ensures
        one(v) == v,
        any_of_values(
            present(got).filter(|v: Value| v != Value::Str(Seq::empty())),
            present(got),
            ty,
        )(Ok(finished(Which::Any, ty, v))),
{
    let full = |v: Value| v != Value::Str(Seq::empty());
    let (values, read) = (present(got), present(every));
    lemma_some_stay(every, |v: Value| !(v is Missing));
    lemma_some_stay(values, full);
    if ty == Type::Str {
        lemma_passed(got);
        assert(got.map_values(|v: Value| read_as(Which::Min, Type::Str, v)) =~= every);
    } else {
        assert(every =~= got);
        assert forall|i: int| 0 <= i < values.len() implies full(#[trigger] values[i]) by {
            assert(every.contains(values[i]));
        }
        lemma_all_stay(values, full);
    }
    assert(read == values.filter(full));
    if read.len() > 0 {
        assert(every.contains(v));
    } else if values.len() > 0 {
        if full(values[0]) {
            lemma_one_stays(values, full, 0);
        }
        assert(values.contains(values[0]));
    }
}

/// What stays of some is there where one of them stays.
proof fn lemma_one_stays<T>(of: Seq<T>, stays: spec_fn(T) -> bool, i: int)
    requires
        0 <= i < of.len(),
        stays(of[i]),
    ensures
        of.filter(stays).len() > 0,
    decreases of.len(),
{
    reveal(Seq::filter);
    if i < of.len() - 1 {
        lemma_one_stays(of.drop_last(), stays, i);
    }
}

/// Values the first of which is there are some.
proof fn lemma_first_there(of: Seq<Value>)
    requires
        of.len() > 0,
        !(of[0] is Missing),
    ensures
        present(of).len() > 0,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 1 {
        lemma_first_there(of.drop_last());
    } else {
        assert(of.last() == of[0]);
    }
}

/// The values that are there once the empty texts are null are those that are there and are not
/// the empty text.
proof fn lemma_passed(of: Seq<Value>)
    ensures
        present(of.map_values(|v: Value| read_as(Which::Min, Type::Str, v))) == present(of).filter(
            |v: Value| v != Value::Str(Seq::empty()),
        ),
    decreases of.len(),
{
    reveal(Seq::filter);
    let f = |v: Value| read_as(Which::Min, Type::Str, v);
    let full = |v: Value| v != Value::Str(Seq::empty());
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_passed(less);
        assert(of.map_values(f).drop_last() =~= less.map_values(f));
        assert(of.map_values(f).last() == f(of.last()));
        if !(of.last() is Missing) {
            let was = present(less);
            assert(present(of) == was.push(of.last()));
            assert(was.push(of.last()).drop_last() =~= was);
        }
    } else {
        assert(of.map_values(f) =~= of);
    }
}

/// The extreme of some values is one of them.
proof fn lemma_extreme_of(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
    ensures
        of.contains(extreme(of, greatest)),
    decreases of.len(),
{
    if of.len() > 1 {
        let less = of.drop_last();
        lemma_extreme_of(less, greatest);
        let k = choose|k: int| 0 <= k < less.len() && less[k] == extreme(less, greatest);
        assert(of[k] == extreme(less, greatest));
        assert(of[of.len() - 1] == of.last());
    } else {
        assert(of[0] == extreme(of, greatest));
    }
}

/// The least or the greatest of texts is there.
proof fn lemma_text_there(
    q: Asked,
    which: Which,
    many: nat,
    got: Seq<Value>,
    most: Beside,
    v: Value,
)
    requires
        which is Min || which is Max || which is Any,
        gives_of(q, which, Type::Str, many, present(got), most, v),
        forall|i: int| 0 <= i < got.len() ==> one(#[trigger] got[i]) == got[i],
    ensures
        !(one(v) is Missing),
{
    let values = present(got);
    let full = values.filter(|v: Value| v != Value::Str(Seq::empty()));
    lemma_some_stay(got, |v: Value| !(v is Missing));
    lemma_some_stay(values, |v: Value| v != Value::Str(Seq::empty()));
    let of = if which is Min || (which is Any && full.len() > 0) {
        full
    } else {
        values
    };
    if of.len() > 0 {
        if !(which is Any) {
            lemma_extreme_of(of, which is Max);
            assert(v == extreme(of, which is Max));
        }
        let k = choose|k: int| 0 <= k < of.len() && of[k] == v;
        assert(values.contains(v));
        let j = choose|j: int| 0 <= j < values.len() && values[j] == v;
        assert(got.contains(v) && !(v is Missing));
        let i = choose|i: int| 0 <= i < got.len() && got[i] == v;
        assert(one(got[i]) == got[i]);
    }
}

// ------------------------------------------------------------------ the order of the rows
/// The places that a test keeps, and those that it does not.
spec fn kept(n: nat, stays: spec_fn(int) -> bool) -> Seq<int> {
    places(n).filter(stays)
}

spec fn left(n: nat, stays: spec_fn(int) -> bool) -> Seq<int> {
    places(n).filter(|i: int| !stays(i))
}

/// Each place once, in turn, on one side or the other.
proof fn lemma_sides(n: nat, stays: spec_fn(int) -> bool)
    ensures
        kept(n, stays).len() + left(n, stays).len() == n,
        forall|i: int| 0 <= i < kept(n, stays).len() ==> 0 <= #[trigger] kept(n, stays)[i] < n,
        forall|i: int| 0 <= i < kept(n, stays).len() ==> stays(#[trigger] kept(n, stays)[i]),
        forall|i: int| 0 <= i < left(n, stays).len() ==> 0 <= #[trigger] left(n, stays)[i] < n,
        forall|i: int| 0 <= i < left(n, stays).len() ==> !stays(#[trigger] left(n, stays)[i]),
        forall|i: int, j: int|
            0 <= i < j < kept(n, stays).len() ==> #[trigger] kept(n, stays)[i] < #[trigger] kept(
                n,
                stays,
            )[j],
        forall|i: int, j: int|
            0 <= i < j < left(n, stays).len() ==> #[trigger] left(n, stays)[i] < #[trigger] left(
                n,
                stays,
            )[j],
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_sides(m, stays);
        assert(places(n).drop_last() =~= places(m));
        assert(places(n).last() == m);
        if stays(m as int) {
            assert(kept(n, stays) == kept(m, stays).push(m as int));
            assert(left(n, stays) == left(m, stays));
        } else {
            assert(kept(n, stays) == kept(m, stays));
            assert(left(n, stays) == left(m, stays).push(m as int));
        }
    }
}

/// An order of the places that a test keeps, and after them the others.
spec fn whole_order(n: nat, stays: spec_fn(int) -> bool, order: Seq<int>) -> Seq<int> {
    order.map_values(|i: int| kept(n, stays)[i]) + left(n, stays)
}

/// It is an order of all of them.
proof fn lemma_whole_order(n: nat, stays: spec_fn(int) -> bool, order: Seq<int>)
    requires
        is_order(order, kept(n, stays).len()),
    ensures
        is_order(whole_order(n, stays, order), n),
        forall|i: int|
            0 <= i < n ==> (stays(#[trigger] whole_order(n, stays, order)[i]) <==> i < order.len()),
        order.len() <= n,
{
    lemma_sides(n, stays);
    let all = whole_order(n, stays, order);
    let (a, b) = (kept(n, stays), left(n, stays));
    let m = order.len() as int;
    assert(all.len() == n);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] all[i] < n && (stays(all[i]) <==> i
        < m) by {
        if i < m {
            assert(0 <= order[i] < a.len());
            assert(all[i] == a[order[i]]);
        } else {
            assert(all[i] == b[i - m]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] all[i] != #[trigger] all[j] by {
        if j < m {
            assert(order[i] != order[j]);
            assert(0 <= order[i] < a.len() && 0 <= order[j] < a.len());
            assert(all[i] == a[order[i]] && all[j] == a[order[j]]);
            if order[i] < order[j] {
                assert(a[order[i]] < a[order[j]]);
            } else {
                assert(a[order[j]] < a[order[i]]);
            }
        } else if i < m {
            assert(stays(all[i]) && !stays(all[j]));
        } else {
            assert(all[i] == b[i - m] && all[j] == b[j - m]);
            assert(b[i - m] < b[j - m]);
        }
    }
}

/// A test that holds of the first so many places alone keeps those.
proof fn lemma_first_places(n: nat, m: nat, stays: spec_fn(int) -> bool)
    requires
        m <= n,
        forall|i: int| 0 <= i < n ==> (#[trigger] stays(i) <==> i < m),
    ensures
        places(n).filter(stays) == places(m),
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        let less = (n - 1) as nat;
        assert(places(n).drop_last() =~= places(less));
        assert(places(n).last() == less);
        assert(stays(less as int) <==> less < m);
        if m == n {
            lemma_first_places(less, less, stays);
            assert(places(n) =~= places(less).push(less as int));
        } else {
            lemma_first_places(less, m, stays);
        }
    } else {
        assert(places(0).filter(stays) =~= places(0));
    }
}

/// Some numbers that a test keeps are those at the places it keeps.
proof fn lemma_kept_at(of: Seq<int>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> a(#[trigger] of[i]) == b(i),
    ensures
        of.filter(a) == kept(of.len(), b).map_values(|i: int| of[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    let n = of.len();
    if n > 0 {
        let less = of.drop_last();
        let m = less.len();
        assert forall|i: int| 0 <= i < m implies a(#[trigger] less[i]) == b(i) by {
            assert(less[i] == of[i]);
        }
        lemma_kept_at(less, a, b);
        lemma_sides(m, b);
        assert(places(n).drop_last() =~= places(m));
        assert(a(of[n - 1]) == b(n - 1));
        let was = kept(m, b);
        assert(was.map_values(|i: int| less[i]) =~= was.map_values(|i: int| of[i]));
        if b(n - 1) {
            assert(kept(n, b) == was.push(n - 1));
            assert(was.push(n - 1).map_values(|i: int| of[i]) =~= was.map_values(
                |i: int| of[i],
            ).push(of[n - 1]));
        } else {
            assert(kept(n, b) == was);
        }
    } else {
        assert(of.filter(a) =~= kept(n, b).map_values(|i: int| of[i]));
    }
}

// ------------------------------------------------------------------ what it says of a group
/// What an aggregate's value is at a row of a group; nothing where it counts the rows.
pub(in crate::kql) open spec fn read_at(q: Asked, t: Tabled, ask: Said, row: Record) -> Value {
    match ask.value {
        Some(x) => value_at(q, t, ask.which, x, row),
        None => Value::Missing,
    }
}

/// Whether its test is true of a row; of each where it has none.
pub(in crate::kql) closed spec fn kept_at(q: Asked, t: Tabled, ask: Said, row: Record) -> bool {
    match reads_where(q, t, ask) {
        Some(f) => f(row),
        None => true,
    }
}

/// Its outcomes at some rows.
pub(in crate::kql) open spec fn xs_of(q: Asked, t: Tabled, ask: Said, rows: Seq<Record>) -> Seq<
    Fate<Value>,
> {
    Seq::new(rows.len(), |i: int| Ok::<Value, Stop>(read_at(q, t, ask, rows[i])))
}

pub(in crate::kql) open spec fn ps_of(q: Asked, t: Tabled, ask: Said, rows: Seq<Record>) -> Seq<
    Fate<Truth>,
> {
    Seq::new(
        rows.len(),
        |i: int|
            Ok::<Truth, Stop>(
                match ask.test {
                    Some(p) => truth_at(q, t, p, rows[i]),
                    None => Truth::True,
                },
            ),
    )
}

/// What an aggregate gives is said of the environment alone.
proof fn lemma_gives_at(
    q: Asked,
    at: Asked,
    which: Which,
    ty: Type,
    many: nat,
    values: Seq<Value>,
    most: Beside,
    v: Value,
)
    requires
        gives_of(q, which, ty, many, values, most, v),
        q.env == at.env,
    ensures
        gives_of(at, which, ty, many, values, most, v),
{
}

/// A call of an aggregate means that.
proof fn lemma_value_is(at: Asked, e: Expr)
    requires
        said(e) is Some,
        e.says matches Says::Call(c) && is_aggregate(c.name@),
        at.group is Some && !at.group->0.free,
    ensures
        value(at, e) == aggregate(at, e),
{
    assert(value(at, e) == meaning::plain(at, e));
    assert(meaning::plain(at, e) == meaning::call(at, e));
}

/// How many values it holds is what the query says, or what its name does.
proof fn lemma_limit(at: Asked, e: Expr, c: Call)
    requires
        said(e) is Some,
        e.says == Says::Call(c),
    ensures
        limit_of(at, c) == if collects(said(e)->0.which) {
            Some(said(e)->0.most.many() as int)
        } else {
            None
        },
{
    reveal(limit_of);
    lemma_is_call(e);
    let (which, tests) = which_of(c.name@)->0;
    lemma_by_name(c, which, tests);
}

/// The outcomes of its value and of its test at each row are what the query means.
proof fn lemma_outcomes(q: Asked, t: Tabled, e: Expr, c: Call, rows: Seq<Record>)
    requires
        said(e) is Some,
        e.says == Says::Call(c),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, said(e)->0, #[trigger] rows[i]),
    ensures
        ({
            let at = of_group(q, t, rows);
            let (xs, ps) = (xs_of(q, t, said(e)->0, rows), ps_of(q, t, said(e)->0, rows));
            let which = said(e)->0.which;
            &&& if which is Rows {
                xs == Seq::new(rows.len(), |i: int| Ok::<Value, Stop>(Value::Missing))
            } else {
                values_at(at, e, 0, xs)
            }
            &&& tested(e) is Some ==> tests_at(at, e, before_test(which), ps)
            &&& stop_of(xs) is None
            &&& stop_of(ps) is None
        }),
{
    reveal(values_at);
    reveal(tests_at);
    lemma_is_call(e);
    let at = of_group(q, t, rows);
    let n = rows.len();
    let s = said(e)->0;
    let (xs, ps) = (xs_of(q, t, said(e)->0, rows), ps_of(q, t, said(e)->0, rows));
    assert forall|i: int| 0 <= i < n implies #[trigger] member(at, rows[i]) == on_row(
        q,
        t,
        rows[i],
    ) by {}
    if s.which is Rows {
        assert(xs =~= Seq::new(n, |i: int| Ok::<Value, Stop>(Value::Missing)));
    } else {
        assert forall|i: int| 0 <= i < n implies value(member(at, rows[i]), s.value->0)(
            #[trigger] xs[i],
        ) by {
            assert(has_its_own(q, t, said(e)->0, rows[i]));
        }
    }
    if let Some(p) = tested(e) {
        assert forall|i: int| 0 <= i < n implies test(member(at, rows[i]), p)(#[trigger] ps[i]) by {
            assert(has_its_own(q, t, said(e)->0, rows[i]));
        }
    }
}

/// `count()` gives how many rows there are.
proof fn lemma_counts_all(at: Asked, e: Expr, c: Call, v: Value)
    requires
        e.says == Says::Call(c),
        c.name@ == "count"@,
        c.args@.len() == 0,
        !boxed_aggregate(c.name@),
        at.group matches Some(Members { of: rows, .. }) && v == Value::Int(rows.len() as int),
    ensures
        aggregate(at, e)(Ok(v)),
{
}

/// Of how many in a hundred the meaning says that a call's percentile is.
spec fn percent_in(at: Asked, c: Call) -> Option<Value> {
    if c.name@ == "percentile"@ && c.args@.len() == 2 {
        match c.args@[1] {
            Argument::Of(a) => constant(member(at, Seq::empty()), a),
            _ => None,
        }
    } else {
        None
    }
}

/// It is what the query writes there.
proof fn lemma_percent(at: Asked, e: Expr, c: Call)
    requires
        said(e) is Some,
        e.says == Says::Call(c),
    ensures
        percent_in(at, c) == said(e)->0.most.percent(),
{
    lemma_is_call(e);
    let (which, tests) = which_of(c.name@)->0;
    lemma_by_name(c, which, tests);
    if which is Percentile {
        assert(!tests) by {
            reveal(which_of);
            letters!["count" "countif" "dcount" "dcountif" "count_distinct" "count_distinctif"
                "make_list" "makelist" "make_list_if" "make_set" "makeset" "make_set_if" "sum"
                "sumif" "min" "minif" "max" "maxif" "avg" "avgif" "stdev" "stdevif" "stdevp"
                "variance" "varianceif" "variancep" "variancepif" "percentile" "anyif"
                "take_anyif" "any" "take_any"];
        }
        assert(percent_at(c, 1) is Some);
    }
}

/// Any other gives what it does of the outcomes at each row.
proof fn lemma_gives_of_each(
    at: Asked,
    e: Expr,
    c: Call,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
    f: Fate<Value>,
)
    requires
        e.says == Says::Call(c),
        c.name@ != "count"@,
        !boxed_aggregate(c.name@),
        at.group matches Some(Members { of: rows, .. }) && of_each_row(rows.len(), xs, ps)
            && aggregated_of(
            at,
            e,
            rows.len(),
            c.name@ != "countif"@,
            test_place(c.name@, c.args@.len()),
            limit_of(at, c),
            percent_in(at, c),
            xs,
            ps,
            f,
        ),
    ensures
        aggregate(at, e)(f),
{
    reveal(aggregated_of);
    reveal(limit_of);
    assert(of_each_row(at.group->0.of.len(), xs, ps));
}

/// What it gives of outcomes is by the type of its first argument.
proof fn lemma_by_type(
    at: Asked,
    e: Expr,
    c: Call,
    n: nat,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
)
    requires
        e.says == Says::Call(c),
    ensures
        of_outcomes(at, e, n, xs, ps, limit, p) == one_value(
            at,
            c.name@,
            n,
            first_type(at, e),
            xs,
            ps,
            limit,
            p,
        ),
{
    reveal(of_outcomes);
    reveal(first_type);
}

/// What it gives of them, where none of them stops.
proof fn lemma_gives_told(
    at: Asked,
    e: Expr,
    c: Call,
    n: nat,
    tests: Option<int>,
    limit: Option<int>,
    p: Option<Value>,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
    v: Value,
)
    requires
        e.says == Says::Call(c),
        of_each_row(n, xs, ps),
        if c.name@ != "countif"@ {
            values_at(at, e, 0, xs)
        } else {
            xs == Seq::new(n, |i: int| Ok::<Value, Stop>(Value::Missing))
        },
        tests matches Some(k) ==> tests_at(at, e, k, ps),
        stop_of(xs) is None,
        stop_of(ps) is None,
        of_outcomes(
            at,
            e,
            n,
            xs,
            if tests is Some {
                Some(ps)
            } else {
                None
            },
            limit,
            p,
        )(Ok(v)),
    ensures
        aggregated_of(at, e, n, c.name@ != "countif"@, tests, limit, p, xs, ps, Ok(v)),
{
    hide(stop_of);
    reveal(values_at);
    reveal(tests_at);
    reveal(aggregated_of);
    reveal(of_outcomes);
}

/// The value of one that is not `count()`, of such rows.
proof fn lemma_one_gives(q: Asked, t: Tabled, e: Expr, c: Call, rows: Seq<Record>, v: Value)
    requires
        said(e) is Some,
        e.says == Says::Call(c),
        c.name@ != "count"@,
        fits_type(said(e)->0.which, read_type(on_row(q, t, Seq::empty()), said(e)->0)),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, said(e)->0, #[trigger] rows[i]),
        gives_of(
            q,
            said(e)->0.which,
            reads_ty(q, t, said(e)->0),
            kept_rows(rows.len(), told_ps(q, t, said(e)->0, rows)).len(),
            present_at(
                xs_of(q, t, said(e)->0, rows),
                kept_rows(rows.len(), told_ps(q, t, said(e)->0, rows)),
            ),
            said(e)->0.most,
            v,
        ),
    ensures
        one_value(
            of_group(q, t, rows),
            c.name@,
            rows.len(),
            first_type(of_group(q, t, rows), e),
            xs_of(q, t, said(e)->0, rows),
            told_ps(q, t, said(e)->0, rows),
            limit_of(of_group(q, t, rows), c),
            percent_in(of_group(q, t, rows), c),
        )(Ok(v)),
{
    let at = of_group(q, t, rows);
    let n = rows.len();
    let s = said(e)->0;
    let xs = xs_of(q, t, said(e)->0, rows);
    let told = told_ps(q, t, said(e)->0, rows);
    lemma_is_call(e);
    let (which, tests) = which_of(c.name@)->0;
    lemma_by_name(c, which, tests);
    lemma_limit(at, e, c);
    lemma_percent(at, e, c);
    lemma_first_type(q, t, e, rows);
    let (many, values) = (kept_rows(n, told).len(), present_at(xs, kept_rows(n, told)));
    lemma_gives_at(q, at, which, reads_ty(q, t, said(e)->0), many, values, s.most, v);
    lemma_one_value(at, c.name@, which, tests, n, first_type(at, e), xs, told, s.most, v);
}

/// Whether it adds up what it takes, and what one gives is one.
spec fn takes_read(which: Which, v: Value) -> bool {
    &&& adds(which) ==> v is Missing || is_summed(v)
    &&& which is Any ==> one(v) == v && v != Value::Str(Seq::empty())
}

/// What KQL gives of a group whose rows stand so, where the aggregate comes to that.
proof fn lemma_aggregate_gives(q: Asked, t: Tabled, e: Expr, rows: Seq<Record>, v: Value)
    requires
        said(e) is Some,
        fits_type(said(e)->0.which, read_type(on_row(q, t, Seq::empty()), said(e)->0)),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, said(e)->0, #[trigger] rows[i]),
        gives_of(
            q,
            said(e)->0.which,
            reads_ty(q, t, said(e)->0),
            kept_rows(rows.len(), told_ps(q, t, said(e)->0, rows)).len(),
            present_at(
                xs_of(q, t, said(e)->0, rows),
                kept_rows(rows.len(), told_ps(q, t, said(e)->0, rows)),
            ),
            said(e)->0.most,
            v,
        ),
    ensures
        value(of_group(q, t, rows), e)(Ok(v)),
{
    let at = of_group(q, t, rows);
    let n = rows.len();
    lemma_is_call(e);
    if let Says::Call(c) = e.says {
        let (which, tests) = which_of(c.name@)->0;
        lemma_by_name(c, which, tests);
        lemma_value_is(at, e);
        if which is Rows && !tests {
            lemma_all_stay(places(n), keeps(None));
            assert(kept_rows(n, None) == places(n));
            lemma_counts_all(at, e, c, v);
        } else {
            let (xs, ps) = (xs_of(q, t, said(e)->0, rows), ps_of(q, t, said(e)->0, rows));
            let asks = test_place(c.name@, c.args@.len());
            let p = percent_in(at, c);
            lemma_outcomes(q, t, e, c, rows);
            lemma_one_gives(q, t, e, c, rows, v);
            lemma_by_type(at, e, c, n, xs, told_ps(q, t, said(e)->0, rows), limit_of(at, c), p);
            lemma_gives_told(at, e, c, n, asks, limit_of(at, c), p, xs, ps, v);
            lemma_gives_of_each(at, e, c, xs, ps, Ok(v));
        }
    }
}

/// What a module's aggregate gives of a group is what KQL's may give of it.
pub(in crate::kql) proof fn lemma_said_of(
    q: Asked,
    t: Tabled,
    ask: Said,
    a: means_as::Aggregate,
    made: Made,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
)
    requires
        is_asked(ask),
        is_read(a, ask, made),
        made_ty(made) == reads_ty(q, t, ask),
        is_whole(made, ask),
        fits_type(ask.which, read_type(on_row(q, t, Seq::empty()), ask)),
        ask.value is Some ==> reads_freely(t),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, ask, (#[trigger] rows[i]).row),
        is_given(
            q.env,
            a,
            rows,
            counted(rows, members, reads_where(q, t, ask)),
            reads_what(q, t, ask),
            v,
        ),
        is_mean(ask.which, reads_ty(q, t, ask)) ==> members.len() > 0 && ask.test is None,
        ask.which is Percentile ==> guesses_no_null(q.env),
    ensures
        ask_says(q, t, rows_at(bare_rows(rows), members), ask, finish_of(q, t, ask, v)),
        reads_ty(q, t, ask) == Type::Str && gives_read(ask.which) ==> !(one(
            finish_of(q, t, ask, v),
        ) is Missing),
        is_ready(ask.which, reads_ty(q, t, ask), v),
{
    let few = rows_at(bare_rows(rows), members);
    let read = counted(rows, members, reads_where(q, t, ask));
    let exact = choose|exact: Value| #[trigger]
        is_said(q.env, a, rows, read, reads_what(q, t, ask), exact) && (v == exact || (
        a.estimate is Some && exists|site: Site| #[trigger] (q.env.estimates)(site, exact) == v));
    lemma_what_reads(q, t, ask);
    if let Some(f) = reads_what(q, t, ask) {
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, read.len()) && {
                let every = order.map_values(|i: int| one(f(rows[read[i]].row)));
                exact == aggregated(q.env, a, every, present(every))
            };
        lemma_reads_some(q, t, ask, a, made, rows, members, order, exact, v);
    } else {
        lemma_reads_none(q, t, ask, a, made, rows, members, v);
    }
}

/// Where it reads a value of each row it is none that counts them.
proof fn lemma_what_reads(q: Asked, t: Tabled, ask: Said)
    ensures
        reads_what(q, t, ask) is Some <==> ask.value is Some,
{
}

/// An aggregate that counts the rows is no estimate, and has no order to read.
proof fn lemma_reads_none(
    q: Asked,
    t: Tabled,
    ask: Said,
    a: means_as::Aggregate,
    made: Made,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
)
    requires
        ask.which is Rows && ask.value is None,
        is_read(a, ask, made),
        fits_type(ask.which, reads_ty(q, t, ask)),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, ask, (#[trigger] rows[i]).row),
        is_given(
            q.env,
            a,
            rows,
            counted(rows, members, reads_where(q, t, ask)),
            reads_what(q, t, ask),
            v,
        ),
    ensures
        ask_says(q, t, rows_at(bare_rows(rows), members), ask, v),
{
    let few = rows_at(bare_rows(rows), members);
    let n = members.len();
    let stays = |i: int| kept_at(q, t, ask, few[i]);
    let all = places(n);
    let turned = in_order_of(few, all);
    lemma_reads_at(q, t, ask, rows, members);
    assert(is_order(all, few.len()));
    assert(turned =~= few);
    assert forall|i: int| 0 <= i < n implies has_its_own(q, t, ask, #[trigger] few[i]) by {
        assert(few[i] == rows[members[i]].row);
    }
    let ps = told_ps(q, t, ask, few);
    lemma_keeps_same(q, t, ask, few);
    lemma_kept_at(places(n), keeps(ps), stays);
    assert(kept_rows(n, ps).len() == counted(rows, members, reads_where(q, t, ask)).len());
    lemma_says(q, t, ask, few, all, v);
}

/// Its test at the rows, where it has one.
pub(in crate::kql) open spec fn told_ps(
    q: Asked,
    t: Tabled,
    ask: Said,
    rows: Seq<Record>,
) -> Option<Seq<Fate<Truth>>> {
    if ask.test is Some {
        Some(ps_of(q, t, ask, rows))
    } else {
        None
    }
}

/// The rows that the test keeps are those that it is true of.
proof fn lemma_keeps_same(q: Asked, t: Tabled, ask: Said, rows: Seq<Record>)
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] keeps(told_ps(q, t, ask, rows))(i) <==> kept_at(
                q,
                t,
                ask,
                rows[i],
            )),
{
}

/// One that reads values reads those that the test keeps in the order the module does, and then
/// the others.
proof fn lemma_reads_some(
    q: Asked,
    t: Tabled,
    ask: Said,
    a: means_as::Aggregate,
    made: Made,
    rows: Tuples,
    members: Seq<int>,
    order: Seq<int>,
    exact: Value,
    v: Value,
)
    requires
        is_asked(ask),
        ask.value is Some && !(ask.which is Rows),
        is_read(a, ask, made),
        made_ty(made) == reads_ty(q, t, ask),
        fits_type(ask.which, read_type(on_row(q, t, Seq::empty()), ask)),
        reads_freely(t),
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, ask, (#[trigger] rows[i]).row),
        is_order(order, counted(rows, members, reads_where(q, t, ask)).len()),
        ({
            let read = counted(rows, members, reads_where(q, t, ask));
            let every = order.map_values(
                |i: int| one((reads_what(q, t, ask)->0)(rows[read[i]].row)),
            );
            exact == aggregated(q.env, a, every, present(every))
        }),
        v == exact || (a.estimate is Some && exists|site: Site| #[trigger]
            (q.env.estimates)(site, exact) == v),
        is_mean(ask.which, reads_ty(q, t, ask)) ==> members.len() > 0 && ask.test is None,
        ask.which is Percentile ==> guesses_no_null(q.env),
    ensures
        ask_says(q, t, rows_at(bare_rows(rows), members), ask, finish_of(q, t, ask, v)),
        reads_ty(q, t, ask) == Type::Str && gives_read(ask.which) ==> !(one(
            finish_of(q, t, ask, v),
        ) is Missing),
        is_ready(ask.which, reads_ty(q, t, ask), v),
{
    let few = rows_at(bare_rows(rows), members);
    let n = members.len();
    let stays = |i: int| kept_at(q, t, ask, few[i]);
    let read = counted(rows, members, reads_where(q, t, ask));
    let all = whole_order(n, stays, order);
    let turned = in_order_of(few, all);
    let every = order.map_values(|i: int| one((reads_what(q, t, ask)->0)(rows[read[i]].row)));
    lemma_reads_at(q, t, ask, rows, members);
    assert(is_order(order, kept(n, stays).len()));
    lemma_whole_order(n, stays, order);
    assert(is_order(all, few.len()));
    assert forall|i: int| 0 <= i < n implies has_its_own(q, t, ask, #[trigger] turned[i]) by {
        assert(0 <= all[i] < n);
        assert(turned[i] == rows[members[all[i]]].row);
    }
    let ps = told_ps(q, t, ask, turned);
    let xs = xs_of(q, t, ask, turned);
    lemma_keeps_same(q, t, ask, turned);
    assert forall|i: int| 0 <= i < n implies (#[trigger] keeps(ps)(i) <==> i < order.len()) by {
        assert(turned[i] == few[all[i]]);
        assert(stays(all[i]) <==> i < order.len());
    }
    lemma_first_places(n, order.len(), keeps(ps));
    let places_kept = kept_rows(n, ps);
    assert(places_kept == places(order.len()));
    let got = places_kept.map_values(|i: int| xs[i]->Ok_0);
    lemma_every(q, t, ask, rows, members, order);
    let (which, ty) = (ask.which, reads_ty(q, t, ask));
    assert forall|i: int| 0 <= i < order.len() implies {
        &&& #[trigger] every[i] == read_as(which, ty, xs[i]->Ok_0)
        &&& takes_read(which, every[i])
        &&& one(xs[i]->Ok_0) == xs[i]->Ok_0
        &&& is_mean(which, ty) ==> !(xs[i]->Ok_0 is Missing)
    } by {
        assert(taken_well(q, t, ask, every[i], xs[i]->Ok_0));
    }
    assert(got.map_values(|v: Value| read_as(which, ty, v)) =~= every);
    if is_mean(which, ty) {
        lemma_all_stay(members, |i: int| true);
        assert(read.len() == members.len());
        assert(got[0] == xs[0]->Ok_0);
    }
    assert(present_at(xs, places_kept) == present(got));
    lemma_exact(q, a, ask, made, got, every, exact, v);
    let u = finish_of(q, t, ask, v);
    if ty == Type::Str && gives_read(which) {
        lemma_text_there(q, which, got.len(), got, ask.most, u);
    }
    lemma_says(q, t, ask, few, all, u);
}

/// The first values in that order are those that the module reads, each as it is taken.
#[verifier::spinoff_prover]
proof fn lemma_every(
    q: Asked,
    t: Tabled,
    ask: Said,
    rows: Tuples,
    members: Seq<int>,
    order: Seq<int>,
)
    requires
        ask.value is Some,
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> has_its_own(q, t, ask, (#[trigger] rows[i]).row),
        is_order(order, counted(rows, members, reads_where(q, t, ask)).len()),
    ensures
        ({
            let few = rows_at(bare_rows(rows), members);
            let stays = |i: int| kept_at(q, t, ask, few[i]);
            let read = counted(rows, members, reads_where(q, t, ask));
            let turned = in_order_of(few, whole_order(members.len(), stays, order));
            let every = order.map_values(
                |i: int| one((reads_what(q, t, ask)->0)(rows[read[i]].row)),
            );
            &&& order.len() <= turned.len()
            &&& forall|i: int|
                0 <= i < order.len() ==> taken_well(
                    q,
                    t,
                    ask,
                    #[trigger] every[i],
                    xs_of(q, t, ask, turned)[i]->Ok_0,
                )
        }),
{
    let few = rows_at(bare_rows(rows), members);
    let stays = |i: int| kept_at(q, t, ask, few[i]);
    let n = members.len();
    let read = counted(rows, members, reads_where(q, t, ask));
    let all = whole_order(n, stays, order);
    let turned = in_order_of(few, all);
    let f = reads_what(q, t, ask)->0;
    let every = order.map_values(|i: int| one(f(rows[read[i]].row)));
    lemma_reads_at(q, t, ask, rows, members);
    lemma_sides(n, stays);
    lemma_whole_order(n, stays, order);
    assert forall|i: int| 0 <= i < order.len() implies {
        &&& #[trigger] every[i] == one(f(turned[i]))
        &&& has_its_own(q, t, ask, turned[i])
    } by {
        let k = order[i];
        assert(0 <= k < read.len());
        assert(all[i] == kept(n, stays)[k]);
        assert(read[k] == members[all[i]]);
        assert(turned[i] == rows[read[k]].row);
    }
    let xs = xs_of(q, t, ask, turned);
    assert forall|i: int| 0 <= i < order.len() implies taken_well(
        q,
        t,
        ask,
        #[trigger] every[i],
        xs[i]->Ok_0,
    ) by {
        lemma_taken_well(q, t, ask, turned[i]);
        assert(xs[i]->Ok_0 == read_at(q, t, ask, turned[i]));
    }
}

/// Whether what the module reads of a row is its value of KQL's, as the aggregate takes it.
spec fn taken_well(q: Asked, t: Tabled, ask: Said, read: Value, x: Value) -> bool {
    &&& read == read_as(ask.which, reads_ty(q, t, ask), x)
    &&& takes_read(ask.which, read)
    &&& one(x) == x
    &&& is_mean(ask.which, reads_ty(q, t, ask)) ==> !(x is Missing)
}

/// What is read of one row is its value of KQL's, as the aggregate takes it.
proof fn lemma_taken_well(q: Asked, t: Tabled, ask: Said, row: Record)
    requires
        ask.value is Some,
        has_its_own(q, t, ask, row),
    ensures
        taken_well(q, t, ask, one((reads_what(q, t, ask)->0)(row)), read_at(q, t, ask, row)),
{
}

/// The rows that it reads are those at the places that its test keeps.
proof fn lemma_reads_at(q: Asked, t: Tabled, ask: Said, rows: Tuples, members: Seq<int>)
    requires
        forall|i: int| 0 <= i < members.len() ==> 0 <= #[trigger] members[i] < rows.len(),
    ensures
        ({
            let few = rows_at(bare_rows(rows), members);
            let stays = |i: int| kept_at(q, t, ask, few[i]);
            let read = counted(rows, members, reads_where(q, t, ask));
            read == kept(members.len(), stays).map_values(|i: int| members[i])
        }),
{
    let few = rows_at(bare_rows(rows), members);
    let stays = |i: int| kept_at(q, t, ask, few[i]);
    let n = members.len();
    if let Some(says) = reads_where(q, t, ask) {
        let a = |i: int| says(rows[i].row);
        assert forall|i: int| 0 <= i < n implies a(#[trigger] members[i]) == stays(i) by {
            assert(few[i] == rows[members[i]].row);
        }
        lemma_kept_at(members, a, stays);
        assert(counted(rows, members, Some(says)) =~= members.filter(a));
    } else {
        lemma_all_stay(places(n), stays);
        assert(places(n).map_values(|i: int| members[i]) =~= members);
    }
}

// ------------------------------------------------------------------ what is said of it as asked
/// An order of the rows, and what the aggregate gives of them so.
proof fn lemma_says(q: Asked, t: Tabled, ask: Said, rows: Seq<Record>, order: Seq<int>, v: Value)
    requires
        fits_type(ask.which, reads_ty(q, t, ask)),
        is_order(order, rows.len()),
        reads_freely(t) || order == places(rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> has_its_own(q, t, ask, #[trigger] in_order_of(rows, order)[i]),
        gives_of(
            q,
            ask.which,
            reads_ty(q, t, ask),
            kept_rows(rows.len(), told_ps(q, t, ask, in_order_of(rows, order))).len(),
            present_at(
                xs_of(q, t, ask, in_order_of(rows, order)),
                kept_rows(rows.len(), told_ps(q, t, ask, in_order_of(rows, order))),
            ),
            ask.most,
            v,
        ),
    ensures
        ask_says(q, t, rows, ask, v),
{
    let turned = in_order_of(rows, order);
    assert(turned.len() == rows.len());
}

/// Of no rows, the count is 0.
pub(in crate::kql) proof fn lemma_counts_none(q: Asked, t: Tabled, of: Said)
    requires
        of.which is Rows,
        of.value is None,
        of.test is None,
    ensures
        ask_says(q, t, Seq::empty(), of, Value::Int(0)),
{
    let none = Seq::<Record>::empty();
    let order = Seq::<int>::empty();
    assert(places(0) =~= order);
    assert(is_order(order, 0));
    assert(in_order_of(none, order) =~= none);
    assert(kept_rows(0, told_ps(q, t, of, none)).len() == 0);
}

/// What may be said of what an aggregate asks is what KQL may give of it.
pub(in crate::kql) proof fn lemma_asked_gives(
    q: Asked,
    t: Tabled,
    e: Expr,
    rows: Seq<Record>,
    v: Value,
)
    requires
        said(e) is Some,
        ask_says(q, t, rows, said(e)->0, v),
    ensures
        in_some_order(q, t, rows, e)(Ok(v)),
{
    let ask = said(e)->0;
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, rows.len()) && (reads_freely(t) || order == places(rows.len())) && {
            let turned = in_order_of(rows, order);
            &&& forall|i: int|
                0 <= i < turned.len() ==> has_its_own(q, t, ask, #[trigger] turned[i])
            &&& gives_of(
                q,
                ask.which,
                reads_ty(q, t, ask),
                kept_rows(turned.len(), told_ps(q, t, ask, turned)).len(),
                present_at(
                    xs_of(q, t, ask, turned),
                    kept_rows(turned.len(), told_ps(q, t, ask, turned)),
                ),
                ask.most,
                v,
            )
        };
    lemma_aggregate_gives(q, t, e, in_order_of(rows, order), v);
}

/// What a percentile gives is the percentile of what it reads.
pub(in crate::kql) proof fn lemma_gives_percentiles(q: Asked)
    ensures
        super::super::around::percentiles::gives_percentiles(q),
{
}

} // verus!
