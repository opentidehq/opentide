//! `percentiles(x, p, …)` as one `percentile(x, p)` for each of its columns (#5243). Each ask
//! reads the rows in an order of its own, and a percentile sorts what it reads.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, is_order};
use opentide_semantics::value::{Record, Value};
use opentide_semantics::words::Method;
use opentide_semantics::{aggregate::percentile, function::sorted};
use vstd::prelude::*;

use super::super::grouped::{
    Beside, Said, argument_at, ask_says, gives_of, has_its_own, percent_at, reads_ty, result_type,
    told_ps, xs_of,
};
use super::super::meaning::tables::grouped::{
    aggregate_type, estimated, first_type, in_order, keeps, kept_rows, member, of_group, places,
    present_at, several_of, types_given, values_at,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::tables::rows::{reads_freely, in_order_of};
use super::super::meaning::{Asked, Tabled, constant, type_of, value};
use super::super::tabular::asks::Which;
use super::super::tree::{Argument, Call, Expr, Item, Says};
use super::super::types::Type;
use crate::yaral::medians::{lemma_sorted_turned, stand};
use crate::yaral::totals::{are_apart, lemma_turned, turned_to};

verus! {

/// What the column with this number of a `percentiles` asks: one `percentile`.
pub(in crate::kql) open spec fn percentile_said(c: Call, i: int) -> Option<Said> {
    if c.name@ == "percentiles"@ && 0 <= i < c.args@.len() - 1 && argument_at(c, 0) is Some
        && percent_at(c, i + 1) is Some {
        Some(
            Said {
                which: Which::Percentile,
                value: argument_at(c, 0),
                test: None,
                most: Beside::Percent(percent_at(c, i + 1)->0),
            },
        )
    } else {
        None
    }
}

/// The type of one `percentile`.
#[verifier::spinoff_prover]
proof fn lemma_percentile_type(ty: Type)
    ensures
        aggregate_type("percentile"@, ty) == result_type(Which::Percentile, ty),
{
    reveal(aggregate_type);
    reveal_strlit("percentile");
    reveal_strlit("count");
    reveal_strlit("countif");
    reveal_strlit("dcount");
    reveal_strlit("dcountif");
    reveal_strlit("count_distinct");
    reveal_strlit("count_distinctif");
    reveal_strlit("avg");
    reveal_strlit("avgif");
    reveal_strlit("anyif");
    reveal_strlit("take_anyif");
    reveal_strlit("any");
    reveal_strlit("take_any");
    reveal_strlit("stdev");
    reveal_strlit("stdevif");
    reveal_strlit("stdevp");
    reveal_strlit("variance");
    reveal_strlit("varianceif");
    reveal_strlit("variancep");
    reveal_strlit("variancepif");
    reveal_strlit("make_list");
    reveal_strlit("makelist");
    reveal_strlit("make_list_if");
    reveal_strlit("make_set");
    reveal_strlit("makeset");
    reveal_strlit("make_set_if");
    reveal_strlit("sum");
    reveal_strlit("sumif");
}

proof fn lemma_group_first_type(q: Asked, t: Tabled, e: Expr, c: Call, x: Expr)
    requires
        e.says == Says::Call(c),
        c.args@.len() >= 1,
        c.args@[0] == Argument::Of(x),
    ensures
        first_type(of_group(q, t, Seq::empty()), e) == type_of(on_row(q, t, Seq::empty()), x),
{
    reveal(first_type);
    assert(member(of_group(q, t, Seq::empty()), Seq::empty()) == on_row(q, t, Seq::empty()));
}

#[verifier::spinoff_prover]
proof fn lemma_percentiles_given_types(q: Asked, t: Tabled, keys: Seq<Item>, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        c.name@ == "percentiles"@,
    ensures
        types_given(q, t, keys, e) == Seq::new(
            (c.args@.len() - 1) as nat,
            |i: int| aggregate_type("percentile"@, first_type(of_group(q, t, Seq::empty()), e)),
        ),
{
    reveal(types_given);
}

/// Each column of a `percentiles` has the type that its one `percentile` has.
pub(in crate::kql) proof fn lemma_percentiles_types(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    e: Expr,
    c: Call,
)
    requires
        e.says == Says::Call(c),
        c.name@ == "percentiles"@,
        c.args@.len() >= 1,
    ensures
        types_given(q, t, keys, e).len() == c.args@.len() - 1,
        forall|i: int|
            0 <= i < c.args@.len() - 1 && #[trigger] percentile_said(c, i) is Some ==> types_given(
                q,
                t,
                keys,
                e,
            )[i] == result_type(Which::Percentile, reads_ty(q, t, percentile_said(c, i)->0)),
{
    let at = of_group(q, t, Seq::empty());
    let ty = first_type(at, e);
    assert forall|i: int|
        0 <= i < c.args@.len() - 1 && #[trigger] percentile_said(
            c,
            i,
        ) is Some implies aggregate_type("percentile"@, ty) == result_type(
        Which::Percentile,
        reads_ty(q, t, percentile_said(c, i)->0),
    ) by {
        let x = argument_at(c, 0)->0;
        assert(c.args@[0] == Argument::Of(x));
        lemma_group_first_type(q, t, e, c, x);
        lemma_percentile_type(ty);
    }
    lemma_percentiles_given_types(q, t, keys, e, c);
}

/// The percentile of some values.
pub(in crate::kql) open spec fn percentile_of(
    q: Asked,
    values: Seq<Value>,
    p: Value,
    v: Value,
) -> bool {
    if values.len() == 0 {
        v is Missing
    } else {
        estimated(q, percentile(in_order(values), p, Method::Nearest))(Ok(v))
    }
}

/// What [`gives_of`] says of a percentile.
pub(in crate::kql) open spec fn gives_percentiles(q: Asked) -> bool {
    forall|ty: Type, many: nat, values: Seq<Value>, most: Beside, v: Value| #[trigger]
        gives_of(q, Which::Percentile, ty, many, values, most, v) && most is Percent
            ==> percentile_of(q, values, most->Percent_0, v)
}

/// What a percentile reads of some rows.
spec fn read_of_rows(q: Asked, t: Tabled, of: Said, rows: Seq<Record>) -> Seq<Value> {
    xs_of(q, t, of, rows).map_values(|x: Fate<Value>| x->Ok_0)
}

/// Whether the rows may come in another order with another percentile to show for it: two of
/// what is read stand alike and are not one, as `0.0` and `-0.0` do.
pub(in crate::kql) open spec fn reads_apart(
    q: Asked,
    t: Tabled,
    of: Said,
    rows: Seq<Record>,
) -> bool {
    are_apart(xs_of(q, t, of, rows).map_values(|x: Fate<Value>| x->Ok_0))
}

proof fn lemma_filter_counts(a: Seq<Value>, f: spec_fn(Value) -> bool, x: Value)
    ensures
        a.filter(f).to_multiset().count(x) == if f(x) {
            a.to_multiset().count(x)
        } else {
            0
        },
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    reveal(Seq::filter);
    if a.len() > 0 {
        let front = a.drop_last();
        lemma_filter_counts(front, f, x);
        assert(front.push(a.last()) =~= a);
    } else {
        assert(a.filter(f) =~= a);
    }
}

/// All places are kept where there is no test.
proof fn lemma_all_kept(n: nat)
    ensures
        kept_rows(n, None) == places(n),
    decreases n,
{
    reveal(Seq::filter);
    if n > 0 {
        lemma_all_kept((n - 1) as nat);
        assert(places(n).drop_last() =~= places((n - 1) as nat));
    }
    assert(kept_rows(n, None) =~= places(n));
}

/// The values that are not null, sorted, are the same in every order of the rows.
proof fn lemma_any_order_sorts(raw: Seq<Value>, order: Seq<int>)
    requires
        is_order(order, raw.len()),
        are_apart(raw),
    ensures
        ({
            let there = |v: Value| !(v is Missing);
            in_order(turned_to(raw, order).filter(there)) == in_order(raw.filter(there))
        }),
{
    let there = |v: Value| !(v is Missing);
    let (a, b) = (raw.filter(there), turned_to(raw, order).filter(there));
    lemma_turned(raw, order);
    assert forall|x: Value| #[trigger] a.to_multiset().count(x) == b.to_multiset().count(x) by {
        lemma_filter_counts(raw, there, x);
        lemma_filter_counts(turned_to(raw, order), there, x);
    }
    assert(a.to_multiset() =~= b.to_multiset());
    assert(are_apart(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies raw.contains(#[trigger] a[i]) by {
            raw.lemma_filter_contains_rev(there, a[i]);
        }
    }
    lemma_sorted_turned(a, b);
    let by = |x: Value, y: Value|
        opentide_semantics::value::keys(
            opentide_semantics::value::key(x),
            opentide_semantics::value::key(y),
        );
    assert(by =~= stand());
    assert(in_order(a) =~= sorted(a, stand()));
    assert(in_order(b) =~= sorted(b, stand()));
}

/// What each ask may say of its column, `percentiles` may give in one row.
pub(in crate::kql) proof fn lemma_percentiles_given(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    e: Expr,
    c: Call,
    rows: Seq<Record>,
    vals: Seq<Value>,
)
    requires
        e.says == Says::Call(c),
        c.name@ == "percentiles"@,
        c.args@.len() >= 2,
        vals.len() == c.args@.len() - 1,
        forall|i: int| 0 <= i < vals.len() ==> #[trigger] percentile_said(c, i) is Some,
        forall|i: int|
            0 <= i < vals.len() ==> ask_says(
                q,
                t,
                rows,
                percentile_said(c, i)->0,
                #[trigger] vals[i],
            ),
        forall|j: int|
            0 <= j < rows.len() ==> has_its_own(q, t, percentile_said(c, 0)->0, #[trigger] rows[j]),
        reads_freely(t) ==> reads_apart(q, t, percentile_said(c, 0)->0, rows),
        gives_percentiles(q),
    ensures
        exists|xs: Seq<Fate<Value>>| #[trigger]
            several_of(of_group(q, t, rows), t, keys, e, xs, Ok(vals)),
{
    let of = percentile_said(c, 0)->0;
    let n = rows.len();
    let at = of_group(q, t, rows);
    let xs = xs_of(q, t, of, rows);
    let x = argument_at(c, 0)->0;
    assert(percentile_said(c, 0) is Some) by {
        let i = 0int;
        assert(percentile_said(c, i) is Some);
    }
    assert(c.args@[0] == Argument::Of(x));
    assert(values_at(at, e, 0, xs)) by {
        reveal(values_at);
        assert forall|j: int| 0 <= j < n implies value(on_row(q, t, rows[j]), x)(
            #[trigger] xs[j],
        ) by {
            assert(has_its_own(q, t, of, rows[j]));
        }
        assert forall|j: int| 0 <= j < n implies #[trigger] member(at, rows[j]) == on_row(
            q,
            t,
            rows[j],
        ) by {}
    }
    assert(!(exists|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]) is Err));
    lemma_all_kept(n);
    let there = |v: Value| !(v is Missing);
    let raw = read_of_rows(q, t, of, rows);
    assert(places(n).map_values(|j: int| xs[j]->Ok_0) =~= raw);
    let values = present_at(xs, kept_rows(n, None));
    assert(values == raw.filter(there));
    assert forall|i: int| 0 <= i < vals.len() implies percentile_of(
        q,
        values,
        percent_at(c, i + 1)->0,
        #[trigger] vals[i],
    ) by {
        assert(percentile_said(c, i) is Some);
        let mine = percentile_said(c, i)->0;
        assert(ask_says(q, t, rows, mine, vals[i]));
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, rows.len()) && (reads_freely(t) || order == places(rows.len())) && {
                let turned = in_order_of(rows, order);
                &&& forall|j: int|
                    0 <= j < turned.len() ==> has_its_own(q, t, mine, #[trigger] turned[j])
                &&& gives_of(
                    q,
                    mine.which,
                    reads_ty(q, t, mine),
                    kept_rows(turned.len(), told_ps(q, t, mine, turned)).len(),
                    present_at(
                        xs_of(q, t, mine, turned),
                        kept_rows(turned.len(), told_ps(q, t, mine, turned)),
                    ),
                    mine.most,
                    vals[i],
                )
            };
        let turned = in_order_of(rows, order);
        let read = read_of_rows(q, t, mine, turned);
        assert(kept_rows(turned.len(), told_ps(q, t, mine, turned)) == kept_rows(n, None));
        assert(places(n).map_values(|j: int| xs_of(q, t, mine, turned)[j]->Ok_0) =~= read);
        let theirs = present_at(xs_of(q, t, mine, turned), kept_rows(n, None));
        assert(theirs == read.filter(there));
        assert(percentile_of(q, theirs, percent_at(c, i + 1)->0, vals[i]));
        if reads_freely(t) {
            assert(read =~= turned_to(raw, order));
            lemma_any_order_sorts(raw, order);
            lemma_turned(raw, order);
            assert(theirs.len() == values.len()) by {
                lemma_sorted_len(theirs);
                lemma_sorted_len(values);
            }
        } else {
            assert(turned =~= rows);
            assert(read =~= raw);
        }
    }
    assert forall|i: int| 0 <= i < vals.len() implies match c.args@[i + 1] {
        Argument::Of(a) => match constant(member(q, Seq::empty()), a) {
            Some(p) => if values.len() == 0 {
                vals[i] == Value::Missing
            } else {
                estimated(at, percentile(in_order(values), p, Method::Nearest))(
                    Ok(#[trigger] vals[i]),
                )
            },
            None => true,
        },
        _ => true,
    } by {
        assert(percentile_said(c, i) is Some);
        assert(percentile_of(q, values, percent_at(c, i + 1)->0, vals[i]));
        if values.len() > 0 {
            let p = percent_at(c, i + 1)->0;
            assert(estimated(at, percentile(in_order(values), p, Method::Nearest)) =~= estimated(
                q,
                percentile(in_order(values), p, Method::Nearest),
            ));
        }
    }
    assert(several_of(at, t, keys, e, xs, Ok(vals)));
}

/// Sorting keeps the count.
proof fn lemma_sorted_len(of: Seq<Value>)
    ensures
        in_order(of).len() == of.len(),
{
    crate::yaral::medians::lemma_sorted_len(of);
}

} // verus!
