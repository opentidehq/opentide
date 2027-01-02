//! The least and the greatest of the numbers a field holds: `min()` and `max()`. The module's
//! aggregate reads the values in an order that the engine picks for it, and the meaning in the
//! order of the node; the least and the greatest are the same number in both, though not
//! always the same value (a whole number and the double that equals it are two values, one key).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregated, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, key, keys, numbers, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, Layout, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::stages::aggregates::{self, bare, numbers_of, shows};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::{OneField, Reading, alone, plain_in};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::orders::plain;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Asked as Stated, Event, Events, number_of, there};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_field_settled, settled};
#[cfg(verus_keep_ghost)]
use super::folds::{Said, folded, grouped_row, read_from, says_at, says_of};
#[cfg(verus_keep_ghost)]
use super::folds_count::a_row_of_none;
#[cfg(verus_keep_ghost)]
use super::folds_list::{Worth, gives_by, said_by};
#[cfg(verus_keep_ghost)]
use super::folds_mean::{mean_or_none, says_mean};
#[cfg(verus_keep_ghost)]
use super::folds_row::{lemma_value_flows, one_column};
#[cfg(verus_keep_ghost)]
use super::sort_page::lemma_numbers;
#[cfg(verus_keep_ghost)]
use super::sort_reads::{reads_as, settled_says};
#[cfg(verus_keep_ghost)]
use super::ways::{by_keys, number_key};
#[cfg(verus_keep_ghost)]
use super::{May, Shape, arranged, asked, behind, events, fit, flows, sound};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, lemma_aggregate_says, says_aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_absent, lemma_there, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::folded::{
    every, group_at, group_own, lemma_exact_of_values, lemma_read_order, read_in, read_order,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

verus! {

/// The number that a key is.
pub open spec fn num(k: Key) -> int {
    match k {
        Key::Number(n) => n,
        _ => 0,
    }
}

/// The values of some places, in an order.
pub open spec fn through(order: Seq<int>, base: Seq<Value>) -> Seq<Value> {
    order.map_values(|i: int| base[i])
}

/// Whether every value has a number for its key.
pub open spec fn all_numbers(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> key(#[trigger] xs[i]) is Number
}

/// Whether a value is a whole number, a double or none.
pub open spec fn a_number(v: Value) -> bool {
    v is Int || v is Real || v is Missing
}

/// What the order of two keys that are numbers is.
proof fn lemma_keys_numbers(a: int, b: int)
    ensures
        keys(Key::Number(a), Key::Number(b)) == numbers(a, b),
{
    reveal_with_fuel(keys, 2);
}

/// The least or the greatest of numbers is one of them, and no other is further.
pub proof fn lemma_extreme_best(xs: Seq<Value>, g: bool)
    requires
        all_numbers(xs),
        xs.len() > 0,
    ensures
        xs.contains(extreme(xs, g)),
        key(extreme(xs, g)) is Number,
        forall|i: int|
            0 <= i < xs.len() ==> if g {
                num(key(#[trigger] xs[i])) <= num(key(extreme(xs, g)))
            } else {
                num(key(xs[i])) >= num(key(extreme(xs, g)))
            },
    decreases xs.len(),
{
    reveal_with_fuel(extreme, 2);
    if xs.len() == 1 {
        assert(xs[0] == extreme(xs, g));
        assert(xs.contains(xs[0]));
    } else {
        let rest = xs.drop_last();
        assert(all_numbers(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies key(#[trigger] rest[i]) is Number by {
                assert(rest[i] == xs[i]);
            }
        }
        lemma_extreme_best(rest, g);
        let best = extreme(rest, g);
        let last = xs.last();
        assert(key(last) is Number) by {
            assert(xs[xs.len() - 1] == last);
        }
        assert(rest.contains(best));
        let (a, b) = (num(key(last)), num(key(best)));
        lemma_keys_numbers(a, b);
        let stands = keys(key(last), key(best));
        assert(stands == numbers(a, b));
        let r = extreme(xs, g);
        assert(r == if (g && stands is After) || (!g && stands is Before) {
            last
        } else {
            best
        });
        assert forall|i: int| 0 <= i < xs.len() implies if g {
            num(key(#[trigger] xs[i])) <= num(key(r))
        } else {
            num(key(xs[i])) >= num(key(r))
        } by {
            if i < rest.len() {
                assert(rest[i] == xs[i]);
            } else {
                assert(xs[i] == last);
            }
        }
        if r == last {
            assert(xs.contains(last)) by {
                assert(xs[xs.len() - 1] == last);
            }
        } else {
            assert(r == best);
            let k = choose|k: int| 0 <= k < rest.len() && rest[k] == best;
            assert(xs[k] == best);
        }
    }
}

/// The same numbers, in whatever order, have one least and one greatest.
pub proof fn lemma_extreme_same_items(xs: Seq<Value>, ys: Seq<Value>, g: bool)
    requires
        all_numbers(xs),
        all_numbers(ys),
        forall|v: Value| xs.contains(v) <==> ys.contains(v),
    ensures
        key(extreme(xs, g)) == key(extreme(ys, g)),
{
    if xs.len() == 0 {
        assert(ys.len() == 0) by {
            if ys.len() > 0 {
                assert(ys.contains(ys[0]));
                assert(xs.contains(ys[0]));
            }
        }
        reveal_with_fuel(extreme, 1);
    } else {
        assert(ys.len() > 0) by {
            assert(xs.contains(xs[0]));
            assert(ys.contains(xs[0]));
        }
        lemma_extreme_best(xs, g);
        lemma_extreme_best(ys, g);
        let (r, s) = (extreme(xs, g), extreme(ys, g));
        assert(ys.contains(r));
        assert(xs.contains(s));
        let i = choose|i: int| 0 <= i < ys.len() && ys[i] == r;
        let j = choose|j: int| 0 <= j < xs.len() && xs[j] == s;
        assert(num(key(r)) == num(key(s)));
    }
}

/// Values whose keys are those of other values, one by one, have the least and the
/// greatest of the same key.
pub proof fn lemma_extreme_by_keys(xs: Seq<Value>, ys: Seq<Value>, g: bool)
    requires
        xs.len() == ys.len(),
        forall|i: int| 0 <= i < xs.len() ==> key(#[trigger] xs[i]) == key(ys[i]),
    ensures
        key(extreme(xs, g)) == key(extreme(ys, g)),
    decreases xs.len(),
{
    reveal_with_fuel(extreme, 2);
    if xs.len() >= 2 {
        let (rest, more) = (xs.drop_last(), ys.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies key(#[trigger] rest[i]) == key(
            more[i],
        ) by {
            assert(rest[i] == xs[i] && more[i] == ys[i]);
        }
        lemma_extreme_by_keys(rest, more, g);
        assert(key(xs.last()) == key(ys.last())) by {
            assert(xs[xs.len() - 1] == xs.last() && ys[ys.len() - 1] == ys.last());
        }
    } else if xs.len() == 1 {
        assert(key(xs[0]) == key(ys[0]));
    }
}

/// An order of all rows has each of them.
// algebra: replace with `algebra::orders::lemma_is_order` once PR 5 is in
pub proof fn lemma_order_covers(order: Seq<int>, len: nat, x: int)
    requires
        is_order(order, len),
        0 <= x < len,
    ensures
        order.contains(x),
{
    assert(order.no_duplicates());
    order.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, len as int);
    vstd::set_lib::lemma_int_range(0, len as int);
    assert forall|y: int| order.to_set().contains(y) implies #[trigger] all.contains(y) by {
        let k = choose|k: int| 0 <= k < order.len() && order[k] == y;
        assert(0 <= order[k] < len);
    }
    vstd::set_lib::lemma_subset_equality(order.to_set(), all);
    assert(order.to_set().contains(x));
}

/// What a filter leaves of a sequence has what is in the sequence and meets the test.
proof fn lemma_filter_has<A>(s: Seq<A>, p: spec_fn(A) -> bool, x: A)
    ensures
        s.filter(p).contains(x) <==> s.contains(x) && p(x),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        let last = s.last();
        lemma_filter_has(rest, p, x);
        assert(s.contains(x) <==> rest.contains(x) || x == last) by {
            if s.contains(x) {
                let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
                if i < s.len() - 1 {
                    assert(rest[i] == x);
                }
            }
            if rest.contains(x) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
                assert(s[i] == x);
            }
            if x == last {
                assert(s[s.len() - 1] == x);
            }
        }
        let before = rest.filter(p);
        if p(last) {
            assert(s.filter(p) =~= before.push(last));
            assert(s.filter(p).contains(x) <==> before.contains(x) || x == last) by {
                if s.filter(p).contains(x) {
                    let i = choose|i: int| 0 <= i < s.filter(p).len() && s.filter(p)[i] == x;
                    if i < before.len() {
                        assert(before[i] == x);
                    }
                }
                if before.contains(x) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                    assert(s.filter(p)[i] == x);
                }
                if x == last {
                    assert(s.filter(p)[before.len() as int] == x);
                }
            }
        } else {
            assert(s.filter(p) =~= before);
        }
    }
}

/// The values of some places, in an order, that are present: those of any place of the
/// table, whatever the order.
pub proof fn lemma_present_has(order: Seq<int>, base: Seq<Value>, x: Value)
    requires
        is_order(order, base.len()),
    ensures
        present(through(order, base)).contains(x) <==> !(x is Missing) && exists|j: int|
            0 <= j < base.len() && base[j] == x,
{
    let mapped = through(order, base);
    lemma_filter_has(mapped, |v: Value| !(v is Missing), x);
    if mapped.contains(x) {
        let k = choose|k: int| 0 <= k < mapped.len() && mapped[k] == x;
        assert(0 <= order[k] < base.len());
        assert(base[order[k]] == x);
    }
    if exists|j: int| 0 <= j < base.len() && base[j] == x {
        let j = choose|j: int| 0 <= j < base.len() && base[j] == x;
        assert(order.contains(j)) by {
            lemma_order_covers(order, base.len(), j);
        }
        let k = choose|k: int| 0 <= k < order.len() && order[k] == j;
        assert(mapped[k] == x);
    }
}

/// The least and the greatest of the numbers that some values are do not depend on the
/// order in which they are read.
pub proof fn lemma_extreme_orders(base: Seq<Value>, a: Seq<int>, b: Seq<int>, g: bool)
    requires
        is_order(a, base.len()),
        is_order(b, base.len()),
        forall|j: int|
            0 <= j < base.len() && !(base[j] is Missing) ==> key(#[trigger] base[j]) is Number,
    ensures
        key(extreme(present(through(a, base)), g)) == key(extreme(present(through(b, base)), g)),
{
    let (xs, ys) = (present(through(a, base)), present(through(b, base)));
    assert(all_numbers(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies key(#[trigger] xs[i]) is Number by {
            assert(xs.contains(xs[i]));
            lemma_present_has(a, base, xs[i]);
            let j = choose|j: int| 0 <= j < base.len() && base[j] == xs[i];
        }
    }
    assert(all_numbers(ys)) by {
        assert forall|i: int| 0 <= i < ys.len() implies key(#[trigger] ys[i]) is Number by {
            assert(ys.contains(ys[i]));
            lemma_present_has(b, base, ys[i]);
            let j = choose|j: int| 0 <= j < base.len() && base[j] == ys[i];
        }
    }
    assert forall|v: Value| xs.contains(v) <==> ys.contains(v) by {
        lemma_present_has(a, base, v);
        lemma_present_has(b, base, v);
    }
    lemma_extreme_same_items(xs, ys, g);
}

/// What is present of two series of values with the same keys, and the same places that are
/// none, has the same keys.
pub proof fn lemma_present_keys(order: Seq<int>, base: Seq<Value>, other: Seq<Value>)
    requires
        forall|j: int| 0 <= j < order.len() ==> 0 <= #[trigger] order[j] < base.len(),
        base.len() == other.len(),
        forall|j: int|
            0 <= j < base.len() ==> (base[j] is Missing) == (#[trigger] other[j] is Missing),
        forall|j: int|
            0 <= j < base.len() && !(base[j] is Missing) ==> key(#[trigger] base[j]) == key(
                other[j],
            ),
    ensures
        present(through(order, base)).len() == present(through(order, other)).len(),
        forall|k: int|
            0 <= k < present(through(order, base)).len() ==> key(
                #[trigger] present(through(order, base))[k],
            ) == key(present(through(order, other))[k]),
    decreases order.len(),
{
    reveal(Seq::filter);
    let (m, n) = (through(order, base), through(order, other));
    if order.len() > 0 {
        let rest = order.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies 0 <= #[trigger] rest[j] < base.len() by {
            assert(rest[j] == order[j]);
        }
        lemma_present_keys(rest, base, other);
        assert(m.drop_last() =~= through(rest, base));
        assert(n.drop_last() =~= through(rest, other));
        let (u, w) = (present(m.drop_last()), present(n.drop_last()));
        let at = order.last();
        assert(order[order.len() - 1] == at);
        assert(m.last() == base[at] && n.last() == other[at]);
        assert(0 <= at < base.len());
        if !(m.last() is Missing) {
            assert(!(n.last() is Missing));
            assert(present(m) =~= u.push(m.last()));
            assert(present(n) =~= w.push(n.last()));
            assert forall|k: int| 0 <= k < present(m).len() implies key(#[trigger] present(m)[k])
                == key(present(n)[k]) by {
                if k < u.len() {
                    assert(present(m)[k] == u[k] && present(n)[k] == w[k]);
                }
            }
        } else {
            assert(n.last() is Missing);
            assert(present(m) =~= u);
            assert(present(n) =~= w);
        }
    }
}

// ---- What the aggregate and the meaning say
/// What `min()` or `max()` says of the events it reads: a number or none, and, where the
/// values are plain, a number that has the key of the least or the greatest of the numbers.
pub open spec fn says_extreme(f: Text, g: bool) -> Said {
    |e: Env, read: Events, v: Value|
        a_number(v) && (plain_in(read, f) ==> key(v) == key(extreme(numbers_of(read, f), g)))
}

/// What a function that makes a number of a value gives is a whole number, a double or none.
pub(super) proof fn lemma_number_key_shape(v: Value)
    ensures
        a_number(number_key(v)),
        one(number_key(v)) == number_key(v),
{
}

/// What a field of a row that fits holds is no list of one.
pub proof fn lemma_settled_field(names: Names, query: Text, cols: Layout, f: Text)
    requires
        f.len() > 0,
    ensures
        settled_says(names, query, cols, |q: Asked| field(q, f)),
{
    assert forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row) implies {
        let v = field(asked(ground(w), query, cols, here.row), f);
        one(v) == v
    } by {
        lemma_field_settled(ground(w), query, cols, here.row, f);
    }
}

/// What an aggregate that is `min()` or `max()` is read as: its name, its word, the term it
/// reads, and nothing else is written.
pub(super) proof fn lemma_extreme_aggregate(
    j: formal::Json,
    column: Text,
    of: Term,
    g: bool,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        dressed(
            j,
            aggregate_json(
                column,
                if g {
                    Agg::Max(of)
                } else {
                    Agg::Min(of)
                },
            ),
        ),
    ensures
        a.name == column,
        if g {
            a.agg is Max
        } else {
            a.agg is Min
        },
        !a.each,
        a.order is None,
        a.condition is None,
        a.estimate is None,
        a.empty == Some(Value::Missing),
        a.of matches Some(x) && says_term(of.formal(), x),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("min");
    reveal_strlit("estimate");
    reveal_strlit("empty");
    reveal_strlit("skip_missing");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let agg = if g {
        Agg::Max(of)
    } else {
        Agg::Min(of)
    };
    let base = aggregate_json(column, agg);
    let word = if g {
        "max"@
    } else {
        "min"@
    };
    let head = seq![("name"@, formal::Json::Str(column)), ("agg"@, formal::Json::Str(word))];
    let all = head.push(("of"@, of.formal()));
    assert(agg.says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(agg.reads() == Some(of));
    assert(base->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(base, "where"@) is None);
    assert(get(base, "elements"@) is None);
    assert(get(base, "order"@) is None);
    assert(get(base, "max"@) is None);
    assert(get(base, "estimate"@) is None);
    assert(get(base, "empty"@) is None);
    assert(get(base, "skip_missing"@) is None);
    lemma_aggregate_says(j, a);
    assert(get(j, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(base, "where"@));
    assert(get(j, "elements"@) == get(base, "elements"@));
    assert(get(j, "order"@) == get(base, "order"@));
    assert(get(j, "max"@) == get(base, "max"@));
    assert(get(j, "estimate"@) == get(base, "estimate"@));
    assert(get(j, "empty"@) == get(base, "empty"@));
    reveal(form::agg);
}

/// What the meaning reads of the events, the numbers of a field, is what is present of the number
/// that each is.
pub(super) proof fn lemma_numbers_of_present(m: Seq<Value>)
    ensures
        m.filter(|v: Value| there(v)) == present(m),
    decreases m.len(),
{
    reveal(Seq::filter);
    if m.len() > 0 {
        lemma_numbers_of_present(m.drop_last());
    }
}

/// What the module reads of each row, one number or none, as `min()` and `max()` have it.
pub open spec fn extreme_base(g0: Ground, s: Shape, rows: Table, f: Text) -> Seq<Value> {
    Seq::new(
        rows.len(),
        |i: int| one(number_key(field(asked(g0, s.query, s.cols, rows[i].row), f))),
    )
}

/// What the meaning reads of each row: the number that its field is.
pub open spec fn number_base(g0: Ground, s: Shape, rows: Table, f: Text) -> Seq<Value> {
    Seq::new(rows.len(), |i: int| number_of(field(asked(g0, s.query, s.cols, rows[i].row), f)))
}

/// The least or the greatest that the module reads, in the order it picks, says what the meaning
/// says of the events, in any order.
pub proof fn lemma_extreme_said(
    g0: Ground,
    s: Shape,
    rows: Table,
    f: Text,
    g: bool,
    turn: Seq<int>,
    order: Seq<int>,
    env: Env,
    v: Value,
)
    requires
        f.len() > 0,
        is_order(turn, rows.len()),
        is_order(order, rows.len()),
        forall|i: int| 0 <= i < rows.len() ==> fit(g0, s, (#[trigger] rows[i]).row),
        v == extreme(present(through(order, extreme_base(g0, s, rows, f))), g),
    ensures
        says_extreme(f, g)(env, arranged(events(g0, s, rows), turn), v),
{
    let n = rows.len();
    let base = extreme_base(g0, s, rows, f);
    let other = number_base(g0, s, rows, f);
    let read = arranged(events(g0, s, rows), turn);
    let xs = present(through(order, base));
    assert forall|i: int| 0 <= i < n implies a_number(#[trigger] base[i]) by {
        lemma_number_key_shape(field(asked(g0, s.query, s.cols, rows[i].row), f));
    }
    assert(all_numbers(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies key(#[trigger] xs[i]) is Number by {
            assert(xs.contains(xs[i]));
            lemma_present_has(order, base, xs[i]);
            let k = choose|k: int| 0 <= k < n && base[k] == xs[i];
        }
    }
    // The value is a number or none.
    assert(a_number(v)) by {
        if xs.len() == 0 {
            reveal_with_fuel(extreme, 1);
        } else {
            lemma_extreme_best(xs, g);
            let r = extreme(xs, g);
            assert(xs.contains(r));
            lemma_present_has(order, base, r);
            let k = choose|k: int| 0 <= k < n && base[k] == r;
        }
    }
    if plain_in(read, f) {
        assert forall|i: int| 0 <= i < n implies plain(
            field(asked(g0, s.query, s.cols, (#[trigger] rows[i]).row), f),
        ) by {
            lemma_order_covers(turn, n, i);
            let j = choose|j: int| 0 <= j < turn.len() && turn[j] == i;
            assert(read[j] == events(g0, s, rows)[turn[j]]);
            assert(read[j](f) == field(asked(g0, s.query, s.cols, rows[i].row), f));
        }
        assert forall|i: int| 0 <= i < n implies (base[i] is Missing) == (
        #[trigger] other[i] is Missing) && (!(base[i] is Missing) ==> key(base[i]) == key(
            other[i],
        )) by {
            let value = field(asked(g0, s.query, s.cols, rows[i].row), f);
            lemma_numbers(value);
            lemma_number_key_shape(value);
        }
        assert forall|j: int| 0 <= j < n && !(base[j] is Missing) implies key(
            #[trigger] base[j],
        ) is Number by {
            assert(a_number(base[j]));
        }
        assert forall|j: int| 0 <= j < turn.len() implies 0 <= #[trigger] turn[j] < base.len() by {}
        lemma_extreme_orders(base, order, turn, g);
        lemma_present_keys(turn, base, other);
        let (ys, zs) = (present(through(turn, base)), present(through(turn, other)));
        lemma_extreme_by_keys(ys, zs, g);
        let mapped = read.map_values(|e: Event| number_of(e(f)));
        assert(mapped =~= through(turn, other)) by {
            assert forall|j: int| 0 <= j < mapped.len() implies #[trigger] mapped[j] == through(
                turn,
                other,
            )[j] by {
                assert(read[j] == events(g0, s, rows)[turn[j]]);
            }
        }
        lemma_numbers_of_present(mapped);
        assert(numbers_of(read, f) == zs);
    }
}

/// What the term of a field reads, with a function made of it, is what each place of a row
/// that fits has of it.
pub(super) proof fn lemma_reads_gives(
    names: Names,
    s: Shape,
    term: Term,
    f: Text,
    w: World,
    x: means::Term,
    here: Scope,
)
    requires
        has_plans(w, names),
        says_term(term.formal(), x),
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: Asked| field(q, f),
            |e: Env, v: Value| number_key(v),
        ),
        fit(ground(w), s, here.row),
    ensures
        gives(w, x, here, number_key(field(asked(ground(w), s.query, s.cols, here.row), f))),
{
    hide(has_plans);
    hide(crate::cql::flow::sound);
    hide(crate::cql::flow::asked);
    assert(crate::cql::flow::sound(ground(w), s.query, s.cols, here.row));
    assert(worth(w, term, here, number_key(field(asked(ground(w), s.query, s.cols, here.row), f))));
}

/// An aggregate that is `min()` or `max()` of the number of a field says what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_says_extreme(
    names: Names,
    s: Shape,
    j: formal::Json,
    column: Text,
    f: Text,
    term: Term,
    g: bool,
)
    requires
        dressed(
            j,
            aggregate_json(
                column,
                if g {
                    Agg::Max(term)
                } else {
                    Agg::Min(term)
                },
            ),
        ),
        f.len() > 0,
        reads_as(
            names,
            s.query,
            s.cols,
            term,
            |q: Asked| field(q, f),
            |e: Env, v: Value| number_key(v),
        ),
    ensures
        says_of(names, s, j, column, says_extreme(f, g)),
{
    hide(crate::cql::flow::sound);
    hide(crate::cql::meaning::field);
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, says_extreme(f, g), w, a, rows, at) by {
        if has_plans(w, names) && says_aggregate(j, a) && (forall|i: int|
            0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row)) {
            let g0 = ground(w);
            lemma_extreme_aggregate(j, column, term, g, a);
            reveal(opentide_semantics::meaning::agg);
            let value = |row: Record| number_key(field(asked(g0, s.query, s.cols, row), f));
            let good = |row: Record| fit(g0, s, row);
            let x = a.of->Some_0;
            assert forall|here: Scope|
                #![trigger within(here, group_at(at))]
                within(here, group_at(at)) && good(here.row) implies gives(
                w,
                x,
                here,
                value(here.row),
            ) by {
                lemma_reads_gives(names, s, term, f, w, x, here);
            }
            lemma_exact_of_values(w, a, rows, at, value, good);
            lemma_read_order(w.env, rows, at);
            let turn = read_order(w.env, rows, at);
            let own = own_scope(a, group_own(at));
            let made = opentide_semantics::meaning::agg(w, a);
            let found = opentide_semantics::aggregate::exact(
                w.env,
                made,
                rows,
                every(rows.len()),
                group_at(at).site,
                own,
            );
            let v = found->Ok_0.0;
            let order = choose|order: Seq<int>|
                #![trigger read_in(rows, value, order)]
                is_order(order, rows.len()) && v == aggregated(
                    w.env,
                    a,
                    read_in(rows, value, order),
                    present(read_in(rows, value, order)),
                );
            let base = extreme_base(g0, s, rows, f);
            assert(read_in(rows, value, order) =~= through(order, base));
            let xs = present(through(order, base));
            assert(v == extreme(xs, g)) by {
                reveal_with_fuel(extreme, 1);
                reveal_with_fuel(opentide_semantics::aggregate::aggregated, 1);
            }
            assert(is_order(turn, rows.len()));
            lemma_extreme_said(g0, s, rows, f, g, turn, order, w.env, v);
            assert(opentide_semantics::aggregate::aggregate(
                w.env,
                made,
                rows,
                every(rows.len()),
                group_at(at).site,
                group_own(at),
            ) == Ok::<Value, Stop>(v));
        }
    }
}

/// What `min()` or `max()` of a field is as a function: its value is one of a number or none.
pub open spec fn extreme_kind(g: bool) -> OneField {
    if g {
        OneField::Max
    } else {
        OneField::Min
    }
}

/// A grouping that gives the least, the greatest or the mean of the numbers of a field is a
/// flow of the function's stage.
pub(in crate::cql) proof fn lemma_number_flows(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    t: Shape,
    reading: Reading,
    w: Worth,
    name: Text,
)
    requires
        folded(
            j,
            names,
            s,
            may,
            a_row_of_none(),
            grouped_row(seq![column_of(name)], seq![said_by(w)]),
        ),
        name.len() > 0,
        !(w is Count),
        !(w is Latest),
        !(w is Collected),
        !(w is Sum),
        t.cols == one_column(name, true),
        t.by == by_keys(Seq::empty(), false),
        forall|g0: Ground, row: Record| #[trigger] (t.also)(g0, row),
        forall|q: Stated, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == gives_by(w, q, before, name, after),
    ensures
        flows(j, names, t, behind(may, alone(reading))),
{
    let said = said_by(w);
    let of_none = a_row_of_none();
    assert forall|g0: Ground, read: Events, v: Value|
        #![trigger read_from(g0, s, read), said(g0.env, read, v)]
        (read.len() > 0 || of_none(g0.env)) && read_from(g0, s, read) && said(
            g0.env,
            read,
            v,
        ) implies {
        &&& settled(v)
        &&& one_string(v)
        &&& true ==> v is Int || v is Real || v is Missing
        &&& false ==> !(v is Missing)
        &&& forall|e: Event| #[trigger]
            shows(e, name, v) && e(name) == v ==> (reading.gives)(rows_asked(g0), read, seq![e])
    } by {
        let q = rows_asked(g0);
        assert(a_number(v)) by {
            match w {
                Worth::Furthest(f, g) => {
                    assert(says_extreme(f, g)(g0.env, read, v));
                },
                Worth::Mean(f) => {
                    assert(says_mean(f)(g0.env, read, v));
                },
                Worth::Count(..) => {},
                Worth::Latest(_) => {},
                Worth::Collected(..) => {},
                Worth::Sum(_) => {},
            }
        }
        assert(settled(v)) by {
            reveal_with_fuel(one, 2);
        }
        assert forall|e: Event| #[trigger] shows(e, name, v) && e(name) == v implies (
        reading.gives)(q, read, seq![e]) by {
            assert(seq![e][0] == e);
            match w {
                Worth::Furthest(f, g) => {
                    assert(says_extreme(f, g)(g0.env, read, v));
                    let x = extreme(numbers_of(read, f), g);
                    if plain_in(read, f) {
                        assert(key(v) == key(x));
                        if x is Missing {
                            assert(v is Missing) by {
                                assert(key(x) == Key::Missing);
                            }
                            assert(bare(e));
                        } else {
                            assert(shows(e, name, x));
                        }
                        if g {
                            assert(aggregates::max(q, read, f, name, seq![e]));
                        } else {
                            assert(aggregates::min(q, read, f, name, seq![e]));
                        }
                    }
                },
                Worth::Mean(f) => {
                    assert(says_mean(f)(g0.env, read, v));
                    if plain_in(read, f) {
                        let xs = numbers_of(read, f);
                        assert(v == mean_or_none(xs));
                        if v is Missing {
                            assert(bare(e));
                        } else {
                            assert(shows(e, name, v));
                        }
                        if xs.len() > 0 {
                            assert(aggregates::averaged(xs, v));
                        }
                        assert(aggregates::avg(q, read, f, name, seq![e]));
                    }
                },
                Worth::Count(..) => {},
                Worth::Latest(_) => {},
                Worth::Collected(..) => {},
                Worth::Sum(_) => {},
            }
        }
    }
    assert forall|g0: Ground| !of_none(g0.env) implies #[trigger] (reading.gives)(
        rows_asked(g0),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g0);
        let none = Seq::<Event>::empty();
        reveal(Seq::filter);
        match w {
            Worth::Furthest(f, g) => {
                assert(numbers_of(none, f) =~= Seq::<Value>::empty());
                reveal_with_fuel(extreme, 1);
                assert(plain_in(none, f));
                if g {
                    assert(aggregates::max(q, none, f, name, Seq::empty()));
                } else {
                    assert(aggregates::min(q, none, f, name, Seq::empty()));
                }
            },
            Worth::Mean(f) => {
                assert(numbers_of(none, f) =~= Seq::<Value>::empty());
                assert(plain_in(none, f));
                assert(aggregates::avg(q, none, f, name, Seq::empty()));
            },
            Worth::Count(..) => {},
            Worth::Latest(_) => {},
            Worth::Collected(..) => {},
            Worth::Sum(_) => {},
        }
    }
    lemma_value_flows(j, names, s, may, of_none, said, t, reading, name, true, false);
}

} // verus!
