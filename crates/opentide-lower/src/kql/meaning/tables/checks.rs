//! The tables' meaning at measured cases of `tests/cases/kql.json`, each named
//! by its query. A lemma says what a stage allows there and that a wrong answer
//! is not, so a meaning that allows everything fails here. As in `checks` of
//! the expressions, a lemma takes of the rows before a stage only what it
//! reads, and of the stage's expressions only what they come to.
//!
//! The rows of a case are a multiset: the order of the measured rows is not
//! the engine's, so a lemma says which rows there are and, after a `sort`,
//! which order.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Argument, Call, Does, Expr, Item, Primary, Query, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, kept_as, test};
#[cfg(verus_keep_ghost)]
use super::expanded::elements;
#[cfg(verus_keep_ghost)]
use super::grouped::{in_a_group, is_grouping, is_key, key_column};
#[cfg(verus_keep_ghost)]
use super::joined::{Kind, every, join_gives, kind_of, numbered, pair_of, pairs_of_all};
#[cfg(verus_keep_ghost)]
use super::named::{
    apart, argument_name, before_first_name, column_n, first_names, free_number, is_nameless,
    items_of, last_number, made_names, name_by, untyped,
};
#[cfg(verus_keep_ghost)]
use super::rows::{
    events_of, exactly, has_column, in_any_order, in_order_of, number_text, picks, reorders,
    row_by_row, set_value, then,
};
#[cfg(verus_keep_ghost)]
use super::{
    all_kept, as_kql_has, at_row, comes_before, counted, kept_row, query, range_count, source,
    staged, step, tabled, taken, where_at, where_rows, workspace_columns,
};
#[cfg(verus_keep_ghost)]
use crate::told::exact::only;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, each_row, is_order};
use opentide_semantics::number::fraction;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, with};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ some fate
/// Every order of rows has the one they come in.
proof fn lemma_as_they_come(rows: Seq<Record>)
    ensures
        in_any_order(exactly(Ok(rows)))(Ok(rows)),
{
    let order = Seq::new(rows.len(), |i: int| i);
    assert(is_order(order, rows.len()));
    assert(in_order_of(rows, order) =~= rows);
    assert(reorders(exactly(Ok(rows)), Ok(rows), order, Ok(rows)));
}

/// The meaning is not empty: of any environment, a query of a table of the
/// workspace gives that table's events, so `query` allows a fate.
proof fn lemma_some_fate(q: Asked, of: Query)
    requires
        of.body.stages@.len() == 0,
        of.body.source.is matches Primary::Named(n) && n.stands is Nothing,
    ensures
        exists|f: Fate<Seq<Record>>| #[trigger] query(q, of)(f),
{
    if let Primary::Named(n) = of.body.source.is {
        let rows = match workspace_columns(q, n.text@) {
            Some(columns) => events_of(q.events, n.text@).map_values(
                |row: Record| as_kql_has(all_kept(q, columns), row),
            ),
            None => events_of(q.events, n.text@),
        };
        lemma_as_they_come(rows);
        assert(source(q, *of.body.source).may == in_any_order(exactly(Ok(rows))));
        assert(staged(q, of.body, 0).may == source(q, *of.body.source).may);
        assert(tabled(q, of.body).may == staged(q, of.body, 0).may);
        assert(query(q, of)(Ok(rows)));
    }
}

// ------------------------------------------------------------------ rows row by row
/// Of rows that each give none, none come.
proof fn lemma_each_row_none(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] pick(i) == Ok::<Seq<Record>, Stop>(Seq::empty()),
    ensures
        each_row(n, pick) == Ok::<Seq<Record>, Stop>(Seq::empty()),
    decreases n,
{
    if n > 0 {
        lemma_each_row_none((n - 1) as nat, pick);
        assert(pick(n - 1) == Ok::<Seq<Record>, Stop>(Seq::empty()));
        assert(Seq::<Record>::empty() + Seq::<Record>::empty() =~= Seq::<Record>::empty());
    }
}

/// Of rows that each give themselves, they come in their order.
proof fn lemma_each_row_all(n: nat, rows: Seq<Record>, pick: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        n <= rows.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] pick(i) == Ok::<Seq<Record>, Stop>(seq![rows[i]]),
    ensures
        each_row(n, pick) == Ok::<Seq<Record>, Stop>(rows.take(n as int)),
    decreases n,
{
    if n > 0 {
        lemma_each_row_all((n - 1) as nat, rows, pick);
        assert(pick(n - 1) == Ok::<Seq<Record>, Stop>(seq![rows[n - 1]]));
        assert(rows.take(n - 1) + seq![rows[n - 1]] =~= rows.take(n as int));
    } else {
        assert(rows.take(0) =~= Seq::<Record>::empty());
    }
}

// ------------------------------------------------------------------ where
/// `D | where i>100 | count` is 0: a test false of every row leaves none,
/// and nothing else.
#[verifier::spinoff_prover]
proof fn lemma_where_keeps_none(q: Asked, before: Tabled, e: Expr, rows: Seq<Record>)
    requires
        before.may == exactly(Ok(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] test(at_row(q, before, rows, i), e) == only(
                Truth::False,
            ),
    ensures
        then(before.may, where_rows(q, before, e))(Ok(Seq::empty())),
        forall|f: Fate<Seq<Record>>| #[trigger]
            then(before.may, where_rows(q, before, e))(f) ==> f == Ok::<Seq<Record>, Stop>(
                Seq::empty(),
            ),
{
    let one = where_at(q, before, e, rows);
    let none = |i: int| Ok::<Seq<Record>, Stop>(Seq::empty());
    assert forall|i: int| 0 <= i < rows.len() implies one(i, #[trigger] none(i)) by {
        assert(only(Truth::False)(Ok::<Truth, Stop>(Truth::False)));
        assert(test(at_row(q, before, rows, i), e)(Ok::<Truth, Stop>(Truth::False)));
    }
    lemma_each_row_none(rows.len(), none);
    assert(picks(rows.len(), one, none, Ok(Seq::empty())));
    assert(row_by_row(rows.len(), one)(Ok(Seq::empty())));
    assert((before.may)(Ok(rows)));
    assert forall|f: Fate<Seq<Record>>| #[trigger]
        then(before.may, where_rows(q, before, e))(f) implies f == Ok::<Seq<Record>, Stop>(
        Seq::empty(),
    ) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            (before.may)(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rs) => where_rows(q, before, e)(rs)(f),
            };
        assert(g == Ok::<Seq<Record>, Stop>(rows));
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), one, pick, f);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<
            Seq<Record>,
            Stop,
        >(Seq::empty()) by {
            assert(one(i, pick(i)));
            let t = choose|t: Fate<Truth>| #[trigger]
                test(at_row(q, before, rows, i), e)(t) && pick(i) == match t {
                    Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![rows[i]]),
                    Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                    Err(stop) => Err::<Seq<Record>, Stop>(stop),
                };
            assert(only(Truth::False)(t));
        }
        lemma_each_row_none(rows.len(), pick);
    }
}

/// `D | where i < 3` keeps the rows the test is true of: a test true of every
/// row keeps them all, in their order.
#[verifier::spinoff_prover]
proof fn lemma_where_keeps_all(q: Asked, before: Tabled, e: Expr, rows: Seq<Record>)
    requires
        before.may == exactly(Ok(rows)),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] test(at_row(q, before, rows, i), e) == only(
                Truth::True,
            ),
    ensures
        then(before.may, where_rows(q, before, e))(Ok(rows)),
        !then(before.may, where_rows(q, before, e))(Ok(Seq::empty())) || rows.len() == 0,
{
    let one = where_at(q, before, e, rows);
    let all = |i: int| Ok::<Seq<Record>, Stop>(seq![rows[i]]);
    assert forall|i: int| 0 <= i < rows.len() implies one(i, #[trigger] all(i)) by {
        assert(test(at_row(q, before, rows, i), e)(Ok::<Truth, Stop>(Truth::True)));
    }
    lemma_each_row_all(rows.len(), rows, all);
    assert(rows.take(rows.len() as int) =~= rows);
    assert(picks(rows.len(), one, all, Ok(rows)));
    assert(row_by_row(rows.len(), one)(Ok(rows)));
    assert((before.may)(Ok(rows)));
    if rows.len() > 0 && then(before.may, where_rows(q, before, e))(Ok(Seq::empty())) {
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), one, pick, Ok(Seq::empty()));
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<
            Seq<Record>,
            Stop,
        >(seq![rows[i]]) by {
            assert(one(i, pick(i)));
            let t = choose|t: Fate<Truth>| #[trigger]
                test(at_row(q, before, rows, i), e)(t) && pick(i) == match t {
                    Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![rows[i]]),
                    Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                    Err(stop) => Err::<Seq<Record>, Stop>(stop),
                };
            assert(only(Truth::True)(t));
        }
        lemma_each_row_all(rows.len(), rows, pick);
        assert(rows.take(rows.len() as int) =~= rows);
    }
}

// ------------------------------------------------------------------ count, take
/// `D | count` is `Count` 6, and no other number.
#[verifier::spinoff_prover]
proof fn lemma_count(before: Tabled, rows: Seq<Record>, n: int)
    requires
        before.may == exactly(Ok(rows)),
    ensures
        (counted(before, "Count"@).may)(
            Ok(
                seq![
                    set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(rows.len() as int)),
                ],
            ),
        ),
        n != rows.len() ==> !(counted(before, "Count"@).may)(
            Ok(seq![set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(n))]),
        ),
{
    assert((before.may)(Ok(rows)));
    let name = kept_as(Map::empty(), "Count"@);
    assert(set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(n)) == seq![
        (name, Value::Int(n)),
    ]);
    assert(set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(rows.len() as int)) == seq![
        (name, Value::Int(rows.len() as int)),
    ]);
    let wrong = seq![set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(n))];
    let right = seq![
        set_value(Map::empty(), Seq::empty(), "Count"@, Value::Int(rows.len() as int)),
    ];
    if n != rows.len() && (counted(before, "Count"@).may)(Ok(wrong)) {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            (before.may)(g) && match g {
                Err(stop) => Ok::<Seq<Record>, Stop>(wrong) == Err::<Seq<Record>, Stop>(stop),
                Ok(rs) => exactly(
                    Ok(
                        seq![
                            set_value(
                                Map::empty(),
                                Seq::empty(),
                                "Count"@,
                                Value::Int(rs.len() as int),
                            ),
                        ],
                    ),
                )(Ok(wrong)),
            };
        assert(g == Ok::<Seq<Record>, Stop>(rows));
        assert(wrong == right);
        assert(wrong[0][0].1 == right[0][0].1);
    }
}

/// `D | order by i asc | take 3` is the first three, and `D | sample 100 |
/// count` all six: `take` of more than there are keeps all.
#[verifier::spinoff_prover]
proof fn lemma_take(before: Tabled, rows: Seq<Record>, n: int)
    requires
        before.may == exactly(Ok(rows)),
        n >= 0,
    ensures
        (taken(before, n).may)(
            Ok(
                if n >= rows.len() {
                    rows
                } else {
                    rows.take(n)
                },
            ),
        ),
        forall|f: Fate<Seq<Record>>| #[trigger]
            (taken(before, n).may)(f) ==> f == Ok::<Seq<Record>, Stop>(
                if n >= rows.len() {
                    rows
                } else {
                    rows.take(n)
                },
            ),
{
    let kept = if n <= 0 {
        Seq::<Record>::empty()
    } else if n >= rows.len() {
        rows
    } else {
        rows.take(n)
    };
    assert(kept == (if n >= rows.len() {
        rows
    } else {
        rows.take(n)
    })) by {
        if n == 0 {
            assert(rows.take(0) =~= Seq::<Record>::empty());
        }
    }
    assert((before.may)(Ok(rows)));
    assert(exactly(Ok(kept))(Ok(kept)));
    assert forall|f: Fate<Seq<Record>>| #[trigger] (taken(before, n).may)(f) implies f == Ok::<
        Seq<Record>,
        Stop,
    >(kept) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            (before.may)(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rs) => exactly(
                    Ok(
                        if n <= 0 {
                            Seq::empty()
                        } else if n >= rs.len() {
                            rs
                        } else {
                            rs.take(n)
                        },
                    ),
                )(f),
            };
        assert(g == Ok::<Seq<Record>, Stop>(rows));
    }
}

// ------------------------------------------------------------------ summarize
/// `D | where false | summarize count()` is one row: without keys there is
/// one group, also of no rows ("`summarize` without `by` gives one row of no
/// input").
proof fn lemma_one_group_of_nothing(groups: Seq<Seq<int>>)
    ensures
        is_grouping(Seq::empty(), false, groups) <==> groups == seq![Seq::<int>::empty()],
{
    assert(Seq::new(0, |i: int| i) =~= Seq::<int>::empty());
}

/// `D | where false | summarize count() by b` is no row: with keys, no rows
/// make no group ("with `by` it gives none").
proof fn lemma_no_group_of_nothing(groups: Seq<Seq<int>>)
    ensures
        is_grouping(Seq::empty(), true, groups) <==> groups.len() == 0,
{
    if is_grouping(Seq::empty(), true, groups) && groups.len() > 0 {
        assert(groups[0].len() > 0);
        let first = groups[0][0];
        assert(first < 0);
        assert(first >= 0);
    }
}

/// `D | summarize count() by b` of two rows of one key is one group of both.
proof fn lemma_one_key_one_group(ks: Seq<Seq<Fate<Value>>>, v: Value)
    requires
        ks == seq![seq![Ok::<Value, Stop>(v)], seq![Ok::<Value, Stop>(v)]],
    ensures
        is_grouping(ks, true, seq![seq![0int, 1int]]),
        !is_grouping(ks, true, seq![seq![0int], seq![1int]]),
{
    let groups = seq![seq![0int, 1int]];
    assert forall|i: int| 0 <= i < 2 implies #[trigger] in_a_group(groups, i) by {
        assert(groups[0][i] == i);
    }
    let apart = seq![seq![0int], seq![1int]];
    assert(super::grouped::same_keys(ks[apart[0][0]], ks[apart[1][0]]));
}

// ------------------------------------------------------------------ join and lookup
/// "The default is `innerunique`"; of `lookup` it is `leftouter`
/// (`D | lookup (…) on n` keeps the rows of `D` that have no match).
proof fn lemma_default_kinds(j: super::super::super::tree::Join)
    requires
        j.kind is None,
    ensures
        kind_of(j) == if j.looks_up {
            Some(Kind::LeftOuter)
        } else {
            Some(Kind::InnerUnique)
        },
{
}

/// No row matches one of a right side that has none.
proof fn lemma_no_inner_row(left: Tabled, right: Tabled, pairs: Seq<(Text, Text)>, l: Record)
    ensures
        super::joined::inner_rows(left, right, pairs, true, seq![l], Seq::empty()) =~= Seq::<
            Record,
        >::empty(),
{
    let ls = seq![l];
    let rs = Seq::<Record>::empty();
    reveal_with_fuel(Seq::filter, 1);
    reveal_with_fuel(Seq::flatten, 2);
    let each = Seq::new(
        ls.len(),
        |i: int|
            rs.filter(|r: Record| super::joined::matches(left, right, pairs, ls[i], r)).map_values(
                |r: Record| super::joined::paired(left, right, pairs, true, Some(ls[i]), Some(r)),
            ),
    );
    assert(each.len() == 1);
    assert(each[0] =~= Seq::<Record>::empty());
    assert(each =~= seq![Seq::<Record>::empty()]);
    assert(seq![Seq::<Record>::empty()].drop_last() =~= Seq::<Seq<Record>>::empty());
    assert(seq![Seq::<Record>::empty()].flatten() =~= Seq::<Record>::empty());
}

/// A left row then stands alone.
proof fn lemma_left_row_alone(left: Tabled, right: Tabled, pairs: Seq<(Text, Text)>, l: Record)
    ensures
        super::joined::left_alone(left, right, pairs, seq![l], Seq::empty(), false) =~= seq![l],
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![l].drop_last() =~= Seq::<Record>::empty());
}

/// `lookup kind=inner` drops a left row that matches none, the default
/// `leftouter` keeps it as it is.
#[verifier::spinoff_prover]
proof fn lemma_unmatched_left_row(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    l: Record,
    out: Seq<Record>,
)
    ensures
        join_gives(left, right, pairs, true, Kind::LeftOuter, seq![l], Seq::empty(), out) <==> out
            == seq![l],
        join_gives(left, right, pairs, true, Kind::Inner, seq![l], Seq::empty(), out) <==> out
            == Seq::<Record>::empty(),
{
    let ls = seq![l];
    let rs = Seq::<Record>::empty();
    let inner = super::joined::inner_rows(left, right, pairs, true, ls, rs);
    lemma_no_inner_row(left, right, pairs, l);
    let alone = super::joined::left_alone(left, right, pairs, ls, rs, false);
    lemma_left_row_alone(left, right, pairs, l);
    assert(super::joined::paired(left, right, pairs, true, Some(l), None) == l);
    assert(alone.map_values(
        |x: Record| super::joined::paired(left, right, pairs, true, Some(x), None),
    ) =~= seq![l]);
    assert(inner + seq![l] =~= seq![l]);
}

// ------------------------------------------------------------------ mv-expand
/// `mv-expand` of null gives one row, of an empty list none, of a bag one
/// for each key: a bag of one with `kind=bag`, the key and its value with
/// `kind=array` (the profile; `mv-expand kind=bag`, `kind=array makes a pair
/// of each key`).
proof fn lemma_elements(a: Text, x: Value, b: Text, y: Value)
    ensures
        elements(Value::Missing, false) == seq![Value::Missing],
        elements(Value::List(Seq::empty()), false) == Seq::<Value>::empty(),
        elements(Value::Map(seq![(a, x), (b, y)]), false) =~= seq![
            Value::Map(seq![(a, x)]),
            Value::Map(seq![(b, y)]),
        ],
        elements(Value::Map(seq![(a, x), (b, y)]), true) =~= seq![
            Value::List(seq![Value::Str(a), x]),
            Value::List(seq![Value::Str(b), y]),
        ],
        elements(Value::Str(a), false) == seq![Value::Str(a)],
{
}

// ------------------------------------------------------------------ range
/// `range x from 1 to 5 step 2` is 1, 3 and 5; `step 1` five rows.
proof fn lemma_range()
    ensures
        range_count(Value::Int(1), Value::Int(5), Value::Int(2)) == 3,
        range_count(Value::Int(1), Value::Int(5), Value::Int(1)) == 5,
        range_count(Value::Int(5), Value::Int(1), Value::Int(1)) == 0,
{
    assert(fraction(Value::Int(1)) == (1int, 1int) && fraction(Value::Int(2)) == (2int, 1int)
        && fraction(Value::Int(5)) == (5int, 1int));
}

// ------------------------------------------------------------------ order
/// 2 to any power is above 0.
proof fn lemma_two_to(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(opentide_semantics::value::two_to, 2);
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// "Ascending puts nulls first, descending last": `D | top 2 by n asc` has
/// the row without `n`, and `D | top 2 by n` has the two 9s.
proof fn lemma_nulls_in_order(n: int)
    ensures
        comes_before(seq![Value::Missing], seq![Value::Int(n)], seq![(true, true)], 0),
        !comes_before(seq![Value::Int(n)], seq![Value::Missing], seq![(true, true)], 0),
        comes_before(seq![Value::Int(n)], seq![Value::Missing], seq![(false, false)], 0),
        comes_before(seq![Value::Int(9)], seq![Value::Int(5)], seq![(false, false)], 0),
        !comes_before(seq![Value::Int(5)], seq![Value::Int(9)], seq![(false, false)], 0),
        comes_before(seq![Value::Int(-7)], seq![Value::Int(0)], seq![(true, true)], 0),
{
    let unit = opentide_semantics::value::two_to(1074);
    assert(unit > 0) by {
        lemma_two_to(1074);
    }
    assert(9 * unit > 5 * unit) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(!super::is_null(Value::Int(n))) by {
        reveal(super::super::values::not_a_number);
    }
    assert(!super::is_null(Value::Int(9)));
    assert(!super::is_null(Value::Int(5)));
    assert(!super::is_null(Value::Int(-7)));
    assert(!super::is_null(Value::Int(0)));
}

// ------------------------------------------------------------------ the names
/// A list of one item, that nothing names.
spec fn is_one_nameless(s: Stage, columns: Seq<(Text, Type)>) -> bool {
    items_of(s).len() == 1 && is_nameless(columns, items_of(s)[0])
}

/// `T | extend Column1=1 | project i+1` is `Column1`, and `T | extend
/// Column1=1 | extend i+1` adds `Column2`: `extend` counts the columns there
/// are, `project` its own.
proof fn lemma_next_column(columns: Seq<(Text, Type)>, s: Stage)
    requires
        is_one_nameless(s, columns),
        has_column(columns, column_n(1)),
        !has_column(columns, column_n(2)),
    ensures
        s.is is Project ==> made_names(columns, s) =~= seq![column_n(1)],
        s.is is Extend ==> made_names(columns, s) =~= seq![column_n(2)],
{
    let items = items_of(s);
    let none = Seq::<(Text, Type)>::empty();
    reveal_with_fuel(first_names, 2);
    reveal_with_fuel(last_number, 2);
    reveal_with_fuel(free_number, 3);
    reveal_with_fuel(apart, 2);
    assert(columns.len() > 0);
    assert(!has_column(none, column_n(1)));
    assert(!has_column(untyped(Seq::<Text>::empty()), column_n(1)));
}

/// `T | project r, abs(r)` is `r` and `r1`: a second column of one name gets
/// a number, and replaces nothing.
proof fn lemma_numbered_apart(r: Text)
    ensures
        apart(seq![r, r], 2) =~= seq![r, r + number_text(1)],
{
    let names = seq![r, r];
    reveal_with_fuel(apart, 3);
    reveal_with_fuel(numbered, 2);
    assert(apart(names, 0) =~= Seq::<Text>::empty());
    assert(!has_column(untyped(Seq::<Text>::empty()), r));
    assert(apart(names, 1) =~= seq![r]);
    assert(untyped(seq![r])[0].0 == r);
    let all = untyped(seq![r] + names);
    assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).0 != r + number_text(
        1,
    ) by {
        assert(all[i].0 == r);
        assert(number_text(1).len() == 1);
        assert((r + number_text(1)).len() == r.len() + 1);
    }
}

/// `abs(r)` is `r`, `strlen(s)` `strlen_s` and `gettype(s)` `type_s`.
proof fn lemma_named_by_argument(columns: Seq<(Text, Type)>, e: Expr, c: Call, a: Expr, x: Text)
    requires
        e.says == Says::Call(c),
        c.args@ == seq![Argument::Of(a)],
        a.says matches Says::Name(n) && n.text@ == x,
    ensures
        c.name@ == "abs"@ ==> name_by(columns, e) == Some(x),
        before_first_name("strlen"@) == Some("strlen"@),
        before_first_name("gettype"@) == Some("type"@),
        name_by(columns, a) == Some(x),
        argument_name(columns, c, 0) == Some(x),
{
    reveal_with_fuel(name_by, 3);
    reveal_with_fuel(argument_name, 2);
    reveal_strlit("strlen");
    reveal_strlit("string_size");
    reveal_strlit("percentile_tdigest");
    reveal_strlit("dcount_hll");
    reveal_strlit("gettype");
    assert(c.args@[0] == Argument::Of(a));
}

/// `T | summarize arg_max(i, *) by z=s`: `*` leaves out `s`, a key under any
/// name, and none that a key only reads.
proof fn lemma_star_leaves_keys(keys: Seq<Item>, at: Expr, s: Text)
    requires
        keys.len() == 1,
        super::item_expr(keys[0]) == Some(at),
    ensures
        at.says matches Says::Name(n) && n.text@ == s ==> is_key(keys, s),
        at.says is Call ==> !is_key(keys, s),
{
    if at.says matches Says::Name(n) && n.text@ == s {
        assert(key_column(keys[0]) == Some(s));
    }
}

/// `on $left.a == $right.b and $left.c == $right.d` pairs both.
proof fn lemma_on_both(e: Expr, one: Expr, two: Expr, p: (Text, Text), q: (Text, Text))
    requires
        e.says matches Says::All(of) && of@ == seq![one, two],
        pair_of(one) == Some(seq![p]),
        pair_of(two) == Some(seq![q]),
    ensures
        pair_of(e) == Some(seq![p, q]),
{
    reveal_with_fuel(pairs_of_all, 4);
    reveal_with_fuel(pair_of, 2);
    assert(every(e).len() == 2);
    assert(pairs_of_all(e, 0) == Some(Seq::<(Text, Text)>::empty()));
    assert(pairs_of_all(e, 1) == Some(Seq::<(Text, Text)>::empty() + seq![p]));
    assert(pairs_of_all(e, 2) == Some(Seq::<(Text, Text)>::empty() + seq![p] + seq![q]));
    assert(Seq::<(Text, Text)>::empty() + seq![p] + seq![q] =~= seq![p, q]);
}

} // verus!
