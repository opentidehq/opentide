//! What the nodes that read a row at a time, or put rows in order, give of their
//! input's rows.
//!
//! What is proved: a filter keeps the rows that it says are so, a `map` gives each
//! row with its new columns, a `keep` the first rows of its input as its order has
//! them, and a `ref` the rows of the plan it names. Each stops only where its input
//! does.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Crumb, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{map_is, ref_is};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::placed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, as_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, key_lists, key_maps, keys, over, texts, turned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::outcomes::in_order;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Whether one place is in the other, or beside it, with nothing more to read than
/// another row.
pub open spec fn within(here: Scope, at: Scope) -> bool {
    here.of == at.of && here.params == at.params && here.elements == at.elements
}

/// The same where the predicate is known only on rows of which `good` holds, as it
/// does of each row that the filter reads.
pub proof fn lemma_filter_on(
    w: World,
    p: means::Plan,
    at: Scope,
    holds: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope|
            within(here, at) && good(here.row) ==> #[trigger] tells(
                w,
                condition,
                here,
                holds(here.row),
            ),
        table(w, *p->Filter_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, holds)),
        },
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (all, says) = (all_rows(rows), saying(w, condition));
            let f = |k: int|
                match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                    Ok(Truth::True) => Ok(seq![all[k]]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                };
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<
                Seq<int>,
                Stop,
            >(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ) by {
                let here = at.part(9).on(k as nat, rows[k].row);
                assert(good(rows[k].row));
                assert(within(here, at));
                assert(tells(w, condition, here, holds(here.row)));
                reveal(tells);
                assert(alike(here, here));
            }
            lemma_kept(rows, holds, f, rows.len());
            assert(rows.take(rows.len() as int) =~= rows);
            assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
            reveal(opentide_semantics::nodes::filter);
        }
    }
}

/// "The rows whose predicate is true", where the predicate reads what `at` gives.
pub proof fn lemma_filter_within(
    w: World,
    p: means::Plan,
    at: Scope,
    holds: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { condition, .. } && forall|here: Scope|
            within(here, at) ==> #[trigger] tells(w, condition, here, holds(here.row)),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, holds)),
        },
{
    lemma_filter_on(w, p, at, holds, |row: Record| true);
}

/// "The rows whose predicate is true", where the predicate is told of the rows that the input
/// gives, and of no other: those are all that it is read of.
pub proof fn lemma_filter_rows(w: World, p: means::Plan, at: Scope, holds: spec_fn(Record) -> bool)
    requires
        p matches means::Plan::Filter { input, condition } && (table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) ==> forall|k: int|
            0 <= k < rows.len() ==> #[trigger] tells(
                w,
                condition,
                at.part(9).on(k as nat, rows[k].row),
                holds(rows[k].row),
            )),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, holds)),
        },
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let (all, says) = (all_rows(rows), saying(w, condition));
            let f = |k: int|
                match says(at.part(9).on(all[k] as nat, rows[all[k]].row)) {
                    Ok(Truth::True) => Ok(seq![all[k]]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                };
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<
                Seq<int>,
                Stop,
            >(
                if holds(rows[k].row) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ) by {
                let here = at.part(9).on(k as nat, rows[k].row);
                assert(tells(w, condition, here, holds(here.row)));
                reveal(tells);
                assert(alike(here, here));
            }
            lemma_kept(rows, holds, f, rows.len());
            assert(rows.take(rows.len() as int) =~= rows);
            assert(passing(says, rows, all, at.part(9)) == each_row(rows.len(), f));
            reveal(opentide_semantics::nodes::filter);
        }
    }
}

/// A row with these columns more, of those it had only what stays.
pub open spec fn set_on(
    row: Record,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    values: Seq<Value>,
) -> Record {
    over(staying(row, keep, drop), Seq::new(set.len(), |k: int| (set[k].0, values[k])))
}

/// Terms that are read in turn give their values.
pub(crate) proof fn lemma_read_values(terms: Seq<Reads>, here: Scope, of: Seq<Value>)
    requires
        terms.len() == of.len(),
        forall|k: int|
            0 <= k < terms.len() ==> #[trigger] (terms[k])(here.part(k as nat)) == Ok::<
                Value,
                Stop,
            >(of[k]),
    ensures
        read_all(terms, here) == Ok::<Seq<Value>, Stop>(of),
{
    let f = |i: int| (terms[i])(here.part(i as nat));
    lemma_each(terms.len(), f);
    assert forall|i: int| 0 <= i < terms.len() implies (#[trigger] f(i)) is Ok by {
        assert((terms[i])(here.part(i as nat)) == Ok::<Value, Stop>(of[i]));
    }
    let read = each(terms.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] read[i] == of[i] by {
        assert(f(i) == Ok::<Value, Stop>(read[i]));
        assert((terms[i])(here.part(i as nat)) == Ok::<Value, Stop>(of[i]));
    }
    assert(read =~= of);
    assert(read_all(terms, here) == each(terms.len(), f));
}

/// The same where the terms have their values only on rows of which `good` holds, as
/// it does of each row that the `map` reads.
pub proof fn lemma_map_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Map { set, .. } && forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() ==> #[trigger] gives(
                w,
                set[k].1,
                here,
                values(here.row)[k],
            ),
        table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Map { input, set, keep, drop } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, values(t.row)), ..t },
                ),
            ),
        },
{
    map_is(w, p, at);
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(opentide_semantics::meaning::sets);
            reveal(opentide_semantics::nodes::map);
            let (there, made) = (at.part(9), opentide_semantics::meaning::sets(w, set));
            let terms = made.map_values(|s: (Text, Reads)| s.1);
            let f = |i: int|
                {
                    let t = rows[i];
                    match read_all(
                        made.map_values(|s: (Text, Reads)| s.1),
                        there.on(i as nat, t.row),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(read) => Ok(
                            seq![
                                Tuple {
                                    row: over(
                                        staying(t.row, keep, drop),
                                        Seq::new(made.len(), |k: int| (made[k].0, read[k])),
                                    ),
                                    ..t
                                },
                            ],
                        ),
                    }
                };
            let want = rows.map_values(
                |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, values(t.row)), ..t },
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
                seq![want[i]],
            ) by {
                let t = rows[i];
                assert(good(t.row));
                let here = there.on(i as nat, t.row);
                let of = Seq::new(set.len(), |k: int| values(t.row)[k]);
                assert forall|k: int| 0 <= k < terms.len() implies #[trigger] (terms[k])(
                    here.part(k as nat),
                ) == Ok::<Value, Stop>(of[k]) by {
                    let one = here.part(k as nat);
                    assert(within(one, at));
                    assert(gives(w, set[k].1, one, values(one.row)[k]));
                    reveal(gives);
                    assert(alike(one, one));
                }
                lemma_read_values(terms, here, of);
                assert(Seq::new(made.len(), |k: int| (made[k].0, of[k])) =~= Seq::new(
                    set.len(),
                    |k: int| (set[k].0, values(t.row)[k]),
                ));
            }
            lemma_each_one(rows.len(), f, want);
            assert(want.take(rows.len() as int) =~= want);
            assert(nodes::map(rows, made, keep, drop, there) == each_row(rows.len(), f));
        }
    }
}

/// What the terms of a `map` give at a row, each at its own place.
pub open spec fn set_fates(w: World, set: Seq<(Text, means::Term)>, here: Scope) -> Seq<
    Fate<Value>,
> {
    Seq::new(set.len(), |k: int| term(w, set[k].1, here.part(k as nat)))
}

/// What a `map` makes of one row: the row with its columns, or what stops one of them.
pub open spec fn mapped(
    w: World,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    t: Tuple,
    here: Scope,
) -> Fate<Table> {
    match in_order(set_fates(w, set, here)) {
        Err(stop) => Err(stop),
        Ok(values) => Ok(seq![Tuple { row: set_on(t.row, set, keep, drop, values), ..t }]),
    }
}

/// Two that agree on each number below `n` give the same.
pub proof fn lemma_each_alike<T>(n: nat, f: spec_fn(int) -> Fate<T>, g: spec_fn(int) -> Fate<T>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each(n, f) == each(n, g),
    decreases n,
{
    if n > 0 {
        lemma_each_alike((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// The same of rows.
pub proof fn lemma_each_row_alike<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each_row(n, f) == each_row(n, g),
    decreases n,
{
    if n > 0 {
        lemma_each_row_alike((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// "Each row with the new columns", whatever its terms come to.
pub proof fn lemma_map_each(w: World, p: means::Plan, at: Scope)
    requires
        p is Map,
    ensures
        p matches means::Plan::Map { input, set, keep, drop } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => each_row(
                rows.len(),
                |i: int| mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row)),
            ),
        },
{
    map_is(w, p, at);
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(opentide_semantics::meaning::sets);
            reveal(opentide_semantics::nodes::map);
            let (there, made) = (at.part(9), opentide_semantics::meaning::sets(w, set));
            let terms = made.map_values(|s: (Text, Reads)| s.1);
            let f = |i: int|
                {
                    let t = rows[i];
                    match read_all(
                        made.map_values(|s: (Text, Reads)| s.1),
                        there.on(i as nat, t.row),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(read) => Ok(
                            seq![
                                Tuple {
                                    row: over(
                                        staying(t.row, keep, drop),
                                        Seq::new(made.len(), |k: int| (made[k].0, read[k])),
                                    ),
                                    ..t
                                },
                            ],
                        ),
                    }
                };
            let g = |i: int|
                mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == g(i) by {
                let here = there.on(i as nat, rows[i].row);
                let fates = set_fates(w, set, here);
                let a = |k: int| (terms[k])(here.part(k as nat));
                let b = |k: int| fates[k];
                assert forall|k: int| 0 <= k < terms.len() implies #[trigger] a(k) == b(k) by {
                    assert(terms[k] == made[k].1);
                }
                lemma_each_alike(terms.len(), a, b);
                assert(read_all(terms, here) == each(terms.len(), a));
                if let Ok(read) = in_order(fates) {
                    assert(Seq::new(made.len(), |k: int| (made[k].0, read[k])) =~= Seq::new(
                        set.len(),
                        |k: int| (set[k].0, read[k]),
                    ));
                }
            }
            lemma_each_row_alike(rows.len(), f, g);
            assert(nodes::map(rows, made, keep, drop, there) == each_row(rows.len(), f));
        }
    }
}

/// Whether a row that a `map` gives is the row read with these values, each allowed.
pub open spec fn some_of_row(
    made: Tuple,
    read: Tuple,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    may_be: spec_fn(Record, int, Value) -> bool,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == set.len()
    &&& forall|k: int| 0 <= k < set.len() ==> may_be(read.row, k, #[trigger] values[k])
    &&& made == Tuple { row: set_on(read.row, set, keep, drop, values), ..read }
}

/// Whether a row that a `map` gives is the row read with some allowed values.
pub open spec fn with_some_values(
    made: Tuple,
    read: Tuple,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    may_be: spec_fn(Record, int, Value) -> bool,
) -> bool {
    exists|values: Seq<Value>| #[trigger] some_of_row(made, read, set, keep, drop, may_be, values)
}

/// The same where a term has at each place one of the values that `may_be` allows for
/// the row that is read: each row is the one read with some such values.
pub proof fn lemma_map_some(
    w: World,
    p: means::Plan,
    at: Scope,
    may_be: spec_fn(Record, int, Value) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Map { set, .. } && forall|here: Scope, k: int|
            good(here.row) && 0 <= k < set.len() ==> (#[trigger] term(w, set[k].1, here) matches Ok(
                v,
            ) && may_be(here.row, k, v)),
        table(w, *p->Map_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Map { input, set, keep, drop } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && forall|
                i: int,
            |
                #![trigger out[i]]
                0 <= i < rows.len() ==> with_some_values(
                    out[i],
                    rows[i],
                    set,
                    keep,
                    drop,
                    may_be,
                ),
        },
{
    map_is(w, p, at);
    if let means::Plan::Map { input, set, keep, drop } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(opentide_semantics::meaning::sets);
            reveal(opentide_semantics::nodes::map);
            let (there, made) = (at.part(9), opentide_semantics::meaning::sets(w, set));
            let terms = made.map_values(|s: (Text, Reads)| s.1);
            let f = |i: int|
                {
                    let t = rows[i];
                    match read_all(
                        made.map_values(|s: (Text, Reads)| s.1),
                        there.on(i as nat, t.row),
                    ) {
                        Err(stop) => Err(stop),
                        Ok(read) => Ok(
                            seq![
                                Tuple {
                                    row: over(
                                        staying(t.row, keep, drop),
                                        Seq::new(made.len(), |k: int| (made[k].0, read[k])),
                                    ),
                                    ..t
                                },
                            ],
                        ),
                    }
                };
            let chosen = |i: int|
                Seq::new(
                    set.len(),
                    |k: int|
                        term(w, set[k].1, there.on(i as nat, rows[i].row).part(k as nat))->Ok_0,
                );
            let want = Seq::new(
                rows.len(),
                |i: int|
                    Tuple { row: set_on(rows[i].row, set, keep, drop, chosen(i)), ..rows[i] },
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
                seq![want[i]],
            ) by {
                let t = rows[i];
                assert(good(t.row));
                let here = there.on(i as nat, t.row);
                let of = chosen(i);
                assert forall|k: int| 0 <= k < terms.len() implies #[trigger] (terms[k])(
                    here.part(k as nat),
                ) == Ok::<Value, Stop>(of[k]) by {
                    let one = here.part(k as nat);
                    assert(term(w, set[k].1, one) is Ok);
                }
                lemma_read_values(terms, here, of);
                assert(Seq::new(made.len(), |k: int| (made[k].0, of[k])) =~= Seq::new(
                    set.len(),
                    |k: int| (set[k].0, chosen(i)[k]),
                ));
            }
            lemma_each_one(rows.len(), f, want);
            assert(want.take(rows.len() as int) =~= want);
            assert(nodes::map(rows, made, keep, drop, there) == each_row(rows.len(), f));
            assert(table(w, p, at) == Ok::<Table, Stop>(want));
            assert forall|i: int| #![trigger want[i]] 0 <= i < rows.len() implies with_some_values(
                want[i],
                rows[i],
                set,
                keep,
                drop,
                may_be,
            ) by {
                let values = chosen(i);
                let here = there.on(i as nat, rows[i].row);
                assert(good(rows[i].row));
                assert forall|k: int| 0 <= k < set.len() implies may_be(
                    rows[i].row,
                    k,
                    #[trigger] values[k],
                ) by {
                    assert(term(w, set[k].1, here.part(k as nat)) is Ok);
                }
                assert(some_of_row(want[i], rows[i], set, keep, drop, may_be, values));
            }
        } else {
            assert(table(w, p, at) == Err::<Table, Stop>(table(w, *input, at.part(0))->Err_0));
        }
    }
}

/// "Each row with the new columns": `values` says what each of its terms gives on a
/// row.
pub proof fn lemma_map_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Map { set, .. } && forall|here: Scope, k: int|
            within(here, at) && 0 <= k < set.len() ==> #[trigger] gives(
                w,
                set[k].1,
                here,
                values(here.row)[k],
            ),
    ensures
        p matches means::Plan::Map { input, set, keep, drop } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, values(t.row)), ..t },
                ),
            ),
        },
{
    lemma_map_on(w, p, at, values, |row: Record| true);
}

/// Which of two rows comes first by the first `n` parts of an order: the direction
/// of each, and where a value that is missing stands.
pub open spec fn stands(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, n: nat) -> Order
    decreases n,
{
    if n == 0 || n > by.len() {
        Order::Tied
    } else {
        let i = n - 1;
        let here = match (a[i] is Missing, b[i] is Missing) {
            (true, true) => Order::Tied,
            (true, false) => if by[i].1 is First {
                Order::Before
            } else {
                Order::After
            },
            (false, true) => if by[i].1 is First {
                Order::After
            } else {
                Order::Before
            },
            (false, false) => if by[i].0 is Desc {
                opentide_semantics::value::turned(keys(a[i], b[i]))
            } else {
                keys(a[i], b[i])
            },
        };
        opentide_semantics::value::then(stands(by, a, b, i as nat), here)
    }
}

/// Whether the rows are in this order: none stands after a later one. Rows that
/// tie may be either way.
pub open spec fn is_sorted(
    rows: Table,
    order: Seq<int>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    forall|i: int, j: int|
        #![trigger order[i], order[j]]
        0 <= i < j < order.len() ==> !(stands(
            by,
            as_keys(values(rows[order[i]].row)),
            as_keys(values(rows[order[j]].row)),
            by.len(),
        ) is After)
}

/// The direction of each part of an order, and where a missing value stands, as an
/// environment settles what is open of them.
pub open spec fn directions(e: Env, of: Seq<means::OrderKey>) -> Seq<(Dir, Place)> {
    Seq::new(of.len(), |k: int| (taken(e, of[k].dir), taken(e, of[k].missing)))
}

/// Whether `ac` is how a stands to c, when `ab` and `bc` are how a stands to b and
/// b to c.
pub(crate) open spec fn chained(ab: Order, bc: Order, ac: Order) -> bool {
    &&& ab is Tied ==> ac == bc
    &&& bc is Tied ==> ac == ab
    &&& ab == bc ==> ac == ab
}

/// Texts turn round.
proof fn lemma_texts_turn(a: Text, b: Text)
    ensures
        texts(b, a) == turned(texts(a, b)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_turn(a.skip(1), b.skip(1));
    }
}

/// Texts chain.
pub(crate) proof fn lemma_texts_chain(a: Text, b: Text, c: Text)
    ensures
        chained(texts(a, b), texts(b, c), texts(a, c)),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 {
        lemma_texts_chain(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// Keys turn round.
pub(crate) proof fn lemma_key_turn(a: Key, b: Key)
    ensures
        keys(b, a) == turned(keys(a, b)),
    decreases a, 1nat, 0nat,
{
    match (a, b) {
        (Key::Str(x), Key::Str(y)) => lemma_texts_turn(x, y),
        (Key::List(_), Key::List(_)) => lemma_lists_turn(a, b, 0),
        (Key::Map(_), Key::Map(_)) => lemma_maps_turn(a, b, 0),
        _ => {},
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_turn(a: Key, b: Key, i: nat)
    requires
        a is List,
        b is List,
    ensures
        key_lists(b, a->List_0, i) == turned(key_lists(a, b->List_0, i)),
    decreases a, 0nat, b->List_0.len() - i,
{
    let (x, y) = (a->List_0, b->List_0);
    if i < x.len() && i < y.len() {
        lemma_key_turn(x[i as int], y[i as int]);
        lemma_lists_turn(a, b, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_turn(a: Key, b: Key, i: nat)
    requires
        a is Map,
        b is Map,
    ensures
        key_maps(b, a->Map_0, i) == turned(key_maps(a, b->Map_0, i)),
    decreases a, 0nat, b->Map_0.len() - i,
{
    let (x, y) = (a->Map_0, b->Map_0);
    if i < x.len() && i < y.len() {
        lemma_texts_turn(x[i as int].0, y[i as int].0);
        lemma_key_turn(x[i as int].1, y[i as int].1);
        lemma_maps_turn(a, b, i + 1);
    }
}

/// Keys chain: what is before what is before a key is before it.
pub(crate) proof fn lemma_key_chain(a: Key, b: Key, c: Key)
    ensures
        chained(keys(a, b), keys(b, c), keys(a, c)),
    decreases a, 1nat, 0nat,
{
    match (a, b, c) {
        (Key::Str(x), Key::Str(y), Key::Str(z)) => lemma_texts_chain(x, y, z),
        (Key::List(_), Key::List(_), Key::List(_)) => lemma_lists_chain(a, b, c, 0),
        (Key::Map(_), Key::Map(_), Key::Map(_)) => lemma_maps_chain(a, b, c, 0),
        _ => {
            lemma_keys(a, b);
            lemma_keys(b, c);
        },
    }
}

/// So do lists, from a place on.
proof fn lemma_lists_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is List,
        b is List,
        c is List,
    ensures
        chained(key_lists(a, b->List_0, i), key_lists(b, c->List_0, i), key_lists(a, c->List_0, i)),
    decreases a, 0nat, a->List_0.len() - i,
{
    let (x, y, z) = (a->List_0, b->List_0, c->List_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_key_chain(x[i as int], y[i as int], z[i as int]);
        lemma_lists_chain(a, b, c, i + 1);
    }
}

/// And maps.
proof fn lemma_maps_chain(a: Key, b: Key, c: Key, i: nat)
    requires
        a is Map,
        b is Map,
        c is Map,
    ensures
        chained(key_maps(a, b->Map_0, i), key_maps(b, c->Map_0, i), key_maps(a, c->Map_0, i)),
    decreases a, 0nat, a->Map_0.len() - i,
{
    let (x, y, z) = (a->Map_0, b->Map_0, c->Map_0);
    if i < x.len() && i < y.len() && i < z.len() {
        lemma_texts_chain(x[i as int].0, y[i as int].0, z[i as int].0);
        lemma_key_chain(x[i as int].1, y[i as int].1, z[i as int].1);
        lemma_maps_chain(a, b, c, i + 1);
    }
}

/// How the places of rows stand is an order, which a sort can go by.
pub(crate) proof fn lemma_places_order(
    order: Seq<By>,
    a: Seq<Key>,
    b: Seq<Key>,
    c: Seq<Key>,
    n: nat,
)
    ensures
        chained(places(order, a, b, n), places(order, b, c, n), places(order, a, c, n)),
        places(order, b, a, n) == turned(places(order, a, b, n)),
    decreases n,
{
    hide(keys);
    if 0 < n <= order.len() {
        let m = (n - 1) as nat;
        lemma_places_order(order, a, b, c, m);
        let (x, y, z) = (a[m as int], b[m as int], c[m as int]);
        lemma_key_chain(x, y, z);
        lemma_key_turn(x, y);
        lemma_key_turn(y, z);
        lemma_key_turn(x, z);
    }
}

/// The places of an order stand as its directions say.
pub(crate) proof fn lemma_places_stand(
    order: Seq<By>,
    by: Seq<(Dir, Place)>,
    a: Seq<Key>,
    b: Seq<Key>,
    n: nat,
)
    requires
        order.len() == by.len(),
        forall|k: int|
            0 <= k < order.len() ==> (#[trigger] order[k]).dir == by[k].0 && order[k].missing
                == by[k].1,
    ensures
        places(order, a, b, n) == stands(by, a, b, n),
    decreases n,
{
    if 0 < n <= by.len() {
        lemma_places_stand(order, by, a, b, (n - 1) as nat);
        assert(order[n - 1].dir == by[n - 1].0);
    }
}

/// Where `placed` puts one more item: behind the last that does not come after it.
pub(crate) open spec fn slot<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order) -> int
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        slot(items.drop_last(), x, by)
    } else {
        items.len() as int
    }
}

/// `placed` puts the item in at one place, and moves none of the others.
pub(crate) proof fn lemma_placed_slot<T>(items: Seq<T>, x: T, by: spec_fn(T, T) -> Order)
    ensures
        0 <= slot(items, x, by) <= items.len(),
        placed(items, x, by) == items.insert(slot(items, x, by), x),
        slot(items, x, by) > 0 ==> !(by(items[slot(items, x, by) - 1], x) is After),
        forall|i: int|
            slot(items, x, by) <= i < items.len() ==> by(#[trigger] items[i], x) is After,
    decreases items.len(),
{
    if items.len() > 0 && by(items.last(), x) is After {
        let rest = items.drop_last();
        lemma_placed_slot(rest, x, by);
        let k = slot(rest, x, by);
        assert(rest.insert(k, x).push(items.last()) =~= items.insert(k, x));
        assert forall|i: int| k <= i < items.len() implies by(#[trigger] items[i], x) is After by {
            if i < rest.len() {
                assert(rest[i] == items[i]);
            }
        }
    } else {
        assert(items.push(x) =~= items.insert(items.len() as int, x));
    }
}

/// Sorting by an order gives the same items, each once by what `of` tells them
/// apart by, and none after a later one.
pub(crate) proof fn lemma_sorted_order<T>(
    items: Seq<T>,
    by: spec_fn(T, T) -> Order,
    of: spec_fn(T) -> int,
)
    requires
        forall|a: T, b: T| #[trigger] by(b, a) == turned(by(a, b)),
        forall|a: T, b: T, c: T|
            !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) ==> !(by(
                a,
                c,
            ) is After),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> of(#[trigger] items[i]) != of(#[trigger] items[j]),
    ensures
        sorted(items, by).len() == items.len(),
        forall|i: int| 0 <= i < items.len() ==> items.contains(#[trigger] sorted(items, by)[i]),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> of(#[trigger] sorted(items, by)[i]) != of(
                #[trigger] sorted(items, by)[j],
            ),
        forall|i: int, j: int|
            0 <= i < j < items.len() ==> !(by(
                #[trigger] sorted(items, by)[i],
                #[trigger] sorted(items, by)[j],
            ) is After),
    decreases items.len(),
{
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert forall|i: int, j: int| 0 <= i < j < front.len() implies of(#[trigger] front[i])
            != of(#[trigger] front[j]) by {
            assert(front[i] == items[i] && front[j] == items[j]);
        }
        lemma_sorted_order(front, by, of);
        let rest = sorted(front, by);
        lemma_placed_slot(rest, x, by);
        let k = slot(rest, x, by);
        let out = sorted(items, by);
        assert(out == rest.insert(k, x));
        assert forall|i: int| 0 <= i < rest.len() implies items.contains(#[trigger] rest[i]) && of(
            rest[i],
        ) != of(x) by {
            let m = choose|m: int| 0 <= m < front.len() && front[m] == rest[i];
            assert(items[m] == rest[i]);
            assert(of(items[m]) != of(items[items.len() - 1]));
        }
        assert forall|i: int| 0 <= i < items.len() implies items.contains(#[trigger] out[i]) by {
            if i == k {
                assert(items[items.len() - 1] == out[i]);
            } else {
                assert(out[i] == rest[if i < k {
                    i
                } else {
                    i - 1
                }]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] out[i]) != of(
            #[trigger] out[j],
        ) && !(by(out[i], out[j]) is After) by {
            if i == k {
                assert(out[j] == rest[j - 1]);
                assert(by(rest[j - 1], x) is After);
            } else if j == k {
                assert(out[i] == rest[i]);
                assert(!(by(rest[k - 1], x) is After));
                if i < k - 1 {
                    assert(!(by(rest[i], rest[k - 1]) is After));
                }
            } else {
                let (a, b) = (
                    if i < k {
                        i
                    } else {
                        i - 1
                    },
                    if j < k {
                        j
                    } else {
                        j - 1
                    },
                );
                assert(out[i] == rest[a] && out[j] == rest[b]);
                assert(of(rest[a]) != of(rest[b]));
                assert(!(by(rest[a], rest[b]) is After));
            }
        }
    }
}

/// The rows of a table as the engine picks them, each with what its terms give.
pub(crate) open spec fn read_places(
    e: Env,
    rows: Table,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
) -> Seq<Placed> {
    Seq::new(
        rows.len(),
        |k: int|
            {
                let i = picked(e, here.site, rows.len())[k];
                Placed { row: i, place: as_keys(values(rows[i].row)) }
            },
    )
}

/// Whether something holds of each row of a table.
#[verifier::opaque]
pub(crate) open spec fn all_good(rows: Table, good: spec_fn(Record) -> bool) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)
}

/// What `ordered` sorts by.
pub(crate) open spec fn by_places(order: Seq<By>) -> spec_fn(Placed, Placed) -> Order {
    |a: Placed, b: Placed| places(order, a.place, b.place, order.len())
}

/// Rows in an order are their places, sorted.
pub(crate) proof fn lemma_ordered_places(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    at: Scope,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(here, at),
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        all_good(rows, good),
    ensures
        ordered(
            w.env,
            opentide_semantics::meaning::by(w, of),
            rows,
            Seq::new(rows.len(), |i: int| i),
            here,
        ) == Ok::<Seq<Placed>, Stop>(
            sorted(
                read_places(w.env, rows, here, values),
                by_places(opentide_semantics::meaning::by(w, of)),
            ),
        ),
{
    let len = rows.len();
    let all = Seq::new(len, |i: int| i);
    let order = opentide_semantics::meaning::by(w, of);
    let chosen = picked(w.env, here.site, len);
    assert(is_order(chosen, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    assert forall|i: int| 0 <= i < chosen.len() implies 0 <= #[trigger] chosen[i] < len by {}
    lemma_as_ordered(chosen, len);
    let place = |k: int|
        match place_of(order, here.on(chosen[k] as nat, rows[chosen[k]].row)) {
            Ok(place) => Ok(seq![Placed { row: chosen[k], place }]),
            Err(stop) => Err(stop),
        };
    let found = read_places(w.env, rows, here, values);
    assert forall|k: int| 0 <= k < len implies #[trigger] place(k) == Ok::<Seq<Placed>, Stop>(
        seq![found[k]],
    ) by {
        let row = rows[chosen[k]].row;
        assert(good(row)) by {
            reveal(all_good);
        }
        let there = here.on(chosen[k] as nat, row);
        let terms = order.map_values(|b: By| b.term);
        reveal(opentide_semantics::meaning::by);
        assert(values(row).len() == of.len());
        assert forall|j: int| 0 <= j < terms.len() implies #[trigger] (terms[j])(
            there.part(j as nat),
        ) == Ok::<Value, Stop>(values(row)[j]) by {
            let one = there.part(j as nat);
            assert(within(one, at));
            assert(gives(w, of[j].by, one, values(one.row)[j]));
            reveal(gives);
            assert(alike(one, one));
        }
        lemma_read_values(terms, there, values(row));
        assert(place_of(order, there) == Ok::<Seq<Key>, Stop>(as_keys(values(row))));
    }
    lemma_each_one(len, place, found);
    assert(found.take(len as int) =~= found);
    assert(in_picked_order(w.env, rows, all, here) == chosen);
    assert(each_row(len, place) == Ok::<Seq<Placed>, Stop>(found));
    let tied = |a: Placed, b: Placed| places(order, a.place, b.place, order.len());
    assert(tied =~= by_places(order));
    assert(ordered(w.env, order, rows, all, here) == Ok::<Seq<Placed>, Stop>(sorted(found, tied)));
}

/// With no `per`, a `keep` that cuts gives the first `n` of its rows as they are
/// ordered.
proof fn lemma_keep_takes(
    e: Env,
    rows: Table,
    n: nat,
    per: KeyedBy,
    order: Seq<By>,
    at: Scope,
    out: Seq<Placed>,
)
    requires
        per.terms.len() == 0,
        ordered(e, order, rows, Seq::new(rows.len(), |i: int| i), at.part(1)) == Ok::<
            Seq<Placed>,
            Stop,
        >(out),
        out.len() == rows.len(),
    ensures
        nodes::keep(e, rows, n, per, order, KeepTies::Pick, PastKeep::Cut, at) == Ok::<Table, Stop>(
            Seq::new(
                if n < rows.len() {
                    n
                } else {
                    rows.len()
                },
                |i: int| rows[out[i].row],
            ),
        ),
{
    reveal(nodes::keep);
    reveal_with_fuel(each_row, 2);
    let len = rows.len();
    lemma_one_group(per, rows, at.part(0), len);
    let got = nodes::keep(e, rows, n, per, order, KeepTies::Pick, PastKeep::Cut, at);
    let want = Seq::new(
        if n < len {
            n
        } else {
            len
        },
        |i: int| rows[out[i].row],
    );
    assert(got->Ok_0 =~= want);
}

/// Places in their order are rows in the order that the directions say.
pub(crate) proof fn lemma_placed_sorted(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    out: Seq<Placed>,
    found: Seq<int>,
)
    requires
        found.len() == out.len(),
        forall|i: int|
            0 <= i < found.len() ==> (#[trigger] out[i]).place == as_keys(
                values(rows[found[i]].row),
            ),
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> !(by_places(opentide_semantics::meaning::by(w, of))(
                #[trigger] out[i],
                #[trigger] out[j],
            ) is After),
    ensures
        is_sorted(rows, found, directions(w.env, of), values),
{
    let order = opentide_semantics::meaning::by(w, of);
    let cmp = by_places(order);
    let ways = directions(w.env, of);
    assert(is_sorted(rows, found, ways, values)) by {
        reveal(opentide_semantics::meaning::by);
        assert forall|i: int, j: int| 0 <= i < j < found.len() implies !(stands(
            ways,
            as_keys(values(rows[#[trigger] found[i]].row)),
            as_keys(values(rows[#[trigger] found[j]].row)),
            ways.len(),
        ) is After) by {
            assert(!(cmp(out[i], out[j]) is After));
            lemma_places_stand(order, ways, out[i].place, out[j].place, ways.len());
        }
    }
}

/// The numbers of rows as they are placed.
pub(crate) open spec fn numbers(out: Seq<Placed>) -> Seq<int> {
    out.map_values(|p: Placed| p.row)
}

/// Rows that their numbers tell apart, sorted by their places, are the same rows,
/// each once, and none before one that it stands after.
proof fn lemma_sort_places(order: Seq<By>, read: Seq<Placed>)
    requires
        forall|i: int, j: int|
            0 <= i < j < read.len() ==> (#[trigger] read[i]).row != (#[trigger] read[j]).row,
    ensures
        sorted(read, by_places(order)).len() == read.len(),
        forall|i: int|
            0 <= i < read.len() ==> read.contains(#[trigger] sorted(read, by_places(order))[i]),
        forall|i: int, j: int|
            0 <= i < j < read.len() ==> (#[trigger] sorted(read, by_places(order))[i]).row != (
            #[trigger] sorted(read, by_places(order))[j]).row,
        forall|i: int, j: int|
            0 <= i < j < read.len() ==> !(places(
                order,
                (#[trigger] sorted(read, by_places(order))[i]).place,
                (#[trigger] sorted(read, by_places(order))[j]).place,
                order.len(),
            ) is After),
{
    hide(places);
    let cmp = by_places(order);
    assert forall|a: Placed, b: Placed| #[trigger] cmp(b, a) == turned(cmp(a, b)) by {
        lemma_places_order(order, a.place, b.place, a.place, order.len());
    }
    assert forall|a: Placed, b: Placed, c: Placed|
        !(#[trigger] cmp(a, b) is After) && !(#[trigger] cmp(b, c) is After) implies !(cmp(
        a,
        c,
    ) is After) by {
        lemma_places_order(order, a.place, b.place, c.place, order.len());
    }
    let row = |p: Placed| p.row;
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies row(#[trigger] read[i]) != row(
        #[trigger] read[j],
    ) by {}
    lemma_sorted_order(read, cmp, row);
    let out = sorted(read, cmp);
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies (#[trigger] out[i]).row != (
    #[trigger] out[j]).row && !(places(
        order,
        out[i].place,
        out[j].place,
        order.len(),
    ) is After) by {
        assert(row(out[i]) != row(out[j]));
        assert(!(cmp(out[i], out[j]) is After));
    }
}

/// The rows as the engine picks them, sorted: their numbers are an order of the
/// rows, and each has the place that the row of its number gives.
pub(crate) proof fn lemma_sorted_reads(
    e: Env,
    rows: Table,
    here: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    order: Seq<By>,
)
    ensures
        sorted(read_places(e, rows, here, values), by_places(order)).len() == rows.len(),
        is_order(numbers(sorted(read_places(e, rows, here, values), by_places(order))), rows.len()),
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] sorted(
                read_places(e, rows, here, values),
                by_places(order),
            )[i]).place == as_keys(
                values(
                    rows[sorted(read_places(e, rows, here, values), by_places(order))[i].row].row,
                ),
            ),
        forall|i: int, j: int|
            0 <= i < j < rows.len() ==> !(places(
                order,
                (#[trigger] sorted(read_places(e, rows, here, values), by_places(order))[i]).place,
                (#[trigger] sorted(read_places(e, rows, here, values), by_places(order))[j]).place,
                order.len(),
            ) is After),
{
    hide(places);
    hide(opentide_semantics::function::sorted);
    let len = rows.len();
    let read = read_places(e, rows, here, values);
    let chosen = picked(e, here.site, len);
    assert(is_order(chosen, len)) by {
        assert(is_order(Seq::new(len, |i: int| i), len));
    }
    assert forall|i: int, j: int| 0 <= i < j < read.len() implies (#[trigger] read[i]).row != (
    #[trigger] read[j]).row by {
        assert(chosen[i] != chosen[j]);
    }
    lemma_sort_places(order, read);
    let out = sorted(read, by_places(order));
    let found = numbers(out);
    // Each row that is sorted is one that was read, with that row's place.
    assert forall|i: int| 0 <= i < len implies 0 <= #[trigger] found[i] < len && (
    #[trigger] out[i]).place == as_keys(values(rows[out[i].row].row)) by {
        assert(read.contains(out[i]));
        let m = choose|m: int| 0 <= m < read.len() && read[m] == out[i];
        assert(0 <= chosen[m] < len);
    }
    assert forall|i: int, j: int| 0 <= i < j < len implies #[trigger] found[i]
        != #[trigger] found[j] by {
        assert(out[i].row != out[j].row);
    }
}

/// The parts of an order have the directions that the environment settles.
proof fn lemma_by_directions(w: World, of: Seq<means::OrderKey>)
    ensures
        opentide_semantics::meaning::by(w, of).len() == directions(w.env, of).len(),
        forall|k: int|
            0 <= k < of.len() ==> (#[trigger] opentide_semantics::meaning::by(w, of)[k]).dir
                == directions(w.env, of)[k].0 && opentide_semantics::meaning::by(w, of)[k].missing
                == directions(w.env, of)[k].1,
{
    reveal(opentide_semantics::meaning::by);
}

/// Rows whose places stand in no wrong order are sorted, as the directions say.
proof fn lemma_places_sorted(
    rows: Table,
    out: Seq<Placed>,
    order: Seq<By>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        order.len() == ways.len(),
        forall|k: int|
            0 <= k < order.len() ==> (#[trigger] order[k]).dir == ways[k].0 && order[k].missing
                == ways[k].1,
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] out[i]).place == as_keys(
                values(rows[out[i].row].row),
            ),
        forall|i: int, j: int|
            0 <= i < j < out.len() ==> !(places(
                order,
                (#[trigger] out[i]).place,
                (#[trigger] out[j]).place,
                order.len(),
            ) is After),
    ensures
        is_sorted(rows, numbers(out), ways, values),
{
    hide(places);
    hide(stands);
    let found = numbers(out);
    assert forall|i: int, j: int| 0 <= i < j < found.len() implies !(stands(
        ways,
        as_keys(values(rows[#[trigger] found[i]].row)),
        as_keys(values(rows[#[trigger] found[j]].row)),
        ways.len(),
    ) is After) by {
        assert(!(places(order, out[i].place, out[j].place, order.len()) is After));
        lemma_places_stand(order, ways, out[i].place, out[j].place, ways.len());
    }
}

/// The same of the node's table: the numbers of the rows in their order are the
/// ones that a `keep` takes the first of.
#[verifier::spinoff_prover]
proof fn lemma_sorted_rows(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    n: nat,
    per: KeyedBy,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        per.terms.len() == 0,
        forall|one: Scope, k: int|
            within(one, at) && good(one.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                one,
                values(one.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        all_good(rows, good),
    ensures
        nodes::keep(
            w.env,
            rows,
            n,
            per,
            opentide_semantics::meaning::by(w, of),
            KeepTies::Pick,
            PastKeep::Cut,
            at.part(9),
        ) matches Ok(out) && exists|found: Seq<int>| #[trigger]
            is_order(found, rows.len()) && is_sorted(rows, found, directions(w.env, of), values)
                && out == first_in(rows, found, n),
{
    // How places stand, and how the rows are sorted, are the steps' own to read.
    hide(places);
    hide(stands);
    hide(opentide_semantics::function::sorted);
    let order = opentide_semantics::meaning::by(w, of);
    let here = at.part(9).part(1);
    lemma_ordered_places(w, of, rows, at, here, values, good);
    let out = sorted(read_places(w.env, rows, here, values), by_places(order));
    lemma_sorted_reads(w.env, rows, here, values, order);
    lemma_keep_takes(w.env, rows, n, per, order, at.part(9), out);
    let found = numbers(out);
    let ways = directions(w.env, of);
    lemma_by_directions(w, of);
    lemma_places_sorted(rows, out, order, ways, values);
    let got = nodes::keep(w.env, rows, n, per, order, KeepTies::Pick, PastKeep::Cut, at.part(9));
    assert(got->Ok_0 =~= first_in(rows, found, n));
}

/// The same where the order reads its values only of rows of which `good` holds, as
/// it does of each row that the `keep` reads.
pub proof fn lemma_keep_sorted_on(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && per.terms.len() == 0 && ties
            == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut)
            && order is Set && forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < order->Set_0.len() ==> #[trigger] gives(
                w,
                order->Set_0[k].by,
                here,
                values(here.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == p->Keep_order->Set_0.len(),
        table(w, *p->Keep_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Keep { input, n, order, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(
                    rows,
                    found,
                    directions(w.env, order->Set_0),
                    values,
                ) && out == first_in(rows, found, taken(w.env, n)),
        },
{
    keep_is(w, p, at);
    if let means::Plan::Keep { input, n, per, order, ties, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(opentide_semantics::meaning::keyed);
            reveal(opentide_semantics::meaning::reads);
            reveal(opentide_semantics::meaning::ordering);
            let keys_by = keyed(w, per);
            assert(keys_by.terms.len() == 0);
            let of = order->Set_0;
            reveal(opentide_semantics::meaning::by);
            assert(ordering(w, order) =~= opentide_semantics::meaning::by(w, of));
            assert(all_good(rows, good)) by {
                reveal(all_good);
            }
            lemma_sorted_rows(w, of, rows, taken(w.env, n), keys_by, at, values, good);
        }
    }
}

/// "The first n rows" in an order: with no `per`, a `keep` that lets no tie stay
/// gives the first `n` rows of its input as the order has them, the engine picking
/// between those that tie.
pub proof fn lemma_keep_sorted_tells(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Keep { per, order, ties, past, .. } && per.terms.len() == 0 && ties
            == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(PastKeep::Cut)
            && order is Set && forall|here: Scope, k: int|
            within(here, at) && 0 <= k < order->Set_0.len() ==> #[trigger] gives(
                w,
                order->Set_0[k].by,
                here,
                values(here.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == p->Keep_order->Set_0.len(),
    ensures
        p matches means::Plan::Keep { input, n, order, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(
                    rows,
                    found,
                    directions(w.env, order->Set_0),
                    values,
                ) && out == first_in(rows, found, taken(w.env, n)),
        },
{
    lemma_keep_sorted_on(w, p, at, values, |row: Record| true);
}

/// A `ref` gives the rows of the plan it names, which reads one plan less deep.
pub proof fn lemma_ref_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Ref { plan } && w.left > 0 && w.module.plans.contains_key(plan)
            && !w.module.once.contains(plan),
    ensures
        p matches means::Plan::Ref { plan } && table(w, p, at) == table(
            w.deeper(),
            w.module.plans[plan],
            Scope { site: at.site.at(Crumb::Plan(plan)), ..at },
        ),
{
    ref_is(w, p, at);
}

/// How rows stand by the first parts of an order is an order: turned round it is the
/// other way round, and it goes on from one row to the next.
pub proof fn lemma_stands_order(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, c: Seq<Key>)
    ensures
        stands(by, b, a, by.len()) == turned(stands(by, a, b, by.len())),
        !(stands(by, a, b, by.len()) is After) && !(stands(by, b, c, by.len()) is After) ==> !(
        stands(by, a, c, by.len()) is After),
{
    let order = by.map_values(
        |one: (Dir, Place)| By { term: arbitrary(), dir: one.0, missing: one.1 },
    );
    let n = by.len();
    lemma_places_order(order, a, b, c, n);
    lemma_places_stand(order, by, a, b, n);
    lemma_places_stand(order, by, b, a, n);
    lemma_places_stand(order, by, b, c, n);
    lemma_places_stand(order, by, a, c, n);
}

} // verus!
