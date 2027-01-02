//! What `shape::filtered` and `shape::mapped` make of a plan: its rows with some columns set
//! one after the other, and those of them of which some tests hold.
//!
//! What is proved: where each test is told of the rows below, the rows left are those of which
//! all hold, in the same order, also where many tests stand as one `and`
//! ([`lemma_sifted_rows`]); and each row gets every column, with the value that its term has
//! where the columns that it reads are set, however they are grouped into nodes
//! ([`lemma_turned_rows`]).
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, over};
use vstd::prelude::*;

use super::beside::{lemma_value_in, value_in};
use super::node_rows::readable_as;
use super::own_rows::{lemma_all_stay, lemma_set_node, sets_over};
use crate::form::{Predicate, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{
    dressed, each_pair, each_says, lemma_dressed_plan, pair, says, says_plan, says_term,
};
use crate::told::rows::{lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::{alike, gives, kept, lemma_all_tells, tells, true_when, worth};

verus! {

/// Whether a plan is a filter over another by this test.
pub(super) open spec fn sieves(j: formal::Json, from: formal::Json, test: formal::Json) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Filter { input, condition } && says_plan(
            from,
            *input,
        ) && says(test, condition))
}

/// Whether a plan has a filter for each of some tests over another, in their order.
pub(super) open spec fn sifts(j: formal::Json, from: formal::Json, tests: Seq<Predicate>) -> bool
    decreases tests.len(),
{
    if tests.len() == 0 {
        j == from
    } else {
        exists|m: formal::Json| #[trigger]
            sieves(j, m, tests.last().formal()) && sifts(m, from, tests.drop_last())
    }
}

/// Whether a test is that all of some hold.
pub(super) open spec fn is_all(test: Predicate, tests: Seq<Predicate>) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(test.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(tests, ps))
}

/// Whether a plan is another with those of its rows of which some tests hold.
pub(super) open spec fn sifted(j: formal::Json, from: formal::Json, tests: Seq<Predicate>) -> bool {
    sifts(j, from, tests) || exists|all: Predicate| #[trigger]
        sieves(j, from, all.formal()) && is_all(all, tests)
}

/// What tells a predicate at a scope does at one like it.
proof fn lemma_tells_like(w: World, p: means::Predicate, a: Scope, b: Scope, holds: bool)
    requires
        tells(w, p, a, holds),
        alike(b, a),
    ensures
        tells(w, p, b, holds),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, b) implies alike(here, a) by {}
}

/// Whether some tests are told of a row.
pub(super) open spec fn tests_told(
    w: World,
    tests: Seq<Predicate>,
    s: Scope,
    row: Record,
    holds: spec_fn(int, Record) -> bool,
) -> bool {
    forall|k: int|
        0 <= k < tests.len() ==> true_when(
            w,
            #[trigger] tests[k],
            Scope { row, ..s },
            holds(k, row),
        )
}

/// Whether the first `n` tests hold of a row.
pub(super) open spec fn all_hold(n: int, holds: spec_fn(int, Record) -> bool) -> spec_fn(
    Record,
) -> bool {
    |row: Record| forall|k: int| 0 <= k < n ==> #[trigger] holds(k, row)
}

/// The rows of one filter.
proof fn lemma_sieved_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    test: Predicate,
    p: means::Plan,
    at: Scope,
    s: Scope,
    holds: spec_fn(Record) -> bool,
    good: spec_fn(Record) -> bool,
)
    requires
        sieves(j, from, test.formal()),
        says_plan(j, p),
        within(at, s),
        forall|row: Record| #[trigger]
            good(row) ==> true_when(w, test, Scope { row, ..s }, holds(row)),
        p matches means::Plan::Filter { input, .. } ==> (table(w, *input, at.part(0)) matches Ok(
            rows,
        ) ==> forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)),
    ensures
        p matches means::Plan::Filter { input, .. } && says_plan(from, *input) && table(w, p, at)
            == match table(w, *input, at.part(0)) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, holds)),
        },
{
    let condition = p->Filter_condition;
    assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
        w,
        condition,
        here,
        holds(here.row),
    ) by {
        let there = Scope { row: here.row, ..s };
        assert(true_when(w, test, there, holds(here.row)));
        lemma_tells_like(w, condition, there, here, holds(here.row));
    }
    lemma_filter_on(w, p, at, holds, good);
}

/// What is kept of what is kept.
pub(super) proof fn lemma_kept_twice<A>(
    xs: Seq<A>,
    f: spec_fn(A) -> bool,
    g: spec_fn(A) -> bool,
    both: spec_fn(A) -> bool,
)
    requires
        forall|i: int| 0 <= i < xs.len() ==> both(#[trigger] xs[i]) == (f(xs[i]) && g(xs[i])),
    ensures
        xs.filter(f).filter(g) == xs.filter(both),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies both(#[trigger] less[i]) == (f(less[i])
            && g(less[i])) by {
            assert(less[i] == xs[i]);
        }
        lemma_kept_twice(less, f, g, both);
        let last = xs[xs.len() - 1];
        assert(both(last) == (f(last) && g(last)));
        if f(last) {
            assert(less.filter(f).push(last).drop_last() =~= less.filter(f));
        }
    }
}

/// The rows of some filters.
proof fn lemma_sifts_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    tests: Seq<Predicate>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    holds: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
) -> (source: (means::Plan, Scope))
    requires
        sifts(j, from, tests),
        says_plan(j, p),
        within(at, s),
        forall|row: Record| #[trigger] good(row) ==> tests_told(w, tests, s, row, holds),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        (table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) ==> table(w, p, at)
            == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, all_hold(tests.len() as int, holds))),
        },
    decreases tests.len(),
{
    let n = tests.len() as int;
    if n == 0 {
        if let Ok(rows) = table(w, p, at) {
            opentide_semantics::algebra::seqs::lemma_filter_all(
                rows,
                |one: Tuple| all_hold(0, holds)(one.row),
            );
        }
        (p, at)
    } else {
        let test = tests.last();
        let m = choose|m: formal::Json| #[trigger]
            sieves(j, m, test.formal()) && sifts(m, from, tests.drop_last());
        let input = *p->Filter_input;
        let less = tests.drop_last();
        assert forall|row: Record| #[trigger] good(row) implies tests_told(
            w,
            less,
            s,
            row,
            holds,
        ) by {
            assert forall|k: int| 0 <= k < less.len() implies true_when(
                w,
                #[trigger] less[k],
                Scope { row, ..s },
                holds(k, row),
            ) by {
                assert(tests[k] == less[k]);
            }
        }
        let source = lemma_sifts_rows(w, m, from, less, input, at.part(0), s, holds, good);
        let last = |row: Record| holds(n - 1, row);
        if table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row) {
            if let Ok(rows) = table(w, source.0, source.1) {
                let before = kept(rows, all_hold(n - 1, holds));
                assert forall|i: int| 0 <= i < before.len() implies good(
                    #[trigger] before[i].row,
                ) by {
                    let f = |one: Tuple| all_hold(n - 1, holds)(one.row);
                    rows.lemma_filter_contains_rev(f, before[i]);
                    let k = choose|k: int| 0 <= k < rows.len() && rows[k] == before[i];
                    assert(good(rows[k].row));
                }
            }
            assert forall|row: Record| #[trigger] good(row) implies true_when(
                w,
                test,
                Scope { row, ..s },
                last(row),
            ) by {
                assert(tests_told(w, tests, s, row, holds));
                assert(tests[n - 1] == test);
            }
            lemma_sieved_rows(w, j, m, test, p, at, s, last, good);
            if let Ok(rows) = table(w, source.0, source.1) {
                let f = |one: Tuple| all_hold(n - 1, holds)(one.row);
                let g = |one: Tuple| last(one.row);
                let both = |one: Tuple| all_hold(n, holds)(one.row);
                assert forall|i: int| 0 <= i < rows.len() implies both(#[trigger] rows[i]) == (f(
                    rows[i],
                ) && g(rows[i])) by {
                    let row = rows[i].row;
                    if f(rows[i]) && g(rows[i]) {
                        assert forall|k: int| 0 <= k < n implies #[trigger] holds(k, row) by {
                            if k < n - 1 {
                                assert(all_hold(n - 1, holds)(row));
                            }
                        }
                    }
                    if both(rows[i]) {
                        assert(holds(n - 1, row));
                    }
                }
                lemma_kept_twice(rows, f, g, both);
            }
        }
        source
    }
}

/// The rows that some tests leave of those of a plan, where each test is told of each of
/// its rows: those of which all hold, in the same order.
pub(super) proof fn lemma_sifted_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    tests: Seq<Predicate>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    holds: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
) -> (source: (means::Plan, Scope))
    requires
        sifted(j, from, tests),
        says_plan(j, p),
        within(at, s),
        forall|row: Record| #[trigger] good(row) ==> tests_told(w, tests, s, row, holds),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        (table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) ==> table(w, p, at)
            == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, all_hold(tests.len() as int, holds))),
        },
{
    if sifts(j, from, tests) {
        lemma_sifts_rows(w, j, from, tests, p, at, s, holds, good)
    } else {
        let n = tests.len() as int;
        let all = choose|all: Predicate| #[trigger]
            sieves(j, from, all.formal()) && is_all(all, tests);
        assert forall|row: Record| #[trigger] good(row) implies true_when(
            w,
            all,
            Scope { row, ..s },
            all_hold(n, holds)(row),
        ) by {
            let there = Scope { row, ..s };
            assert(tests_told(w, tests, s, row, holds));
            assert forall|q: means::Predicate| #[trigger] says(all.formal(), q) implies tells(
                w,
                q,
                there,
                all_hold(n, holds)(row),
            ) by {
                let ps = q->All_0;
                let hold = Seq::new(tests.len(), |k: int| holds(k, row));
                assert forall|k: int| 0 <= k < ps.len() implies tells(
                    w,
                    #[trigger] ps[k],
                    there,
                    hold[k],
                ) by {
                    assert(true_when(w, tests[k], there, holds(k, row)));
                }
                lemma_all_tells(w, ps, there, hold);
                let every = forall|k: int| 0 <= k < hold.len() ==> hold[k];
                if every {
                    assert forall|k: int| 0 <= k < n implies #[trigger] holds(k, row) by {
                        assert(hold[k]);
                    }
                }
                if all_hold(n, holds)(row) {
                    assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                        assert(holds(k, row));
                    }
                }
                assert(every == all_hold(n, holds)(row));
            }
        }
        let input = *p->Filter_input;
        if table(w, input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row) {
            lemma_sieved_rows(w, j, from, all, p, at, s, all_hold(n, holds), good);
        }
        (input, at.part(0))
    }
}

/// Whether the definition reads a test.
pub(super) open spec fn is_read(test: Predicate) -> bool {
    exists|q: means::Predicate| #[trigger] says(test.formal(), q)
}

/// Each test of filters that are read is read.
pub(super) proof fn lemma_tests_read(
    j: formal::Json,
    from: formal::Json,
    tests: Seq<Predicate>,
    p: means::Plan,
)
    requires
        sifted(j, from, tests),
        says_plan(j, p),
    ensures
        forall|k: int| 0 <= k < tests.len() ==> is_read(#[trigger] tests[k]),
    decreases tests.len(),
{
    if sifts(j, from, tests) {
        if tests.len() > 0 {
            let less = tests.drop_last();
            let m = choose|m: formal::Json| #[trigger]
                sieves(j, m, tests.last().formal()) && sifts(m, from, less);
            lemma_tests_read(m, from, less, *p->Filter_input);
            assert forall|k: int| 0 <= k < tests.len() implies is_read(#[trigger] tests[k]) by {
                if k < less.len() {
                    assert(less[k] == tests[k]);
                } else {
                    assert(says(tests[k].formal(), p->Filter_condition));
                }
            }
        }
    } else {
        let all = choose|all: Predicate| #[trigger]
            sieves(j, from, all.formal()) && is_all(all, tests);
        let q = p->Filter_condition;
        assert(says(all.formal(), q));
        let ps = q->All_0;
        assert forall|k: int| 0 <= k < tests.len() implies is_read(#[trigger] tests[k]) by {
            assert(says(tests[k].formal(), ps[k]));
        }
    }
}

/// Each term of columns that are read is read.
pub(super) proof fn lemma_terms_read(
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        sets_turned(j, from, columns),
        says_plan(j, p),
    ensures
        forall|k: int| 0 <= k < columns.len() ==> readable_as((#[trigger] columns[k]).1),
    decreases columns.len(),
{
    if columns.len() > 0 {
        let (b, m) = choose|b: int, m: formal::Json|
            0 <= b < columns.len() && #[trigger] sets_over(j, m, columns.skip(b)) && unread(
                columns,
                b,
            ) && sets_turned(m, from, columns.take(b));
        let (few, set) = (columns.take(b), columns.skip(b));
        let n = choose|n: formal::Json| #[trigger]
            dressed(j, n) && is_node(n, "map"@, seq![("input"@, m), ("set"@, each_pair(set))]);
        lemma_dressed_plan(j, n, p);
        lemma_set_node(n, m, set, p);
        lemma_terms_read(m, from, few, *p->Map_input);
        let named = p->Map_set;
        assert forall|k: int| 0 <= k < columns.len() implies readable_as(
            (#[trigger] columns[k]).1,
        ) by {
            if k < b {
                assert(few[k] == columns[k]);
            } else {
                assert(set[k - b] == columns[k]);
                assert(named[k - b].0 == set[k - b].0@);
                assert(says_term(set[k - b].1.formal(), named[k - b].1));
            }
        }
    }
}

/// Whether a term reads a column by this name, as [`super::shape::reads`] finds it.
#[verifier::opaque]
pub(super) open spec fn reads_name(term: formal::Json, name: Text) -> bool {
    super::shape::reads_field(term, name)
}

/// Whether no column from `b` on is read by one behind it.
pub(super) open spec fn unread(columns: Seq<(String, Term)>, b: int) -> bool {
    forall|c: int, i: int|
        b <= c < i < columns.len() ==> !#[trigger] reads_name(columns[i].1.formal(), columns[c].0@)
}

/// Whether a plan is another with some columns set in each row, one after the other: each
/// `map` sets some that read none of each other.
pub(super) open spec fn sets_turned(
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term)>,
) -> bool
    decreases columns.len(),
{
    if columns.len() == 0 {
        j == from
    } else {
        exists|b: int, m: formal::Json|
            0 <= b < columns.len() && #[trigger] sets_over(j, m, columns.skip(b)) && unread(
                columns,
                b,
            ) && sets_turned(m, from, columns.take(b))
    }
}

/// The columns with their values.
pub(super) open spec fn pairs_with(columns: Seq<(String, Term)>, values: Seq<Value>) -> Record {
    Seq::new(columns.len(), |i: int| (columns[i].0@, values[i]))
}

/// Whether each term has its value on a row that has the first `b` columns, where it reads
/// none of those between.
pub(super) open spec fn turned_told(
    w: World,
    columns: Seq<(String, Term)>,
    s: Scope,
    row: Record,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == columns.len()
    &&& forall|i: int, b: int|
        #![trigger columns[i], pairs_with(columns, values).take(b)]
        0 <= b <= i < columns.len() && (forall|c: int|
            b <= c < i ==> !#[trigger] reads_name(columns[i].1.formal(), columns[c].0@)) ==> worth(
            w,
            columns[i].1,
            Scope { row: over(row, pairs_with(columns, values).take(b)), ..s },
            values[i],
        )
}

/// A row with those columns.
pub(super) open spec fn turned(
    columns: Seq<(String, Term)>,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(Tuple) -> Tuple {
    |t: Tuple| Tuple { row: over(t.row, pairs_with(columns, values(t.row))), ..t }
}

/// Columns set behind others.
pub(super) proof fn lemma_over_add(r: Record, a: Record, b: Record)
    ensures
        over(over(r, a), b) == over(r, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_over_add(r, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

/// The rows of one `map`, by what its terms come to on each row of the source.
proof fn lemma_group_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    good: spec_fn(Record) -> bool,
) -> (source: (means::Plan, Scope))
    requires
        set.len() > 0,
        sets_over(j, from, set),
        says_plan(j, p),
        within(at, s),
        forall|row: Record, i: int|
            #![trigger good(row), set[i]]
            good(row) && 0 <= i < set.len() ==> super::beside::gives_some(
                w,
                set[i].1,
                Scope { row, ..s },
            ),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        (table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) ==> table(w, p, at)
            == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows.map_values(
                    |t: Tuple|
                        Tuple { row: over(t.row, super::beside::set_in(w, s, set, t.row)), ..t },
                ),
            ),
        },
{
    let n = choose|n: formal::Json| #[trigger]
        dressed(j, n) && is_node(n, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]);
    lemma_dressed_plan(j, n, p);
    lemma_set_node(n, from, set, p);
    let input = *p->Map_input;
    let named = p->Map_set;
    let nothing = means::Naming { names: Seq::empty(), like: Seq::empty() };
    let values = |row: Record|
        Seq::new(named.len(), |i: int| value_in(w, set[i].1, Scope { row, ..s }));
    assert forall|here: Scope, i: int|
        within(here, at) && good(here.row) && 0 <= i < named.len() implies #[trigger] gives(
        w,
        named[i].1,
        here,
        values(here.row)[i],
    ) by {
        let there = Scope { row: here.row, ..s };
        assert(named[i].0 == set[i].0@);
        assert(says_term(set[i].1.formal(), named[i].1));
        assert(super::beside::gives_some(w, set[i].1, there));
        let v = choose|v: Value| #[trigger] worth(w, set[i].1, there, v);
        lemma_value_in(w, set[i].1, named[i].1, there, here, v);
    }
    if table(w, input, at.part(0)) matches Ok(rows) ==> forall|i: int|
        0 <= i < rows.len() ==> good(#[trigger] rows[i].row) {
        lemma_map_on(w, p, at, values, good);
        if let Ok(rows) = table(w, input, at.part(0)) {
            let f = |t: Tuple|
                Tuple { row: over(t.row, super::beside::set_in(w, s, set, t.row)), ..t };
            let out = table(w, p, at)->Ok_0;
            assert forall|i: int| 0 <= i < rows.len() implies out[i] == f(#[trigger] rows[i]) by {
                let row = rows[i].row;
                lemma_all_stay(row);
                let more = Seq::new(named.len(), |k: int| (named[k].0, values(row)[k]));
                assert(more =~= super::beside::set_in(w, s, set, row)) by {
                    assert forall|k: int| 0 <= k < more.len() implies more[k]
                        == #[trigger] super::beside::set_in(w, s, set, row)[k] by {
                        assert(named[k].0 == set[k].0@);
                    }
                }
                assert(set_on(row, named, None, nothing, values(row)) == over(row, more));
            }
            assert(out =~= rows.map_values(f));
        }
    }
    (input, at.part(0))
}

/// The columns before `b` have their terms' values as all of them do.
proof fn lemma_turned_few(
    w: World,
    columns: Seq<(String, Term)>,
    b: int,
    s: Scope,
    row: Record,
    values: Seq<Value>,
)
    requires
        0 <= b < columns.len(),
        turned_told(w, columns, s, row, values),
    ensures
        turned_told(w, columns.take(b), s, row, values.take(b)),
{
    let (few, first) = (columns.take(b), values.take(b));
    let all = pairs_with(columns, values);
    let some = pairs_with(few, first);
    assert forall|i: int, c: int|
        #![trigger few[i], some.take(c)]
        0 <= c <= i < few.len() && (forall|d: int|
            c <= d < i ==> !#[trigger] reads_name(few[i].1.formal(), few[d].0@)) implies worth(
        w,
        few[i].1,
        Scope { row: over(row, some.take(c)), ..s },
        first[i],
    ) by {
        assert(some.take(c) =~= all.take(c));
        assert(columns[i] == few[i]);
        assert forall|d: int| c <= d < i implies !#[trigger] reads_name(
            columns[i].1.formal(),
            columns[d].0@,
        ) by {
            assert(few[d] == columns[d]);
        }
    }
}

/// A term of the columns from `b` on has a value on a row that has those before them.
proof fn lemma_turned_some(
    w: World,
    columns: Seq<(String, Term)>,
    b: int,
    i: int,
    s: Scope,
    base: Record,
    values: Seq<Value>,
)
    requires
        0 <= b < columns.len(),
        0 <= i < columns.len() - b,
        unread(columns, b),
        turned_told(w, columns, s, base, values),
    ensures
        super::beside::gives_some(
            w,
            columns.skip(b)[i].1,
            Scope { row: over(base, pairs_with(columns, values).take(b)), ..s },
        ),
{
    let row = over(base, pairs_with(columns, values).take(b));
    assert(columns[b + i] == columns.skip(b)[i]);
    assert(pairs_with(columns, values).take(b).len() == b);
    assert(worth(w, columns[b + i].1, Scope { row, ..s }, values[b + i]));
}

/// What one row has when the columns from `b` on are set behind those before it: them all.
proof fn lemma_turned_row(
    w: World,
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term)>,
    b: int,
    p: means::Plan,
    s: Scope,
    base: Record,
    values: Seq<Value>,
)
    requires
        0 <= b < columns.len(),
        unread(columns, b),
        sets_over(j, from, columns.skip(b)),
        says_plan(j, p),
        turned_told(w, columns, s, base, values),
    ensures
        pairs_with(columns.take(b), values.take(b)) == pairs_with(columns, values).take(b),
        over(
            over(base, pairs_with(columns, values).take(b)),
            super::beside::set_in(
                w,
                s,
                columns.skip(b),
                over(base, pairs_with(columns, values).take(b)),
            ),
        ) == over(base, pairs_with(columns, values)),
{
    let (few, set) = (columns.take(b), columns.skip(b));
    assert(pairs_with(few, values.take(b)) =~= pairs_with(columns, values).take(b));
    let all = pairs_with(columns, values);
    let row = over(base, all.take(b));
    let more = super::beside::set_in(w, s, set, row);
    assert(more =~= all.skip(b)) by {
        assert forall|k: int| 0 <= k < more.len() implies #[trigger] more[k] == all.skip(b)[k] by {
            let there = Scope { row, ..s };
            assert(columns[b + k] == set[k]);
            assert(worth(w, columns[b + k].1, there, values[b + k]));
            lemma_set_value(w, j, from, set, p, k, there, values[b + k]);
        }
    }
    lemma_over_add(base, all.take(b), more);
    assert(all.take(b) + all.skip(b) =~= all);
}

/// Each row of a plan with some columns set one after the other: it has them all, each with
/// the value that its term has where what it reads is set.
pub(super) proof fn lemma_turned_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term)>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
) -> (source: (means::Plan, Scope))
    requires
        sets_turned(j, from, columns),
        says_plan(j, p),
        within(at, s),
        forall|row: Record| #[trigger] good(row) ==> turned_told(w, columns, s, row, values(row)),
    ensures
        says_plan(from, source.0),
        within(source.1, s),
        (table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row)) ==> table(w, p, at)
            == match table(w, source.0, source.1) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(rows) => Ok::<Table, Stop>(rows.map_values(turned(columns, values))),
        },
    decreases columns.len(),
{
    if columns.len() == 0 {
        if let Ok(rows) = table(w, p, at) {
            assert(rows.map_values(turned(columns, values)) =~= rows);
        }
        (p, at)
    } else {
        let (b, m) = choose|b: int, m: formal::Json|
            0 <= b < columns.len() && #[trigger] sets_over(j, m, columns.skip(b)) && unread(
                columns,
                b,
            ) && sets_turned(m, from, columns.take(b));
        let (few, set) = (columns.take(b), columns.skip(b));
        let first = |row: Record| values(row).take(b);
        assert forall|row: Record| #[trigger] good(row) implies turned_told(
            w,
            few,
            s,
            row,
            first(row),
        ) by {
            lemma_turned_few(w, columns, b, s, row, values(row));
        }
        // The rows that the last `map` reads.
        let half = |row: Record|
            exists|base: Record| #[trigger]
                good(base) && row == over(base, pairs_with(columns, values(base)).take(b));
        assert forall|row: Record, i: int|
            #![trigger half(row), set[i]]
            half(row) && 0 <= i < set.len() implies super::beside::gives_some(
            w,
            set[i].1,
            Scope { row, ..s },
        ) by {
            let base = choose|base: Record| #[trigger]
                good(base) && row == over(base, pairs_with(columns, values(base)).take(b));
            assert(good(base));
            lemma_turned_some(w, columns, b, i, s, base, values(base));
        }
        let mid = lemma_group_rows(w, j, m, set, p, at, s, half);
        let source = lemma_turned_rows(w, m, from, few, mid.0, mid.1, s, first, good);
        if table(w, source.0, source.1) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row) {
            if let Ok(rows) = table(w, source.0, source.1) {
                let between = rows.map_values(turned(few, first));
                assert forall|i: int| 0 <= i < rows.len() implies half(#[trigger] between[i].row)
                    && between[i].row == over(
                    rows[i].row,
                    pairs_with(columns, values(rows[i].row)).take(b),
                ) by {
                    let base = rows[i].row;
                    assert(good(base));
                    lemma_turned_row(w, j, m, columns, b, p, s, base, values(base));
                }
                let out = table(w, p, at)->Ok_0;
                assert forall|i: int| 0 <= i < rows.len() implies out[i] == turned(columns, values)(
                    #[trigger] rows[i],
                ) by {
                    let base = rows[i].row;
                    assert(good(base));
                    assert(between[i].row == over(base, pairs_with(columns, values(base)).take(b)));
                    lemma_turned_row(w, j, m, columns, b, p, s, base, values(base));
                }
                assert(out =~= rows.map_values(turned(columns, values)));
            }
        }
        source
    }
}

/// The value of a term of a `map` that is read is the one it is proved to be worth.
proof fn lemma_set_value(
    w: World,
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
    k: int,
    s: Scope,
    v: Value,
)
    requires
        0 <= k < set.len(),
        sets_over(j, from, set),
        says_plan(j, p),
        worth(w, set[k].1, s, v),
    ensures
        value_in(w, set[k].1, s) == v,
{
    let n = choose|n: formal::Json| #[trigger]
        dressed(j, n) && is_node(n, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]);
    lemma_dressed_plan(j, n, p);
    lemma_set_node(n, from, set, p);
    let named = p->Map_set;
    assert(named[k].0 == set[k].0@);
    lemma_value_in(w, set[k].1, named[k].1, s, s, v);
}

/// One more `map` in a chain of them.
pub(super) proof fn lemma_turn(
    j: formal::Json,
    m: formal::Json,
    from: formal::Json,
    all: Seq<(String, Term)>,
    b: int,
    i: int,
    set: Seq<(String, Term)>,
)
    requires
        0 <= b < i <= all.len(),
        set.len() == i - b,
        forall|k: int| 0 <= k < set.len() ==> pair(#[trigger] set[k]) == pair(all[b + k]),
        exists|n: formal::Json| #[trigger]
            dressed(j, n) && is_node(n, "map"@, seq![("input"@, m), ("set"@, each_pair(set))]),
        unread(all.take(i), b),
        sets_turned(m, from, all.take(b)),
    ensures
        sets_turned(j, from, all.take(i)),
{
    let some = all.take(i);
    let last = some.skip(b);
    assert forall|k: int| 0 <= k < set.len() implies pair(#[trigger] set[k]) == pair(last[k]) by {
        assert(last[k] == all[b + k]);
    }
    assert(each_pair(set)->List_0 =~= each_pair(last)->List_0);
    assert(sets_over(j, m, last));
    assert(some.take(b) =~= all.take(b));
}

/// Two columns that are written alike have one name and one term.
pub(super) proof fn lemma_pair_name(a: (String, Term), b: (String, Term))
    requires
        pair(a) == pair(b),
    ensures
        a.0@ == b.0@,
        a.1.formal() == b.1.formal(),
{
    let (x, y) = (pair(a)->List_0, pair(b)->List_0);
    assert(x[0] == y[0] && x[1] == y[1]);
}

/// A plan that filters is that where a part of it says where it stands.
pub(super) proof fn lemma_dressed_sieve(
    j: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    test: formal::Json,
)
    requires
        dressed(j, bare),
        sieves(bare, from, test),
    ensures
        sieves(j, from, test),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (
    p matches means::Plan::Filter { input, condition } && says_plan(from, *input) && says(
        test,
        condition,
    )) by {
        lemma_dressed_plan(j, bare, p);
    }
}

} // verus!
