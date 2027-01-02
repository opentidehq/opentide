//! Stages that read the order of the rows (#5243): `prev`, `next`, `row_number`, and a `take`
//! some stages after a `sort`.
//!
//! A module has no order of its rows that lasts from one node to the next. So a `sort` whose
//! order something reads gives each row its place, a number in a column that no query can
//! write ([`PLACE`]), and each stage after it goes by that number. Here is what such rows are,
//! and that a stage that goes row by row makes of them what it makes of the rows without it:
//! the same rows, each with the number of the row that it comes from, so still in order.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, in_order, with};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::meaning::tables::named::{
    item_row, items_at, made_at, made_names, made_rows, put_items,
};
use super::meaning::tables::rows::{Rows, picks, row_by_row, then};
use super::meaning::tables::{at_row, kept_row, where_at, where_rows};
use super::meaning::{Asked, Tabled, kept_as, test};
use super::staged::{after_stage, all_fit, fits_row};
use super::tree::{Does, Expr, Item, Stage};
use super::unnamed::{lemma_test, like_for, rows_alike, valued, writes};
use super::unnamed_stages::{lemma_items_at, paired, plain_items, shapes_alike};
use crate::told::applied::{
    lemma_column_less, lemma_filter_in_order, lemma_less_map, lemma_same_columns,
    lemma_with_in_order, lemma_with_map, less,
};

verus! {

/// The column that holds the place of a row among the sorted.
pub(in crate::kql) open spec fn place() -> Text {
    "place::1"@
}

/// A row with its place.
pub(in crate::kql) open spec fn put(row: Record, n: int) -> Record {
    with(row, place(), Value::Int(n))
}

/// Whether numbers go up, one after the other.
pub(in crate::kql) open spec fn goes_up(nums: Seq<int>) -> bool {
    forall|i: int, j: int| 0 <= i < j < nums.len() ==> #[trigger] nums[i] < #[trigger] nums[j]
}

/// Whether `out` are these rows, each with its place.
pub(in crate::kql) open spec fn are_put(
    out: Seq<Record>,
    rows: Seq<Record>,
    nums: Seq<int>,
) -> bool {
    &&& out.len() == rows.len()
    &&& nums.len() == rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] out[i] == put(rows[i], nums[i])
}

/// The outcomes of `may`, whose rows have their places.
pub(in crate::kql) open spec fn placed(may: Rows) -> Rows {
    |f: Fate<Seq<Record>>|
        match f {
            Err(_) => may(f),
            Ok(out) => are_placed(may, out),
        }
}

/// Whether these are rows of `may` with their places.
pub(in crate::kql) open spec fn are_placed(may: Rows, out: Seq<Record>) -> bool {
    exists|rows: Seq<Record>, nums: Seq<int>| #[trigger]
        are_put(out, rows, nums) && goes_up(nums) && may(Ok(rows))
}

/// A table whose rows have their places. Its columns do not say so: no expression of a query
/// finds the place.
pub(in crate::kql) open spec fn with_places(t: Tabled) -> Tabled {
    Tabled { may: placed(t.may), sorted: true, ..t }
}

/// Such rows are outcomes of it.
pub(in crate::kql) proof fn lemma_placed(
    may: Rows,
    out: Seq<Record>,
    rows: Seq<Record>,
    nums: Seq<int>,
)
    requires
        are_put(out, rows, nums),
        goes_up(nums),
        may(Ok(rows)),
    ensures
        placed(may)(Ok(out)),
{
    assert(are_placed(may, out));
}

// ------------------------------------------------------------------ row by row
/// Whether what a row gives with its place is what it gives without, with that place: the same
/// stop, no row, or one.
pub(in crate::kql) open spec fn lifts(f: Fate<Seq<Record>>, g: Fate<Seq<Record>>, n: int) -> bool {
    match (f, g) {
        (Err(a), Err(b)) => a == b,
        (Ok(x), Ok(y)) => x.len() == y.len() && y.len() <= 1 && (y.len() == 1 ==> x[0] == put(
            y[0],
            n,
        )),
        _ => false,
    }
}

/// Whether what some rows give with their places is what they give without, none of them placed
/// after `n`.
spec fn lifts_all(f: Fate<Seq<Record>>, g: Fate<Seq<Record>>, nums: Seq<int>, k: nat) -> bool {
    match (f, g) {
        (Err(a), Err(b)) => a == b,
        (Ok(x), Ok(y)) => some_lifted(x, y, nums, k),
        _ => false,
    }
}

/// Whether rows are others with some such places.
spec fn some_lifted(out: Seq<Record>, rows: Seq<Record>, nums: Seq<int>, k: nat) -> bool {
    exists|ns: Seq<int>| #[trigger] are_lifted(out, rows, ns, nums, k)
}

/// Whether rows are others with these places, none after the last of the first `k`.
spec fn are_lifted(
    out: Seq<Record>,
    rows: Seq<Record>,
    ns: Seq<int>,
    nums: Seq<int>,
    k: nat,
) -> bool {
    are_put(out, rows, ns) && goes_up(ns) && are_by(ns, nums, k)
}

/// Whether none of some numbers is after the last of the first `k` of others.
spec fn are_by(ns: Seq<int>, nums: Seq<int>, k: nat) -> bool {
    forall|i: int| 0 <= i < ns.len() ==> k > 0 && #[trigger] ns[i] <= nums[k - 1]
}

/// Such rows are all that it asks for.
proof fn lemma_lifted_so(out: Seq<Record>, rows: Seq<Record>, ns: Seq<int>, nums: Seq<int>, k: nat)
    requires
        are_lifted(out, rows, ns, nums, k),
    ensures
        lifts_all(Ok(out), Ok(rows), nums, k),
{
    assert(some_lifted(out, rows, nums, k));
}

proof fn lemma_lifts_all(
    nums: Seq<int>,
    k: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        goes_up(nums),
        k <= nums.len(),
        forall|i: int| 0 <= i < k ==> lifts(#[trigger] f(i), g(i), nums[i]),
    ensures
        lifts_all(each_row(k, f), each_row(k, g), nums, k),
    decreases k,
{
    reveal_with_fuel(each_row, 2);
    if k == 0 {
        let (rows, none) = (Seq::<Record>::empty(), Seq::<int>::empty());
        lemma_lifted_so(rows, rows, none, nums, k);
        assert(each_row(k, f) =~= Ok::<Seq<Record>, Stop>(rows));
        assert(each_row(k, g) =~= Ok::<Seq<Record>, Stop>(rows));
    } else {
        let m = (k - 1) as nat;
        lemma_lifts_all(nums, m, f, g);
        assert(lifts(f(k - 1), g(k - 1), nums[k - 1]));
        if let (Ok(done), Ok(other)) = (each_row(m, f), each_row(m, g)) {
            let ns = choose|ns: Seq<int>| #[trigger] are_lifted(done, other, ns, nums, m);
            assert forall|i: int| 0 <= i < ns.len() implies #[trigger] ns[i] < nums[k - 1] by {
                assert(nums[m - 1] < nums[k - 1]);
            }
            lemma_lifted_so(done, other, ns, nums, k);
            if let (Ok(x), Ok(y)) = (f(k - 1), g(k - 1)) {
                if y.len() == 1 {
                    let more = ns.push(nums[k - 1]);
                    assert(are_put(done + x, other + y, more)) by {
                        assert forall|i: int| 0 <= i < (other + y).len() implies #[trigger] (done
                            + x)[i] == put((other + y)[i], more[i]) by {
                            if i < other.len() {
                                assert(done[i] == put(other[i], ns[i]));
                            }
                        }
                    }
                    assert(goes_up(more));
                    assert(each_row(k, f) == Ok::<Seq<Record>, Stop>(done + x));
                    assert(each_row(k, g) == Ok::<Seq<Record>, Stop>(other + y));
                    assert forall|i: int| 0 <= i < more.len() implies #[trigger] more[i] <= nums[k
                        - 1] by {
                        if i < ns.len() {
                            assert(more[i] == ns[i]);
                        }
                    }
                    assert(are_by(more, nums, k));
                    lemma_lifted_so(done + x, other + y, more, nums, k);
                } else {
                    assert(done + x =~= done);
                    assert(other + y =~= other);
                    assert(each_row(k, f) == Ok::<Seq<Record>, Stop>(done));
                    assert(each_row(k, g) == Ok::<Seq<Record>, Stop>(other));
                }
            } else if f(k - 1) == Err::<Seq<Record>, Stop>(Stop::Row) {
                assert(each_row(k, f) == Ok::<Seq<Record>, Stop>(done));
                assert(each_row(k, g) == Ok::<Seq<Record>, Stop>(other));
            } else {
                assert(each_row(k, f) is Err);
                assert(each_row(k, g) == each_row(k, f));
            }
        } else {
            assert(each_row(k, f) == each_row(m, f));
            assert(each_row(k, g) == each_row(m, g));
        }
    }
}

/// A stage that goes row by row gives rows with their places what it gives the rows without, in
/// their order.
pub(in crate::kql) proof fn lemma_lifted(
    out: Seq<Record>,
    rows: Seq<Record>,
    nums: Seq<int>,
    a: spec_fn(int, Fate<Seq<Record>>) -> bool,
    b: spec_fn(int, Fate<Seq<Record>>) -> bool,
    f: Fate<Seq<Record>>,
)
    requires
        are_put(out, rows, nums),
        goes_up(nums),
        forall|i: int, x: Fate<Seq<Record>>|
            0 <= i < rows.len() && #[trigger] a(i, x) ==> exists|y: Fate<Seq<Record>>| #[trigger]
                b(i, y) && lifts(x, y, nums[i]),
        row_by_row(out.len(), a)(f),
    ensures
        placed(row_by_row(rows.len(), b))(f),
{
    let n = rows.len();
    let one = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger] picks(n, a, pick, f);
    let other = |i: int|
        choose|y: Fate<Seq<Record>>| #[trigger] b(i, y) && lifts(one(i), y, nums[i]);
    assert forall|i: int| 0 <= i < n implies b(i, #[trigger] other(i)) && lifts(
        one(i),
        other(i),
        nums[i],
    ) by {
        assert(a(i, one(i)));
    }
    assert forall|i: int| 0 <= i < n implies lifts(#[trigger] one(i), other(i), nums[i]) by {
        assert(b(i, other(i)));
    }
    lemma_lifts_all(nums, n, one, other);
    let g = each_row(n, other);
    assert(picks(n, b, other, g));
    assert(row_by_row(n, b)(g));
    if let (Ok(x), Ok(y)) = (each_row(n, one), g) {
        let ns = choose|ns: Seq<int>| #[trigger] are_lifted(x, y, ns, nums, n);
        assert(are_put(x, y, ns) && goes_up(ns));
    }
}

/// The same of a stage, over every outcome of the rows before it.
pub(in crate::kql) proof fn lemma_then_lifted(
    may: Rows,
    a: spec_fn(Seq<Record>) -> Rows,
    b: spec_fn(Seq<Record>) -> Rows,
    f: Fate<Seq<Record>>,
)
    requires
        forall|out: Seq<Record>, rows: Seq<Record>, nums: Seq<int>, x: Fate<Seq<Record>>|
            may(Ok(rows)) && #[trigger] are_put(out, rows, nums) && goes_up(nums) && #[trigger] a(
                out,
            )(x) ==> placed(b(rows))(x),
        then(placed(may), a)(f),
    ensures
        placed(then(may, b))(f),
{
    let h = choose|h: Fate<Seq<Record>>| #[trigger]
        placed(may)(h) && match h {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(out) => a(out)(f),
        };
    match h {
        Err(stop) => {
            assert(may(h));
            assert(then(may, b)(f));
        },
        Ok(out) => {
            let (rows, nums) = choose|rows: Seq<Record>, nums: Seq<int>| #[trigger]
                are_put(out, rows, nums) && goes_up(nums) && may(Ok(rows));
            assert(a(out)(f));
            assert(placed(b(rows))(f));
            let was = Ok::<Seq<Record>, Stop>(rows);
            assert(may(was));
            match f {
                Err(_) => {
                    assert(b(rows)(f));
                    assert(then(may, b)(f));
                },
                Ok(x) => {
                    let (y, ns) = choose|y: Seq<Record>, ns: Seq<int>| #[trigger]
                        are_put(x, y, ns) && goes_up(ns) && b(rows)(Ok(y));
                    assert(then(may, b)(Ok(y)));
                },
            }
        },
    }
}

// ------------------------------------------------------------------ what a query can name
/// The names that read nothing of a row's place.
pub(in crate::kql) open spec fn beyond_place() -> ISet<Text> {
    ISet::new(|name: Text| !read_from(name, place()))
}

/// Whether the place is the only thing that is dropped.
pub(in crate::kql) open spec fn is_place() -> spec_fn(Text) -> bool {
    |n: Text| n == place()
}

/// A row with its place, without it again.
pub(in crate::kql) proof fn lemma_put_less(row: Record, n: int)
    requires
        in_order(row),
        !as_map(row).contains_key(place()),
    ensures
        in_order(put(row, n)),
        less(put(row, n), is_place()) == row,
        as_map(put(row, n)) == as_map(row).insert(place(), Value::Int(n)),
{
    lemma_with_in_order(row, place(), Value::Int(n));
    lemma_with_map(row, place(), Value::Int(n));
    lemma_less_map(put(row, n), is_place());
    lemma_filter_in_order(put(row, n), |c: (Text, Value)| !is_place()(c.0));
    assert(as_map(less(put(row, n), is_place())) =~= as_map(row));
    lemma_same_columns(less(put(row, n), is_place()), row);
}

/// A query reads the same of a row with its place as without it.
proof fn lemma_put_alike(row: Record, n: int, stored: Map<Text, Text>)
    requires
        in_order(row),
        !as_map(row).contains_key(place()),
        stored == Map::<Text, Text>::empty(),
    ensures
        rows_alike(put(row, n), row, stored, beyond_place()),
{
    lemma_put_less(row, n);
    assert forall|name: Text| #[trigger] beyond_place().contains(name) implies column(
        Value::Map(put(row, n)),
        kept_as(stored, name),
    ) == column(Value::Map(row), kept_as(stored, name)) by {
        lemma_column_less(put(row, n), is_place(), name);
    }
}

/// Whether no row that a table may have holds a place of its own, and each is a row.
pub(in crate::kql) open spec fn has_no_place(may: Rows) -> bool {
    forall|rows: Seq<Record>, i: int|
        may(Ok(rows)) && 0 <= i < rows.len() ==> in_order(#[trigger] rows[i]) && !as_map(
            rows[i],
        ).contains_key(place())
}

proof fn lemma_are_paired(
    out: Seq<Record>,
    rows: Seq<Record>,
    nums: Seq<int>,
    stored: Map<Text, Text>,
)
    requires
        are_put(out, rows, nums),
        stored == Map::<Text, Text>::empty(),
        forall|i: int|
            0 <= i < rows.len() ==> in_order(#[trigger] rows[i]) && !as_map(rows[i]).contains_key(
                place(),
            ),
    ensures
        paired(stored, beyond_place(), Ok(out), Ok(rows)),
{
    assert forall|i: int| 0 <= i < out.len() implies rows_alike(
        #[trigger] out[i],
        rows[i],
        stored,
        beyond_place(),
    ) by {
        lemma_put_alike(rows[i], nums[i], stored);
    }
}

// ------------------------------------------------------------------ `where`
/// `where` of rows with their places is `where` of the rows.
pub(in crate::kql) proof fn lemma_where_placed(q: Asked, t: Tabled, e: Expr, f: Fate<Seq<Record>>)
    requires
        t.stored == Map::<Text, Text>::empty(),
        has_no_place(t.may),
        writes(e, beyond_place()),
        valued(e),
        then(placed(t.may), where_rows(q, with_places(t), e))(f),
    ensures
        placed(then(t.may, where_rows(q, t, e)))(f),
{
    let u = with_places(t);
    let n = beyond_place();
    assert forall|out: Seq<Record>, rows: Seq<Record>, nums: Seq<int>, x: Fate<Seq<Record>>|
        (t.may)(Ok(rows)) && #[trigger] are_put(out, rows, nums) && goes_up(nums)
            && #[trigger] where_rows(q, u, e)(out)(x) implies placed(where_rows(q, t, e)(rows))(
        x,
    ) by {
        lemma_are_paired(out, rows, nums, t.stored);
        let (a, b) = (where_at(q, u, e, out), where_at(q, t, e, rows));
        assert forall|i: int, x: Fate<Seq<Record>>|
            0 <= i < rows.len() && #[trigger] a(i, x) implies exists|y: Fate<Seq<Record>>|
         #[trigger]
            b(i, y) && lifts(x, y, nums[i]) by {
            let (l, r) = (at_row(q, u, out, i), at_row(q, t, rows, i));
            assert(rows_alike(out[i], rows[i], t.stored, n));
            assert(like_for(l, r, n));
            lemma_test(l, r, e, n);
            let v = choose|v: Fate<Truth>| #[trigger]
                test(l, e)(v) && x == match v {
                    Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![out[i]]),
                    Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                    Err(stop) => Err::<Seq<Record>, Stop>(stop),
                };
            let y = match v {
                Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![rows[i]]),
                Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            };
            assert(test(r, e)(v));
            assert(kept_row(test(r, e), rows[i], y));
            assert(b(i, y));
        }
        lemma_lifted(out, rows, nums, a, b, x);
    }
    lemma_then_lifted(t.may, where_rows(q, u, e), where_rows(q, t, e), f);
}

// ------------------------------------------------------------------ `extend`
/// Columns set in a row with its place are set in the row, which then gets its place.
proof fn lemma_put_items(row: Record, n: int, names: Seq<Text>, vs: Seq<Fate<Value>>, k: nat)
    requires
        in_order(row),
        k <= names.len(),
        forall|i: int| 0 <= i < names.len() ==> #[trigger] names[i] != place(),
    ensures
        in_order(put_items(Map::empty(), row, names, vs, k)),
        put_items(Map::empty(), put(row, n), names, vs, k) == put(
            put_items(Map::empty(), row, names, vs, k),
            n,
        ),
    decreases k,
{
    if 0 < k <= vs.len() {
        let m = (k - 1) as nat;
        lemma_put_items(row, n, names, vs, m);
        let made = put_items(Map::empty(), row, names, vs, m);
        let one = put_items(Map::empty(), row, names, vs, k);
        assert(names[k - 1] != place());
        assert(kept_as(Map::empty(), names[k - 1]) == names[k - 1]);
        let (name, v) = (names[k - 1], vs[k - 1]->Ok_0);
        assert(one == with(made, name, v));
        lemma_with_in_order(made, name, v);
        lemma_with_map(made, name, v);
        lemma_with_in_order(made, place(), Value::Int(n));
        lemma_with_map(made, place(), Value::Int(n));
        lemma_with_in_order(put(made, n), name, v);
        lemma_with_map(put(made, n), name, v);
        lemma_with_in_order(one, place(), Value::Int(n));
        lemma_with_map(one, place(), Value::Int(n));
        assert(as_map(with(put(made, n), name, v)) =~= as_map(put(one, n)));
        lemma_same_columns(with(put(made, n), name, v), put(one, n));
    }
}

/// `extend` of rows with their places is `extend` of the rows.
pub(in crate::kql) proof fn lemma_extend_placed(q: Asked, t: Tabled, s: Stage, f: Fate<Seq<Record>>)
    requires
        s.is is Extend,
        t.stored == Map::<Text, Text>::empty(),
        t.sorted,
        has_no_place(t.may),
        plain_items(s, beyond_place()),
        !made_names(t.columns, s).contains(place()),
        then(placed(t.may), made_rows(q, with_places(t), s))(f),
    ensures
        placed(then(t.may, made_rows(q, t, s)))(f),
{
    let u = with_places(t);
    let n = beyond_place();
    let names = made_names(t.columns, s);
    assert forall|out: Seq<Record>, rows: Seq<Record>, nums: Seq<int>, x: Fate<Seq<Record>>|
        (t.may)(Ok(rows)) && #[trigger] are_put(out, rows, nums) && goes_up(nums)
            && #[trigger] made_rows(q, u, s)(out)(x) implies placed(made_rows(q, t, s)(rows))(
        x,
    ) by {
        lemma_are_paired(out, rows, nums, t.stored);
        let (a, b) = (made_at(q, u, s, out), made_at(q, t, s, rows));
        assert forall|i: int, x: Fate<Seq<Record>>|
            0 <= i < rows.len() && #[trigger] a(i, x) implies exists|y: Fate<Seq<Record>>|
         #[trigger]
            b(i, y) && lifts(x, y, nums[i]) by {
            let vs = choose|vs: Seq<Fate<Value>>|
                items_at(q, u, s, out, i, vs) && x == #[trigger] item_row(u, s, out[i], vs);
            lemma_items_at(q, u, t, s, n, out, rows, i, vs);
            let y = item_row(t, s, rows[i], vs);
            lemma_put_items(rows[i], nums[i], names, vs, names.len());
            assert(b(i, y));
            assert(lifts(x, y, nums[i]));
        }
        lemma_lifted(out, rows, nums, a, b, x);
    }
    lemma_then_lifted(t.may, made_rows(q, u, s), made_rows(q, t, s), f);
}

} // verus!
