//! What a node gives that puts the rows of one table with rows of another: a
//! `join` on equal keys, an `apply` of a plan to each row, and a `fill` of the
//! points that have no row.
//!
//! What is proved: of two rows with a pair of key terms each, they are a pair when
//! the values are equal as keys, and what a missing value does is as the node says;
//! a `semi` join gives the left rows that have a pair and an `anti` join those that
//! have none, each as it was; an `inner` join gives each left row with each of its
//! pairs and a `left` join those and the left rows that have none; a column of a
//! pair has the value of the side that `clash` names, or the other's where that one
//! is missing; an `apply` with no `max` runs its plan once for each row, with what is
//! passed in, and lays the rows of each run over that row; a `fill` keeps its input
//! and adds a row for each combination of its keys and each point of its grid that no
//! row has.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, as_map, both, each, each_row, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{apply_is, fill_is, giving, join_is, reading, side_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    KeyedBy, Reads, RowKey, Says, Sets, all_rows, as_keys, choices, different_keys, keys_of, lacks,
    product, read_all, row_keys, set, those,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::sets;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::points;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, merged, paired, renamed, share, side_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, holds, key, one, over, value_at, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, JoinKind, ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::applied::{
    beside, is_run_of, lemma_keys, lemma_less_map, lemma_with_map, less, passed_in,
};
#[cfg(verus_keep_ghost)]
use super::rows::within;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- Which rows are a pair
/// Whether a row lacks one of the keys that these are the values of. A list of
/// one value is that value.
pub open spec fn lacks_key(values: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < values.len() && one(#[trigger] values[i]) is Missing
}

/// Whether two rows, by the values of their key terms, are a pair: the values are
/// equal as keys, and under `drop` or `alone` none of them is missing. Under
/// `same` a missing value is equal to a missing value.
pub open spec fn is_pair(missing: MissingKey, a: Seq<Value>, b: Seq<Value>) -> bool {
    &&& as_keys(a) == as_keys(b)
    &&& missing is Same || !lacks_key(a)
}

/// Whether a row with these key values is left out of the whole join: under `drop`
/// a row that lacks a key is in no result. Under `same` and `alone` none is.
pub open spec fn is_out(missing: MissingKey, values: Seq<Value>) -> bool {
    missing is Drop && lacks_key(values)
}

/// Whether some row of the right table is a pair with a row of these key values.
pub open spec fn has_pair(
    missing: MissingKey,
    values: Seq<Value>,
    right: Table,
    right_values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    exists|j: int|
        0 <= j < right.len() && is_pair(missing, values, #[trigger] right_values(right[j].row))
}

/// The left rows that a `semi` join gives.
pub open spec fn with_pair(
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
) -> Table {
    kept(left, |row: Record| has_pair(missing, left_values(row), right, right_values))
}

/// The left rows that have no pair and are not left out: those that an `anti` join
/// gives.
pub open spec fn without_pair(
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
) -> Table {
    kept(
        left,
        |row: Record|
            !is_out(missing, left_values(row)) && !has_pair(
                missing,
                left_values(row),
                right,
                right_values,
            ),
    )
}

/// Whether some row of the left table is a pair with a row of these key values.
pub open spec fn has_left(
    missing: MissingKey,
    values: Seq<Value>,
    left: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    exists|i: int|
        0 <= i < left.len() && is_pair(missing, #[trigger] left_values(left[i].row), values)
}

/// The right rows that have no pair and are not left out, each column under the name that
/// `names` gives it: those that a `right` and a `full` join give after the pairs.
pub open spec fn right_without(
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    names: Map<Text, Text>,
) -> Table {
    kept(
        right,
        |row: Record|
            !is_out(missing, right_values(row)) && !has_left(
                missing,
                right_values(row),
                left,
                left_values,
            ),
    ).map_values(|r: Tuple| Tuple { row: renamed(r.row, names), behind: r.behind })
}

/// What a join that gives the columns of both sides gives, by its kind: the pairs, and after
/// them the rows that have none of the sides it keeps.
pub open spec fn beside_by(
    kind: JoinKind,
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    names: Map<Text, Text>,
    clash: Clash,
) -> Table {
    let pairs = all_pairs(missing, left, right, left_values, right_values, names, clash);
    let without = without_pair(missing, left, right, left_values, right_values);
    let alone = right_without(missing, left, right, left_values, right_values, names);
    match kind {
        JoinKind::Inner => pairs,
        JoinKind::Left => pairs + without,
        JoinKind::Right => pairs + alone,
        JoinKind::Full => pairs + without + alone,
        JoinKind::Semi => with_pair(missing, left, right, left_values, right_values),
        JoinKind::Anti => without,
    }
}

/// Each left row with each right row that is a pair with it, left row by left row, the right
/// one's columns under the names that `names` gives them.
pub open spec fn all_pairs(
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    names: Map<Text, Text>,
    clash: Clash,
) -> Table {
    Seq::new(
        left.len(),
        |i: int|
            kept(
                right,
                |row: Record| is_pair(missing, left_values(left[i].row), right_values(row)),
            ).map_values(
                |r: Tuple|
                    Tuple {
                        row: paired(left[i].row, renamed(r.row, names), clash),
                        behind: left[i].behind.union(r.behind),
                    },
            ),
    ).flatten()
}

// ---- The pairs
/// The rows that one left row gives with its pairs on the right, in the order of the
/// right table: the columns of both, and the events behind both.
pub open spec fn pairs_for(
    missing: MissingKey,
    one: Tuple,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
) -> Table {
    kept(right, |row: Record| is_pair(missing, left_values(one.row), right_values(row))).map_values(
        |r: Tuple| Tuple { row: paired(one.row, r.row, clash), behind: one.behind.union(r.behind) },
    )
}

/// The pairs of two tables, those of each left row one after the other. The columns
/// of each are what `lemma_pair_columns` says.
pub open spec fn pairs_of(
    missing: MissingKey,
    left: Table,
    right: Table,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    clash: Clash,
) -> Table {
    Seq::new(
        left.len(),
        |i: int| pairs_for(missing, left[i], right, left_values, right_values, clash),
    ).flatten()
}

/// What stands under each name after some columns are set, whatever the record.
proof fn lemma_set_map(r: Record, set: Record)
    ensures
        as_map(over(r, set)) == as_map(r).union_prefer_right(as_map(set)),
    decreases set.len(),
{
    if set.len() == 0 {
        assert(as_map(r).union_prefer_right(as_map(set)) =~= as_map(r));
    } else {
        let rest = set.drop_last();
        lemma_set_map(r, rest);
        lemma_with_map(over(r, rest), set.last().0, set.last().1);
        assert(as_map(over(r, set)) =~= as_map(r).union_prefer_right(as_map(set)));
    }
}

/// The columns of a pair are those of either row. Each has the value of the row that
/// wins, the right one under `clash` `right` and the left one under `left`, which is
/// what is read where no `clash` is written; where that value is missing, the other
/// row's.
pub proof fn lemma_pair_columns(left: Record, right: Record, clash: Clash, name: Text)
    ensures
        holds(paired(left, right, clash), name) == (holds(left, name) || holds(right, name)),
        value_at(paired(left, right, clash), name) == ({
            let (wins, other) = if clash is Right {
                (right, left)
            } else {
                (left, right)
            };
            if value_at(wins, name) is Missing {
                value_at(other, name)
            } else {
                value_at(wins, name)
            }
        }),
{
    let (wins, other) = if clash is Right {
        (right, left)
    } else {
        (left, right)
    };
    let gone = |n: Text| value_at(wins, n) is Missing && holds(other, n);
    let stay = wins.filter(
        |c: (Text, Value)| !(value_at(wins, c.0) is Missing) || !holds(other, c.0),
    );
    assert(stay == less(wins, gone)) by {
        assert((|c: (Text, Value)| !(value_at(wins, c.0) is Missing) || !holds(other, c.0)) =~= (|
            c: (Text, Value),
        |
            !gone(c.0)));
    }
    let both = paired(left, right, clash);
    assert(both == over(other, stay));
    lemma_set_map(other, stay);
    lemma_less_map(wins, gone);
    lemma_keys(both, name);
    lemma_keys(wins, name);
    lemma_keys(other, name);
    lemma_keys(stay, name);
}

/// With no new names, a right row keeps its columns.
pub(super) proof fn lemma_no_names(row: Record)
    ensures
        renamed(row, Map::empty()) == row,
{
    let names = Map::<Text, Text>::empty();
    let others = |c: (Text, Value)| !names.contains_key(c.0);
    let named = |c: (Text, Value)| names.contains_key(c.0);
    lemma_all_or_none(row, others, true);
    lemma_all_or_none(row, named, false);
    assert(opentide_semantics::nodes::moved(row, names) =~= Record::empty());
    let none = Record::empty();
    reveal(Seq::filter);
    assert(none.filter(|c: (Text, Value)| !(value_at(none, c.0) is Missing) || !holds(row, c.0))
        =~= none);
}

// algebra: replace with algebra::seqs::lemma_filter_all and lemma_filter_none, PR 4, once it is in (the plan's statement, a copy here)
/// A filter that every column passes leaves a record, and one that none does empties
/// it.
proof fn lemma_all_or_none(row: Record, passes: spec_fn((Text, Value)) -> bool, all: bool)
    requires
        forall|c: (Text, Value)| #[trigger] passes(c) == all,
    ensures
        row.filter(passes) == if all {
            row
        } else {
            Record::empty()
        },
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_or_none(row.drop_last(), passes, all);
        assert(passes(row.last()) == all);
        assert(row.drop_last().push(row.last()) =~= row);
    } else {
        assert(row =~= Record::empty());
    }
}

// ---- The keys of a row
/// A list of one value is that value, as a key too.
pub proof fn lemma_one_is_key(v: Value)
    ensures
        key(one(v)) == key(v),
        key(v) is Missing <==> one(v) is Missing,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_is_key(items[0]);
        }
    }
}

/// Values that are equal as keys lack a key alike.
proof fn lemma_lack_alike(a: Seq<Value>, b: Seq<Value>)
    requires
        as_keys(a) == as_keys(b),
    ensures
        lacks_key(a) == lacks_key(b),
{
    assert(a.len() == as_keys(a).len() && b.len() == as_keys(b).len());
    assert forall|i: int| 0 <= i < a.len() implies (one(#[trigger] a[i]) is Missing <==> one(
        b[i],
    ) is Missing) by {
        assert(as_keys(a)[i] == key(a[i]) && as_keys(b)[i] == key(b[i]));
        lemma_one_is_key(a[i]);
        lemma_one_is_key(b[i]);
    }
    if lacks_key(b) {
        let i = choose|i: int| 0 <= i < b.len() && one(#[trigger] b[i]) is Missing;
        assert(one(a[i]) is Missing);
    }
}

/// With one choice for each column there is one way to take them.
proof fn lemma_one_way(columns: Seq<Seq<Value>>, of: Seq<Value>)
    requires
        columns.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] columns[i] == seq![of[i]],
    ensures
        product(columns) == seq![of],
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of =~= Seq::<Value>::empty());
    } else {
        let front = of.drop_last();
        let rest = columns.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies #[trigger] rest[i] == seq![front[i]] by {
            assert(rest[i] == columns[i]);
        }
        lemma_one_way(rest, front);
        let last = columns.last();
        assert(last == seq![of[of.len() - 1]]);
        let longer = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
        assert(longer(front) =~= seq![of]) by {
            assert(front.push(of[of.len() - 1]) =~= of);
        }
        assert(product(rest).map_values(longer) =~= seq![seq![of]]);
        seq![seq![of]].lemma_flatten_one_element();
    }
}

/// What the keys of a row are where a list is one value: one key, or none.
pub(super) open spec fn one_key(missing: MissingKey, values: Seq<Value>) -> Seq<RowKey> {
    if is_out(missing, values) {
        Seq::empty()
    } else if missing is Alone && lacks_key(values) {
        seq![None]
    } else {
        seq![Some(values.map_values(|v: Value| one(v)))]
    }
}

proof fn lemma_one_key(by: KeyedBy, values: Seq<Value>)
    requires
        by.list is Whole,
    ensures
        keys_of(by, values) == one_key(by.missing, values),
{
    let ones = values.map_values(|v: Value| one(v));
    let columns = values.map_values(|v: Value| choices(v, by.list));
    assert forall|i: int| 0 <= i < ones.len() implies #[trigger] columns[i] == seq![ones[i]] by {}
    lemma_one_way(columns, ones);
    let ways = seq![ones];
    reveal_with_fuel(different_keys, 2);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(different_keys(ways) =~= ways);
    assert(lacks(ones) == lacks_key(values)) by {
        if lacks(ones) {
            let i = choose|i: int| 0 <= i < ones.len() && (#[trigger] ones[i]) is Missing;
            assert(one(values[i]) is Missing);
        }
        if lacks_key(values) {
            let i = choose|i: int| 0 <= i < values.len() && one(#[trigger] values[i]) is Missing;
            assert(ones[i] is Missing);
        }
    }
    reveal_with_fuel(Seq::filter, 2);
    assert(keys_of(by, values) =~= one_key(by.missing, values));
}

/// What the values of key terms are as keys: under `missing` a list is no value, and else it
/// is itself. A list of one value is that value.
pub open spec fn read_keys(list: ListKey, values: Seq<Value>) -> Seq<Value> {
    values.map_values(
        |v: Value|
            if list is Missing && one(v) is List {
                Value::Missing
            } else {
                v
            },
    )
}

/// The keys of a row where a list is one value or none.
proof fn lemma_read_key(by: KeyedBy, values: Seq<Value>)
    requires
        by.list is Whole || by.list is Missing,
    ensures
        keys_of(by, values) == one_key(by.missing, read_keys(by.list, values)),
{
    let whole = KeyedBy { list: ListKey::Whole, ..by };
    let read = read_keys(by.list, values);
    assert(values.map_values(|v: Value| choices(v, by.list)) =~= read.map_values(
        |v: Value| choices(v, whole.list),
    ));
    lemma_one_key(whole, read);
}

/// Two rows share a key exactly when they are a pair.
pub(super) proof fn lemma_share(missing: MissingKey, a: Seq<Value>, b: Seq<Value>)
    ensures
        share(one_key(missing, a), one_key(missing, b)) == is_pair(missing, a, b),
{
    let (x, y) = (one_key(missing, a), one_key(missing, b));
    let (s, t) = (a.map_values(|v: Value| one(v)), b.map_values(|v: Value| one(v)));
    assert(as_keys(s) =~= as_keys(a)) by {
        assert forall|i: int| 0 <= i < a.len() implies key(#[trigger] s[i]) == key(a[i]) by {
            lemma_one_is_key(a[i]);
        }
    }
    assert(as_keys(t) =~= as_keys(b)) by {
        assert forall|i: int| 0 <= i < b.len() implies key(#[trigger] t[i]) == key(b[i]) by {
            lemma_one_is_key(b[i]);
        }
    }
    if as_keys(a) == as_keys(b) {
        lemma_lack_alike(a, b);
    }
    if share(x, y) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < x.len() && 0 <= j < y.len() && (#[trigger] x[i]) is Some && (
            #[trigger] y[j]) is Some && as_keys(x[i]->0) == as_keys(y[j]->0);
        assert(x[i] == Some(s));
        assert(y[j] == Some(t));
    }
    if is_pair(missing, a, b) {
        assert(x[0] == Some(s));
        assert(y[0] == Some(t));
    }
}

// ---- The join itself
/// The keys of every row of a side, whose terms have these values on it.
pub(super) proof fn lemma_side(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        by.list is Whole,
        forall|i: int|
            0 <= i < rows.len() ==> read_all(by.terms, #[trigger] at.on(i as nat, rows[i].row))
                == Ok::<Seq<Value>, Stop>(values(rows[i].row)),
    ensures
        side_keys(by, rows, at) == Ok::<Seq<Seq<RowKey>>, Stop>(
            Seq::new(rows.len(), |i: int| one_key(by.missing, values(rows[i].row))),
        ),
{
    let f = |i: int|
        match row_keys(by, at.on(i as nat, rows[i].row)) {
            Err(Stop::Row) => Ok(Seq::empty()),
            out => out,
        };
    let want = Seq::new(rows.len(), |i: int| one_key(by.missing, values(rows[i].row)));
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Seq<RowKey>, Stop>(
        want[i],
    ) by {
        let here = at.on(i as nat, rows[i].row);
        assert(read_all(by.terms, here) == Ok::<Seq<Value>, Stop>(values(rows[i].row)));
        lemma_one_key(by, values(rows[i].row));
    }
    lemma_each(rows.len(), f);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(i)) is Ok by {}
    let got = each(rows.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] got[i] == want[i] by {
        assert(f(i) == Ok::<Seq<RowKey>, Stop>(got[i]));
    }
    assert(got =~= want);
    assert(side_keys(by, rows, at) == each(rows.len(), f));
}

/// The same where a list may be no value.
pub(super) proof fn lemma_side_keys(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        by.list is Whole || by.list is Missing,
        forall|i: int|
            0 <= i < rows.len() ==> read_all(by.terms, #[trigger] at.on(i as nat, rows[i].row))
                == Ok::<Seq<Value>, Stop>(values(rows[i].row)),
    ensures
        side_keys(by, rows, at) == Ok::<Seq<Seq<RowKey>>, Stop>(
            Seq::new(
                rows.len(),
                |i: int| one_key(by.missing, read_keys(by.list, values(rows[i].row))),
            ),
        ),
{
    let f = |i: int|
        match row_keys(by, at.on(i as nat, rows[i].row)) {
            Err(Stop::Row) => Ok(Seq::empty()),
            out => out,
        };
    let want = Seq::new(
        rows.len(),
        |i: int| one_key(by.missing, read_keys(by.list, values(rows[i].row))),
    );
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Seq<RowKey>, Stop>(
        want[i],
    ) by {
        let here = at.on(i as nat, rows[i].row);
        assert(read_all(by.terms, here) == Ok::<Seq<Value>, Stop>(values(rows[i].row)));
        lemma_read_key(by, values(rows[i].row));
    }
    lemma_each(rows.len(), f);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(i)) is Ok by {}
    let got = each(rows.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] got[i] == want[i] by {
        assert(f(i) == Ok::<Seq<RowKey>, Stop>(got[i]));
    }
    assert(got =~= want);
    assert(side_keys(by, rows, at) == each(rows.len(), f));
}

/// The numbers below `n` that pass give the rows that pass.
pub(super) proof fn lemma_numbers(
    rows: Table,
    passes: spec_fn(int) -> bool,
    holds: spec_fn(Record) -> bool,
)
    requires
        forall|k: int| 0 <= k < rows.len() ==> #[trigger] passes(k) == holds(rows[k].row),
    ensures
        those(rows, all_rows(rows).filter(passes)) == kept(rows, holds),
{
    let f = |k: int|
        Ok::<Seq<int>, Stop>(
            if passes(k) {
                seq![k]
            } else {
                Seq::empty()
            },
        );
    lemma_passed_numbers(rows.len(), passes, f);
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
        if holds(rows[k].row) {
            seq![k]
        } else {
            Seq::empty()
        },
    ) by {
        assert(passes(k) == holds(rows[k].row));
    }
    lemma_kept(rows, holds, f, rows.len());
    assert(rows.take(rows.len() as int) =~= rows);
    assert(all_rows(rows) =~= Seq::new(rows.len(), |i: int| i));
}

// algebra: replace with algebra::seqs::lemma_each_row_kept, PR 4, once it is in (the plan's statement, a copy here)
/// Each number that passes, one after the other, is the numbers that pass.
pub(super) proof fn lemma_passed_numbers(
    n: nat,
    passes: spec_fn(int) -> bool,
    f: spec_fn(int) -> Fate<Seq<int>>,
)
    requires
        forall|k: int|
            0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if passes(k) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Seq<int>, Stop>(Seq::new(n, |i: int| i).filter(passes)),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(Seq::new(n, |i: int| i) =~= Seq::<int>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_passed_numbers(k, passes, f);
        assert(f(k as int) == Ok::<Seq<int>, Stop>(
            if passes(k as int) {
                seq![k as int]
            } else {
                Seq::empty()
            },
        ));
        let all = Seq::new(n, |i: int| i);
        assert(all.drop_last() =~= Seq::new(k, |i: int| i));
        let before = Seq::new(k, |i: int| i).filter(passes);
        if passes(k as int) {
            assert(before + seq![k as int] =~= before.push(k as int));
        } else {
            assert(before + Seq::<int>::empty() =~= before);
        }
    }
}

// algebra: replace with algebra::seqs::lemma_filter_some, PR 4, once it is in (the plan's statement, a copy here)
/// Some rows are kept exactly when one of them is so.
proof fn lemma_some_kept(rows: Table, holds: spec_fn(Record) -> bool)
    ensures
        kept(rows, holds).len() > 0 <==> exists|j: int|
            0 <= j < rows.len() && holds(#[trigger] rows[j].row),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        lemma_some_kept(rest, holds);
        assert forall|j: int| 0 <= j < rest.len() implies #[trigger] rest[j] == rows[j] by {}
        if exists|j: int| 0 <= j < rest.len() && holds(#[trigger] rest[j].row) {
            let j = choose|j: int| 0 <= j < rest.len() && holds(#[trigger] rest[j].row);
            assert(holds(rows[j].row));
        }
        if holds(rows.last().row) {
            assert(holds(rows[rows.len() - 1].row));
        }
        if exists|j: int| 0 <= j < rows.len() && holds(#[trigger] rows[j].row) {
            let j = choose|j: int| 0 <= j < rows.len() && holds(#[trigger] rows[j].row);
            if j < rest.len() {
                assert(holds(rest[j].row));
            }
        }
    }
}

/// The right rows that each left row matches, where the join has no condition.
proof fn lemma_matches(
    a: Table,
    b: Table,
    left_keys: Seq<Seq<RowKey>>,
    right_keys: Seq<Seq<RowKey>>,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
) -> (matches: Seq<Seq<int>>)
    requires
        left_keys == Seq::new(a.len(), |i: int| one_key(missing, left_values(a[i].row))),
        right_keys == Seq::new(b.len(), |i: int| one_key(missing, right_values(b[i].row))),
    ensures
        matches.len() == a.len(),
        forall|i: int|
            0 <= i < a.len() ==> those(b, #[trigger] matches[i]) == kept(
                b,
                |row: Record| is_pair(missing, left_values(a[i].row), right_values(row)),
            ),
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] matches[i].contains(j) == is_pair(
                missing,
                left_values(a[i].row),
                right_values(b[j].row),
            ),
        ({
            let condition: Option<Says> = None;
            each(
                a.len(),
                |i: int|
                    each_row(
                        b.len(),
                        |j: int|
                            if !share(left_keys[i], right_keys[j]) {
                                Ok(Seq::empty())
                            } else {
                                match condition {
                                    None => Ok(seq![j]),
                                    Some(says) => match says(
                                        at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                            "left"@,
                                            a[i].row,
                                        ).beside("right"@, b[j].row),
                                    ) {
                                        Ok(Truth::True) => Ok(seq![j]),
                                        Ok(_) => Ok(Seq::empty()),
                                        Err(stop) => Err(stop),
                                    },
                                }
                            },
                    ),
            ) == Ok::<Seq<Seq<int>>, Stop>(matches)
        }),
{
    let condition: Option<Says> = None;
    let row_of = |i: int|
        each_row(
            b.len(),
            |j: int|
                if !share(left_keys[i], right_keys[j]) {
                    Ok(Seq::empty())
                } else {
                    match condition {
                        None => Ok(seq![j]),
                        Some(says) => match says(
                            at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                "left"@,
                                a[i].row,
                            ).beside("right"@, b[j].row),
                        ) {
                            Ok(Truth::True) => Ok(seq![j]),
                            Ok(_) => Ok(Seq::empty()),
                            Err(stop) => Err(stop),
                        },
                    }
                },
        );
    let want = Seq::new(
        a.len(),
        |i: int| all_rows(b).filter(|j: int| share(left_keys[i], right_keys[j])),
    );
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] row_of(i) == Ok::<Seq<int>, Stop>(
        want[i],
    ) by {
        let passes = |j: int| share(left_keys[i], right_keys[j]);
        let f = |j: int|
            if !share(left_keys[i], right_keys[j]) {
                Ok(Seq::empty())
            } else {
                match condition {
                    None => Ok(seq![j]),
                    Some(says) => match says(
                        at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                            "left"@,
                            a[i].row,
                        ).beside("right"@, b[j].row),
                    ) {
                        Ok(Truth::True) => Ok(seq![j]),
                        Ok(_) => Ok(Seq::empty()),
                        Err(stop) => Err(stop),
                    },
                }
            };
        lemma_passed_numbers(b.len(), passes, f);
        assert(all_rows(b) =~= Seq::new(b.len(), |i: int| i));
        assert(row_of(i) == each_row(b.len(), f));
    }
    lemma_each(a.len(), row_of);
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] row_of(i)) is Ok by {}
    let got = each(a.len(), row_of)->Ok_0;
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] got[i] == want[i] by {
        assert(row_of(i) == Ok::<Seq<int>, Stop>(got[i]));
    }
    assert(got =~= want);
    assert forall|i: int| 0 <= i < a.len() implies those(b, #[trigger] want[i]) == kept(
        b,
        |row: Record| is_pair(missing, left_values(a[i].row), right_values(row)),
    ) by {
        let passes = |j: int| share(left_keys[i], right_keys[j]);
        let holds = |row: Record| is_pair(missing, left_values(a[i].row), right_values(row));
        assert forall|j: int| 0 <= j < b.len() implies #[trigger] passes(j) == holds(b[j].row) by {
            lemma_share(missing, left_values(a[i].row), right_values(b[j].row));
        }
        lemma_numbers(b, passes, holds);
    }
    assert forall|i: int, j: int|
        0 <= i < a.len() && 0 <= j < b.len() implies #[trigger] want[i].contains(j) == is_pair(
        missing,
        left_values(a[i].row),
        right_values(b[j].row),
    ) by {
        let passes = |j: int| share(left_keys[i], right_keys[j]);
        lemma_share(missing, left_values(a[i].row), right_values(b[j].row));
        broadcast use vstd::seq_lib::group_filter_ensures;

        assert(all_rows(b)[j] == j);
    }
    want
}

/// The join of two tables with no condition, where the terms of each side have
/// these values on its rows.
proof fn lemma_join_node(
    kind: JoinKind,
    a: Table,
    b: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
)
    requires
        left_by.list is Whole,
        right_by.list is Whole,
        left_by.missing == missing,
        right_by.missing == missing,
        forall|i: int|
            0 <= i < a.len() ==> read_all(
                left_by.terms,
                #[trigger] at.part(0).on(i as nat, a[i].row),
            ) == Ok::<Seq<Value>, Stop>(left_values(a[i].row)),
        forall|i: int|
            0 <= i < b.len() ==> read_all(
                right_by.terms,
                #[trigger] at.part(1).on(i as nat, b[i].row),
            ) == Ok::<Seq<Value>, Stop>(right_values(b[i].row)),
    ensures
        nodes::join(kind, a, b, left_by, right_by, None, names, clash, at) == Ok::<Table, Stop>(
            beside_by(kind, missing, a, b, left_values, right_values, names, clash),
        ),
{
    reveal(nodes::join);
    lemma_side(left_by, a, at.part(0), left_values);
    lemma_side(right_by, b, at.part(1), right_values);
    let left_keys = Seq::new(a.len(), |i: int| one_key(missing, left_values(a[i].row)));
    let right_keys = Seq::new(b.len(), |i: int| one_key(missing, right_values(b[i].row)));
    let matches = lemma_matches(
        a,
        b,
        left_keys,
        right_keys,
        at,
        missing,
        left_values,
        right_values,
    );
    let other = |j: int| renamed(b[j].row, names);
    let pairs = Seq::new(
        a.len(),
        |i: int|
            matches[i].map_values(
                |j: int|
                    Tuple {
                        row: paired(a[i].row, other(j), clash),
                        behind: a[i].behind.union(b[j].behind),
                    },
            ),
    );
    let want = Seq::new(
        a.len(),
        |i: int|
            kept(
                b,
                |row: Record| is_pair(missing, left_values(a[i].row), right_values(row)),
            ).map_values(
                |r: Tuple|
                    Tuple {
                        row: paired(a[i].row, renamed(r.row, names), clash),
                        behind: a[i].behind.union(r.behind),
                    },
            ),
    );
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] pairs[i] == want[i] by {
        let of = kept(b, |row: Record| is_pair(missing, left_values(a[i].row), right_values(row)));
        assert(those(b, matches[i]) == of);
        assert(of.len() == matches[i].len());
        assert forall|k: int| 0 <= k < of.len() implies #[trigger] pairs[i][k] == want[i][k] by {
            assert(of[k] == b[matches[i][k]]);
        }
        assert(pairs[i] =~= want[i]);
    }
    assert(pairs =~= want);
    // Which left rows have a match, and which have none.
    let some = |i: int| matches[i].len() > 0;
    let none = |i: int| matches[i].len() == 0 && left_keys[i].len() > 0;
    let has = |row: Record| has_pair(missing, left_values(row), b, right_values);
    let has_not = |row: Record|
        !is_out(missing, left_values(row)) && !has_pair(missing, left_values(row), b, right_values);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] some(i) == has(a[i].row) && none(i)
        == has_not(a[i].row) by {
        let holds = |row: Record| is_pair(missing, left_values(a[i].row), right_values(row));
        assert(those(b, matches[i]) == kept(b, holds));
        assert(kept(b, holds).len() == matches[i].len());
        lemma_some_kept(b, holds);
        if has(a[i].row) {
            let j = choose|j: int|
                0 <= j < b.len() && is_pair(
                    missing,
                    left_values(a[i].row),
                    #[trigger] right_values(b[j].row),
                );
            assert(holds(b[j].row));
        }
        if exists|j: int| 0 <= j < b.len() && holds(#[trigger] b[j].row) {
            let j = choose|j: int| 0 <= j < b.len() && holds(#[trigger] b[j].row);
            assert(is_pair(missing, left_values(a[i].row), right_values(b[j].row)));
        }
        assert(left_keys[i] == one_key(missing, left_values(a[i].row)));
    }
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] none(i) == has_not(a[i].row) by {
        assert(some(i) == has(a[i].row));
    }
    lemma_numbers(a, some, has);
    lemma_numbers(a, none, has_not);
    lemma_right_alone(a, b, right_keys, matches, missing, left_values, right_values, names);
    let alone = all_rows(b).filter(
        |j: int|
            right_keys[j].len() > 0 && !exists|i: int|
                0 <= i < a.len() && (#[trigger] matches[i]).contains(j),
    ).map_values(|j: int| Tuple { row: other(j), ..b[j] });
    assert(alone =~= right_without(missing, a, b, left_values, right_values, names));
    assert(pairs.flatten() == all_pairs(missing, a, b, left_values, right_values, names, clash));
}

/// The right rows that no left row matches are those that have no pair.
proof fn lemma_right_alone(
    a: Table,
    b: Table,
    right_keys: Seq<Seq<RowKey>>,
    matches: Seq<Seq<int>>,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    names: Map<Text, Text>,
)
    requires
        matches.len() == a.len(),
        right_keys == Seq::new(b.len(), |i: int| one_key(missing, right_values(b[i].row))),
        forall|i: int, j: int|
            0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] matches[i].contains(j) == is_pair(
                missing,
                left_values(a[i].row),
                right_values(b[j].row),
            ),
    ensures
        all_rows(b).filter(
            |j: int|
                right_keys[j].len() > 0 && !exists|i: int|
                    0 <= i < a.len() && (#[trigger] matches[i]).contains(j),
        ).map_values(|j: int| Tuple { row: renamed(b[j].row, names), ..b[j] }) == right_without(
            missing,
            a,
            b,
            left_values,
            right_values,
            names,
        ),
{
    let alone = |j: int|
        right_keys[j].len() > 0 && !exists|i: int|
            0 <= i < a.len() && (#[trigger] matches[i]).contains(j);
    let holds = |row: Record|
        !is_out(missing, right_values(row)) && !has_left(
            missing,
            right_values(row),
            a,
            left_values,
        );
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] alone(j) == holds(b[j].row) by {
        assert(right_keys[j] == one_key(missing, right_values(b[j].row)));
        if exists|i: int| 0 <= i < a.len() && (#[trigger] matches[i]).contains(j) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] matches[i]).contains(j);
            assert(is_pair(missing, left_values(a[i].row), right_values(b[j].row)));
        }
        if has_left(missing, right_values(b[j].row), a, left_values) {
            let i = choose|i: int|
                0 <= i < a.len() && is_pair(
                    missing,
                    #[trigger] left_values(a[i].row),
                    right_values(b[j].row),
                );
            assert(matches[i].contains(j));
        }
    }
    lemma_numbers(b, alone, holds);
    let numbers = all_rows(b).filter(alone);
    let rows = kept(b, holds);
    assert(those(b, numbers) == rows);
    assert(numbers.len() == rows.len());
    assert forall|k: int| 0 <= k < rows.len() implies #[trigger] rows[k] == b[numbers[k]] by {
        assert(those(b, numbers)[k] == b[numbers[k]]);
    }
    assert(numbers.map_values(|j: int| Tuple { row: renamed(b[j].row, names), ..b[j] })
        =~= right_without(missing, a, b, left_values, right_values, names));
}

/// The values of the key terms of one side of a join, on each row of that side.
pub(super) proof fn lemma_side_reads(
    w: World,
    by: KeyedBy,
    on: Seq<means::Term>,
    rows: Table,
    at: Scope,
    there: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        within(there, at),
        by.terms.len() == on.len(),
        forall|k: int| 0 <= k < on.len() ==> #[trigger] by.terms[k] == reading(w, on[k]),
        forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                w,
                on[k],
                here,
                values(here.row)[k],
            ),
        forall|row: Record| (#[trigger] values(row)).len() == on.len(),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> read_all(by.terms, #[trigger] there.on(i as nat, rows[i].row))
                == Ok::<Seq<Value>, Stop>(values(rows[i].row)),
{
    assert forall|i: int| 0 <= i < rows.len() implies read_all(
        by.terms,
        #[trigger] there.on(i as nat, rows[i].row),
    ) == Ok::<Seq<Value>, Stop>(values(rows[i].row)) by {
        let here = there.on(i as nat, rows[i].row);
        let of = values(rows[i].row);
        assert(good(rows[i].row));
        let f = |k: int| (by.terms[k])(here.part(k as nat));
        assert forall|k: int| 0 <= k < on.len() implies #[trigger] f(k) == Ok::<Value, Stop>(
            of[k],
        ) by {
            let x = here.part(k as nat);
            assert(within(x, at));
            assert(gives(w, on[k], x, values(x.row)[k]));
            reveal(gives);
            assert(alike(x, x));
            assert(by.terms[k] == reading(w, on[k]));
        }
        lemma_each(on.len(), f);
        assert forall|k: int| 0 <= k < on.len() implies (#[trigger] f(k)) is Ok by {}
        let got = each(on.len(), f)->Ok_0;
        assert forall|k: int| 0 <= k < on.len() implies #[trigger] got[k] == of[k] by {
            assert(f(k) == Ok::<Value, Stop>(got[k]));
        }
        assert(got =~= of);
        assert(read_all(by.terms, here) == each(on.len(), f));
    }
}

/// What a `missing` option of a join says, written or left out.
pub open spec fn missing_is(
    w: World,
    written: Option<means::Choice<MissingKey>>,
    missing: MissingKey,
) -> bool {
    match written {
        Some(c) => taken(w.env, c) == missing,
        None => missing == MissingKey::Same,
    }
}

/// The table of a join that the lowering writes, from the two tables it reads:
/// the pairs with the right side's columns under their new names, and the rows that have none.
pub proof fn lemma_join_tables(
    w: World,
    p: means::Plan,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    good_left: spec_fn(Record) -> bool,
    good_right: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Join { kind, on, missing: written, list, condition, .. } && {
            &&& condition is None
            &&& taken(w.env, list) is Whole
            &&& missing_is(w, written, missing)
            &&& forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].0,
                    here,
                    left_values(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].1,
                    here,
                    right_values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] left_values(row)).len() == on.len()
            &&& forall|row: Record| (#[trigger] right_values(row)).len() == on.len()
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_left(#[trigger] rows[i].row),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_right(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Join { kind, left, right, names, clash, .. } && table(w, p, at)
            == match both(table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((a, b)) => Ok::<Table, Stop>(
                beside_by(
                    kind,
                    missing,
                    a,
                    b,
                    left_values,
                    right_values,
                    names,
                    taken(w.env, clash),
                ),
            ),
        },
{
    join_is(w, p, at);
    if let means::Plan::Join {
        kind,
        left,
        right,
        on,
        missing: written,
        list,
        condition,
        names,
        clash,
    } = p {
        if let (Ok(a), Ok(b)) = (table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            let left_by = side_of(w, on, written, list, true);
            let right_by = side_of(w, on, written, list, false);
            assert(left_by.missing == missing && right_by.missing == missing) by {
                reveal(opentide_semantics::meaning::missing_key);
            }
            assert(opentide_semantics::meaning::says(w, condition) == None::<Says>) by {
                reveal(opentide_semantics::meaning::says);
            }
            let own = at.part(9);
            let firsts = on.map_values(|pair: (means::Term, means::Term)| pair.0);
            let seconds = on.map_values(|pair: (means::Term, means::Term)| pair.1);
            assert forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k
                    < firsts.len() implies #[trigger] gives(
                w,
                firsts[k],
                here,
                left_values(here.row)[k],
            ) by {
                assert(gives(w, on[k].0, here, left_values(here.row)[k]));
            }
            assert forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k
                    < seconds.len() implies #[trigger] gives(
                w,
                seconds[k],
                here,
                right_values(here.row)[k],
            ) by {
                assert(gives(w, on[k].1, here, right_values(here.row)[k]));
            }
            lemma_side_reads(w, left_by, firsts, a, at, own.part(0), left_values, good_left);
            lemma_side_reads(w, right_by, seconds, b, at, own.part(1), right_values, good_right);
            lemma_join_node(
                kind,
                a,
                b,
                left_by,
                right_by,
                names,
                taken(w.env, clash),
                own,
                missing,
                left_values,
                right_values,
            );
        }
    }
}

/// "The left rows that have a pair" (`semi`), "or have none" (`anti`), each as it
/// was. `left_values` and `right_values` say what the key terms of each side give
/// on a row. The left side is read at `at.part(0)`, the right one at `at.part(1)`.
pub proof fn lemma_join_exists(
    w: World,
    p: means::Plan,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    good_left: spec_fn(Record) -> bool,
    good_right: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Join { kind, on, missing: written, list, condition, .. } && {
            &&& kind is Semi || kind is Anti
            &&& condition is None
            &&& taken(w.env, list) is Whole
            &&& missing_is(w, written, missing)
            &&& forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].0,
                    here,
                    left_values(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].1,
                    here,
                    right_values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] left_values(row)).len() == on.len()
            &&& forall|row: Record| (#[trigger] right_values(row)).len() == on.len()
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_left(#[trigger] rows[i].row),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_right(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Join { kind, left, right, .. } && table(w, p, at) == match both(
            table(w, *left, at.part(0)),
            table(w, *right, at.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((a, b)) => Ok::<Table, Stop>(
                if kind is Semi {
                    with_pair(missing, a, b, left_values, right_values)
                } else {
                    without_pair(missing, a, b, left_values, right_values)
                },
            ),
        },
{
    lemma_join_tables(w, p, at, missing, left_values, right_values, good_left, good_right);
}

/// "For each left row, the pairs with the right rows of the same keys" (`inner`);
/// under `left` also, after all pairs, the left rows that have none, as they were.
/// `clash` says whose value a column of both has: see `lemma_pair_columns`. The
/// left side is read at `at.part(0)`, the right one at `at.part(1)`.
pub proof fn lemma_join_pairs(
    w: World,
    p: means::Plan,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    good_left: spec_fn(Record) -> bool,
    good_right: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Join { kind, on, missing: written, list, condition, names, .. } && {
            &&& kind is Inner || kind is Left
            &&& condition is None
            &&& names == Map::<Text, Text>::empty()
            &&& taken(w.env, list) is Whole
            &&& missing_is(w, written, missing)
            &&& forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].0,
                    here,
                    left_values(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].1,
                    here,
                    right_values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] left_values(row)).len() == on.len()
            &&& forall|row: Record| (#[trigger] right_values(row)).len() == on.len()
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_left(#[trigger] rows[i].row),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_right(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Join { kind, left, right, clash, .. } && table(w, p, at)
            == match both(table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((a, b)) => Ok::<Table, Stop>(
                if kind is Inner {
                    pairs_of(missing, a, b, left_values, right_values, taken(w.env, clash))
                } else {
                    pairs_of(missing, a, b, left_values, right_values, taken(w.env, clash))
                        + without_pair(missing, a, b, left_values, right_values)
                },
            ),
        },
{
    lemma_join_tables(w, p, at, missing, left_values, right_values, good_left, good_right);
    if let means::Plan::Join { left, right, names, clash, .. } = p {
        if let (Ok(a), Ok(b)) = (table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            let way = taken(w.env, clash);
            assert(all_pairs(missing, a, b, left_values, right_values, names, way) == pairs_of(
                missing,
                a,
                b,
                left_values,
                right_values,
                way,
            )) by {
                let one = Seq::new(
                    a.len(),
                    |i: int|
                        kept(
                            b,
                            |row: Record|
                                is_pair(missing, left_values(a[i].row), right_values(row)),
                        ).map_values(
                            |r: Tuple|
                                Tuple {
                                    row: paired(a[i].row, renamed(r.row, names), way),
                                    behind: a[i].behind.union(r.behind),
                                },
                        ),
                );
                let two = Seq::new(
                    a.len(),
                    |i: int| pairs_for(missing, a[i], b, left_values, right_values, way),
                );
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] one[i] == two[i] by {
                    let of = kept(
                        b,
                        |row: Record| is_pair(missing, left_values(a[i].row), right_values(row)),
                    );
                    assert forall|k: int| 0 <= k < of.len() implies #[trigger] one[i][k]
                        == two[i][k] by {
                        lemma_no_names(of[k].row);
                    }
                    assert(one[i] =~= two[i]);
                }
                assert(one =~= two);
            }
        }
    }
}

// ---- `apply`
/// Where an `apply` at `at` reads its plan for row number `i` of its input: with no
/// row at hand, and what it passes in as parameters more.
pub open spec fn run_place(at: Scope, i: int, row: Record, given: Record) -> Scope {
    Scope { row: Record::empty(), ..at.part(9).on(i as nat, row).part(1).given(given) }
}

/// What an `apply` gives for one row of its input, where its plan gives `found` for
/// it: each row of `found` laid over the row, with the events behind both. A column
/// of both has the plan's value, or the row's where the plan's is missing
/// (`lemma_pair_columns` with `clash` `right`). Where `found` is empty the row gives
/// nothing, or under `optional` itself, as it was.
pub open spec fn laid(one: Tuple, found: Table, optional: bool) -> Table {
    if found.len() == 0 && optional {
        seq![one]
    } else {
        beside(one, found)
    }
}

/// What the run for row number `i` gives, or how it stops.
pub open spec fn run_gives(
    w: World,
    plan: means::Plan,
    at: Scope,
    i: int,
    one: Tuple,
    given: Record,
    optional: bool,
) -> Fate<Table> {
    match table(w, plan, run_place(at, i, one.row, given)) {
        Ok(found) => Ok(laid(one, found, optional)),
        Err(stop) => Err(stop),
    }
}

/// Where no number stops, what each gives comes one after the other.
pub proof fn lemma_each_gives<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>, of: Seq<Seq<T>>)
    requires
        n <= of.len(),
        forall|k: int| 0 <= k < n ==> #[trigger] f(k) == Ok::<Seq<T>, Stop>(of[k]),
    ensures
        each_row(n, f) == Ok::<Seq<T>, Stop>(of.take(n as int).flatten()),
    decreases n,
{
    if n == 0 {
        assert(of.take(0).flatten() =~= Seq::<T>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_each_gives(k, f, of);
        assert(f(k as int) == Ok::<Seq<T>, Stop>(of[k as int]));
        of.take(k as int).lemma_flatten_push(of[k as int]);
        assert(of.take(k as int).push(of[k as int]) =~= of.take(n as int));
    }
}

/// The columns that terms set on a row, where they give these values.
proof fn lemma_given(
    w: World,
    params: Seq<(Text, means::Term)>,
    row: Record,
    here: Scope,
    of: Seq<Value>,
)
    requires
        of.len() == params.len(),
        forall|k: int|
            0 <= k < params.len() ==> #[trigger] gives(w, params[k].1, here.part(k as nat), of[k]),
    ensures
        set(row, sets(w, params), here) == Ok::<Record, Stop>(
            over(row, Seq::new(params.len(), |k: int| (params[k].0, of[k]))),
        ),
{
    reveal(sets);
    let made = sets(w, params);
    let terms = made.map_values(|s: (Text, Reads)| s.1);
    let f = |i: int| (terms[i])(here.part(i as nat));
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        of[i],
    ) by {
        let x = here.part(i as nat);
        assert(gives(w, params[i].1, x, of[i]));
        reveal(gives);
        assert(alike(x, x));
    }
    lemma_each(terms.len(), f);
    assert forall|i: int| 0 <= i < terms.len() implies (#[trigger] f(i)) is Ok by {}
    let got = each(terms.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < terms.len() implies #[trigger] got[i] == of[i] by {
        assert(f(i) == Ok::<Value, Stop>(got[i]));
    }
    assert(got =~= of);
    assert(read_all(terms, here) == each(terms.len(), f));
    assert(Seq::new(made.len(), |i: int| (made[i].0, of[i])) =~= Seq::new(
        params.len(),
        |k: int| (params[k].0, of[k]),
    ));
}

/// "The plan's rows for each input row", with no `max`: `values` says what the
/// terms that are passed in give on a row. The input is read at `at.part(0)`, the
/// plan for row `i` at `run_place`. `each_row` puts what the runs give one after the
/// other, leaves out a row whose run stops that row only, and else stops where the
/// first run stops.
pub proof fn lemma_apply_runs(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Apply { params, max, .. } && {
            &&& max is None
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < params.len() ==> #[trigger] gives(
                    w,
                    params[k].1,
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == params.len()
        },
        table(w, *p->Apply_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Apply { input, params, plan, left, .. } && match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) == each_row(
                rows.len(),
                |i: int|
                    run_gives(
                        w,
                        *plan,
                        at,
                        i,
                        rows[i],
                        passed_in(params, values(rows[i].row)),
                        left,
                    ),
            ),
        },
{
    apply_is(w, p, at);
    if let means::Plan::Apply { input, params, plan, left, max, past } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            reveal(nodes::apply);
            let (of, inner, own) = (sets(w, params), giving(w, *plan), at.part(9));
            let all = all_rows(rows);
            let f = |k: int|
                {
                    let t = rows[all[k]];
                    let here = own.on(all[k] as nat, t.row);
                    match set(Seq::empty(), of, here.part(0)) {
                        Err(stop) => Err(stop),
                        Ok(given) => match inner(
                            Scope { row: Seq::empty(), ..here.part(1).given(given) },
                        ) {
                            Err(stop) => Err(stop),
                            Ok(found) => Ok(
                                if found.len() == 0 && left {
                                    seq![t]
                                } else {
                                    found.map_values(
                                        |r: Tuple|
                                            Tuple {
                                                row: merged(t.row, r.row),
                                                behind: t.behind.union(r.behind),
                                            },
                                    )
                                },
                            ),
                        },
                    }
                };
            let g = |i: int|
                run_gives(w, *plan, at, i, rows[i], passed_in(params, values(rows[i].row)), left);
            assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == g(k) by {
                let t = rows[k];
                let here = own.on(k as nat, t.row);
                let first = here.part(0);
                let given = passed_in(params, values(t.row));
                assert(good(t.row));
                assert forall|j: int| 0 <= j < params.len() implies #[trigger] gives(
                    w,
                    params[j].1,
                    first.part(j as nat),
                    values(t.row)[j],
                ) by {
                    let x = first.part(j as nat);
                    assert(within(x, at));
                    assert(gives(w, params[j].1, x, values(x.row)[j]));
                }
                lemma_given(w, params, Seq::empty(), first, values(t.row));
                assert(set(Seq::empty(), of, first) == Ok::<Record, Stop>(given));
                let there = run_place(at, k, t.row, given);
                assert(there == Scope { row: Seq::empty(), ..here.part(1).given(given) });
                assert(inner(there) == table(w, *plan, there));
                if let Ok(found) = table(w, *plan, there) {
                    assert(f(k)->Ok_0 =~= laid(t, found, left));
                }
            }
            each_row_same(rows.len(), f, g);
            assert(nodes::apply(w.env, rows, of, inner, left, None, taken_if(w.env, past), own)
                == each_row(rows.len(), f));
        }
    }
}

/// The same for a plan whose table is known as a function of what is passed in:
/// `inner`. Each row of the input then gives its run's rows, one row after the
/// other.
pub proof fn lemma_apply_known(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    inner: spec_fn(Record) -> Table,
)
    requires
        p matches means::Plan::Apply { params, plan, max, .. } && {
            &&& max is None
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < params.len() ==> #[trigger] gives(
                    w,
                    params[k].1,
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == params.len()
            &&& forall|here: Scope, row: Record|
                good(row) && #[trigger] is_run_of(here, at, passed_in(params, values(row)))
                    ==> table(w, *plan, here) == Ok::<Table, Stop>(
                    inner(passed_in(params, values(row))),
                )
        },
        table(w, *p->Apply_input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Apply { input, params, left, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                Seq::new(
                    rows.len(),
                    |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), left),
                ).flatten(),
            ),
        },
{
    lemma_apply_runs(w, p, at, values, good);
    if let means::Plan::Apply { input, params, plan, left, .. } = p {
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let g = |i: int|
                run_gives(w, *plan, at, i, rows[i], passed_in(params, values(rows[i].row)), left);
            let want = Seq::new(
                rows.len(),
                |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), left),
            );
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] g(i) == Ok::<Table, Stop>(
                want[i],
            ) by {
                let given = passed_in(params, values(rows[i].row));
                let there = run_place(at, i, rows[i].row, given);
                assert(good(rows[i].row));
                assert(is_run_of(there, at, given));
            }
            lemma_each_gives(rows.len(), g, want);
            assert(want.take(rows.len() as int) =~= want);
        }
    }
}

// ---- `fill`
/// The values that a row has in these columns.
pub open spec fn combination(row: Record, names: Seq<Text>) -> Seq<Value> {
    names.map_values(|n: Text| value_at(row, n))
}

/// The combinations of key values that a `fill` fills. With keys, those of its
/// input's rows, each once (`lemma_filled_for`). With no keys there is one, the
/// empty one, which an empty input has only where `on_empty` is `row`.
pub open spec fn filled_for(rows: Table, names: Seq<Text>, on_empty: Option<OnEmpty>) -> Seq<
    Seq<Value>,
> {
    if names.len() > 0 {
        different_keys(rows.map_values(|t: Tuple| combination(t.row, names)))
    } else if rows.len() > 0 || on_empty == Some(OnEmpty::Row) {
        seq![Seq::empty()]
    } else {
        Seq::empty()
    }
}

/// Whether some row has these key values and this point, both as keys.
pub open spec fn has_point(
    rows: Table,
    names: Seq<Text>,
    of: Seq<Value>,
    axis: Text,
    point: Value,
) -> bool {
    exists|i: int|
        0 <= i < rows.len() && as_keys(combination(#[trigger] rows[i].row, names)) == as_keys(of)
            && key(value_at(rows[i].row, axis)) == key(point)
}

/// The key columns with these values, and the point under `axis`.
pub open spec fn point_row(names: Seq<Text>, of: Seq<Value>, axis: Text, point: Value) -> Record {
    with(over(Record::empty(), Seq::new(names.len(), |n: int| (names[n], of[n]))), axis, point)
}

/// The row that is added for a point: its `point_row`, then the columns that are
/// set, with what `values` says their terms give on it. No event is behind it.
pub open spec fn added_row(
    names: Seq<Text>,
    of: Seq<Value>,
    axis: Text,
    point: Value,
    columns: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
) -> Tuple {
    let row = point_row(names, of, axis, point);
    Tuple {
        row: over(row, Seq::new(columns.len(), |j: int| (columns[j], values(row)[j]))),
        behind: Set::empty(),
    }
}

/// The rows added for one combination: one for each point of the grid that no row of
/// the input has it at, in the order of the grid.
pub open spec fn added_for(
    rows: Table,
    names: Seq<Text>,
    of: Seq<Value>,
    axis: Text,
    grid: Seq<Value>,
    columns: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
) -> Table {
    grid.filter(|point: Value| !has_point(rows, names, of, axis, point)).map_values(
        |point: Value| added_row(names, of, axis, point, columns, values),
    )
}

/// All the rows that are added, combination by combination.
pub open spec fn added_rows(
    rows: Table,
    names: Seq<Text>,
    axis: Text,
    grid: Seq<Value>,
    on_empty: Option<OnEmpty>,
    columns: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
) -> Table {
    let all = filled_for(rows, names, on_empty);
    Seq::new(
        all.len(),
        |c: int| added_for(rows, names, all[c], axis, grid, columns, values),
    ).flatten()
}

/// Whether these key values are one of some, as keys.
pub open spec fn is_among(all: Seq<Seq<Value>>, of: Seq<Value>) -> bool {
    exists|c: int| 0 <= c < all.len() && as_keys(#[trigger] all[c]) == as_keys(of)
}

/// Whether some row has just these values in these columns.
pub open spec fn is_of_a_row(rows: Table, names: Seq<Text>, of: Seq<Value>) -> bool {
    exists|i: int| 0 <= i < rows.len() && of == combination(#[trigger] rows[i].row, names)
}

/// The combinations of a `fill` with keys: each row's is one of them, each of them
/// is some row's, and no two are equal as keys.
pub proof fn lemma_filled_for(rows: Table, names: Seq<Text>, on_empty: Option<OnEmpty>)
    requires
        names.len() > 0,
    ensures
        ({
            let all = filled_for(rows, names, on_empty);
            &&& forall|i: int|
                0 <= i < rows.len() ==> is_among(all, combination(#[trigger] rows[i].row, names))
            &&& forall|c: int| 0 <= c < all.len() ==> is_of_a_row(rows, names, #[trigger] all[c])
            &&& forall|c: int, d: int|
                0 <= c < d < all.len() ==> as_keys(#[trigger] all[c]) != as_keys(#[trigger] all[d])
        }),
{
    let every = rows.map_values(|t: Tuple| combination(t.row, names));
    let all = different_keys(every);
    lemma_once_each(every);
    lemma_all_among(every);
    assert forall|i: int| 0 <= i < rows.len() implies is_among(
        all,
        combination(#[trigger] rows[i].row, names),
    ) by {
        assert(every[i] == combination(rows[i].row, names));
    }
    assert forall|c: int| 0 <= c < all.len() implies is_of_a_row(
        rows,
        names,
        #[trigger] all[c],
    ) by {
        assert(every.contains(all[c]));
        let i = choose|i: int| 0 <= i < every.len() && every[i] == all[c];
        assert(all[c] == combination(rows[i].row, names));
    }
}

/// Keys that are taken once each are of those there were, and no two are one.
proof fn lemma_once_each(every: Seq<Seq<Value>>)
    ensures
        forall|c: int|
            0 <= c < different_keys(every).len() ==> every.contains(
                #[trigger] different_keys(every)[c],
            ),
        forall|c: int, d: int|
            0 <= c < d < different_keys(every).len() ==> as_keys(
                #[trigger] different_keys(every)[c],
            ) != as_keys(#[trigger] different_keys(every)[d]),
    decreases every.len(),
{
    if every.len() > 0 {
        let rest = every.drop_last();
        lemma_once_each(rest);
        let before = different_keys(rest);
        let now = different_keys(every);
        assert forall|c: int| 0 <= c < now.len() implies every.contains(#[trigger] now[c]) by {
            if c < before.len() {
                assert(now[c] == before[c]);
                assert(rest.contains(before[c]));
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[c];
                assert(every[k] == now[c]);
            } else {
                assert(every[every.len() - 1] == now[c]);
            }
        }
    }
}

/// And they stand for all of them.
proof fn lemma_all_among(every: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < every.len() ==> is_among(different_keys(every), #[trigger] every[i]),
    decreases every.len(),
{
    if every.len() > 0 {
        let rest = every.drop_last();
        let last = every.last();
        lemma_all_among(rest);
        let before = different_keys(rest);
        let now = different_keys(every);
        assert forall|i: int| 0 <= i < every.len() implies is_among(now, #[trigger] every[i]) by {
            if i < rest.len() {
                assert(every[i] == rest[i]);
                assert(is_among(before, rest[i]));
                let c = choose|c: int|
                    0 <= c < before.len() && as_keys(#[trigger] before[c]) == as_keys(rest[i]);
                assert(now[c] == before[c]);
            } else if is_among(before, last) {
                let c = choose|c: int|
                    0 <= c < before.len() && as_keys(#[trigger] before[c]) == as_keys(last);
                assert(now == before);
                assert(as_keys(now[c]) == as_keys(every[i]));
            } else {
                assert(now == before.push(last));
                assert(now[before.len() as int] == last);
            }
        }
    }
}

/// With no keys every row has the one combination.
proof fn lemma_no_keys(rows: Table, names: Seq<Text>, every: Seq<Seq<Value>>)
    requires
        names.len() == 0,
        every.len() == rows.len(),
        forall|i: int| 0 <= i < every.len() ==> #[trigger] every[i] == Seq::<Value>::empty(),
    ensures
        different_keys(every) == if rows.len() > 0 {
            seq![Seq::<Value>::empty()]
        } else {
            Seq::empty()
        },
{
    lemma_once_each(every);
    let all = different_keys(every);
    if rows.len() > 0 {
        lemma_all_among(every);
        assert(is_among(all, every[0]));
        let c = choose|c: int|
            0 <= c < all.len() && as_keys(#[trigger] all[c]) == as_keys(every[0]);
        assert forall|d: int| 0 <= d < all.len() implies #[trigger] all[d] == Seq::<
            Value,
        >::empty() by {
            assert(every.contains(all[d]));
        }
        if all.len() > 1 {
            assert(as_keys(all[0]) != as_keys(all[1]));
        }
        assert(all =~= seq![Seq::<Value>::empty()]);
    } else {
        assert(every.len() == 0);
    }
}

// algebra: replace with algebra::seqs::lemma_each_row_kept with lemma_filter_map, PR 4, once it is in (the plan's statement, a copy here)
/// The points that pass give their rows, in the order of the points.
proof fn lemma_points_given(
    grid: Seq<Value>,
    stays: spec_fn(Value) -> bool,
    made: spec_fn(Value) -> Tuple,
    f: spec_fn(int) -> Fate<Table>,
    n: nat,
)
    requires
        n <= grid.len(),
        forall|k: int|
            0 <= k < n ==> #[trigger] f(k) == Ok::<Table, Stop>(
                if stays(grid[k]) {
                    seq![made(grid[k])]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) == Ok::<Table, Stop>(grid.take(n as int).filter(stays).map_values(made)),
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(grid.take(0).filter(stays).map_values(made) =~= Seq::<Tuple>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_points_given(grid, stays, made, f, k);
        let point = grid[k as int];
        assert(f(k as int) == Ok::<Table, Stop>(
            if stays(point) {
                seq![made(point)]
            } else {
                Seq::empty()
            },
        ));
        assert(grid.take(n as int).drop_last() =~= grid.take(k as int));
        assert(grid.take(n as int).last() == point);
        let before = grid.take(k as int).filter(stays);
        if stays(point) {
            assert(before.push(point).map_values(made) =~= before.map_values(made) + seq![
                made(point),
            ]);
        } else {
            assert(before.map_values(made) + Seq::<Tuple>::empty() =~= before.map_values(made));
        }
    }
}

/// The rows that `nodes::fill` adds are `added_rows`.
proof fn lemma_fill_node(
    table: Table,
    names: Seq<Text>,
    axis: Text,
    from: Value,
    to: Value,
    step: Value,
    of: Sets,
    on_empty: Option<OnEmpty>,
    at: Scope,
    columns: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        forall|row: Record, c: nat, k: nat|
            #![trigger set(row, of, at.part(c).on(k, row))]
            set(row, of, at.part(c).on(k, row)) == Ok::<Record, Stop>(
                over(row, Seq::new(columns.len(), |j: int| (columns[j], values(row)[j]))),
            ),
    ensures
        nodes::fill(table, names, axis, from, to, step, of, on_empty, at) == Ok::<Table, Stop>(
            table + added_rows(
                table,
                names,
                axis,
                points(one(from), one(to), one(step)),
                on_empty,
                columns,
                values,
            ),
        ),
{
    reveal(nodes::fill);
    broadcast use each_row_same;

    let combo = |t: Tuple| names.map_values(|n: Text| value_at(t.row, n));
    let every = table.map_values(combo);
    let all = if table.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
        seq![Seq::empty()]
    } else {
        different_keys(every)
    };
    assert(all =~= filled_for(table, names, on_empty)) by {
        if names.len() == 0 {
            assert forall|i: int| 0 <= i < every.len() implies #[trigger] every[i] == Seq::<
                Value,
            >::empty() by {
                assert(every[i] =~= Seq::<Value>::empty());
            }
            lemma_no_keys(table, names, every);
        } else {
            assert(every =~= table.map_values(|t: Tuple| combination(t.row, names)));
        }
    }
    let grid = points(one(from), one(to), one(step));
    let theirs = |c: int|
        each_row(
            grid.len(),
            |k: int|
                if exists|i: int|
                    0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(all[c])
                        && key(value_at(table[i].row, axis)) == key(grid[k]) {
                    Ok(Seq::empty())
                } else {
                    let row = with(
                        over(Seq::empty(), Seq::new(names.len(), |n: int| (names[n], all[c][n]))),
                        axis,
                        grid[k],
                    );
                    match set(row, of, at.part(c as nat).on(k as nat, row)) {
                        Err(stop) => Err(stop),
                        Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                    }
                },
        );
    let want = Seq::new(
        all.len(),
        |c: int| added_for(table, names, all[c], axis, grid, columns, values),
    );
    assert forall|c: int| 0 <= c < all.len() implies #[trigger] theirs(c) == Ok::<Table, Stop>(
        want[c],
    ) by {
        let inner = |k: int|
            if exists|i: int|
                0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(all[c])
                    && key(value_at(table[i].row, axis)) == key(grid[k]) {
                Ok(Seq::empty())
            } else {
                let row = with(
                    over(Seq::empty(), Seq::new(names.len(), |n: int| (names[n], all[c][n]))),
                    axis,
                    grid[k],
                );
                match set(row, of, at.part(c as nat).on(k as nat, row)) {
                    Err(stop) => Err(stop),
                    Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                }
            };
        let stays = |point: Value| !has_point(table, names, all[c], axis, point);
        let made = |point: Value| added_row(names, all[c], axis, point, columns, values);
        assert forall|k: int| 0 <= k < grid.len() implies #[trigger] inner(k) == Ok::<Table, Stop>(
            if stays(grid[k]) {
                seq![made(grid[k])]
            } else {
                Seq::empty()
            },
        ) by {
            assert forall|i: int| 0 <= i < table.len() implies combo(#[trigger] table[i])
                == combination(table[i].row, names) by {}
            let found = exists|i: int|
                0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(all[c])
                    && key(value_at(table[i].row, axis)) == key(grid[k]);
            assert(found == has_point(table, names, all[c], axis, grid[k])) by {
                if found {
                    let i = choose|i: int|
                        0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(
                            all[c],
                        ) && key(value_at(table[i].row, axis)) == key(grid[k]);
                    assert(as_keys(combination(table[i].row, names)) == as_keys(all[c]));
                }
                if has_point(table, names, all[c], axis, grid[k]) {
                    let i = choose|i: int|
                        0 <= i < table.len() && as_keys(combination(#[trigger] table[i].row, names))
                            == as_keys(all[c]) && key(value_at(table[i].row, axis)) == key(grid[k]);
                    assert(as_keys(combo(table[i])) == as_keys(all[c]));
                }
            }
            let row = point_row(names, all[c], axis, grid[k]);
            assert(set(row, of, at.part(c as nat).on(k as nat, row)) == Ok::<Record, Stop>(
                made(grid[k]).row,
            ));
        }
        lemma_points_given(grid, stays, made, inner, grid.len());
        assert(grid.take(grid.len() as int) =~= grid);
        assert(theirs(c) == each_row(grid.len(), inner));
    }
    lemma_each_gives(all.len(), theirs, want);
    assert(want.take(all.len() as int) =~= want);
}

/// "The input, and one row for every point […] that a combination of `keys` in the
/// input has no row for": after the input's rows come `added_rows`. `first` and
/// `last` are what `from` and `to` give, and `values` what the terms of `set` give on
/// an added row. The grid is every point from `first` in steps of `step` below `last`
/// (`points`; `lemma_time_points` for times). The input is read at `at.part(0)`.
pub proof fn lemma_fill_adds(
    w: World,
    p: means::Plan,
    at: Scope,
    first: Value,
    last: Value,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Fill { from, to, set, .. } && {
            &&& forall|here: Scope| within(here, at) ==> #[trigger] gives(w, from, here, first)
            &&& forall|here: Scope| within(here, at) ==> #[trigger] gives(w, to, here, last)
            &&& forall|here: Scope, j: int|
                within(here, at) && 0 <= j < set.len() ==> #[trigger] gives(
                    w,
                    set[j].1,
                    here,
                    values(here.row)[j],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == set.len()
        },
    ensures
        p matches means::Plan::Fill { input, keys, axis, step, set, on_empty, .. } && table(
            w,
            p,
            at,
        ) == match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                rows + added_rows(
                    rows,
                    keys,
                    axis,
                    points(one(first), one(last), one(taken(w.env, step))),
                    taken_if(w.env, on_empty),
                    set.map_values(|s: (Text, means::Term)| s.0),
                    values,
                ),
            ),
        },
{
    fill_is(w, p, at);
    if let means::Plan::Fill { input, keys, axis, from, to, step, set: sets_of, on_empty } = p {
        let one_at = at.part(9).part(0);
        let two_at = at.part(9).part(1);
        assert(term(w, from, one_at) == Ok::<Value, Stop>(first)) by {
            assert(within(one_at, at));
            assert(gives(w, from, one_at, first));
            reveal(gives);
            assert(alike(one_at, one_at));
        }
        assert(term(w, to, two_at) == Ok::<Value, Stop>(last)) by {
            assert(within(two_at, at));
            assert(gives(w, to, two_at, last));
            reveal(gives);
            assert(alike(two_at, two_at));
        }
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let own = at.part(9).part(2);
            let of = sets(w, sets_of);
            let columns = sets_of.map_values(|s: (Text, means::Term)| s.0);
            assert forall|row: Record, c: nat, k: nat|
                #![trigger set(row, of, own.part(c).on(k, row))]
                set(row, of, own.part(c).on(k, row)) == Ok::<Record, Stop>(
                    over(row, Seq::new(columns.len(), |j: int| (columns[j], values(row)[j]))),
                ) by {
                let here = own.part(c).on(k, row);
                assert forall|j: int| 0 <= j < sets_of.len() implies #[trigger] gives(
                    w,
                    sets_of[j].1,
                    here.part(j as nat),
                    values(row)[j],
                ) by {
                    let x = here.part(j as nat);
                    assert(within(x, at));
                    assert(gives(w, sets_of[j].1, x, values(x.row)[j]));
                }
                lemma_given(w, sets_of, row, here, values(row));
                assert(Seq::new(sets_of.len(), |j: int| (sets_of[j].0, values(row)[j]))
                    =~= Seq::new(columns.len(), |j: int| (columns[j], values(row)[j])));
            }
            lemma_fill_node(
                rows,
                keys,
                axis,
                first,
                last,
                taken(w.env, step),
                of,
                taken_if(w.env, on_empty),
                own,
                columns,
                values,
            );
        }
    }
}

/// The grid of a `fill` over times: `first + k·step` for each `k` while that is
/// below `last`.
pub proof fn lemma_time_points(first: int, last: int, step: int)
    requires
        fits(first),
        fits(last),
        step > 0,
    ensures
        ({
            let grid = points(Value::Time(first), Value::Time(last), Value::Duration(step));
            &&& forall|k: int| 0 <= k ==> (k < grid.len() <==> #[trigger] (first + k * step) < last)
            &&& forall|k: int|
                0 <= k < grid.len() ==> #[trigger] grid[k] == Value::Time(first + k * step)
        }),
{
    let grid = points(Value::Time(first), Value::Time(last), Value::Duration(step));
    let away = last - first;
    let many: int = if away > 0 {
        -((-away) / step)
    } else {
        0
    };
    // How far the grid goes, and no further.
    assert(away > 0 ==> many * step >= away && (many - 1) * step < away && many > 0)
        by (nonlinear_arith)
        requires
            step > 0,
            many == if away > 0 {
                -((-away) / step)
            } else {
                0
            },
    ;
    assert(one(Value::Time(first)) == Value::Time(first));
    assert(one(Value::Time(last)) == Value::Time(last));
    assert(one(Value::Duration(step)) == Value::Duration(step));
    assert(opentide_semantics::keys::measures(Value::Duration(step), Value::Time(first)));
    assert(opentide_semantics::keys::distance(Value::Time(first), Value::Time(last)) == Some(
        (last - first, 1int),
    ));
    assert(opentide_semantics::number::fraction(Value::Duration(step)) == (step, 1int));
    assert(opentide_semantics::keys::measured(
        Value::Time(first),
        Value::Time(last),
        Value::Duration(step),
    ) == Some((last - first, 1int)));
    assert(grid.len() == many);
    assert forall|k: int| 0 <= k implies (k < grid.len() <==> #[trigger] (first + k * step)
        < last) by {
        if k < many {
            assert(k * step <= (many - 1) * step) by (nonlinear_arith)
                requires
                    k <= many - 1,
                    step > 0,
            ;
        } else {
            assert(k * step >= many * step) by (nonlinear_arith)
                requires
                    k >= many,
                    step > 0,
            ;
            assert(away <= 0 ==> k * step >= 0) by (nonlinear_arith)
                requires
                    k >= 0,
                    step > 0,
            ;
        }
    }
    assert forall|k: int| 0 <= k < grid.len() implies #[trigger] grid[k] == Value::Time(
        first + k * step,
    ) by {
        assert(k * step <= (many - 1) * step && k * step >= 0) by (nonlinear_arith)
            requires
                0 <= k <= many - 1,
                step > 0,
        ;
    }
}

#[cfg(verus_keep_ghost)]
mod sane {
    use super::*;

    /// A row of one column.
    spec fn row_of(name: Text, v: Value) -> Tuple {
        Tuple { row: seq![(name, v)], behind: Set::empty() }
    }

    /// Whether a row has this column and no other.
    spec fn is_one_column(row: Record, name: Text) -> bool {
        row.len() == 1 && row[0].0 == name
    }

    /// What the only column of a row holds, as its key.
    spec fn first_value() -> spec_fn(Record) -> Seq<Value> {
        |row: Record| seq![row[0].1]
    }

    spec fn yes() -> Value {
        Value::Bool(true)
    }

    spec fn no() -> Value {
        Value::Bool(false)
    }

    /// Two of these keys are one exactly when their values are.
    proof fn lemma_told_apart()
        ensures
            as_keys(seq![yes()]) != as_keys(seq![no()]),
            as_keys(seq![yes()]) != as_keys(seq![Value::Missing]),
            as_keys(seq![no()]) != as_keys(seq![Value::Missing]),
            !lacks_key(seq![yes()]),
            !lacks_key(seq![no()]),
            lacks_key(seq![Value::Missing]),
    {
        assert(as_keys(seq![yes()])[0] == key(yes()));
        assert(as_keys(seq![no()])[0] == key(no()));
        assert(as_keys(seq![Value::Missing])[0] == key(Value::Missing));
        assert(one(seq![Value::Missing][0]) is Missing);
    }

    /// Left rows `yes`, `no` and missing, beside right rows `yes` and missing: what
    /// each `missing` option gives of a `semi` and an `anti` join.
    proof fn exists_answers(name: Text) {
        lemma_told_apart();
        let (x, y, z) = (row_of(name, yes()), row_of(name, no()), row_of(name, Value::Missing));
        let (a, b) = (seq![x, y, z], seq![x, z]);
        let of = first_value();
        assert(of(x.row) == seq![yes()] && of(y.row) == seq![no()] && of(z.row) == seq![
            Value::Missing,
        ]);
        assert(of(b[0].row) == seq![yes()] && of(b[1].row) == seq![Value::Missing]);
        let (drop, same, alone) = (MissingKey::Drop, MissingKey::Same, MissingKey::Alone);
        assert(has_pair(drop, of(x.row), b, of) && has_pair(same, of(x.row), b, of));
        assert(has_pair(alone, of(x.row), b, of));
        assert(!has_pair(drop, of(y.row), b, of) && !has_pair(same, of(y.row), b, of));
        assert(!has_pair(alone, of(y.row), b, of));
        assert(has_pair(same, of(z.row), b, of)) by {
            assert(is_pair(same, of(z.row), of(b[1].row)));
        }
        assert(!has_pair(drop, of(z.row), b, of) && !has_pair(alone, of(z.row), b, of));
        reveal_with_fuel(Seq::filter, 4);
        assert(a.drop_last() =~= seq![x, y]);
        assert(a.drop_last().drop_last() =~= seq![x]);
        assert(a.drop_last().drop_last().drop_last() =~= Seq::<Tuple>::empty());
        assert(with_pair(drop, a, b, of, of) =~= seq![x]);
        assert(with_pair(same, a, b, of, of) =~= seq![x, z]);
        assert(without_pair(drop, a, b, of, of) =~= seq![y]);
        assert(without_pair(same, a, b, of, of) =~= seq![y]);
        assert(without_pair(alone, a, b, of, of) =~= seq![y, z]);
        // Refused: `drop` keeps no row without a key.
        assert(without_pair(drop, a, b, of, of) != seq![y, z]) by {
            assert(seq![y, z].len() == 2);
        }
    }

    /// An `anti` join of those tables gives the second row alone, not all of them.
    proof fn anti_answers(w: World, p: means::Plan, at: Scope, name: Text)
        requires
            p matches means::Plan::Join { kind, left, right, on, missing, list, condition, .. } && {
                &&& kind is Anti
                &&& condition is None
                &&& list == means::Choice::Set(ListKey::Whole)
                &&& missing == Some(means::Choice::Set(MissingKey::Drop))
                &&& on.len() == 1
                &&& forall|here: Scope|
                    within(here, at) && is_one_column(here.row, name) ==> #[trigger] gives(
                        w,
                        on[0].0,
                        here,
                        here.row[0].1,
                    )
                &&& forall|here: Scope|
                    within(here, at) && is_one_column(here.row, name) ==> #[trigger] gives(
                        w,
                        on[0].1,
                        here,
                        here.row[0].1,
                    )
                &&& table(w, *left, at.part(0)) == Ok::<Table, Stop>(
                    seq![row_of(name, yes()), row_of(name, no())],
                )
                &&& table(w, *right, at.part(1)) == Ok::<Table, Stop>(seq![row_of(name, yes())])
            },
        ensures
            table(w, p, at) == Ok::<Table, Stop>(seq![row_of(name, no())]),
            table(w, p, at) != Ok::<Table, Stop>(seq![row_of(name, yes()), row_of(name, no())]),
    {
        lemma_told_apart();
        let (x, y) = (row_of(name, yes()), row_of(name, no()));
        let of = first_value();
        let one_column = |row: Record| is_one_column(row, name);
        let m = MissingKey::Drop;
        lemma_join_exists(w, p, at, m, of, of, one_column, one_column);
        let (a, b) = (seq![x, y], seq![x]);
        assert(of(b[0].row) == seq![yes()]);
        assert(has_pair(m, of(x.row), b, of));
        assert(of(y.row) == seq![no()]);
        assert(!has_pair(m, of(y.row), b, of));
        reveal_with_fuel(Seq::filter, 3);
        assert(a.drop_last() =~= seq![x]);
        assert(a.drop_last().drop_last() =~= Seq::<Tuple>::empty());
        assert(without_pair(m, a, b, of, of) =~= seq![y]);
        assert(seq![x, y].len() == 2);
    }

    /// A `left` join of two rows with one: the pair, then the row without one.
    proof fn pair_answers(w: World, p: means::Plan, at: Scope, name: Text)
        requires
            p matches means::Plan::Join {
                kind,
                left,
                right,
                on,
                missing,
                list,
                condition,
                names,
                clash,
            } && {
                &&& kind is Left
                &&& condition is None
                &&& names == Map::<Text, Text>::empty()
                &&& clash == means::Choice::Set(Clash::Right)
                &&& list == means::Choice::Set(ListKey::Whole)
                &&& missing == Some(means::Choice::Set(MissingKey::Alone))
                &&& on.len() == 1
                &&& forall|here: Scope|
                    within(here, at) && is_one_column(here.row, name) ==> #[trigger] gives(
                        w,
                        on[0].0,
                        here,
                        here.row[0].1,
                    )
                &&& forall|here: Scope|
                    within(here, at) && is_one_column(here.row, name) ==> #[trigger] gives(
                        w,
                        on[0].1,
                        here,
                        here.row[0].1,
                    )
                &&& table(w, *left, at.part(0)) == Ok::<Table, Stop>(
                    seq![row_of(name, yes()), row_of(name, no())],
                )
                &&& table(w, *right, at.part(1)) == Ok::<Table, Stop>(seq![row_of(name, yes())])
            },
        ensures
            table(w, p, at) matches Ok(out) && out.len() == 2 && value_at(out[0].row, name) == yes()
                && out[1] == row_of(name, no()),
            table(w, p, at) != Ok::<Table, Stop>(seq![row_of(name, yes())]),
    {
        lemma_told_apart();
        let (x, y) = (row_of(name, yes()), row_of(name, no()));
        let of = first_value();
        let one_column = |row: Record| is_one_column(row, name);
        let m = MissingKey::Alone;
        lemma_join_pairs(w, p, at, m, of, of, one_column, one_column);
        let (a, b) = (seq![x, y], seq![x]);
        assert(of(x.row) == seq![yes()] && of(y.row) == seq![no()] && of(b[0].row) == seq![yes()]);
        reveal_with_fuel(Seq::filter, 3);
        assert(a.drop_last() =~= seq![x]);
        assert(a.drop_last().drop_last() =~= Seq::<Tuple>::empty());
        assert(b.drop_last() =~= Seq::<Tuple>::empty());
        assert(has_pair(m, of(x.row), b, of));
        assert(!has_pair(m, of(y.row), b, of));
        assert(without_pair(m, a, b, of, of) =~= seq![y]);
        let first = pairs_for(m, x, b, of, of, Clash::Right);
        let second = pairs_for(m, y, b, of, of, Clash::Right);
        assert(first =~= seq![
            Tuple { row: paired(x.row, x.row, Clash::Right), behind: x.behind.union(x.behind) },
        ]);
        assert(second =~= Seq::<Tuple>::empty());
        let each_left = Seq::new(a.len(), |i: int| pairs_for(m, a[i], b, of, of, Clash::Right));
        assert(each_left =~= seq![first, second]);
        reveal_with_fuel(Seq::flatten, 3);
        assert(seq![first, second].drop_first() =~= seq![second]);
        assert(seq![second].drop_first() =~= Seq::<Table>::empty());
        assert(pairs_of(m, a, b, of, of, Clash::Right) =~= first);
        lemma_pair_columns(x.row, x.row, Clash::Right, name);
        reveal_with_fuel(opentide_semantics::value::place, 2);
        assert(value_at(x.row, name) == yes());
    }

    /// Where both rows have a column, `clash` says whose value stays; a missing value
    /// gives way.
    proof fn column_answers(name: Text) {
        reveal_with_fuel(opentide_semantics::value::place, 2);
        let (left, right) = (row_of(name, yes()).row, row_of(name, no()).row);
        let none = row_of(name, Value::Missing).row;
        assert(value_at(left, name) == yes() && value_at(right, name) == no());
        assert(value_at(none, name) == Value::Missing);
        lemma_pair_columns(left, right, Clash::Right, name);
        lemma_pair_columns(left, right, Clash::Left, name);
        lemma_pair_columns(left, none, Clash::Right, name);
        assert(value_at(paired(left, right, Clash::Right), name) == no());
        assert(value_at(paired(left, right, Clash::Left), name) == yes());
        assert(value_at(paired(left, none, Clash::Right), name) == yes());
        // Refused: the left value does not stay where the right one wins.
        assert(value_at(paired(left, right, Clash::Right), name) != yes());
    }

    /// An `apply` whose plan finds nothing gives its input under `optional`, and
    /// nothing without it.
    proof fn apply_answers(w: World, p: means::Plan, at: Scope, name: Text)
        requires
            p matches means::Plan::Apply { input, params, plan, max, .. } && {
                &&& max is None
                &&& params.len() == 0
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![row_of(name, yes())])
                &&& forall|here: Scope| #[trigger]
                    table(w, *plan, here) == Ok::<Table, Stop>(Seq::empty())
            },
        ensures
            p->Apply_left ==> table(w, p, at) == Ok::<Table, Stop>(seq![row_of(name, yes())]),
            !p->Apply_left ==> table(w, p, at) == Ok::<Table, Stop>(Seq::empty()),
            p->Apply_left ==> table(w, p, at) != Ok::<Table, Stop>(Seq::empty()),
    {
        let x = row_of(name, yes());
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        let inner = |given: Record| Seq::<Tuple>::empty();
        lemma_apply_known(w, p, at, values, good, inner);
        if let means::Plan::Apply { params, left, .. } = p {
            let rows = seq![x];
            let out = Seq::new(
                rows.len(),
                |i: int| laid(rows[i], inner(passed_in(params, values(rows[i].row))), left),
            );
            let only = laid(x, Seq::empty(), left);
            assert(out =~= seq![only]);
            seq![only].lemma_flatten_one_element();
            if left {
                assert(only == seq![x]);
                assert(seq![x].len() == 1);
            } else {
                assert(only =~= Seq::<Tuple>::empty());
            }
        }
    }

    /// A run that stops its row leaves that row out.
    proof fn stopped_run_answers(w: World, p: means::Plan, at: Scope, name: Text)
        requires
            p matches means::Plan::Apply { input, params, plan, max, .. } && {
                &&& max is None
                &&& params.len() == 0
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(seq![row_of(name, yes())])
                &&& forall|here: Scope| #[trigger]
                    table(w, *plan, here) == Err::<Table, Stop>(Stop::Row)
            },
        ensures
            table(w, p, at) == Ok::<Table, Stop>(Seq::empty()),
            table(w, p, at) != Ok::<Table, Stop>(seq![row_of(name, yes())]),
    {
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        lemma_apply_runs(w, p, at, values, good);
        if let means::Plan::Apply { params, plan, left, .. } = p {
            let rows = seq![row_of(name, yes())];
            let f = |i: int|
                run_gives(w, *plan, at, i, rows[i], passed_in(params, values(rows[i].row)), left);
            assert(f(0) == Err::<Table, Stop>(Stop::Row));
            reveal_with_fuel(each_row, 2);
            assert(each_row(1, f) == Ok::<Table, Stop>(Seq::empty()));
            assert(seq![row_of(name, yes())].len() == 1);
        }
    }

    /// Two rows with one key are one combination; an empty input with no keys has one
    /// only under `row`.
    proof fn combination_answers(name: Text) {
        let x = row_of(name, yes());
        let rows = seq![x, x];
        let names = seq![name];
        lemma_filled_for(rows, names, None);
        let all = filled_for(rows, names, None);
        let of = combination(x.row, names);
        assert(rows[0] == x);
        assert(is_among(all, of));
        if all.len() > 1 {
            assert(is_of_a_row(rows, names, all[0]) && is_of_a_row(rows, names, all[1]));
            assert(all[0] == of && all[1] == of);
            assert(as_keys(all[0]) != as_keys(all[1]));
        }
        assert(all.len() == 1);
        let none = Table::empty();
        assert(filled_for(none, Seq::empty(), Some(OnEmpty::Row)).len() == 1);
        assert(filled_for(none, Seq::empty(), Some(OnEmpty::None)).len() == 0);
    }

    /// A `fill` of a row at 0 over the points 0 and 10: the row, and one for 10, none
    /// for 0.
    proof fn fill_answers(w: World, p: means::Plan, at: Scope, axis: Text)
        requires
            p matches means::Plan::Fill { input, keys, axis: of, from, to, step, set, .. } && {
                &&& keys.len() == 0
                &&& of == axis
                &&& set.len() == 0
                &&& step == means::Choice::Set(Value::Duration(10))
                &&& forall|here: Scope| #[trigger] gives(w, from, here, Value::Time(0))
                &&& forall|here: Scope| #[trigger] gives(w, to, here, Value::Time(20))
                &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(
                    seq![row_of(axis, Value::Time(0))],
                )
            },
        ensures
            table(w, p, at) matches Ok(out) && out.len() == 2 && value_at(out[1].row, axis)
                == Value::Time(10),
            table(w, p, at) != Ok::<Table, Stop>(seq![row_of(axis, Value::Time(0))]),
    {
        let x = row_of(axis, Value::Time(0));
        let values = |row: Record| Seq::<Value>::empty();
        lemma_fill_adds(w, p, at, Value::Time(0), Value::Time(20), values);
        if let means::Plan::Fill { keys, set, on_empty, .. } = p {
            let rows = seq![x];
            let (zero, ten) = (Value::Time(0), Value::Time(10));
            lemma_time_points(0, 20, 10);
            let grid = points(zero, Value::Time(20), Value::Duration(10));
            assert(0int + 0int * 10int < 20 && 0int + 1int * 10int < 20 && !(0int + 2int * 10int
                < 20));
            assert(1 < grid.len());
            assert(!(2 < grid.len()));
            assert(grid[0] == Value::Time(0int + 0int * 10int));
            assert(grid[1] == Value::Time(0int + 1int * 10int));
            assert(grid =~= seq![zero, ten]);
            let columns = set.map_values(|s: (Text, means::Term)| s.0);
            let none = Seq::<Value>::empty();
            assert(keys =~= Seq::<Text>::empty());
            assert(filled_for(rows, keys, None) == seq![none]);
            assert(filled_for(rows, keys, taken_if(w.env, on_empty)) == seq![none]);
            reveal_with_fuel(opentide_semantics::value::place, 2);
            assert(value_at(x.row, axis) == zero);
            assert(combination(x.row, keys) =~= none);
            assert(has_point(rows, keys, none, axis, zero)) by {
                assert(rows[0] == x);
            }
            assert(!has_point(rows, keys, none, axis, ten)) by {
                assert(key(zero) != key(ten));
            }
            let stays = |point: Value| !has_point(rows, keys, none, axis, point);
            reveal_with_fuel(Seq::filter, 3);
            assert(grid.drop_last() =~= seq![zero]);
            assert(grid.drop_last().drop_last() =~= Seq::<Value>::empty());
            assert(grid.filter(stays) =~= seq![ten]);
            let new = added_row(keys, none, axis, ten, columns, values);
            let more = added_for(rows, keys, none, axis, grid, columns, values);
            assert(more =~= seq![new]);
            let all = Seq::new(
                1,
                |c: int| added_for(rows, keys, seq![none][c], axis, grid, columns, values),
            );
            assert(all =~= seq![more]);
            seq![more].lemma_flatten_one_element();
            assert(added_rows(rows, keys, axis, grid, taken_if(w.env, on_empty), columns, values)
                =~= seq![new]);
            // The added row has the point.
            let row = point_row(keys, none, axis, ten);
            assert(Seq::new(keys.len(), |n: int| (keys[n], none[n])) =~= Record::empty());
            assert(Seq::new(columns.len(), |j: int| (columns[j], values(row)[j]))
                =~= Record::empty());
            assert(new.row == row);
            assert(row =~= seq![(axis, ten)]);
            assert(value_at(row, axis) == ten);
            assert(seq![x].len() == 1);
        }
    }

}

} // verus!
