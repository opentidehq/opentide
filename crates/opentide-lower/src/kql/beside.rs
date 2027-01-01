//! `join` and `lookup` with the columns of both sides (#5243): the names that the right
//! side's columns get, and the row that the module's `join` makes of two.
//!
//! Kusto names a right column that the left has too by the first number that gives a name
//! neither side has ([`lemma_named`]). The module's `join` lays one row over the other with
//! the right one's columns renamed: that says what the meaning's row does
//! ([`lemma_beside_row`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_core::duration::{is_digits, lemma_decimal_text};
use opentide_semantics::env::as_map;
use opentide_semantics::nodes::{moved, renamed};
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order, one, own, value_at, with,
};
use opentide_semantics::words::Clash;
use vstd::prelude::*;

use super::meaning::tables::joined::{
    numbered, put_right, right_kept, right_name, right_named, says_alike,
};
use super::meaning::tables::rows::{has_column, names_of, number_text};
use super::meaning::{Tabled, found, kept_as};
use super::projected::lemma_held;
use super::types::Type;
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_filter_in_order, lemma_keys, lemma_less_map, lemma_over_in_order, lemma_with_in_order,
    lemma_with_map, less,
};
use crate::told::joined::lemma_pair_columns;

verus! {

// ------------------------------------------------------------------ the names
/// Whether a name is kept as it is in a module, reads no part of another column, and is none
/// that the lowering makes for itself (`key::a`).
pub(in crate::kql) open spec fn plain_name(name: Text) -> bool {
    &&& doubled(name) == name
    &&& !name.contains('.')
    &&& !name.contains(':')
}

/// Whether the name of each column is so.
pub(in crate::kql) open spec fn all_plain(columns: Seq<(Text, Type)>) -> bool {
    forall|m: int| 0 <= m < columns.len() ==> plain_name((#[trigger] columns[m]).0)
}

/// Whether no two columns have one name.
pub(in crate::kql) open spec fn each_once(columns: Seq<(Text, Type)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < columns.len() ==> (#[trigger] columns[a]).0 != (#[trigger] columns[b]).0
}

/// A plain name is not one of the module's own.
pub(in crate::kql) proof fn lemma_plain(name: Text)
    requires
        plain_name(name),
    ensures
        !own(name),
        kept_as(Map::empty(), name) == name,
{
    if name.len() > 0 && name[0] == '$' {
        assert(doubled(name).len() == name.len() + 1);
    }
}

/// A plain name with a number after it is plain.
pub(in crate::kql) proof fn lemma_numbered_plain(name: Text, n: nat)
    requires
        plain_name(name),
    ensures
        plain_name(name + number_text(n)),
{
    let digits = number_text(n);
    let all = name + digits;
    lemma_decimal_text(n);
    lemma_plain(name);
    assert forall|i: int| 0 <= i < all.len() implies all[i] != '.' && all[i] != ':' && (i == 0
        ==> all[i] != '$') by {
        if i < name.len() {
            assert(name.contains(name[i]));
            if i == 0 && name[0] == '$' {
                assert(doubled(name).len() == name.len() + 1);
            }
        } else {
            assert(all[i] == digits[i - name.len()]);
        }
    }
}

/// Two numbers give two names.
proof fn lemma_numbers_apart(name: Text, m: nat, n: nat)
    ensures
        name + number_text(m) == name + number_text(n) ==> m == n,
{
    lemma_decimal_text(m);
    lemma_decimal_text(n);
    let (a, b) = (name + number_text(m), name + number_text(n));
    if a == b {
        assert(number_text(m) =~= a.subrange(name.len() as int, a.len() as int));
        assert(number_text(n) =~= b.subrange(name.len() as int, b.len() as int));
    }
}

/// A name with each number from 1 to below `n`.
spec fn with_numbers(name: Text, n: nat) -> Set<Text>
    decreases n,
{
    if n <= 1 {
        Set::empty()
    } else {
        with_numbers(name, (n - 1) as nat).insert(name + number_text((n - 1) as nat))
    }
}

/// There are as many as numbers.
proof fn lemma_with_numbers(name: Text, n: nat)
    requires
        n >= 1,
    ensures
        with_numbers(name, n).finite(),
        with_numbers(name, n).len() == n - 1,
        forall|x: Text| #[trigger]
            with_numbers(name, n).contains(x) ==> exists|i: nat|
                1 <= i < n && x == name + #[trigger] number_text(i),
    decreases n,
{
    if n > 1 {
        let (before, last) = ((n - 1) as nat, name + number_text((n - 1) as nat));
        lemma_with_numbers(name, before);
        if with_numbers(name, before).contains(last) {
            let i = choose|i: nat| 1 <= i < before && last == name + #[trigger] number_text(i);
            lemma_numbers_apart(name, i, before);
        }
        assert forall|x: Text| #[trigger] with_numbers(name, n).contains(x) implies exists|i: nat|
            1 <= i < n && x == name + #[trigger] number_text(i) by {
            if x == last {
                assert(x == name + number_text(before));
            } else {
                assert(with_numbers(name, before).contains(x));
            }
        }
    }
}

/// Columns have no more of those names than there are columns.
pub(in crate::kql) proof fn lemma_few_taken(taken: Seq<(Text, Type)>, name: Text, n: nat)
    requires
        n >= 1,
        forall|i: nat| 1 <= i < n ==> has_column(taken, name + #[trigger] number_text(i)),
    ensures
        n <= taken.len() + 1,
{
    let all = names_of(taken);
    lemma_with_numbers(name, n);
    all.lemma_cardinality_of_set();
    assert forall|x: Text| #[trigger]
        with_numbers(name, n).contains(x) implies all.to_set().contains(x) by {
        let i = choose|i: nat| 1 <= i < n && x == name + #[trigger] number_text(i);
        let m = choose|m: int| 0 <= m < taken.len() && (#[trigger] taken[m]).0 == x;
        assert(all[m] == x);
    }
    vstd::set_lib::lemma_len_subset(with_numbers(name, n), all.to_set());
}

/// The first number with a free name is the one that the meaning gives.
pub(in crate::kql) proof fn lemma_numbered(
    taken: Seq<(Text, Type)>,
    name: Text,
    k: nat,
    fuel: nat,
    n: nat,
)
    requires
        k <= n <= k + fuel,
        forall|i: nat| k <= i < n ==> has_column(taken, name + #[trigger] number_text(i)),
        !has_column(taken, name + number_text(n)),
    ensures
        numbered(taken, name, k, fuel) == name + number_text(n),
    decreases fuel,
{
    if fuel > 0 && k < n {
        assert(has_column(taken, name + number_text(k)));
        lemma_numbered(taken, name, k + 1, (fuel - 1) as nat, n);
    }
}

/// There is such a number.
pub(in crate::kql) proof fn lemma_some_free(taken: Seq<(Text, Type)>, name: Text, k: nat) -> (n:
    nat)
    requires
        k >= 1,
        forall|i: nat| 1 <= i < k ==> has_column(taken, name + #[trigger] number_text(i)),
    ensures
        1 <= n <= taken.len() + 1,
        numbered(taken, name, 1, taken.len() + 1) == name + number_text(n),
        !has_column(taken, name + number_text(n)),
    decreases taken.len() + 2 - k,
{
    lemma_few_taken(taken, name, k);
    if has_column(taken, name + number_text(k)) {
        lemma_few_taken(taken, name, k + 1);
        lemma_some_free(taken, name, k + 1)
    } else {
        lemma_numbered(taken, name, 1, taken.len() + 1, k);
        k
    }
}

/// Two lists of columns have the names of each.
pub(in crate::kql) proof fn lemma_has_both(a: Seq<(Text, Type)>, b: Seq<(Text, Type)>, name: Text)
    ensures
        has_column(a + b, name) <==> has_column(a, name) || has_column(b, name),
{
    let all = a + b;
    if has_column(a, name) {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]).0 == name;
        assert(all[i].0 == name);
    }
    if has_column(b, name) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]).0 == name;
        assert(all[a.len() + i].0 == name);
    }
    if has_column(all, name) {
        let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0 == name;
        if i < a.len() {
            assert(a[i].0 == name);
        } else {
            assert(b[i - a.len()].0 == name);
        }
    }
}

/// What the names of the first `n` right columns are: a column keeps its own where the left
/// has none of it, else it gets one that neither side has; each once.
pub(in crate::kql) open spec fn well_named(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    kept: Seq<(Text, Type)>,
    named: Seq<(Text, Type)>,
) -> bool {
    &&& named.len() <= kept.len()
    &&& each_once(named)
    &&& forall|i: int|
        0 <= i < named.len() ==> {
            &&& (#[trigger] named[i]).1 == kept[i].1
            &&& plain_name(named[i].0)
            &&& !has_column(left, named[i].0)
            &&& if has_column(left, kept[i].0) {
                !has_column(right, named[i].0)
            } else {
                named[i].0 == kept[i].0
            }
        }
}

/// The names that the meaning gives are so.
pub(in crate::kql) proof fn lemma_named(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    kept: Seq<(Text, Type)>,
    n: nat,
)
    requires
        n <= kept.len(),
        all_plain(kept),
        each_once(kept),
        forall|i: int| 0 <= i < kept.len() ==> has_column(right, (#[trigger] kept[i]).0),
    ensures
        right_named(left, right, kept, n).len() == n,
        well_named(left, right, kept, right_named(left, right, kept, n)),
    decreases n,
{
    if n > 0 {
        let before = right_named(left, right, kept, (n - 1) as nat);
        let named = right_named(left, right, kept, n);
        let taken = left + right + before;
        let name = kept[n - 1].0;
        lemma_named(left, right, kept, (n - 1) as nat);
        assert(named =~= before.push((right_name(left, taken, name), kept[n - 1].1)));
        let new = named[n - 1].0;
        if has_column(left, name) {
            let k = lemma_some_free(taken, name, 1);
            lemma_numbered_plain(name, k);
            lemma_has_both(left + right, before, new);
            lemma_has_both(left, right, new);
        }
        assert forall|i: int| 0 <= i < n - 1 implies (#[trigger] before[i]).0 != new by {
            if has_column(left, name) {
                if before[i].0 == new {
                    assert(has_column(before, new));
                }
            } else {
                assert(has_column(right, name));
                if !has_column(left, kept[i].0) {
                    assert(kept[i].0 != kept[n - 1].0);
                }
            }
        }
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] named[i] == before[i] by {}
    }
}

/// The names of the first columns stay whatever comes after them.
pub(in crate::kql) proof fn lemma_named_first(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    kept: Seq<(Text, Type)>,
    n: nat,
    m: nat,
)
    requires
        n <= m <= kept.len(),
    ensures
        right_named(left, right, kept, n).len() == n,
        right_named(left, right, kept, m).len() == m,
        right_named(left, right, kept, n) == right_named(left, right, kept, m).take(n as int),
    decreases m,
{
    if m > 0 {
        if n < m {
            lemma_named_first(left, right, kept, n, (m - 1) as nat);
            assert(right_named(left, right, kept, n) =~= right_named(left, right, kept, m).take(
                n as int,
            ));
        } else {
            lemma_named_first(left, right, kept, (m - 1) as nat, (m - 1) as nat);
            assert(right_named(left, right, kept, n) =~= right_named(left, right, kept, m).take(
                n as int,
            ));
        }
    } else {
        assert(right_named(left, right, kept, n) =~= right_named(left, right, kept, m).take(0));
    }
}

// ------------------------------------------------------------------ the columns of a row
/// What a row has under a name: whether it is there, and its value.
pub(in crate::kql) open spec fn cell(row: Record, name: Text) -> (bool, Value) {
    (holds(row, name), value_at(row, name))
}

/// A row with a column set.
pub(in crate::kql) proof fn lemma_with_cell(row: Record, name: Text, v: Value, c: Text)
    ensures
        cell(with(row, name, v), c) == if c == name {
            (true, v)
        } else {
            cell(row, c)
        },
{
    lemma_with_map(row, name, v);
    lemma_keys(row, c);
    lemma_keys(with(row, name, v), c);
}

/// The right row's columns as the meaning puts them: each under its new name, and the others
/// as they were.
proof fn lemma_put_cells(
    t: Tabled,
    u: Tabled,
    kept: Seq<(Text, Type)>,
    into: Record,
    r: Record,
    n: nat,
)
    requires
        n <= kept.len(),
        t.stored == Map::<Text, Text>::empty(),
        u.stored == Map::<Text, Text>::empty(),
        in_order(into),
        all_plain(kept),
        well_named(t.columns, u.columns, kept, right_named(t.columns, u.columns, kept, kept.len())),
    ensures
        in_order(put_right(t, u, kept, into, r, n)),
        ({
            let named = right_named(t.columns, u.columns, kept, kept.len());
            let made = put_right(t, u, kept, into, r, n);
            &&& named.len() == kept.len()
            &&& forall|i: int|
                0 <= i < n ==> cell(made, (#[trigger] named[i]).0) == (
                    true,
                    column(Value::Map(r), kept[i].0),
                )
            &&& forall|c: Text|
                (forall|i: int| 0 <= i < n ==> (#[trigger] named[i]).0 != c) ==> #[trigger] cell(
                    made,
                    c,
                ) == cell(into, c)
        }),
    decreases n,
{
    let named = right_named(t.columns, u.columns, kept, kept.len());
    lemma_named_first(t.columns, u.columns, kept, n, kept.len());
    if n > 0 {
        let before = put_right(t, u, kept, into, r, (n - 1) as nat);
        let made = put_right(t, u, kept, into, r, n);
        lemma_put_cells(t, u, kept, into, r, (n - 1) as nat);
        let new = named[n - 1].0;
        assert(right_named(t.columns, u.columns, kept, n)[n - 1] == named[n - 1]);
        lemma_plain(new);
        lemma_plain(kept[n - 1].0);
        let v = column(Value::Map(r), kept[n - 1].0);
        assert(made == with(before, new, v));
        lemma_with_in_order(before, new, v);
        assert forall|i: int| 0 <= i < n implies cell(made, (#[trigger] named[i]).0) == (
            true,
            column(Value::Map(r), kept[i].0),
        ) by {
            lemma_with_cell(before, new, v, named[i].0);
        }
        assert forall|c: Text|
            (forall|i: int| 0 <= i < n ==> (#[trigger] named[i]).0 != c) implies #[trigger] cell(
            made,
            c,
        ) == cell(into, c) by {
            lemma_with_cell(before, new, v, c);
            assert(named[n - 1].0 != c);
            assert(cell(before, c) == cell(into, c));
        }
    }
}

/// Whether no two columns get one new name.
pub(in crate::kql) open spec fn one_name_each(names: Map<Text, Text>) -> bool {
    forall|a: Text, b: Text| #[trigger]
        names.contains_key(a) && #[trigger] names.contains_key(b) && names[a] == names[b] ==> a == b
}

/// The columns that get another name have it, with what they held.
proof fn lemma_moved(r: Record, names: Map<Text, Text>)
    requires
        one_name_each(names),
    ensures
        forall|a: Text| #[trigger]
            names.contains_key(a) ==> as_map(moved(r, names)).contains_key(names[a]) == as_map(
                r,
            ).contains_key(a) && (as_map(r).contains_key(a) ==> as_map(moved(r, names))[names[a]]
                == as_map(r)[a]),
        forall|c: Text| #[trigger]
            as_map(moved(r, names)).contains_key(c) ==> exists|a: Text| #[trigger]
                names.contains_key(a) && names[a] == c,
    decreases r.len(),
{
    reveal(Seq::filter);
    let all = moved(r, names);
    if r.len() > 0 {
        let (rest, last) = (r.drop_last(), r.last());
        lemma_moved(rest, names);
        let before = moved(rest, names);
        if names.contains_key(last.0) {
            assert(all =~= before.push((names[last.0], last.1)));
            assert(all.drop_last() =~= before);
        } else {
            assert(all =~= before);
        }
        assert forall|a: Text| #[trigger] names.contains_key(a) implies as_map(all).contains_key(
            names[a],
        ) == as_map(r).contains_key(a) && (as_map(r).contains_key(a) ==> as_map(all)[names[a]]
            == as_map(r)[a]) by {}
        assert forall|c: Text| #[trigger] as_map(all).contains_key(c) implies exists|a: Text|
         #[trigger]
            names.contains_key(a) && names[a] == c by {
            if !as_map(before).contains_key(c) {
                assert(names.contains_key(last.0) && names[last.0] == c);
            }
        }
    } else {
        assert(all =~= Record::empty());
    }
}

/// The right row of a module's `join`, its columns renamed.
proof fn lemma_renamed_cells(r: Record, names: Map<Text, Text>)
    requires
        in_order(r),
        one_name_each(names),
        forall|a: Text| #[trigger] names.contains_key(a) ==> !holds(r, names[a]),
    ensures
        in_order(renamed(r, names)),
        forall|a: Text| #[trigger]
            names.contains_key(a) ==> cell(renamed(r, names), names[a]) == cell(r, a),
        forall|c: Text|
            (forall|a: Text| #[trigger] names.contains_key(a) ==> names[a] != c)
                ==> #[trigger] cell(renamed(r, names), c) == if names.contains_key(c) {
                (false, Value::Missing)
            } else {
                cell(r, c)
            },
{
    let gone = |c: Text| names.contains_key(c);
    let stays = |c: (Text, Value)| !names.contains_key(c.0);
    let rest = r.filter(stays);
    let new = moved(r, names);
    let out = renamed(r, names);
    assert(stays =~= (|c: (Text, Value)| !gone(c.0)));
    assert(rest == less(r, gone));
    lemma_filter_in_order(r, stays);
    lemma_less_map(r, gone);
    lemma_moved(r, names);
    assert(in_order(out)) by {
        let set = new.filter(
            |c: (Text, Value)| !(value_at(new, c.0) is Missing) || !holds(rest, c.0),
        );
        lemma_over_in_order(rest, set);
    }
    assert(out == opentide_semantics::nodes::paired(rest, new, Clash::Right));
    assert forall|a: Text| #[trigger] names.contains_key(a) implies cell(out, names[a]) == cell(
        r,
        a,
    ) by {
        let c = names[a];
        lemma_pair_columns(rest, new, Clash::Right, c);
        lemma_keys(rest, c);
        lemma_keys(new, c);
        lemma_keys(r, c);
        lemma_keys(r, a);
    }
    assert forall|c: Text|
        (forall|a: Text| #[trigger]
            names.contains_key(a) ==> names[a] != c) implies #[trigger] cell(out, c)
        == if names.contains_key(c) {
        (false, Value::Missing)
    } else {
        cell(r, c)
    } by {
        lemma_pair_columns(rest, new, Clash::Right, c);
        lemma_keys(rest, c);
        lemma_keys(new, c);
        lemma_keys(r, c);
    }
}

/// Whether a row has no column but those of its table and the module's own.
pub(in crate::kql) open spec fn declared(columns: Seq<(Text, Type)>, row: Record) -> bool {
    forall|c: Text| #[trigger] holds(row, c) && !own(c) ==> has_column(columns, c)
}

/// The name under which a right key goes that `lookup` leaves out, where the left has another
/// column of its name.
pub(in crate::kql) open spec fn hidden(name: Text) -> Text {
    "key::"@ + name
}

/// Whether a right column is a key that `lookup` leaves out.
pub(in crate::kql) open spec fn left_out(
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    name: Text,
) -> bool {
    looks_up && exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == name
}

/// Whether a module's `join` with these new names of the right side's columns, and then
/// without the columns `gone`, has the columns that the meaning gives.
pub(in crate::kql) open spec fn names_beside(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
) -> bool {
    let kept = right_kept(u, pairs, looks_up);
    let named = right_named(t.columns, u.columns, kept, kept.len());
    &&& forall|i: int|
        0 <= i < kept.len() ==> {
            let c = (#[trigger] kept[i]).0;
            &&& names.contains_key(c) == has_column(t.columns, c)
            &&& names.contains_key(c) ==> names[c] == named[i].0
        }
    &&& forall|m: int|
        0 <= m < u.columns.len() && left_out(pairs, looks_up, (#[trigger] u.columns[m]).0) ==> {
            let c = u.columns[m].0;
            if has_column(t.columns, c) && !pairs.contains((c, c)) {
                names.contains_key(c) && names[c] == hidden(c) && gone.contains(hidden(c))
            } else {
                !names.contains_key(c) && (has_column(t.columns, c) || gone.contains(c))
            }
        }
    &&& forall|a: Text| #[trigger] names.contains_key(a) ==> has_column(u.columns, a)
    &&& forall|g: Text| #[trigger]
        gone.contains(g) ==> {
            ||| !has_column(t.columns, g) && has_column(u.columns, g) && left_out(
                pairs,
                looks_up,
                g,
            )
            ||| exists|c: Text| #[trigger] hidden(c) == g && has_column(u.columns, c)
        }
}

/// Whether the columns of two tables are ones that the proof covers.
pub(in crate::kql) open spec fn plain_sides(t: Tabled, u: Tabled) -> bool {
    &&& t.stored == Map::<Text, Text>::empty()
    &&& u.stored == Map::<Text, Text>::empty()
    &&& all_plain(t.columns)
    &&& all_plain(u.columns)
    &&& each_once(u.columns)
}

/// The name of a column of plain ones is plain.
proof fn lemma_has_plain(columns: Seq<(Text, Type)>, name: Text)
    requires
        all_plain(columns),
        has_column(columns, name),
    ensures
        plain_name(name),
        !own(name),
{
    let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
    lemma_plain(name);
}

/// A name that the lowering makes for itself is no plain one, and is another for each column.
proof fn lemma_hidden(name: Text)
    ensures
        !plain_name(hidden(name)),
        !name.contains('.') ==> !hidden(name).contains('.'),
        forall|other: Text| #[trigger] hidden(other) == hidden(name) ==> other == name,
{
    reveal_strlit("key::");
    let all = hidden(name);
    assert(all[3] == ':');
    assert(all.contains(':'));
    if all.contains('.') {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == '.';
        assert(i >= 5);
        assert(name[i - 5] == '.');
    }
    assert forall|other: Text| #[trigger] hidden(other) == hidden(name) implies other == name by {
        assert(hidden(other).subrange(5, hidden(other).len() as int) =~= other);
        assert(hidden(name).subrange(5, hidden(name).len() as int) =~= name);
    }
}

/// The right columns that a `join` gives are those that are not left out.
pub(in crate::kql) proof fn lemma_right_kept(u: Tabled, pairs: Seq<(Text, Text)>, looks_up: bool)
    requires
        each_once(u.columns),
        all_plain(u.columns),
    ensures
        ({
            let kept = right_kept(u, pairs, looks_up);
            &&& each_once(kept)
            &&& all_plain(kept)
            &&& forall|i: int|
                0 <= i < kept.len() ==> has_column(u.columns, (#[trigger] kept[i]).0) && !left_out(
                    pairs,
                    looks_up,
                    kept[i].0,
                )
            &&& forall|c: Text| #[trigger]
                has_column(u.columns, c) && !left_out(pairs, looks_up, c) ==> exists|i: int|
                    0 <= i < kept.len() && (#[trigger] kept[i]).0 == c
        }),
{
    let stays = |c: (Text, Type)|
        !(looks_up && exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == c.0);
    let kept = right_kept(u, pairs, looks_up);
    assert(kept == u.columns.filter(stays));
    u.columns.filter_lemma(stays);
    assert forall|i: int| 0 <= i < kept.len() implies has_column(u.columns, (#[trigger] kept[i]).0)
        && !left_out(pairs, looks_up, kept[i].0) && plain_name(kept[i].0) by {
        assert(stays(kept[i]));
        let m = lemma_was_there(u.columns, stays, i);
        assert(u.columns[m].0 == kept[i].0);
    }
    lemma_kept_once(u.columns, stays);
    assert forall|c: Text| #[trigger]
        has_column(u.columns, c) && !left_out(pairs, looks_up, c) implies exists|i: int|
        0 <= i < kept.len() && (#[trigger] kept[i]).0 == c by {
        let m = choose|m: int| 0 <= m < u.columns.len() && (#[trigger] u.columns[m]).0 == c;
        assert(stays(u.columns[m]));
        assert(kept.contains(u.columns[m]));
        let i = choose|i: int| 0 <= i < kept.len() && kept[i] == u.columns[m];
        assert(kept[i].0 == c);
    }
}

/// What a filter leaves was there before.
pub(in crate::kql) proof fn lemma_was_there<T>(
    all: Seq<T>,
    stays: spec_fn(T) -> bool,
    i: int,
) -> (m: int)
    requires
        0 <= i < all.filter(stays).len(),
    ensures
        0 <= m < all.len(),
        all[m] == all.filter(stays)[i],
        stays(all[m]),
    decreases all.len(),
{
    reveal(Seq::filter);
    let rest = all.drop_last();
    if i < rest.filter(stays).len() {
        let m = lemma_was_there(rest, stays, i);
        assert(all[m] == rest[m]);
        m
    } else {
        all.len() - 1
    }
}

/// Some of columns each of its own name are so too.
proof fn lemma_kept_once(columns: Seq<(Text, Type)>, stays: spec_fn((Text, Type)) -> bool)
    requires
        each_once(columns),
    ensures
        each_once(columns.filter(stays)),
    decreases columns.len(),
{
    reveal(Seq::filter);
    if columns.len() > 0 {
        let (rest, last) = (columns.drop_last(), columns.last());
        assert forall|a: int, b: int| 0 <= a < b < rest.len() implies (#[trigger] rest[a]).0 != (
        #[trigger] rest[b]).0 by {
            assert(columns[a].0 != columns[b].0);
        }
        lemma_kept_once(rest, stays);
        let before = rest.filter(stays);
        rest.filter_lemma(stays);
        assert forall|a: int| 0 <= a < before.len() implies (#[trigger] before[a]).0 != last.0 by {
            let m = lemma_was_there(rest, stays, a);
            assert(columns[m].0 != columns[columns.len() - 1].0);
        }
    }
}

/// The new names: each is of one column, and no column of either side has it.
proof fn lemma_new_names(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
)
    requires
        plain_sides(t, u),
        names_beside(t, u, pairs, looks_up, names, gone),
    ensures
        one_name_each(names),
        forall|a: Text| #[trigger]
            names.contains_key(a) ==> {
                &&& !own(names[a])
                &&& !has_column(t.columns, names[a])
                &&& !has_column(u.columns, names[a])
                &&& is_named(t, u, pairs, looks_up, a, names[a]) || names[a] == hidden(a)
                    && gone.contains(names[a])
            },
{
    let kept = right_kept(u, pairs, looks_up);
    let named = right_named(t.columns, u.columns, kept, kept.len());
    lemma_right_kept(u, pairs, looks_up);
    lemma_named(t.columns, u.columns, kept, kept.len());
    assert forall|a: Text| #[trigger] names.contains_key(a) implies {
        &&& !own(names[a])
        &&& !has_column(t.columns, names[a])
        &&& !has_column(u.columns, names[a])
        &&& is_named(t, u, pairs, looks_up, a, names[a]) || names[a] == hidden(a) && gone.contains(
            names[a],
        )
    } by {
        assert(has_column(u.columns, a));
        if left_out(pairs, looks_up, a) {
            let m = choose|m: int| 0 <= m < u.columns.len() && (#[trigger] u.columns[m]).0 == a;
            assert(names[a] == hidden(a));
            lemma_hidden(a);
            if has_column(t.columns, hidden(a)) {
                lemma_has_plain(t.columns, hidden(a));
            }
            if has_column(u.columns, hidden(a)) {
                lemma_has_plain(u.columns, hidden(a));
            }
            reveal_strlit("key::");
            assert(hidden(a)[0] == 'k');
        } else {
            let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).0 == a;
            assert(named[i].0 == names[a]);
            lemma_plain(named[i].0);
        }
    }
    assert forall|a: Text, b: Text| #[trigger]
        names.contains_key(a) && #[trigger] names.contains_key(b) && names[a] == names[b] implies a
        == b by {
        lemma_hidden(a);
        lemma_hidden(b);
        if is_named(t, u, pairs, looks_up, a, names[a]) {
            let i = choose|i: int|
                0 <= i < kept.len() && (#[trigger] kept[i]).0 == a && named[i].0 == names[a];
            assert(plain_name(named[i].0));
            assert(is_named(t, u, pairs, looks_up, b, names[b]));
            let k = choose|k: int|
                0 <= k < kept.len() && (#[trigger] kept[k]).0 == b && named[k].0 == names[b];
            if i < k {
                assert(named[i].0 != named[k].0);
            }
            if k < i {
                assert(named[k].0 != named[i].0);
            }
        } else if is_named(t, u, pairs, looks_up, b, names[b]) {
            let k = choose|k: int|
                0 <= k < kept.len() && (#[trigger] kept[k]).0 == b && named[k].0 == names[b];
            assert(plain_name(named[k].0));
        }
    }
}

/// Whether a right column with this name gets this one after the `join`.
pub(in crate::kql) open spec fn is_named(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    name: Text,
    new: Text,
) -> bool {
    let kept = right_kept(u, pairs, looks_up);
    exists|i: int|
        0 <= i < kept.len() && (#[trigger] kept[i]).0 == name && right_named(
            t.columns,
            u.columns,
            kept,
            kept.len(),
        )[i].0 == new
}

/// What a pair of rows has under a name: the left one's value, or the right one's where that
/// is missing.
pub(in crate::kql) open spec fn either(a: (bool, Value), b: (bool, Value)) -> (bool, Value) {
    (
        a.0 || b.0,
        if a.1 is Missing {
            b.1
        } else {
            a.1
        },
    )
}

/// Whether the left row lacks a key of the same name on both sides only where the right does.
pub(in crate::kql) open spec fn lacks_both(
    pairs: Seq<(Text, Text)>,
    base: Record,
    r: Record,
) -> bool {
    forall|k: int|
        0 <= k < pairs.len() && (#[trigger] pairs[k]).0 == pairs[k].1 && one(
            value_at(base, pairs[k].0),
        ) is Missing ==> one(value_at(r, pairs[k].0)) is Missing
}

/// What is under one name, in the module's row of two and in the meaning's.
proof fn lemma_beside_cell(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    base: Record,
    r: Record,
    c: Text,
)
    requires
        plain_sides(t, u),
        names_beside(t, u, pairs, looks_up, names, gone),
        in_order(base),
        in_order(r),
        declared(t.columns, base),
        declared(u.columns, r),
        looks_up ==> lacks_both(pairs, base, r),
        !own(c),
    ensures
        ({
            let kept = right_kept(u, pairs, looks_up);
            let made = cell(put_right(t, u, kept, base, r, kept.len()), c);
            let m = if gone.contains(c) {
                (false, Value::Missing)
            } else {
                either(cell(base, c), cell(renamed(r, names), c))
            };
            one(m.1) == one(made.1) && (c.contains('.') ==> m.0 == made.0)
        }),
{
    let kept = right_kept(u, pairs, looks_up);
    let named = right_named(t.columns, u.columns, kept, kept.len());
    lemma_right_kept(u, pairs, looks_up);
    lemma_named(t.columns, u.columns, kept, kept.len());
    lemma_new_names(t, u, pairs, looks_up, names, gone);
    lemma_put_cells(t, u, kept, base, r, kept.len());
    assert forall|a: Text| #[trigger] names.contains_key(a) implies !holds(r, names[a]) by {}
    lemma_renamed_cells(r, names);
    if exists|i: int| 0 <= i < kept.len() && (#[trigger] named[i]).0 == c {
        let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] named[i]).0 == c;
        let a = kept[i].0;
        assert(plain_name(c));
        assert(!holds(base, c));
        lemma_held(r, a);
        lemma_keys(r, a);
        if gone.contains(c) && !(has_column(u.columns, c) && left_out(pairs, looks_up, c)) {
            let x = choose|x: Text| #[trigger] hidden(x) == c && has_column(u.columns, x);
            lemma_hidden(x);
        }
        if names.contains_key(a) {
            assert(names[a] == c);
        } else {
            assert(a == c);
            assert(has_column(u.columns, c));
        }
    } else if gone.contains(c) {
        if has_column(t.columns, c) {
            let x = choose|x: Text| #[trigger] hidden(x) == c && has_column(u.columns, x);
            lemma_hidden(x);
            lemma_has_plain(t.columns, c);
        }
        assert(!holds(base, c));
    } else {
        assert forall|a: Text| #[trigger] names.contains_key(a) implies names[a] != c by {
            if names[a] == c {
                let i = choose|i: int|
                    0 <= i < kept.len() && (#[trigger] kept[i]).0 == a && named[i].0 == names[a];
                assert(named[i].0 == c);
            }
        }
        if holds(base, c) {
            lemma_has_plain(t.columns, c);
        }
        if !names.contains_key(c) && holds(r, c) {
            lemma_has_plain(u.columns, c);
            if !left_out(pairs, looks_up, c) {
                let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).0 == c;
                assert(named[i].0 == c);
            } else {
                let m = choose|m: int| 0 <= m < u.columns.len() && (#[trigger] u.columns[m]).0 == c;
                assert(pairs.contains((c, c)));
                let k = choose|k: int| 0 <= k < pairs.len() && pairs[k] == (c, c);
                assert(pairs[k].0 == pairs[k].1);
            }
        }
    }
}

/// Whether a row says what one of the meaning does, which has its columns in order.
pub(in crate::kql) open spec fn alike(out: Record, want: Record) -> bool {
    in_order(want) && says_alike(out, want)
}

/// A module's row of two, without the columns that go, says what the meaning's does.
pub(in crate::kql) proof fn lemma_beside_row(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    base: Record,
    r: Record,
    m: Record,
)
    requires
        plain_sides(t, u),
        names_beside(t, u, pairs, looks_up, names, gone),
        in_order(base),
        in_order(r),
        in_order(m),
        declared(t.columns, base),
        declared(u.columns, r),
        looks_up ==> lacks_both(pairs, base, r),
        forall|c: Text| #[trigger] cell(m, c) == either(cell(base, c), cell(renamed(r, names), c)),
    ensures
        ({
            let kept = right_kept(u, pairs, looks_up);
            alike(without(m, gone), put_right(t, u, kept, base, r, kept.len()))
        }),
{
    let kept = right_kept(u, pairs, looks_up);
    let made = put_right(t, u, kept, base, r, kept.len());
    let out = without(m, gone);
    lemma_right_kept(u, pairs, looks_up);
    lemma_named(t.columns, u.columns, kept, kept.len());
    lemma_put_cells(t, u, kept, base, r, kept.len());
    lemma_without(m, gone);
    assert forall|c: Text| !own(c) implies one(#[trigger] value_at(out, c)) == one(
        value_at(made, c),
    ) && (c.contains('.') ==> holds(out, c) == holds(made, c)) by {
        lemma_beside_cell(t, u, pairs, looks_up, names, gone, base, r, c);
        assert(cell(out, c) == if gone.contains(c) {
            (false, Value::Missing)
        } else {
            cell(m, c)
        });
    }
}

/// A row without some columns.
pub(in crate::kql) open spec fn without(row: Record, gone: Seq<Text>) -> Record {
    less(row, |c: Text| gone.contains(c))
}

/// What it has.
pub(in crate::kql) proof fn lemma_without(row: Record, gone: Seq<Text>)
    requires
        in_order(row),
    ensures
        in_order(without(row, gone)),
        forall|c: Text| #[trigger]
            cell(without(row, gone), c) == if gone.contains(c) {
                (false, Value::Missing)
            } else {
                cell(row, c)
            },
{
    let g = |c: Text| gone.contains(c);
    lemma_filter_in_order(row, |c: (Text, Value)| !g(c.0));
    lemma_less_map(row, g);
    assert forall|c: Text| #[trigger]
        cell(without(row, gone), c) == if gone.contains(c) {
            (false, Value::Missing)
        } else {
            cell(row, c)
        } by {
        lemma_keys(row, c);
        lemma_keys(without(row, gone), c);
    }
}

/// The right row with its new names is in order.
pub(in crate::kql) proof fn lemma_renamed_order(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    r: Record,
)
    requires
        plain_sides(t, u),
        names_beside(t, u, pairs, looks_up, names, gone),
        in_order(r),
        declared(u.columns, r),
    ensures
        in_order(renamed(r, names)),
{
    lemma_new_names(t, u, pairs, looks_up, names, gone);
    assert forall|a: Text| #[trigger] names.contains_key(a) implies !holds(r, names[a]) by {}
    lemma_renamed_cells(r, names);
}

/// A column that goes is none of the left's.
pub(in crate::kql) proof fn lemma_goes_from_right(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    names: Map<Text, Text>,
    gone: Seq<Text>,
    c: Text,
)
    requires
        plain_sides(t, u),
        names_beside(t, u, pairs, looks_up, names, gone),
        gone.contains(c),
    ensures
        !has_column(t.columns, c),
{
    if has_column(t.columns, c) {
        let x = choose|x: Text| #[trigger] hidden(x) == c && has_column(u.columns, x);
        lemma_hidden(x);
        lemma_has_plain(t.columns, c);
    }
}

/// A column that is found is plain.
pub(in crate::kql) proof fn lemma_found_plain(columns: Seq<(Text, Type)>, name: Text)
    requires
        all_plain(columns),
        found(columns, name) is Some,
    ensures
        plain_name(name),
        has_column(columns, name),
{
    super::sourced::lemma_found_there(columns, name);
    let k = choose|k: int|
        0 <= k < columns.len() && #[trigger] columns[k] == (name, found(columns, name)->0);
    assert(columns[k].0 == name);
}

/// A column of a name is found just where there is one.
pub(in crate::kql) proof fn lemma_found_has(columns: Seq<(Text, Type)>, name: Text)
    ensures
        (found(columns, name) is Some) == has_column(columns, name),
    decreases columns.len(),
{
    if columns.len() > 0 {
        let rest = columns.drop_first();
        lemma_found_has(rest, name);
        if columns[0].0 != name {
            if has_column(columns, name) {
                let i = choose|i: int| 0 <= i < columns.len() && (#[trigger] columns[i]).0 == name;
                assert(rest[i - 1].0 == name);
            }
            if has_column(rest, name) {
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == name;
                assert(columns[i + 1].0 == name);
            }
        } else {
            assert(columns[0].0 == name);
        }
    }
}

/// One column more gives one name more.
pub(in crate::kql) proof fn lemma_has_one_more(columns: Seq<(Text, Type)>, more: (Text, Type))
    ensures
        forall|x: Text| #[trigger]
            has_column(columns.push(more), x) <==> has_column(columns, x) || x == more.0,
{
    let all = columns.push(more);
    assert(all =~= columns + seq![more]);
    assert forall|x: Text| #[trigger]
        has_column(all, x) <==> has_column(columns, x) || x == more.0 by {
        lemma_has_both(columns, seq![more], x);
        assert(seq![more][0].0 == more.0);
        if has_column(seq![more], x) {
            let i = choose|i: int| 0 <= i < 1 && (#[trigger] seq![more][i]).0 == x;
        }
    }
}

} // verus!
