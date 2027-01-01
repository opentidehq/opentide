//! `LIMIT n BY …`: that the first `n` rows of each key, which a `keep` with a `per` gives
//! one group after the other, are in every order that the last `SORT` allows the rows that
//! `stages::limited_by` takes of all of them in some order that it allows.
//!
//! [`lemma_limit_on`] puts the rows that a cut leaves out back behind those of their key
//! that it keeps: no row that the query keeps changes its place by that.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Expr;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Scope, Table, Tuple, is_order, taken};
use opentide_semantics::json::Json;
use opentide_semantics::keys::{as_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Value, one};
use opentide_semantics::words::{KeepTies, ListKey, MissingKey, PastKeep};
use vstd::prelude::*;

use super::chained_proof::{
    goes, lemma_all_order, lemma_goes_allowed, lemma_goes_one, lemma_insert_has, lemma_order_all,
    turn_of,
};
use super::columns_proof::{tidy, tidy_row};
use super::evaluated_proof::{lemma_gives_more, plain};
use super::expr::Lower;
use super::fits::{
    all_proved, cols_of, covered, fits, gives_each, gives_expr, singles_hold, steady,
    whole_literal, written_only,
};
use super::meaning::{Columns, value};
use super::sorted_proof::{
    Turns, allowed, in_turn, lemma_limit_number, order_says, turn_values, turned, unsorted, ways,
};
use super::sorts_proof::lemma_read_more;
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{Flow, Told, alike, asked, limit_command, limited_by, of_events, on};
use super::value::Val;
use crate::form::{Order, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_count, lemma_keep_says, lemma_order, lemma_order_key, lemma_set,
};
use crate::made::{each, lemma_absent, lemma_there, says_plan, says_term, terms_say};
use crate::told::gives as term_gives;
use crate::told::groups::{has_key, in_a_group, is_grouped, is_some_of, keys_by, lemma_one_key_in};
use crate::told::lemma_plain_gives;
use crate::told::parts::{is_first_of_each, lemma_keep_first_of_each_on, upto};
use crate::told::plans::lemma_node;
use crate::told::rows::{directions, is_sorted, within};
use crate::told::windowed::ones;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// What a row is told apart by.
pub(super) type Keyed = spec_fn(Record) -> Seq<Value>;

// What a cut by key leaves --------------------------------------------------------------
/// More rows have a key at least as often.
proof fn lemma_alike_grows(rows: Table, of: Keyed, k: Seq<Value>, p: int)
    requires
        0 <= p <= rows.len(),
    ensures
        alike(rows.take(p), of, k) <= alike(rows, of, k),
    decreases rows.len(),
{
    if p == rows.len() {
        assert(rows.take(p) =~= rows);
    } else {
        assert(rows.drop_last().take(p) =~= rows.take(p));
        lemma_alike_grows(rows.drop_last(), of, k, p);
    }
}

/// Two keys that are one are counted alike.
proof fn lemma_alike_same(rows: Table, of: Keyed, a: Seq<Value>, b: Seq<Value>)
    requires
        as_keys(a) == as_keys(b),
    ensures
        alike(rows, of, a) == alike(rows, of, b),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_alike_same(rows.drop_last(), of, a, b);
    }
}

/// Where no key stands more than `n` times, a cut by key leaves every row.
proof fn lemma_limit_keeps(rows: Table, of: Keyed, n: int)
    requires
        forall|i: int| 0 <= i < rows.len() ==> alike(rows, of, of((#[trigger] rows[i]).row)) <= n,
    ensures
        limited_by(rows, of, n) == rows,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert(rows[rows.len() - 1] == rows.last());
        assert forall|i: int| 0 <= i < rest.len() implies alike(
            rest,
            of,
            of((#[trigger] rest[i]).row),
        ) <= n by {
            assert(rest[i] == rows[i]);
        }
        lemma_limit_keeps(rest, of, n);
        assert(rest.push(rows.last()) =~= rows);
    }
}

/// A row put behind `n` of its key changes nothing of what a cut by key leaves.
proof fn lemma_limit_insert(rows: Table, of: Keyed, n: int, at: int, x: Tuple)
    requires
        0 <= at <= rows.len(),
        alike(rows.take(at), of, of(x.row)) >= n,
    ensures
        limited_by(rows.insert(at, x), of, n) == limited_by(rows, of, n),
        forall|k: Seq<Value>| #[trigger]
            alike(rows.insert(at, x), of, k) == alike(rows, of, k) + if as_keys(of(x.row))
                == as_keys(k) {
                1nat
            } else {
                0nat
            },
    decreases rows.len(),
{
    let all = rows.insert(at, x);
    if at == rows.len() {
        assert(rows.take(at) =~= rows);
        assert(all.drop_last() =~= rows);
        assert(all.last() == x);
    } else {
        let rest = rows.drop_last();
        assert(rest.take(at) =~= rows.take(at));
        lemma_limit_insert(rest, of, n, at, x);
        assert(all.drop_last() =~= rest.insert(at, x));
        assert(all.last() == rows.last());
        let k = of(rows.last().row);
        if as_keys(of(x.row)) == as_keys(k) {
            lemma_alike_grows(rest, of, of(x.row), at);
            lemma_alike_same(rest, of, of(x.row), k);
        }
    }
    assert forall|k: Seq<Value>| #[trigger]
        alike(all, of, k) == alike(rows, of, k) + if as_keys(of(x.row)) == as_keys(k) {
            1nat
        } else {
            0nat
        } by {
        let front = all.drop_last();
        assert(alike(all, of, k) == alike(front, of, k) + if as_keys(of(all.last().row)) == as_keys(
            k,
        ) {
            1nat
        } else {
            0nat
        });
        if at < rows.len() {
            assert(front == rows.drop_last().insert(at, x));
        }
    }
}

/// Rows of one key that stand among others are counted.
proof fn lemma_alike_least(rows: Table, found: Seq<int>, had: Seq<int>, of: Keyed, k: Seq<Value>)
    requires
        had.no_duplicates(),
        forall|i: int|
            0 <= i < had.len() ==> found.contains(#[trigger] had[i]) && as_keys(
                of(unsorted(rows[had[i]].row)),
            ) == as_keys(k),
    ensures
        alike(in_turn(rows, found), of, k) >= had.len(),
    decreases found.len(),
{
    if found.len() == 0 {
        if had.len() > 0 {
            assert(found.contains(had[0]));
        }
    } else {
        let (rest, x) = (found.drop_last(), found.last());
        assert(in_turn(rows, found).drop_last() =~= in_turn(rows, rest));
        let less = if had.contains(x) {
            had.remove(had.index_of(x))
        } else {
            had
        };
        assert forall|i: int| 0 <= i < less.len() implies rest.contains(#[trigger] less[i])
            && as_keys(of(unsorted(rows[less[i]].row))) == as_keys(k) by {
            let j = if had.contains(x) && i >= had.index_of(x) {
                i + 1
            } else {
                i
            };
            assert(less[i] == had[j]);
            assert(had[j] != x) by {
                if had.contains(x) {
                    assert(had[had.index_of(x)] == x);
                } else {
                    assert(had[j] == had[j]);
                }
            }
            let m = found.index_of(had[j]);
            assert(rest[m] == had[j]);
        }
        assert(less.no_duplicates());
        lemma_alike_least(rows, rest, less, of, k);
        if had.contains(x) {
            assert(had[had.index_of(x)] == x);
        }
    }
}

/// Rows of one key that are all among some are no more than these.
proof fn lemma_alike_most(rows: Table, found: Seq<int>, group: Seq<int>, of: Keyed, k: Seq<Value>)
    requires
        found.no_duplicates(),
        forall|i: int|
            0 <= i < found.len() && as_keys(of(unsorted(rows[#[trigger] found[i]].row))) == as_keys(
                k,
            ) ==> group.contains(found[i]),
    ensures
        alike(in_turn(rows, found), of, k) <= group.len(),
    decreases found.len(),
{
    if found.len() > 0 {
        let (rest, x) = (found.drop_last(), found.last());
        assert(in_turn(rows, found).drop_last() =~= in_turn(rows, rest));
        assert(found[found.len() - 1] == x);
        let same = as_keys(of(unsorted(rows[x].row))) == as_keys(k);
        let less = if same {
            group.remove(group.index_of(x))
        } else {
            group
        };
        assert forall|i: int|
            0 <= i < rest.len() && as_keys(of(unsorted(rows[#[trigger] rest[i]].row))) == as_keys(
                k,
            ) implies less.contains(rest[i]) by {
            assert(rest[i] == found[i]);
            assert(rest[i] != x);
            let m = group.index_of(rest[i]);
            assert(group[m] == rest[i]);
            if same {
                let at = group.index_of(x);
                assert(group[at] == x);
                assert(less[if m < at {
                    m
                } else {
                    m - 1
                }] == rest[i]);
            }
        }
        lemma_alike_most(rows, rest, less, of, k);
    }
}

// The rows left out, put back -----------------------------------------------------------
/// Whether `n` rows of its key stand before a row, among some.
pub(super) open spec fn is_cut(
    by: Turns,
    rows: Table,
    of: Keyed,
    some: Seq<int>,
    n: int,
    x: int,
) -> bool {
    exists|had: Seq<int>| #[trigger] cut_behind(by, rows, of, some, n, x, had)
}

/// Whether these are such rows.
pub(super) open spec fn cut_behind(
    by: Turns,
    rows: Table,
    of: Keyed,
    some: Seq<int>,
    n: int,
    x: int,
    had: Seq<int>,
) -> bool {
    &&& had.len() == n
    &&& had.no_duplicates()
    &&& forall|i: int|
        0 <= i < had.len() ==> some.contains(#[trigger] had[i]) && !(turn_of(by, rows)(
            had[i],
            x,
        ) is After) && as_keys(of(unsorted(rows[had[i]].row))) == as_keys(of(unsorted(rows[x].row)))
}

/// Some of the rows in an order, and of the first `m` rows each that is not among them put
/// where the order has it: a cut by key leaves of these what it leaves of the first.
#[verifier::spinoff_prover]
proof fn lemma_limit_on(by: Turns, rows: Table, of: Keyed, some: Seq<int>, n: int, m: nat) -> (all:
    Seq<int>)
    requires
        goes(by, rows, some),
        n >= 0,
        forall|x: int|
            0 <= x < m && !(#[trigger] some.contains(x)) ==> is_cut(by, rows, of, some, n, x),
    ensures
        goes(by, rows, all),
        forall|x: int| 0 <= x < m ==> #[trigger] all.contains(x),
        forall|x: int| #[trigger] some.contains(x) ==> all.contains(x),
        forall|x: int| #[trigger] all.contains(x) ==> some.contains(x) || 0 <= x < m,
        limited_by(in_turn(rows, all), of, n) == limited_by(in_turn(rows, some), of, n),
    decreases m,
{
    hide(turn_of);
    if m == 0 {
        some
    } else {
        let before = lemma_limit_on(by, rows, of, some, n, (m - 1) as nat);
        let x = m - 1;
        if before.contains(x) {
            before
        } else {
            assert(!some.contains(x));
            assert(is_cut(by, rows, of, some, n, x));
            let had = choose|had: Seq<int>| #[trigger] cut_behind(by, rows, of, some, n, x, had);
            let at = lemma_goes_one(by, rows, before, x);
            let all = before.insert(at, x);
            lemma_insert_has(before, at, x);
            let front = before.take(at);
            assert forall|i: int| 0 <= i < had.len() implies front.contains(#[trigger] had[i]) by {
                assert(before.contains(had[i]));
                let j = before.index_of(had[i]);
                assert(before[j] == had[i]);
                assert(j < at);
                assert(front[j] == had[i]);
            }
            let k = of(unsorted(rows[x].row));
            lemma_alike_least(rows, front, had, of, k);
            let made = of_events(rows[x], unsorted(rows[x].row));
            assert(in_turn(rows, before).take(at) =~= in_turn(rows, front));
            lemma_limit_insert(in_turn(rows, before), of, n, at, made);
            assert(in_turn(rows, all) =~= in_turn(rows, before).insert(at, made));
            all
        }
    }
}

// The first rows of each group ----------------------------------------------------------
/// The first `n` of each group.
pub(super) open spec fn firsts(turns: Seq<Seq<int>>, n: nat) -> Seq<Seq<int>> {
    Seq::new(turns.len(), |g: int| upto(turns[g], n))
}

/// Lists that share nothing, one after the other, have what each of them has, once.
proof fn lemma_flat(lists: Seq<Seq<int>>)
    requires
        forall|g: int| 0 <= g < lists.len() ==> (#[trigger] lists[g]).no_duplicates(),
        forall|g: int, h: int, x: int|
            0 <= g < h < lists.len() && #[trigger] lists[g].contains(x) ==> !(
            #[trigger] lists[h].contains(x)),
    ensures
        lists.flatten().no_duplicates(),
        forall|x: int| #[trigger]
            lists.flatten().contains(x) ==> exists|g: int|
                0 <= g < lists.len() && #[trigger] lists[g].contains(x),
        forall|g: int, x: int|
            0 <= g < lists.len() && #[trigger] lists[g].contains(x) ==> lists.flatten().contains(x),
    decreases lists.len(),
{
    if lists.len() == 0 {
        assert(lists.flatten() =~= Seq::<int>::empty());
    } else {
        let (rest, last) = (lists.drop_last(), lists.last());
        assert forall|g: int| 0 <= g < rest.len() implies #[trigger] rest[g] == lists[g] by {}
        lemma_flat(rest);
        rest.lemma_flatten_push(last);
        assert(rest.push(last) =~= lists);
        let (a, all) = (rest.flatten(), lists.flatten());
        assert(all == a + last);
        assert(lists[lists.len() - 1] == last);
        assert forall|x: int| #[trigger] all.contains(x) implies exists|g: int|
            0 <= g < lists.len() && #[trigger] lists[g].contains(x) by {
            let j = all.index_of(x);
            if j < a.len() {
                assert(a[j] == x);
                assert(a.contains(x));
                let g = choose|g: int| 0 <= g < rest.len() && #[trigger] rest[g].contains(x);
                assert(lists[g].contains(x));
            } else {
                assert(last[j - a.len()] == x);
                assert(lists[lists.len() - 1].contains(x));
            }
        }
        assert forall|g: int, x: int|
            0 <= g < lists.len() && #[trigger] lists[g].contains(x) implies all.contains(x) by {
            if g < rest.len() {
                assert(rest[g].contains(x));
                assert(a.contains(x));
                assert(all[a.index_of(x)] == x);
            } else {
                assert(all[a.len() + last.index_of(x)] == x);
            }
        }
        assert forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i] != all[j] by {
            let (lo, hi) = if i < j {
                (i, j)
            } else {
                (j, i)
            };
            if hi < a.len() {
                assert(all[lo] == a[lo] && all[hi] == a[hi]);
            } else if lo >= a.len() {
                assert(all[lo] == last[lo - a.len()] && all[hi] == last[hi - a.len()]);
            } else {
                let x = all[lo];
                assert(a[lo] == x);
                assert(a.contains(x));
                let g = choose|g: int| 0 <= g < rest.len() && #[trigger] rest[g].contains(x);
                assert(lists[g].contains(x));
                if all[hi] == x {
                    assert(last[hi - a.len()] == x);
                    assert(lists[lists.len() - 1].contains(x));
                }
            }
        }
    }
}

/// As many different ones of some that are as many are all of them.
proof fn lemma_all_of(some: Seq<int>, of: Seq<int>)
    requires
        some.no_duplicates(),
        of.no_duplicates(),
        some.len() == of.len(),
        forall|i: int| 0 <= i < some.len() ==> of.contains(#[trigger] some[i]),
    ensures
        forall|x: int| #[trigger] of.contains(x) ==> some.contains(x),
{
    some.unique_seq_to_set();
    of.unique_seq_to_set();
    assert(some.to_set().subset_of(of.to_set())) by {
        assert forall|x: int| #[trigger] some.to_set().contains(x) implies of.to_set().contains(
            x,
        ) by {
            assert(some.contains(x));
            let i = some.index_of(x);
            assert(of.contains(some[i]));
        }
    }
    vstd::set_lib::lemma_subset_equality(some.to_set(), of.to_set());
    assert forall|x: int| #[trigger] of.contains(x) implies some.contains(x) by {
        assert(of.to_set().contains(x));
        assert(some.to_set().contains(x));
    }
}

/// The rows that a `keep` gives of each key, in an order that the keys of the last sort
/// allow, are those that a cut by key leaves of all of them in such an order.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_limited_turned(
    by: Turns,
    rows: Table,
    of: Keyed,
    n: nat,
    out: Table,
    again: Seq<int>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
) -> (whole: Seq<int>)
    requires
        is_first_of_each(rows, keys, ways(by), turn_values(by), n, out),
        allowed(by, out, again),
        // A row has the one key that the query reads of it.
        forall|i: int|
            0 <= i < rows.len() ==> keys((#[trigger] rows[i]).row).len() == 1 && as_keys(
                keys(rows[i].row)[0],
            ) == as_keys(of(unsorted(rows[i].row))),
    ensures
        allowed(by, rows, whole),
        in_turn(out, again) == limited_by(in_turn(rows, whole), of, n as int),
        forall|i: int| 0 <= i < out.len() ==> rows.contains(#[trigger] out[i]),
{
    hide(crate::told::rows::stands);
    hide(turn_values);
    hide(as_keys);
    let (groups, turns) = choose|groups: Seq<opentide_semantics::keys::Group>, turns: Seq<Seq<int>>|

        #![trigger groups.len(), turns.len()]
        {
            &&& is_grouped(rows, keys, groups)
            &&& turns.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> is_some_of(
                    #[trigger] turns[g],
                    groups[g].rows,
                    groups[g].rows.len(),
                ) && is_sorted(rows, turns[g], ways(by), turn_values(by))
            &&& out == those(rows, Seq::new(groups.len(), |g: int| upto(turns[g], n)).flatten())
        };
    let lists = firsts(turns, n);
    assert(lists =~= Seq::new(groups.len(), |g: int| upto(turns[g], n)));
    let key_at = |i: int| as_keys(of(unsorted(rows[i].row)));
    // A row is in the group of its key, and in no other.
    assert forall|g: int, x: int| 0 <= g < groups.len() implies (#[trigger] turns[g].contains(x)
        <==> 0 <= x < rows.len() && key_at(x) == as_keys(groups[g].values)) by {
        let whole = groups[g].rows;
        assert(is_some_of(turns[g], whole, whole.len()));
        assert(turns[g].no_duplicates());
        assert(whole.no_duplicates());
        lemma_all_of(turns[g], whole);
        if turns[g].contains(x) {
            let i = turns[g].index_of(x);
            assert(whole.contains(turns[g][i]));
        }
        assert(groups[g].rows.contains(x) <==> 0 <= x < rows.len() && has_key(
            keys(rows[x].row),
            groups[g].values,
        ));
        if 0 <= x < rows.len() {
            assert(rows[x] == rows[x]);
            let ks = keys(rows[x].row);
            assert(has_key(ks, groups[g].values) <==> key_at(x) == as_keys(groups[g].values)) by {
                if key_at(x) == as_keys(groups[g].values) {
                    assert(as_keys(ks[0]) == as_keys(groups[g].values));
                }
            }
        }
    }
    assert forall|g: int, x: int|
        0 <= g < lists.len() && #[trigger] lists[g].contains(x) implies turns[g].contains(x) by {
        let i = lists[g].index_of(x);
        assert(turns[g][i] == x);
    }
    assert forall|g: int| 0 <= g < lists.len() implies (#[trigger] lists[g]).no_duplicates()
        && lists[g].len() <= n by {
        assert(is_some_of(turns[g], groups[g].rows, groups[g].rows.len()));
    }
    assert forall|g: int, h: int, x: int|
        0 <= g < h < lists.len() && #[trigger] lists[g].contains(x) implies !(
    #[trigger] lists[h].contains(x)) by {
        if lists[h].contains(x) {
            assert(turns[g].contains(x) && turns[h].contains(x));
            assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        }
    }
    lemma_flat(lists);
    let flat = lists.flatten();
    assert(out.len() == flat.len());
    assert forall|i: int| 0 <= i < flat.len() implies 0 <= #[trigger] flat[i] < rows.len() && out[i]
        == rows[flat[i]] by {
        assert(flat.contains(flat[i]));
        let g = choose|g: int| 0 <= g < lists.len() && #[trigger] lists[g].contains(flat[i]);
        assert(turns[g].contains(flat[i]));
    }
    assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
        assert(out[i] == rows[flat[i]]);
    }
    let some = again.map_values(|i: int| flat[i]);
    lemma_order_all(again, out.len());
    assert forall|x: int| #[trigger] some.contains(x) <==> flat.contains(x) by {
        if some.contains(x) {
            let i = some.index_of(x);
            assert(0 <= again[i] < flat.len());
            assert(flat[again[i]] == x);
        }
        if flat.contains(x) {
            let i = flat.index_of(x);
            assert(again.contains(i));
            assert(some[again.index_of(i)] == x);
        }
    }
    lemma_goes_allowed(by, out, again);
    assert(goes(by, rows, some)) by {
        assert forall|i: int, j: int|
            #![trigger some[i], some[j]]
            0 <= i < j < some.len() implies some[i] != some[j] && !(turn_of(by, rows)(
            some[i],
            some[j],
        ) is After) by {
            assert(0 <= again[i] < flat.len() && 0 <= again[j] < flat.len());
            assert(again[i] != again[j]);
            assert(flat[again[i]] != flat[again[j]]);
            assert(!(turn_of(by, out)(again[i], again[j]) is After));
            assert(out[again[i]] == rows[some[i]] && out[again[j]] == rows[some[j]]);
        }
    }
    // Each row left out is behind `n` of its key.
    assert forall|x: int| 0 <= x < rows.len() && !(#[trigger] some.contains(x)) implies is_cut(
        by,
        rows,
        of,
        some,
        n as int,
        x,
    ) by {
        assert(rows[x] == rows[x]);
        let k = keys(rows[x].row)[0];
        assert(in_a_group(groups, k));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(k);
        assert(turns[g].contains(x));
        let at = turns[g].index_of(x);
        let had = lists[g];
        if at < had.len() {
            assert(had[at] == x);
            assert(lists[g].contains(x));
        }
        assert(had.len() == n);
        assert forall|i: int| 0 <= i < had.len() implies some.contains(#[trigger] had[i]) && !(
        turn_of(by, rows)(had[i], x) is After) && key_at(had[i]) == key_at(x) by {
            assert(lists[g].contains(had[i]));
            assert(turns[g].contains(had[i]));
            assert(turns[g][i] == had[i] && turns[g][at] == x);
            assert(is_sorted(rows, turns[g], ways(by), turn_values(by)));
        }
        assert(cut_behind(by, rows, of, some, n as int, x, had));
    }
    let whole = lemma_limit_on(by, rows, of, some, n as int, rows.len());
    assert forall|x: int| 0 <= x < rows.len() <==> #[trigger] whole.contains(x) by {
        if whole.contains(x) && some.contains(x) {
            let i = flat.index_of(x);
            assert(flat[i] == x);
        }
    }
    lemma_all_order(whole, rows.len());
    lemma_goes_allowed(by, rows, whole);
    // None of those kept is left out.
    let kept = in_turn(rows, some);
    assert(kept =~= in_turn(out, again)) by {
        assert forall|i: int| 0 <= i < kept.len() implies kept[i] == in_turn(out, again)[i] by {
            assert(out[again[i]] == rows[some[i]]);
        }
    }
    assert forall|i: int| 0 <= i < kept.len() implies alike(kept, of, of((#[trigger] kept[i]).row))
        <= n by {
        let x = some[i];
        assert(some.contains(x));
        let g = choose|g: int| 0 <= g < lists.len() && #[trigger] lists[g].contains(x);
        assert(turns[g].contains(x));
        let k = of(unsorted(rows[x].row));
        assert forall|j: int|
            0 <= j < some.len() && as_keys(of(unsorted(rows[#[trigger] some[j]].row))) == as_keys(
                k,
            ) implies lists[g].contains(some[j]) by {
            assert(some.contains(some[j]));
            let m = choose|m: int| 0 <= m < lists.len() && #[trigger] lists[m].contains(some[j]);
            assert(turns[m].contains(some[j]));
            assert(key_at(some[j]) == key_at(x));
            assert(as_keys(groups[m].values) == as_keys(groups[g].values));
            if m < g {
                assert(as_keys(groups[m].values) != as_keys(groups[g].values));
            }
            if g < m {
                assert(as_keys(groups[g].values) != as_keys(groups[m].values));
            }
        }
        lemma_alike_most(rows, some, lists[g], of, k);
    }
    lemma_limit_keeps(kept, of, n as int);
    whole
}

// The plan ------------------------------------------------------------------------------
/// What the query tells rows apart by.
pub(super) open spec fn limit_key(t: Told, cols: Columns, of: Seq<Expr>) -> Keyed {
    |r: Record| of.map_values(|e: Expr| one(on(t, cols, r, e)))
}

/// `LIMIT n BY …`.
pub(super) open spec fn limit_by_step(t: Told, count: Expr, of: Seq<Expr>) -> spec_fn(
    Flow,
    Flow,
) -> bool {
    |before: Flow, after: Flow| limit_command(t, count, of, before, after)
}

/// What the lowering and the meaning agree on in the keys, on a row, and that these read
/// nothing of the columns of the last `SORT`.
pub(super) open spec fn limit_row_ok(t: Told, cols: Columns, of: Seq<Expr>, row: Record) -> bool {
    let q = asked(t, cols, row);
    forall|i: int|
        0 <= i < of.len() ==> covered(q, false, #[trigger] of[i]) && steady(q, plain(), of[i])
            && value(asked(t, cols, unsorted(row)), of[i]) == value(q, of[i])
}

/// Whether the keys agree on the rows that a plan gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_limit(j: Json, h: How, cols: Columns, of: Seq<Expr>) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> limit_row_ok(h.t, cols, of, (#[trigger] rows[i]).row))
}

/// What a `keep` of keys and an order of columns is read as.
#[verifier::spinoff_prover]
proof fn lemma_keep_by(
    input: Json,
    per: Seq<Term>,
    order: Order,
    by: Turns,
    n: u32,
    j: Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        order_says(order, by),
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n.formal()),
                ("per"@, each(per)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n: most, per: keys, order, ties, past } && {
            &&& says_plan(input, *q)
            &&& most == means::Choice::Set(n as nat)
            &&& terms_say(each(per), keys.terms)
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& keys.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& order is Set
            &&& order->Set_0.len() == by.len()
            &&& forall|i: int|
                0 <= i < by.len() ==> {
                    &&& (#[trigger] order->Set_0[i]).by == means::Term::Field(by[i].0, None)
                    &&& order->Set_0[i].dir == means::Choice::Set(by[i].1)
                    &&& order->Set_0[i].missing == means::Choice::Set(by[i].2)
                }
        },
{
    letters!["node" "input" "n" "per" "order" "ties" "past" "missing_key" "list_key" "keep"];
    let of = seq![
        ("input"@, input),
        ("n"@, n.formal()),
        ("per"@, each(per)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, order.formal()),
    ];
    lemma_node(j, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "missing_key"@
        && of[4].0 == "order"@);
    lemma_keep_says(j, p);
    lemma_count(n, p->Keep_n);
    lemma_set::<MissingKey>(MissingKey::Same, p->Keep_per.missing->0);
    lemma_order(order, p->Keep_order);
    let keys = p->Keep_order->Set_0;
    assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] keys[i]).by == means::Term::Field(
        by[i].0,
        None,
    ) && keys[i].dir == means::Choice::Set(by[i].1) && keys[i].missing == means::Choice::Set(
        by[i].2,
    ) by {
        lemma_order_key(order.0@[i], keys[i]);
        lemma_set(by[i].1, keys[i].dir);
        lemma_set(by[i].2, keys[i].missing);
    }
}

/// The table of such a `keep`: the first rows of each key in the order of the columns.
#[verifier::spinoff_prover]
proof fn lemma_by_table(
    l: Lower<'_>,
    values: Seq<Val>,
    of: Seq<Expr>,
    input: Json,
    order: Order,
    by: Turns,
    n: u32,
    node: Json,
    p: means::Plan,
    h: How,
    w: World,
    at: Scope,
    good: spec_fn(Record) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        is_read(h, w),
        says_plan(node, p),
        all_proved(of),
        gives_each(l, values, of, plain()),
        forall|i: int| 0 <= i < of.len() ==> !written_only(#[trigger] of[i]),
        order_says(order, by),
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n.formal()),
                ("per"@, each(values.map_values(|x: Val| x.term))),
                ("missing_key"@, MissingKey::Same.formal()),
                ("order"@, order.formal()),
            ],
        ),
        forall|row: Record| #[trigger]
            good(row) ==> singles_hold(asked(h.t, cols_of(l.env), row)) && limit_row_ok(
                h.t,
                cols_of(l.env),
                of,
                row,
            ),
        p matches means::Plan::Keep { input: q, .. } ==> (table(w, *q, at.part(0)) matches Ok(rows)
            ==> forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)),
    ensures
        p matches means::Plan::Keep { input: q, .. } && says_plan(input, *q) && match table(
            w,
            *q,
            at.part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, opentide_semantics::env::Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && is_first_of_each(
                rows,
                |r: Record| seq![limit_key(h.t, cols_of(l.env), of)(r)],
                ways(by),
                turn_values(by),
                n as nat,
                out,
            ),
        },
{
    hide(is_first_of_each);
    hide(covered);
    hide(steady);
    hide(value);
    hide(singles_hold);
    let cols = cols_of(l.env);
    let per = values.map_values(|x: Val| x.term);
    lemma_keep_by(input, per, order, by, n, node, p);
    let q = *p->Keep_input;
    let keys = p->Keep_order->Set_0;
    let terms = p->Keep_per.terms;
    let given = |r: Record| of.map_values(|e: Expr| on(h.t, cols, r, e));
    let turns = turn_values(by);
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < terms.len() implies #[trigger] term_gives(
        w,
        terms[k],
        here,
        given(here.row)[k],
    ) by {
        let row = here.row;
        let qq = asked(h.t, cols, row);
        assert(good(row));
        assert(fits(l, qq, w, here));
        assert(each(per)->List_0[k] == per[k].formal());
        assert(says_term(values[k].term.formal(), terms[k]));
        assert(gives_expr(l, values[k], of[k], plain()));
        assert(crate::told::filled::stays_worth(w, values[k].term, here, value(qq, of[k])));
        assert(crate::told::filled::elsewhere(here, here));
        assert(crate::told::worth(w, values[k].term, here, value(qq, of[k])));
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < keys.len() implies #[trigger] term_gives(
        w,
        keys[k].by,
        here,
        turns(here.row)[k],
    ) by {
        lemma_plain_gives(w, keys[k].by, here, turns(here.row)[k]);
    }
    lemma_keep_first_of_each_on(w, p, at, given, turns, good);
    assert(directions(w.env, keys) =~= ways(by));
    assert(taken(w.env, p->Keep_n) == n as nat);
    let mine = |r: Record| seq![limit_key(h.t, cols, of)(r)];
    let theirs = keys_by(w.env, p->Keep_per, given);
    assert forall|r: Record| #[trigger] theirs(r) == mine(r) by {
        lemma_one_key_in(given(r));
        assert(ones(given(r)) =~= limit_key(h.t, cols, of)(r));
    }
    assert(theirs =~= mine);
}

/// `LIMIT n BY …`: the first rows of each key of what its input gives, in the order of the
/// last `SORT`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_limit_by(
    l: Lower<'_>,
    values: Seq<Val>,
    count: Expr,
    of: Seq<Expr>,
    input: Json,
    order: Order,
    by: Turns,
    n: u32,
    node: Json,
    h: How,
    more: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives(input, h, cols_of(l.env), series, turned(by, may)),
        covers_limit(input, h, cols_of(l.env), of),
        of.len() > 0,
        all_proved(of),
        gives_each(l, values, of, plain()),
        forall|i: int| 0 <= i < of.len() ==> !written_only(#[trigger] of[i]),
        count.says is Number,
        whole_literal(count) == Some(n as int),
        order_says(order, by),
        is_node(
            node,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, n.formal()),
                ("per"@, each(values.map_values(|x: Val| x.term))),
                ("missing_key"@, MissingKey::Same.formal()),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        gives(
            node,
            more,
            cols_of(l.env),
            series,
            turned(by, then(may, limit_by_step(h.t, count, of))),
        ),
        tidy(input, h, cols_of(l.env)) ==> tidy(node, more, cols_of(l.env)),
{
    hide(limited_by);
    hide(is_first_of_each);
    hide(singles_hold);
    hide(tidy_row);
    let cols = cols_of(l.env);
    let next = then(may, limit_by_step(h.t, count, of));
    let good = |row: Record|
        singles_hold(asked(h.t, cols, row)) && limit_row_ok(h.t, cols, of, row);
    let key = limit_key(h.t, cols, of);
    let keys = |r: Record| seq![key(r)];
    let turns = turned(by, next);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(more, w) implies #[trigger] gives_so(
        p,
        more,
        w,
        at,
        cols,
        series,
        turns,
    ) && (tidy(input, h, cols) ==> forall|i: int|
        0 <= i < table(w, p, at)->Ok_0.len() ==> tidy_row(
            cols,
            (#[trigger] table(w, p, at)->Ok_0[i]).row,
        )) by {
        reveal(gives);
        reveal(tidy);
        reveal(covers_limit);
        lemma_read_more(h, more, w);
        lemma_keep_by(input, values.map_values(|x: Val| x.term), order, by, n, node, p);
        let q = *p->Keep_input;
        let below = at.part(0);
        assert(gives_so(q, h, w, below, cols, series, turned(by, may)));
        let rows = table(w, q, below)->Ok_0;
        assert(table(w, q, below) is Ok);
        assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
            assert(limit_row_ok(h.t, cols, of, rows[i].row));
        }
        lemma_by_table(l, values, of, input, order, by, n, node, p, more, w, at, good);
        let out = table(w, p, at)->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies keys((#[trigger] rows[i]).row).len() == 1
            && as_keys(keys(rows[i].row)[0]) == as_keys(key(unsorted(rows[i].row))) by {
            assert(good(rows[i].row));
            assert(key(rows[i].row) =~= key(unsorted(rows[i].row)));
        }
        let had = super::chained_proof::lemma_some_order(by, out);
        let had_whole = lemma_limited_turned(by, rows, key, n as nat, out, had, keys);
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, cols, (#[trigger] out[k]).row),
        ) && (tidy(input, h, cols) ==> tidy_row(cols, out[k].row)) by {
            assert(rows.contains(out[k]));
            let i = rows.index_of(out[k]);
            assert(rows[i] == out[k]);
        }
        let after = Flow { cols, rows: out, series };
        lemma_limit_number(h.t, cols, count, n as int);
        assert forall|again: Seq<int>| #[trigger] allowed(by, out, again) implies next(
            Flow { rows: in_turn(out, again), ..after },
        ) by {
            let whole = lemma_limited_turned(by, rows, key, n as nat, out, again, keys);
            let before = Flow { cols, rows: in_turn(rows, whole), series };
            assert(turned(by, may)(Flow { cols, rows, series }));
            assert(before == Flow { rows: in_turn(rows, whole), ..Flow { cols, rows, series } });
            assert(may(before));
            assert(limit_by_step(h.t, count, of)(
                before,
                Flow { rows: in_turn(out, again), ..after },
            ));
        }
        assert(turns(after));
    }
    reveal(gives);
    if tidy(input, h, cols) {
        reveal(tidy);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(node, p) && is_read(more, w) implies (table(w, p, at) matches Ok(rows)
            ==> forall|i: int|
            0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row)) by {
            assert(gives_so(p, more, w, at, cols, series, turns));
        }
    }
}

} // verus!
