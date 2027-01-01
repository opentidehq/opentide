//! `SORT`: that the `map` which `Lower::sort` writes of its keys gives what
//! `stages::sort_command` says, and that a `SORT` which is left out leaves its rows in any
//! order. An `INLINE STATS` between keeps the order, as an `EVAL` does.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Does, Key as SortKey, Pipeline, Step};
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::records::lemma_texts;
use opentide_semantics::value::{
    Order, Record, Text, Value, column, one, over, texts, value_at, with,
};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::chained_proof::{lemma_order_all, lemma_some_order};
use super::columns::carries;
use super::columns_proof::{
    apart, flat, flat_row, is_remade, lemma_flat_reads, lemma_mark_begins, lemma_over_flat,
    lemma_sort_own, lemma_stored_kinds, no_other, remade_tuple, remakes, texts_in, tidy, tidy_row,
    unmarked,
};
use super::evaluated_proof::{lemma_gives_more, lemma_map_names, lemma_stays, plain};
use super::expr::Lower;
use super::fits::{
    cols_of, covered, fits, gives_expr, mapping_of, proved, said_single, singles_hold, steady,
    typed, written_only,
};
use super::keyed_proof::{key_of, key_ready, low_of};
use super::meaning::{Columns, mapping_id, stored, type_of, value};
use super::sorted_proof::{
    Turns, allowed, in_turn, sort_column, turn_values, turned, unsorted, ways,
};
use super::sorting_proof::{
    all_ways, covers_sort, flags_hold, key_marks, key_row_ok, key_static, key_value, key_ways,
    keys_row_given, keys_row_ok, keys_static, lemma_keys_given, lemma_marks_flat,
    lemma_marks_order, marks, single, sort_good, takes_two,
};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{Flow, Told, asked, of_events, picks, rearranged, rows_order};
use super::turned_proof::{
    lemma_gives_sorted, pair_keyed, row_keyed, rows_good, sort_step, turns_as, way_of,
};
use super::value::{Val, doubled};
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::rows::{lemma_map_on, set_on, stands, within};
use crate::told::{gives as term_gives, worth};

verus! {

// A `SORT` that is left out -------------------------------------------------------------
/// Whether nothing reads the order of a `SORT`: another `SORT` follows, a `STATS` that is not
/// inline, or a join (nothing says that it keeps it), before a `LIMIT` or an `MV_EXPAND` does,
/// or none of them and the end cuts none of the rows. An `INLINE STATS` keeps the order, as an
/// `EVAL` does. Each branch of a `FORK` has its rows in that order, and where a branch has none
/// of these commands, so has what comes behind it.
#[verifier::opaque]
pub(super) open spec fn sort_left(rest: Seq<Step>, most: Option<u32>, last_cut: u32) -> bool
    decreases rest.len(),
{
    if rest.len() == 0 {
        most matches Some(n) && n <= last_cut
    } else {
        match rest[0].does {
            Does::Limit(..) | Does::Expand(_) => false,
            Does::Sort(_) | Does::Join(_) => true,
            Does::Stats(of) if !of.is_inline => true,
            Does::Fork(branches) => {
                &&& forall|i: int|
                    0 <= i < branches@.len() ==> branch_reads((#[trigger] branches@[i]).steps@)
                        != Some(true)
                &&& some_reach_end(branches@) ==> sort_left(
                    rest.skip(1),
                    times(most, branches@.len()),
                    last_cut,
                )
            },
            _ => sort_left(rest.skip(1), most, last_cut),
        }
    }
}

/// Whether a branch reads the order of the rows that it is given, or `None` where that order
/// is the one of the rows it gives. No branch has a `FORK` of its own.
pub(super) open spec fn branch_reads(steps: Seq<Step>) -> Option<bool>
    decreases steps.len(),
{
    if steps.len() == 0 {
        None
    } else {
        match steps[0].does {
            Does::Limit(..) | Does::Expand(_) | Does::Fork(_) => Some(true),
            Does::Sort(_) | Does::Join(_) => Some(false),
            Does::Stats(of) if !of.is_inline => Some(false),
            _ => branch_reads(steps.skip(1)),
        }
    }
}

/// Whether the rows of some branch keep the order before the `FORK`.
pub(super) open spec fn some_reach_end(of: Seq<Pipeline>) -> bool {
    exists|i: int| 0 <= i < of.len() && branch_reads((#[trigger] of[i]).steps@) is None
}

/// The most rows that `n` branches give, each of which has at most `most`.
pub(super) open spec fn times(most: Option<u32>, n: nat) -> Option<u32> {
    match most {
        Some(most) if most * n <= u32::MAX => Some((most * n) as u32),
        _ => None,
    }
}

/// The same rows, in any order.
pub(super) open spec fn mixed_step() -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        after.cols == before.cols && after.series == before.series && rearranged(
            before.rows,
            after.rows,
        )
}

/// Any two orders of the same rows are one another's.
proof fn lemma_mixed(rows: Table, old: Seq<int>, found: Seq<int>)
    requires
        is_order(old, rows.len()),
        is_order(found, rows.len()),
    ensures
        rearranged(in_turn(rows, old), in_turn(rows, found)),
{
    lemma_order_all(old, rows.len());
    let (before, after) = (in_turn(rows, old), in_turn(rows, found));
    let places = Seq::new(found.len(), |i: int| old.index_of(found[i]));
    assert forall|i: int| 0 <= i < places.len() implies {
        &&& 0 <= #[trigger] places[i] < before.len()
        &&& old[places[i]] == found[i]
        &&& after[i] == before[places[i]]
    } by {
        assert(0 <= found[i] < rows.len());
        assert(old.contains(found[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < places.len() implies places[i] != places[j] by {
        assert(old[places[i]] == found[i] && old[places[j]] == found[j]);
        assert(found[i] != found[j]);
    }
    assert(places.no_duplicates());
    assert(picks(before, after, places));
}

/// The plan of a `SORT` that is left out gives the rows in any order.
pub(super) proof fn lemma_gives_mixed(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    old: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, turned(old, may)),
    ensures
        gives(j, h, cols, series, turned(Seq::empty(), then(may, mixed_step()))),
{
    reveal(gives);
    let next = then(may, mixed_step());
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        cols,
        series,
        turned(Seq::empty(), next),
    ) by {
        assert(gives_so(p, h, w, at, cols, series, turned(old, may)));
        let rows = table(w, p, at)->Ok_0;
        let f = Flow { cols, rows, series };
        assert forall|found: Seq<int>| #[trigger] allowed(Seq::empty(), rows, found) implies next(
            Flow { rows: in_turn(rows, found), ..f },
        ) by {
            let first = lemma_some_order(old, rows);
            assert(turned(old, may)(f));
            let before = Flow { rows: in_turn(rows, first), ..f };
            assert(may(before));
            lemma_mixed(rows, first, found);
            assert(mixed_step()(before, Flow { rows: in_turn(rows, found), ..f }));
        }
        assert(turned(Seq::empty(), next)(f));
    }
}

// What the loop over the keys has made --------------------------------------------------
/// Whether these terms give, on one row, what the columns of the keys hold.
pub(super) open spec fn terms_here(
    l: Lower<'_>,
    set: Seq<(String, Term)>,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    t: Told,
    w: World,
    at: Scope,
) -> bool {
    let cols = cols_of(l.env);
    fits(l, asked(t, cols, at.row), w, at) && keys_static(t, cols, of, flags) && keys_row_ok(
        t,
        cols,
        of,
        at.row,
    ) ==> {
        &&& flags_hold(t, cols, of, flags, at.row)
        &&& marks(t, cols, of, flags, at.row).len() == set.len()
        &&& forall|k: int|
            0 <= k < set.len() ==> worth(
                w,
                (#[trigger] set[k]).1,
                at,
                marks(t, cols, of, flags, at.row)[k],
            )
    }
}

/// The same on each.
#[verifier::opaque]
pub(super) open spec fn terms_give(
    l: Lower<'_>,
    set: Seq<(String, Term)>,
    of: Seq<SortKey>,
    flags: Seq<bool>,
) -> bool {
    forall|t: Told, w: World, at: Scope| #[trigger] terms_here(l, set, of, flags, t, w, at)
}

/// Whether the columns stand in the ways of the keys.
#[verifier::opaque]
pub(super) open spec fn ways_stand(
    l: Lower<'_>,
    by: Turns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
) -> bool {
    forall|t: Told|
        l.aggs is None && #[trigger] keys_static(t, cols_of(l.env), of, flags) ==> ways(by)
            == all_ways(cols_of(l.env), of, flags)
}

/// The names of the columns: each is one of a `SORT`, no two are one, and the turns and
/// the columns that later stages carry are they.
pub(super) open spec fn names_stand(
    set: Seq<(String, Term)>,
    by: Turns,
    carried: Seq<String>,
) -> bool {
    &&& by.len() == set.len()
    &&& carried.len() == set.len()
    &&& forall|k: int|
        #![trigger set[k]]
        #![trigger by[k]]
        #![trigger carried[k]]
        0 <= k < set.len() ==> by[k].0 == set[k].0@ && carried[k]@ == set[k].0@ && sort_column(
            set[k].0@,
        )
    &&& forall|i: int, k: int|
        0 <= i < k < set.len() ==> (#[trigger] set[i]).0@ != (#[trigger] set[k]).0@
}

/// The names stay apart once those of one more key stand behind them.
pub(super) proof fn lemma_more_names(
    set: Seq<(String, Term)>,
    by: Turns,
    carried: Seq<String>,
    add: Seq<(String, Term)>,
    more: Turns,
    carry: Seq<String>,
)
    requires
        names_stand(set, by, carried),
        names_stand(add, more, carry),
        forall|k: int| 0 <= k < add.len() ==> !texts_in(carried).contains((#[trigger] add[k]).0@),
    ensures
        names_stand(set + add, by + more, carried + carry),
{
    let all = set + add;
    let n = set.len() as int;
    assert forall|k: int| 0 <= k < all.len() implies (by + more)[k].0 == (#[trigger] all[k]).0@ && (
    carried + carry)[k]@ == all[k].0@ && sort_column(all[k].0@) by {
        if k < n {
            assert(all[k] == set[k]);
        } else {
            assert(all[k] == add[k - n]);
            assert(more[k - n].0 == add[k - n].0@);
        }
    }
    assert forall|i: int, k: int| 0 <= i < k < all.len() implies (#[trigger] all[i]).0@ != (
    #[trigger] all[k]).0@ by {
        if k < n {
            assert(all[i] == set[i] && all[k] == set[k]);
        } else if i >= n {
            assert(all[i] == add[i - n] && all[k] == add[k - n]);
        } else {
            assert(all[i] == set[i] && all[k] == add[k - n]);
            assert(texts_in(carried)[i] == set[i].0@);
        }
    }
}

/// The columns that later stages carry are those the turns read.
pub(super) proof fn lemma_names_carry(set: Seq<(String, Term)>, by: Turns, carried: Seq<String>)
    requires
        names_stand(set, by, carried),
    ensures
        carries(texts_in(carried), by),
{
    let all = texts_in(carried);
    assert forall|k: int| 0 <= k < by.len() implies all.contains((#[trigger] by[k]).0)
        && sort_column(by[k].0) by {
        assert(all[k] == set[k].0@);
    }
    assert forall|s: Text| #[trigger] all.contains(s) implies sort_column(s) by {
        let k = choose|k: int| 0 <= k < all.len() && all[k] == s;
        assert(set[k].0@ == s);
    }
}

/// What the terms of one key are.
pub(super) open spec fn key_terms(of: Val, k: SortKey, add: Seq<(String, Term)>) -> bool {
    &&& add.len() == if of.ty is Ip && of.one {
        2nat
    } else {
        1nat
    }
    &&& forall|w: World, at: Scope, v: Value| #[trigger]
        super::compared_proof::held(w, at, of, v) && opentide_semantics::formed::admits(
            w.module,
            w.env,
        ) && key_ready(of.ty, v) ==> {
            &&& worth(
                w,
                add[add.len() - 1].1,
                at,
                key_of(w.env, of.ty, mapping_of(of), of.one, v, k.is_descending),
            )
            &&& add.len() == 2 ==> worth(w, add[0].1, at, low_of(v))
        }
}

/// No key makes no column.
pub(super) proof fn lemma_no_terms(l: Lower<'_>, flags: Seq<bool>)
    requires
        flags.len() == 0,
    ensures
        terms_give(l, Seq::empty(), Seq::empty(), flags),
        ways_stand(l, Seq::empty(), Seq::empty(), flags),
{
    reveal(terms_give);
    reveal(ways_stand);
    assert forall|t: Told, w: World, at: Scope| #[trigger]
        terms_here(l, Seq::empty(), Seq::empty(), flags, t, w, at) by {}
    assert(ways(Seq::empty()) =~= Seq::empty());
}

/// The columns of one key hold what they have to.
#[verifier::spinoff_prover]
proof fn lemma_key_here(
    l: Lower<'_>,
    read: Lower<'_>,
    v: Val,
    k: SortKey,
    add: Seq<(String, Term)>,
    t: Told,
    w: World,
    at: Scope,
)
    requires
        read.env == l.env,
        read.text@ == l.text@,
        read.aggs is None <==> l.aggs is None,
        gives_expr(read, v, k.by, plain()),
        key_terms(v, k, add),
        fits(l, asked(t, cols_of(l.env), at.row), w, at),
        key_static(t, cols_of(l.env), k, v.one),
        key_row_ok(t, cols_of(l.env), k, at.row),
    ensures
        v.one ==> !(key_value(t, cols_of(l.env), k, at.row) is List),
        key_marks(t, cols_of(l.env), k, v.one, at.row).len() == add.len(),
        forall|n: int|
            0 <= n < add.len() ==> worth(
                w,
                (#[trigger] add[n]).1,
                at,
                key_marks(t, cols_of(l.env), k, v.one, at.row)[n],
            ),
{
    hide(value);
    hide(covered);
    hide(steady);
    hide(key_of);
    hide(low_of);
    let cols = cols_of(l.env);
    let q = asked(t, cols, at.row);
    let x = key_value(t, cols, k, at.row);
    assert(fits(read, q, w, at)) by {
        reveal(cols_of);
    }
    assert(crate::told::filled::stays_worth(w, v.term, at, value(q, k.by)));
    assert(super::compared_proof::held(w, at, v, x));
    assert(v.ty == type_of(cols, k.by));
    assert(mapping_of(v) == mapping_id(q, k.by) || !(v.ty is Unknown));
    assert(key_ready(v.ty, x)) by {
        if v.ty is Ip && !(x is List) && !(x is Missing) {
            assert(opentide_semantics::value::listed(x)[0] == x);
        }
    }
    assert(key_of(w.env, v.ty, mapping_of(v), v.one, x, k.is_descending) == key_of(
        t.env,
        v.ty,
        mapping_id(q, k.by),
        v.one,
        x,
        k.is_descending,
    )) by {
        reveal(key_of);
    }
}

/// One more key makes its columns behind those there are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_more_terms(
    l: Lower<'_>,
    read: Lower<'_>,
    v: Val,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    k: SortKey,
    set: Seq<(String, Term)>,
    add: Seq<(String, Term)>,
    by: Turns,
    more: Turns,
)
    requires
        flags.len() == of.len(),
        by.len() == set.len(),
        read.env == l.env,
        read.text@ == l.text@,
        read.aggs is None <==> l.aggs is None,
        terms_give(l, set, of, flags),
        ways_stand(l, by, of, flags),
        proved(k.by) ==> gives_expr(read, v, k.by, plain()),
        key_terms(v, k, add),
        more.len() == add.len(),
        forall|n: int|
            0 <= n < more.len() ==> (#[trigger] more[n]).1 == way_of(k).0 && more[n].2 == way_of(
                k,
            ).1,
    ensures
        terms_give(l, set + add, of.push(k), flags.push(v.one)),
        ways_stand(l, by + more, of.push(k), flags.push(v.one)),
{
    hide(key_static);
    hide(key_row_ok);
    hide(key_marks);
    hide(key_value);
    hide(gives_expr);
    hide(key_terms);
    let cols = cols_of(l.env);
    let (all, had) = (of.push(k), flags.push(v.one));
    assert(all.drop_last() =~= of && had.drop_last() =~= flags);
    assert(all.last() == k && had.last() == v.one);
    assert(all[of.len() as int] == k);
    assert forall|i: int| 0 <= i < of.len() implies all[i] == #[trigger] of[i] && had[i]
        == flags[i] by {}
    reveal(terms_give);
    reveal(ways_stand);
    assert forall|t: Told, w: World, at: Scope| #[trigger]
        terms_here(l, set + add, all, had, t, w, at) by {
        if fits(l, asked(t, cols, at.row), w, at) && keys_static(t, cols, all, had) && keys_row_ok(
            t,
            cols,
            all,
            at.row,
        ) {
            assert(keys_static(t, cols, of, flags));
            assert(keys_row_ok(t, cols, of, at.row));
            assert(terms_here(l, set, of, flags, t, w, at));
            assert(key_static(t, cols, k, v.one) && key_row_ok(t, cols, k, at.row));
            assert(proved(k.by)) by {
                reveal(key_static);
            }
            lemma_key_here(l, read, v, k, add, t, w, at);
            let (a, b) = (marks(t, cols, of, flags, at.row), key_marks(t, cols, k, v.one, at.row));
            assert(marks(t, cols, all, had, at.row) == a + b);
            assert forall|n: int| 0 <= n < (set + add).len() implies worth(
                w,
                (#[trigger] (set + add)[n]).1,
                at,
                (a + b)[n],
            ) by {
                if n < set.len() {
                    assert((set + add)[n] == set[n]);
                } else {
                    assert((set + add)[n] == add[n - set.len()]);
                }
            }
            assert(flags_hold(t, cols, all, had, at.row)) by {
                assert forall|i: int| #![trigger all[i]] 0 <= i < all.len() && had[i] implies !(
                key_value(t, cols, all[i], at.row) is List) by {
                    if i < of.len() {
                        assert(all[i] == of[i] && had[i] == flags[i]);
                    }
                }
            }
        }
    }
    assert forall|t: Told| l.aggs is None && #[trigger] keys_static(t, cols, all, had) implies ways(
        by + more,
    ) == all_ways(cols, all, had) by {
        assert(keys_static(t, cols, of, flags));
        assert(ways(by) == all_ways(cols, of, flags));
        assert(key_static(t, cols, k, v.one));
        assert(v.ty == type_of(cols, k.by)) by {
            reveal(key_static);
            reveal(gives_expr);
        }
        assert(add.len() == if v.ty is Ip && v.one {
            2nat
        } else {
            1nat
        }) by {
            reveal(key_terms);
        }
        assert(ways(more) =~= key_ways(cols, k, v.one));
        assert(ways(by + more) =~= ways(by) + ways(more));
    }
}

// What the `map` makes of a row ---------------------------------------------------------
/// The columns of the keys on a row, under their names.
pub(super) open spec fn sort_columns(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
) -> Record {
    Seq::new(names.len(), |k: int| (names[k], marks(t, cols, of, flags, row)[k]))
}

/// A row with them.
pub(super) open spec fn sort_made(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
) -> spec_fn(Record) -> Record {
    |row: Record| over(row, sort_columns(names, t, cols, of, flags, row))
}

/// A column of a `SORT` in a row changes nothing of the row without them.
proof fn lemma_with_unsorted(row: Record, name: Text, v: Value)
    requires
        sort_column(name),
    ensures
        unsorted(with(row, name, v)) == unsorted(row),
    decreases row.len(),
{
    reveal(Seq::filter);
    let f = |c: (Text, Value)| !sort_column(c.0);
    let all = with(row, name, v);
    if row.len() == 0 {
        assert(all.drop_last() =~= Seq::empty());
        assert(all.drop_last().filter(f) =~= Seq::empty());
        assert(all.filter(f) =~= Seq::empty());
    } else {
        let rest = row.drop_last();
        lemma_texts(row.last().0, name);
        match texts(row.last().0, name) {
            Order::Before => {
                assert(all.drop_last() =~= row);
            },
            Order::Tied => {
                assert(all.drop_last() =~= rest);
            },
            Order::After => {
                assert(all.drop_last() =~= with(rest, name, v));
                assert(all.last() == row.last());
                lemma_with_unsorted(rest, name, v);
            },
        }
    }
}

/// What a row with columns of a `SORT` has under each name.
proof fn lemma_over_sort(row: Record, set: Record)
    requires
        forall|k: int| 0 <= k < set.len() ==> sort_column((#[trigger] set[k]).0),
        forall|i: int, k: int|
            0 <= i < k < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[k]).0,
    ensures
        unsorted(over(row, set)) == unsorted(row),
        forall|s: Text|
            !sort_column(s) ==> #[trigger] value_at(over(row, set), s) == value_at(row, s),
        forall|k: int|
            0 <= k < set.len() ==> value_at(over(row, set), (#[trigger] set[k]).0) == set[k].1,
    decreases set.len(),
{
    if set.len() > 0 {
        let rest = set.drop_last();
        let last = set.last();
        assert(set[set.len() - 1] == last);
        assert forall|k: int| 0 <= k < rest.len() implies sort_column((#[trigger] rest[k]).0) by {
            assert(rest[k] == set[k]);
        }
        assert forall|i: int, k: int| 0 <= i < k < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[k]).0 by {
            assert(rest[i] == set[i] && rest[k] == set[k]);
        }
        lemma_over_sort(row, rest);
        let had = over(row, rest);
        lemma_with_unsorted(had, last.0, last.1);
        assert forall|s: Text| !sort_column(s) implies #[trigger] value_at(over(row, set), s)
            == value_at(row, s) by {
            lemma_with(had, last.0, last.1, s);
        }
        assert forall|k: int| 0 <= k < set.len() implies value_at(
            over(row, set),
            (#[trigger] set[k]).0,
        ) == set[k].1 by {
            lemma_with(had, last.0, last.1, set[k].0);
            if k < rest.len() {
                assert(rest[k] == set[k]);
            }
        }
    }
}

/// Whether the names are ones a `SORT` writes, no two one.
pub(super) open spec fn sort_names(names: Seq<Text>) -> bool {
    &&& forall|k: int| 0 <= k < names.len() ==> sort_column(#[trigger] names[k])
    &&& forall|i: int, k: int|
        0 <= i < k < names.len() ==> #[trigger] names[i] != #[trigger] names[k]
}

/// Whether the key's flags hold on each row that is good and the columns are as many.
pub(super) open spec fn flags_good(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
) -> bool {
    sort_good(t, cols, of)(row) ==> flags_hold(t, cols, of, flags, row) && marks(
        t,
        cols,
        of,
        flags,
        row,
    ).len() == names.len()
}

/// A row with the columns is as the frame asks.
#[verifier::spinoff_prover]
proof fn lemma_row_keyed(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
)
    requires
        apart(cols),
        sort_names(names),
        flags.len() == of.len(),
        keys_static(t, cols, of, flags),
        sort_good(t, cols, of)(row),
        flags_good(names, t, cols, of, flags, row),
    ensures
        row_keyed(t, cols, sort_good(t, cols, of), sort_made(names, t, cols, of, flags), row),
        flat_row(sort_made(names, t, cols, of, flags)(row)),
        forall|k: int|
            0 <= k < names.len() ==> value_at(
                sort_made(names, t, cols, of, flags)(row),
                #[trigger] names[k],
            ) == marks(t, cols, of, flags, row)[k],
{
    hide(keys_static);
    hide(keys_row_ok);
    hide(marks);
    let set = sort_columns(names, t, cols, of, flags, row);
    let out = over(row, set);
    lemma_marks_flat(t, cols, of, flags, row);
    assert forall|k: int| 0 <= k < set.len() implies sort_column((#[trigger] set[k]).0) && flat(
        set[k].1,
    ) by {
        assert(sort_column(names[k]));
        assert(single(marks(t, cols, of, flags, row)[k]));
    }
    assert forall|i: int, k: int| 0 <= i < k < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[k]).0 by {
        assert(names[i] != names[k]);
    }
    lemma_over_sort(row, set);
    lemma_over_flat(row, set);
    assert forall|k: int| 0 <= k < names.len() implies value_at(out, #[trigger] names[k]) == marks(
        t,
        cols,
        of,
        flags,
        row,
    )[k] by {
        assert(set[k].0 == names[k]);
    }
    assert(unmarked(out)) by {
        assert forall|c: Text| "$lookup."@.is_prefix_of(c) implies #[trigger] value_at(
            out,
            c,
        ) is Missing by {
            lemma_mark_begins(c);
            reveal_strlit("$sort.");
            assert(!sort_column(c)) by {
                if sort_column(c) {
                    assert(c.subrange(0, "$sort."@.len() as int) == "$sort."@);
                    assert(c[1] == "$sort."@[1]);
                }
            }
        }
    }
    assert(no_other(cols, out)) by {
        assert forall|name: Text|
            !super::columns_proof::known_to(cols, name) || stored(cols, name) != doubled(
                name,
            ) implies value_at(out, #[trigger] doubled(name)) is Missing by {
            lemma_sort_own(doubled(name));
            assert(value_at(row, doubled(name)) is Missing);
        }
    }
    assert(singles_hold(asked(t, cols, out))) by {
        assert forall|name: Text| said_single(cols, name) implies !(#[trigger] super::meaning::read(
            asked(t, cols, out),
            name,
        ) is List) by {
            lemma_stored_kinds(cols, name);
            lemma_flat_reads(out, stored(cols, name));
            lemma_flat_reads(row, stored(cols, name));
            assert(!(super::meaning::read(asked(t, cols, row), name) is List));
        }
    }
}

/// Two rows with the columns compare by them as the keys do.
#[verifier::spinoff_prover]
proof fn lemma_pair_keyed(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    by: Turns,
    a: Record,
    b: Record,
)
    requires
        apart(cols),
        sort_names(names),
        flags.len() == of.len(),
        by.len() == names.len(),
        forall|k: int| 0 <= k < by.len() ==> (#[trigger] by[k]).0 == names[k],
        ways(by) == all_ways(cols, of, flags),
        keys_static(t, cols, of, flags),
        sort_good(t, cols, of)(a),
        sort_good(t, cols, of)(b),
        flags_good(names, t, cols, of, flags, a),
        flags_good(names, t, cols, of, flags, b),
    ensures
        turns_as(
            t,
            cols,
            of,
            by,
            sort_made(names, t, cols, of, flags)(a),
            sort_made(names, t, cols, of, flags)(b),
        ),
{
    hide(rows_order);
    hide(stands);
    hide(marks);
    hide(keys_static);
    hide(keys_row_ok);
    let made = sort_made(names, t, cols, of, flags);
    lemma_row_keyed(names, t, cols, of, flags, a);
    lemma_row_keyed(names, t, cols, of, flags, b);
    lemma_turn_marks(names, t, cols, of, flags, by, a);
    lemma_turn_marks(names, t, cols, of, flags, by, b);
    lemma_marks_order(t, cols, of, flags, a, b);
    assert(all_ways(cols, of, flags).len() == by.len());
}

/// What a node reads of the keys of a row with the columns.
proof fn lemma_turn_marks(
    names: Seq<Text>,
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    by: Turns,
    row: Record,
)
    requires
        by.len() == names.len(),
        flags.len() == of.len(),
        forall|k: int| 0 <= k < by.len() ==> (#[trigger] by[k]).0 == names[k],
        keys_static(t, cols, of, flags),
        sort_good(t, cols, of)(row),
        flags_good(names, t, cols, of, flags, row),
        flat_row(sort_made(names, t, cols, of, flags)(row)),
        forall|k: int|
            0 <= k < names.len() ==> value_at(
                sort_made(names, t, cols, of, flags)(row),
                #[trigger] names[k],
            ) == marks(t, cols, of, flags, row)[k],
    ensures
        turn_values(by)(sort_made(names, t, cols, of, flags)(row)) == marks(
            t,
            cols,
            of,
            flags,
            row,
        ),
{
    hide(marks);
    hide(keys_static);
    hide(keys_row_ok);
    let out = sort_made(names, t, cols, of, flags)(row);
    let all = marks(t, cols, of, flags, row);
    lemma_marks_flat(t, cols, of, flags, row);
    let read = turn_values(by)(out);
    assert forall|k: int| 0 <= k < read.len() implies read[k] == all[k] by {
        assert(by[k].0 == names[k]);
        lemma_flat_reads(out, names[k]);
        assert(value_at(out, names[k]) == all[k]);
        assert(single(all[k]));
    }
    assert(read =~= all);
}

// The plan ------------------------------------------------------------------------------
/// A world that has more plans has these.
pub(super) proof fn lemma_read_more(h: How, more: How, w: World)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        is_read(more, w),
    ensures
        is_read(h, w),
{
    super::staged::lemma_read_less(h, more, w);
}

/// What is said of the rows of a plan is said where the session has more plans.
proof fn lemma_rows_more(j: Json, h: How, more: How, cols: Columns, of: Seq<SortKey>)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        tidy(j, h, cols),
        covers_sort(j, h, cols, of),
    ensures
        tidy(j, more, cols),
        covers_sort(j, more, cols, of),
{
    hide(tidy_row);
    hide(keys_row_ok);
    hide(keys_row_given);
    hide(proved);
    reveal(tidy);
    reveal(covers_sort);
    assert forall|w: World| is_read(more, w) implies #[trigger] is_read(h, w) by {
        lemma_read_more(h, more, w);
    }
}

/// Each row that the input gives is one the `SORT` is proved for.
proof fn lemma_sort_rows(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    of: Seq<SortKey>,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(j, h, cols, series, may),
        tidy(j, h, cols),
        covers_sort(j, h, cols, of),
        forall|i: int| 0 <= i < of.len() ==> proved((#[trigger] of[i]).by),
    ensures
        rows_good(j, h, sort_good(h.t, cols, of)),
{
    hide(tidy_row);
    hide(keys_row_ok);
    hide(keys_row_given);
    hide(proved);
    hide(singles_hold);
    reveal(gives);
    reveal(tidy);
    reveal(covers_sort);
    reveal(rows_good);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies (table(w, p, at) matches Ok(rows) ==> forall|
        i: int,
    |
        0 <= i < rows.len() ==> sort_good(h.t, cols, of)((#[trigger] rows[i]).row)) by {
        assert(gives_so(p, h, w, at, cols, series, may));
        if let Ok(rows) = table(w, p, at) {
            assert forall|i: int| 0 <= i < rows.len() implies sort_good(h.t, cols, of)(
                (#[trigger] rows[i]).row,
            ) by {
                assert(tidy_row(cols, rows[i].row));
                assert(keys_row_given(h.t, cols, of, rows[i].row));
                lemma_keys_given(h.t, cols, of, rows[i].row);
            }
        }
    }
}

/// The names of the columns of a `map`.
pub(super) open spec fn set_names(set: Seq<(String, Term)>) -> Seq<Text> {
    set.map_values(|s: (String, Term)| s.0@)
}

/// The `map` of the keys makes each row so.
#[verifier::spinoff_prover]
proof fn lemma_sort_remakes(
    l: Lower<'_>,
    input: Json,
    node: Json,
    set: Seq<(String, Term)>,
    h: How,
    of: Seq<SortKey>,
    flags: Seq<bool>,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        terms_give(l, set, of, flags),
        keys_static(h.t, cols_of(l.env), of, flags),
        rows_good(input, h, sort_good(h.t, cols_of(l.env), of)),
    ensures
        remakes(input, node, h, sort_made(set_names(set), h.t, cols_of(l.env), of, flags)),
{
    hide(marks);
    hide(keys_static);
    hide(keys_row_ok);
    hide(tidy_row);
    hide(singles_hold);
    let cols = cols_of(l.env);
    let names = set_names(set);
    let made = sort_made(names, h.t, cols, of, flags);
    let good = sort_good(h.t, cols, of);
    let values = |row: Record| marks(h.t, cols, of, flags, row);
    reveal(remakes);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] is_remade(p, w, at, input, made) by {
        lemma_map_names(input, each_pair(set), node, p);
        let q = *p->Map_input;
        let all = p->Map_set;
        let pairs = each_pair(set)->List_0;
        assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 == set[k].0@
            && says_term(set[k].1.formal(), all[k].1) by {
            assert(pairs[k] is List);
        }
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < all.len() implies #[trigger] term_gives(
            w,
            all[k].1,
            here,
            values(here.row)[k],
        ) by {
            reveal(terms_give);
            assert(terms_here(l, set, of, flags, h.t, w, here));
            assert(fits(l, asked(h.t, cols, here.row), w, here));
            assert(worth(w, set[k].1, here, marks(h.t, cols, of, flags, here.row)[k]));
            assert(says_term(set[k].1.formal(), all[k].1));
        }
        reveal(rows_good);
        lemma_map_on(w, p, at, values, good);
        let there = at.part(0);
        match table(w, q, there) {
            Err(_) => {},
            Ok(rows) => {
                let f = |t: Tuple|
                    Tuple { row: set_on(t.row, all, p->Map_keep, p->Map_drop, values(t.row)), ..t };
                assert forall|t: Tuple| #[trigger] f(t) == remade_tuple(made)(t) by {
                    lemma_stays(t.row, p->Map_keep, p->Map_drop);
                    assert(Seq::new(all.len(), |k: int| (all[k].0, values(t.row)[k]))
                        =~= sort_columns(names, h.t, cols, of, flags, t.row));
                }
                assert(rows.map_values(f) =~= rows.map_values(remade_tuple(made)));
            },
        }
    }
}

/// Where a row is good, the flags of the keys hold on it, and there is a column for each
/// mark, once a world reads it.
proof fn lemma_flags_good(
    l: Lower<'_>,
    set: Seq<(String, Term)>,
    h: How,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    w: World,
    at: Scope,
    row: Record,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        is_read(h, w),
        terms_give(l, set, of, flags),
        keys_static(h.t, cols_of(l.env), of, flags),
    ensures
        flags_good(set_names(set), h.t, cols_of(l.env), of, flags, row),
{
    hide(marks);
    hide(keys_static);
    hide(keys_row_ok);
    hide(tidy_row);
    hide(flags_hold);
    hide(singles_hold);
    let cols = cols_of(l.env);
    if sort_good(h.t, cols, of)(row) {
        let here = Scope { row, ..at };
        reveal(terms_give);
        assert(terms_here(l, set, of, flags, h.t, w, here));
        assert(fits(l, asked(h.t, cols, row), w, here));
    }
}

/// `SORT`: the plan with the columns of the keys, in any order that these allow, is the
/// rows of its input in an order that the `SORT` allows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_sort_made(
    l: Lower<'_>,
    input: Json,
    node: Json,
    set: Seq<(String, Term)>,
    old: Turns,
    by: Turns,
    carried: Seq<String>,
    h: How,
    more: How,
    series: bool,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        flags.len() == of.len(),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        terms_give(l, set, of, flags),
        ways_stand(l, by, of, flags),
        names_stand(set, by, carried),
        gives(input, h, cols_of(l.env), series, turned(old, may)),
        tidy(input, h, cols_of(l.env)),
        keys_static(h.t, cols_of(l.env), of, flags),
        covers_sort(input, h, cols_of(l.env), of),
    ensures
        gives(node, more, cols_of(l.env), series, turned(by, then(may, sort_step(h.t, of)))),
        tidy(node, more, cols_of(l.env)),
{
    hide(marks);
    hide(keys_static);
    hide(keys_row_ok);
    hide(tidy_row);
    hide(flags_hold);
    hide(singles_hold);
    hide(turns_as);
    hide(is_read);
    let cols = cols_of(l.env);
    let names = set_names(set);
    let good = sort_good(h.t, cols, of);
    let made = sort_made(names, h.t, cols, of, flags);
    lemma_gives_more(input, h, more, cols, series, turned(old, may));
    lemma_rows_more(input, h, more, cols, of);
    assert forall|i: int| 0 <= i < of.len() implies proved((#[trigger] of[i]).by) by {
        reveal(keys_static);
        assert(key_static(h.t, cols, of[i], flags[i]));
    }
    lemma_sort_rows(input, more, cols, series, of, turned(old, may));
    lemma_sort_remakes(l, input, node, set, more, of, flags);
    assert(ways(by) == all_ways(cols, of, flags)) by {
        reveal(ways_stand);
    }
    assert(apart(cols)) by {
        reveal(tidy);
    }
    assert forall|i: int, k: int| 0 <= i < k < names.len() implies #[trigger] names[i]
        != #[trigger] names[k] by {
        assert(set[i].0@ != set[k].0@);
    }
    assert(sort_names(names));
    if exists|w: World| is_read(more, w) {
        let w = choose|w: World| is_read(more, w);
        let at = arbitrary::<Scope>();
        assert forall|row: Record| #[trigger] row_keyed(h.t, cols, good, made, row) by {
            if good(row) {
                lemma_flags_good(l, set, more, of, flags, w, at, row);
                lemma_row_keyed(names, h.t, cols, of, flags, row);
            }
        }
        assert forall|a: Record, b: Record| #[trigger]
            pair_keyed(h.t, cols, of, by, good, made, a, b) by {
            if good(a) && good(b) {
                lemma_flags_good(l, set, more, of, flags, w, at, a);
                lemma_flags_good(l, set, more, of, flags, w, at, b);
                assert forall|k: int| 0 <= k < by.len() implies (#[trigger] by[k]).0
                    == names[k] by {}
                lemma_pair_keyed(names, h.t, cols, of, flags, by, a, b);
            }
        }
        lemma_gives_sorted(input, node, good, made, more, cols, series, old, by, of, may);
    } else {
        // No world reads it: nothing is claimed.
        reveal(gives);
        reveal(tidy);
    }
}

} // verus!
