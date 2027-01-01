//! `top` and `rare` with a limit and a `by`: the first values of each group of `by`.
//!
//! The groups run in the order of the texts of `by`, of their counts and of the texts of the
//! fields, and a `keep` leaves the first so many of each `by`.
//!
//! What is proved: going through the groups in that order and keeping one where fewer than the
//! limit before it have its `by` ([`kept_of`]) leaves what the meaning's `ranks` asks for
//! ([`lemma_each_ranks`]), and [`cut_each`] does that ([`lemma_each_flow`]).
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, lacks};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_one_twice, lemma_reads_itself};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::firsts::{counts, first_each, keeps, lemma_first_each_told, lemma_reordered, whole_key};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, cols_of, flow_in, flows, is_row, keys_known, may_run, names, names_field, order_known,
    ways,
};
use super::headed::limited;
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::at;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Ranked, cells_of, grouped, has_keys, honest, is_number, members, names_of, only_has,
    ranked_names, ranking, ranks, with_same,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, column_of, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::pins::{field_json, lemma_field_json};
use super::ranked::Asks;
#[cfg(verus_keep_ghost)]
use super::ranked_flow::{lemma_picks, picked_of};
#[cfg(verus_keep_ghost)]
use super::ranked_said::{
    counts_all, is_counted, keys_of as text_keys, lemma_ranked_rows, picks, plainly, rank_values,
    rank_ways,
};
#[cfg(verus_keep_ghost)]
use super::ranked_share::lemma_let_go;
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::lemma_opened;
use super::table::{Running, Table, own, read_column};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, reads, runs_by};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Term};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::told::arranged::arranged;
#[cfg(verus_keep_ghost)]
use crate::told::deduped::{at_places, is_early, lemma_kept_alike};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::MissingKey as Lacking;

verus! {

// ---- The first of each, by their numbers
/// How many of the first `m` are this one.
pub open spec fn had_of(gs: Seq<Seq<Text>>, g: Seq<Text>, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else if gs[m - 1] == g {
        had_of(gs, g, m - 1) + 1
    } else {
        had_of(gs, g, m - 1)
    }
}

/// Whether fewer than `n` before this one are the same.
pub open spec fn stays(gs: Seq<Seq<Text>>, n: nat, i: int) -> bool {
    had_of(gs, gs[i], i) < n
}

/// The numbers of those that stay, of the first `m`.
pub open spec fn kept_of(gs: Seq<Seq<Text>>, n: nat, m: int) -> Seq<int>
    decreases m,
{
    if m <= 0 {
        Seq::empty()
    } else if stays(gs, n, m - 1) {
        kept_of(gs, n, m - 1).push(m - 1)
    } else {
        kept_of(gs, n, m - 1)
    }
}

/// They go up, and are those that stay.
pub(in crate::spl) proof fn lemma_kept_of(gs: Seq<Seq<Text>>, n: nat, m: int)
    requires
        0 <= m,
    ensures
        forall|k: int|
            0 <= k < kept_of(gs, n, m).len() ==> 0 <= #[trigger] kept_of(gs, n, m)[k] < m && stays(
                gs,
                n,
                kept_of(gs, n, m)[k],
            ),
        forall|k: int, l: int|
            0 <= k < l < kept_of(gs, n, m).len() ==> #[trigger] kept_of(gs, n, m)[k]
                < #[trigger] kept_of(gs, n, m)[l],
        forall|i: int| 0 <= i < m && #[trigger] stays(gs, n, i) ==> kept_of(gs, n, m).contains(i),
    decreases m,
{
    if m > 0 {
        lemma_kept_of(gs, n, m - 1);
        let (less, more) = (kept_of(gs, n, m - 1), kept_of(gs, n, m));
        assert forall|i: int| 0 <= i < m && #[trigger] stays(gs, n, i) implies more.contains(i) by {
            if i == m - 1 {
                assert(more[more.len() - 1] == i);
            } else {
                assert(less.contains(i));
                let k = choose|k: int| 0 <= k < less.len() && less[k] == i;
                assert(more[k] == i);
            }
        }
    }
}

/// Of each there are as many as there were, and `n` at most.
proof fn lemma_kept_many(gs: Seq<Seq<Text>>, n: nat, g: Seq<Text>, m: int)
    requires
        0 <= m,
    ensures
        kept_of(gs, n, m).filter(|i: int| gs[i] == g).len() == if had_of(gs, g, m) < n {
            had_of(gs, g, m)
        } else {
            n
        },
    decreases m,
{
    reveal(Seq::filter);
    if m > 0 {
        lemma_kept_many(gs, n, g, m - 1);
        let (less, more) = (kept_of(gs, n, m - 1), kept_of(gs, n, m));
        if stays(gs, n, m - 1) {
            assert(more.drop_last() =~= less);
            assert(more.last() == m - 1);
        }
    }
}

/// More have no fewer.
proof fn lemma_had_grows(gs: Seq<Seq<Text>>, g: Seq<Text>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        had_of(gs, g, a) <= had_of(gs, g, b),
    decreases b,
{
    if a < b {
        lemma_had_grows(gs, g, a, b - 1);
    }
}

// ---- What the command gives
/// What is asked, without the limit.
pub open spec fn unlimited(of: Ranked) -> Ranked {
    Ranked { most: 0, ..of }
}

/// The groups of `by`.
pub open spec fn by_of(all: Seq<Seq<Text>>, n: int) -> Seq<Seq<Text>> {
    all.map_values(|k: Seq<Text>| k.take(n))
}

/// The first of each `by` of all the groups are those that `top` or `rare` gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_ranks(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    of: Ranked,
    rare: bool,
    all: Seq<Seq<Text>>,
)
    requires
        of.most > 0,
        ranks(rows, cells, unlimited(of), rare, all),
    ensures
        ranks(
            rows,
            cells,
            of,
            rare,
            kept_of(by_of(all, of.by.len() as int), of.most, all.len() as int).map_values(
                |i: int| all[i],
            ),
        ),
{
    hide(members);
    hide(super::meaning::stages::statistics::groups_order);
    hide(super::meaning::stages::statistics::rank_order);
    let n = of.by.len() as int;
    let gs = by_of(all, n);
    let len = all.len() as int;
    let kept = kept_of(gs, of.most, len);
    let of_it = |i: int| all[i];
    let ks = kept.map_values(of_it);
    lemma_kept_of(gs, of.most, len);
    assert forall|k: Seq<Text>| #[trigger]
        with_same(ks, n, k).len() == if had_of(gs, k.take(n), len) < of.most {
            had_of(gs, k.take(n), len)
        } else {
            of.most
        } by {
        let g = k.take(n);
        let same = |other: Seq<Text>| other.take(n) == k.take(n);
        seqs::lemma_filter_map(kept, of_it, same);
        let (a, b) = (|i: int| same(of_it(i)), |i: int| gs[i] == g);
        assert forall|j: int| 0 <= j < kept.len() implies a(#[trigger] kept[j]) == b(kept[j]) by {
            assert(gs[kept[j]] == all[kept[j]].take(n));
        }
        lemma_kept_alike(kept, a, b);
        lemma_kept_many(gs, of.most, g, len);
        assert(with_same(ks, n, k) == kept.filter(a).map_values(of_it));
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies ks[i] != ks[j] by {
        assert(kept[i] < kept[j]);
        assert(all[kept[i]] != all[kept[j]]);
    }
    let live = |k: Seq<Text>|
        k.len() == n + of.fields.len() && members(rows, cells, k, false).len() > 0;
    let ranked = |k: Seq<Text>| (members(rows, cells, k, false).len(), k.skip(n));
    assert forall|i: int| 0 <= i < ks.len() implies live(#[trigger] ks[i]) by {
        assert(ks[i] == all[kept[i]]);
    }
    let order = |a: Seq<Text>, b: Seq<Text>|
        opentide_semantics::value::then(
            super::meaning::stages::statistics::groups_order(a.take(n), b.take(n), false),
            super::meaning::stages::statistics::rank_order(ranked(a), ranked(b), rare),
        ) is Before;
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies order(
        #[trigger] all[i],
        #[trigger] all[j],
    ) by {}
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies order(
        #[trigger] ks[i],
        #[trigger] ks[j],
    ) by {
        assert(kept[i] < kept[j]);
        assert(ks[i] == all[kept[i]] && ks[j] == all[kept[j]]);
    }
    assert forall|k: Seq<Text>| live(k) && !(#[trigger] ks.contains(k)) implies {
        &&& of.most > 0 && with_same(ks, n, k).len() == of.most
        &&& forall|i: int|
            0 <= i < ks.len() && (#[trigger] ks[i]).take(n) == k.take(n)
                ==> super::meaning::stages::statistics::rank_order(
                ranked(ks[i]),
                ranked(k),
                rare,
            ) is Before
    } by {
        assert(all.contains(k));
        let j = choose|j: int| 0 <= j < all.len() && all[j] == k;
        let g = k.take(n);
        assert(gs[j] == g);
        if stays(gs, of.most, j) {
            assert(kept.contains(j));
            let i = choose|i: int| 0 <= i < kept.len() && kept[i] == j;
            assert(ks[i] == k);
            assert(false);
        }
        lemma_had_grows(gs, g, j, len);
        assert forall|i: int|
            0 <= i < ks.len() && (#[trigger] ks[i]).take(n) == k.take(
                n,
            ) implies super::meaning::stages::statistics::rank_order(
            ranked(ks[i]),
            ranked(k),
            rare,
        ) is Before by {
            let x = kept[i];
            assert(ks[i] == all[x] && gs[x] == g);
            assert(stays(gs, of.most, x));
            if x > j {
                lemma_had_grows(gs, g, j + 1, x);
                assert(false);
            }
            assert(x != j);
            assert(order(all[x], all[j]));
            lemma_same_tied(g);
        }
    }
}

/// A group is tied with itself.
proof fn lemma_same_tied(g: Seq<Text>)
    ensures
        super::meaning::stages::statistics::groups_order(g, g, false) is Tied,
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_same_tied(g.drop_last());
        lemma_text_tied(g.last());
    }
}

/// A text is tied with itself.
proof fn lemma_text_tied(t: Text)
    ensures
        opentide_semantics::value::texts(t, t) is Tied,
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_text_tied(t.skip(1));
    }
}

// ---- The rows that stay
/// What a row has for `by`.
pub open spec fn by_values(cols: Layout, of: Ranked, row: Record) -> Seq<Value> {
    of.by.map_values(|name: Text| at(row, place_of(cols, name)))
}

/// The key of a row is its group of `by`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_by_key(cols: Layout, of: Ranked, row: Record, k: Seq<Text>)
    requires
        is_counted(cols, of, row),
        k.len() == of.by.len() + of.fields.len(),
        has_keys(cols, of.by + of.fields, k, row),
    ensures
        whole_key(by_values(cols, of, row)) == Some(text_keys(k.take(of.by.len() as int))),
{
    hide(at);
    hide(place_of);
    let (by, all) = (of.by + of.fields, by_values(cols, of, row));
    let ones = crate::told::windowed::ones(all);
    assert forall|i: int| 0 <= i < of.by.len() implies all[i] == Value::Str(k[i])
        && #[trigger] ones[i] == Value::Str(k[i]) by {
        assert(by[i] == of.by[i]);
        assert(at(row, place_of(cols, by[i])) is Str);
        assert(super::meaning::terms::text_of(at(row, place_of(cols, by[i]))) == Some(k[i]));
        assert(one(Value::Str(k[i])) == Value::Str(k[i]));
    }
    assert(!lacks(ones));
    assert(as_keys(ones) =~= text_keys(k.take(of.by.len() as int)));
}

/// Keys of texts that are one are of one.
proof fn lemma_text_keys(a: Seq<Text>, b: Seq<Text>)
    ensures
        text_keys(a) == text_keys(b) <==> a == b,
{
    if text_keys(a) == text_keys(b) {
        assert(a.len() == text_keys(a).len() && b.len() == text_keys(b).len());
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(text_keys(a)[i] == Key::Str(a[i]) && text_keys(b)[i] == Key::Str(b[i]));
        }
        assert(a =~= b);
    }
}

/// How many rows before one have its key is how many have its group.
proof fn lemma_had_rows(
    run: Seq<Record>,
    gs: Seq<Seq<Text>>,
    g: Seq<Text>,
    test: spec_fn(Record) -> bool,
    m: int,
)
    requires
        0 <= m <= run.len() == gs.len(),
        forall|i: int| 0 <= i < run.len() ==> test(#[trigger] run[i]) == (gs[i] == g),
    ensures
        run.take(m).filter(test).len() == had_of(gs, g, m),
    decreases m,
{
    reveal(Seq::filter);
    if m > 0 {
        lemma_had_rows(run, gs, g, test, m - 1);
        assert(run.take(m).drop_last() =~= run.take(m - 1));
        assert(run.take(m).last() == run[m - 1]);
    }
}

/// The numbers at which a test holds are those that stay, where it says so.
proof fn lemma_numbers_kept(gs: Seq<Seq<Text>>, n: nat, test: spec_fn(int) -> bool, m: int)
    requires
        0 <= m,
        forall|i: int| 0 <= i < m ==> #[trigger] test(i) == stays(gs, n, i),
    ensures
        Seq::new(m as nat, |i: int| i).filter(test) == kept_of(gs, n, m),
    decreases m,
{
    reveal(Seq::filter);
    let all = Seq::new(m as nat, |i: int| i);
    if m > 0 {
        lemma_numbers_kept(gs, n, test, m - 1);
        assert(all.drop_last() =~= Seq::new((m - 1) as nat, |i: int| i));
        assert(all.last() == m - 1);
        assert(test(m - 1) == stays(gs, n, m - 1));
    } else {
        assert(all.filter(test) =~= Seq::<int>::empty());
    }
}

/// The rows that a `keep` of each `by` leaves are those whose numbers stay.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_rows_kept(
    run: Seq<Record>,
    values: spec_fn(Record) -> Seq<Value>,
    gs: Seq<Seq<Text>>,
    n: nat,
)
    requires
        run.len() == gs.len(),
        forall|i: int|
            0 <= i < run.len() ==> whole_key(values(#[trigger] run[i])) == Some(text_keys(gs[i])),
    ensures
        first_each(run, values, n) == kept_of(gs, n, run.len() as int).map_values(|i: int| run[i]),
{
    hide(whole_key);
    hide(text_keys);
    let len = run.len() as int;
    let key = |r: Record| whole_key(values(r));
    let test = |i: int| is_early(run, key, n, i);
    assert forall|i: int| 0 <= i < len implies #[trigger] test(i) == stays(gs, n, i) by {
        let same = |r: Record| key(r) == key(run[i]);
        assert forall|j: int| 0 <= j < run.len() implies same(#[trigger] run[j]) == (gs[j]
            == gs[i]) by {
            lemma_text_keys(gs[j], gs[i]);
        }
        lemma_had_rows(run, gs, gs[i], same, i);
    }
    lemma_numbers_kept(gs, n, test, len);
    let numbers = Seq::new(run.len(), |i: int| i);
    let pair = |i: int| (i, run[i]);
    let pairs = Seq::new(run.len(), |i: int| (i, run[i]));
    let of_pair = |p: (int, Record)| test(p.0);
    assert(numbers.map_values(pair) =~= pairs);
    seqs::lemma_filter_map(numbers, pair, of_pair);
    lemma_kept_alike(numbers, |i: int| of_pair(pair(i)), test);
    let kept = kept_of(gs, n, len);
    assert(pairs.filter(of_pair) == kept.map_values(pair));
    assert(at_places(run, test) =~= kept.map_values(|i: int| run[i]));
}

/// A table of groups of which the first of each `by` stay is what `top` or `rare` gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_ranking(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    text: Text,
    mid: Flow,
    run: Seq<Record>,
    found: Seq<int>,
    after: Flow,
)
    requires
        grouped(
            s,
            before.cols,
            before.rows,
            cells_of(s, before.cols, of.by + of.fields),
            of.by + of.fields,
            seq![counts_all(of, text)],
            plainly(),
            mid,
        ),
        of.has_count && !of.has_percent,
        of.most > 0 && of.by.len() > 0,
        after.cols == mid.cols,
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
        picks(mid.cols, unlimited(of), rare, mid.rows, found, run),
        after.rows == first_each(run, |row: Record| by_values(mid.cols, of, row), of.most),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(members);
    hide(picks);
    hide(has_keys);
    hide(only_has);
    hide(ranks);
    hide(grouped);
    hide(is_counted);
    hide(super::meaning::stages::statistics::groups_layout);
    hide(super::meaning::stages::statistics::asks_honest);
    hide(super::meaning::stages::statistics::gives);
    hide(honest);
    hide(first_each);
    hide(whole_key);
    hide(by_values);
    hide(cells_of);
    hide(known_of);
    hide(place_of);
    hide(at);
    let by = of.by + of.fields;
    let n = of.by.len() as int;
    let asks = seq![counts_all(of, text)];
    let cells = cells_of(s, before.cols, by);
    let cols = mid.cols;
    assert(asks[0] == counts_all(of, text));
    assert(names_of(asks) =~= seq![of.count]);
    assert(ranked_names(of) =~= seq![of.count]);
    let had = lemma_opened(s, before.cols, before.rows, cells, by, asks, mid);
    assert forall|i: int| 0 <= i < mid.rows.len() implies is_counted(
        cols,
        unlimited(of),
        #[trigger] mid.rows[i],
    ) && has_keys(cols, by, had[i], mid.rows[i]) && is_number(
        at(mid.rows[i], place_of(cols, of.count)),
        (members(before.rows, cells, had[i], false).len() as int, 1),
    ) by {
        assert(is_counted(cols, of, mid.rows[i]));
        assert(is_counted(cols, unlimited(of), mid.rows[i])) by {
            reveal(is_counted);
        }
        lemma_gives_rows(
            s,
            before.cols,
            members(before.rows, cells, had[i], false),
            asks[0],
            at(mid.rows[i], place_of(cols, asks[0].name)),
        );
    }
    let all = lemma_ranked_rows(
        before.rows,
        cells,
        cols,
        unlimited(of),
        rare,
        had,
        mid.rows,
        found,
        run,
    );
    assert(run.len() == mid.rows.len()) by {
        reveal(picks);
    }
    let gs = by_of(all, n);
    let values = |row: Record| by_values(cols, of, row);
    assert forall|i: int| 0 <= i < run.len() implies whole_key(values(#[trigger] run[i])) == Some(
        text_keys(gs[i]),
    ) by {
        assert(all[i] == had[found[i]]);
        assert(had.contains(all[i]));
        assert(all[i].len() == by.len());
        lemma_by_key(cols, of, run[i], all[i]);
    }
    lemma_rows_kept(run, values, gs, of.most);
    let kept = kept_of(gs, of.most, run.len() as int);
    lemma_kept_of(gs, of.most, run.len() as int);
    lemma_each_ranks(before.rows, cells, of, rare, all);
    let ks = kept.map_values(|i: int| all[i]);
    let some = Seq::new(kept.len(), |i: int| found[kept[i]]);
    assert forall|i: int| 0 <= i < ks.len() implies {
        let (k, row) = (#[trigger] ks[i], after.rows[i]);
        &&& 0 <= some[i] < mid.rows.len() && row == mid.rows[some[i]]
        &&& only_has(cols, row, by + ranked_names(of))
        &&& has_keys(cols, by, k, row)
        &&& is_number(
            at(row, place_of(cols, of.count)),
            (members(before.rows, cells, k, false).len() as int, 1),
        )
    } by {
        let x = kept[i];
        assert(all[x] == had[found[x]]);
        assert(after.rows[i] == run[x]);
    }
    assert forall|i: int| 0 <= i < after.rows.len() implies 0 <= some[i] < mid.rows.len()
        && #[trigger] after.rows[i] == mid.rows[some[i]] by {
        assert(ks[i] == ks[i]);
    }
    lemma_fewer_known(before.cols, by, of.count, asks, mid, after, some);
}

/// A count of rows is how many there are.
#[verifier::spinoff_prover]
proof fn lemma_gives_rows(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    a: super::meaning::stages::statistics::Asked,
    v: Value,
)
    requires
        super::meaning::stages::statistics::gives(s, cols, rows, false, a, v),
        a.function is Count && a.of is Rows,
    ensures
        is_number(v, (rows.len() as int, 1)),
{
    hide(super::meaning::stages::statistics::held_in);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    assert(super::meaning::stages::statistics::counts_rows(s, cols, rows, a.of, v));
}

/// What is known of the columns of some rows is so of fewer.
#[verifier::spinoff_prover]
proof fn lemma_fewer_known(
    before: Layout,
    by: Seq<Text>,
    count: Text,
    asks: Seq<super::meaning::stages::statistics::Asked>,
    mid: Flow,
    after: Flow,
    some: Seq<int>,
)
    requires
        super::meaning::stages::statistics::groups_layout(before, by, seq![count], mid),
        super::meaning::stages::statistics::asks_honest(before, asks, mid),
        asks.len() == 1 && asks[0].name == count && asks[0].function is Count,
        after.cols == mid.cols,
        forall|i: int|
            0 <= i < after.rows.len() ==> 0 <= some[i] < mid.rows.len() && #[trigger] after.rows[i]
                == mid.rows[some[i]],
    ensures
        super::meaning::stages::statistics::groups_layout(before, by, seq![count], after),
        honest(known_of(after.cols, count), false, false, after.rows, place_of(after.cols, count)),
{
    let cols = mid.cols;
    assert(honest(known_of(cols, count), false, false, mid.rows, place_of(cols, count))) by {
        assert(asks[0].name == count);
    }
    assert forall|name: Text, text: bool, evaluated: bool| #[trigger]
        honest(
            known_of(cols, name),
            text,
            evaluated,
            mid.rows,
            place_of(cols, name),
        ) implies honest(
        known_of(cols, name),
        text,
        evaluated,
        after.rows,
        place_of(cols, name),
    ) by {
        assert forall|i: int| 0 <= i < after.rows.len() implies can_hold(
            known_of(cols, name),
            at(#[trigger] after.rows[i], place_of(cols, name)),
        ) by {
            assert(can_hold(known_of(cols, name), at(mid.rows[some[i]], place_of(cols, name))));
        }
    }
}

// ---- The node
/// The columns that the groups are sorted by.
pub open spec fn each_names(of: Ranked) -> Seq<Text> {
    of.by.push(of.count) + of.fields
}

/// Whether these keys sort the groups.
pub(in crate::spl) open spec fn sorts_each(
    keys: Seq<(Term, bool)>,
    of: Ranked,
    rare: bool,
) -> bool {
    &&& keys.len() == each_names(of).len()
    &&& forall|k: int|
        0 <= k < keys.len() ==> reads((#[trigger] keys[k]).0, column_of(each_names(of)[k]))
            && keys[k].0.formal() == field_json(column_of(each_names(of)[k])) && keys[k].1 == (k
            >= of.by.len() && !rare)
}

/// Whether a table has the first of each `by` of another.
pub(in crate::spl) open spec fn is_each_of(
    mid: Table,
    to: Table,
    of: Ranked,
    rare: bool,
    order: Running,
    per: Seq<Term>,
) -> bool {
    &&& cols_of(to) == cols_of(mid) && to.order is Unknown
    &&& order is By && sorts_each(keys_of(order), of, rare)
    &&& per.len() == of.by.len()
    &&& forall|k: int| 0 <= k < per.len() ==> reads(#[trigger] per[k], column_of(of.by[k]))
    &&& keeps(
        to.plan.formal(),
        mid.plan.formal(),
        of.most,
        each(per)->List_0,
        MissingKey::Drop,
        keys_of(order),
    )
}

/// Whether it is so by some terms.
pub(in crate::spl) open spec fn is_some_each(
    mid: Table,
    to: Table,
    of: Ranked,
    rare: bool,
) -> bool {
    exists|order: Running, per: Seq<Term>| #[trigger] is_each_of(mid, to, of, rare, order, per)
}

/// The tables of the first of each `by`, of those that are allowed.
pub(in crate::spl) open spec fn each_of(
    whole: Whole,
    cols: Layout,
    of: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|run: Flow| #[trigger]
            picked_of(whole, cols, unlimited(of), rare, may)(g, run) && after == (Flow {
                rows: first_each(run.rows, |row: Record| by_values(cols, of, row), of.most),
                cols,
            })
}

/// A term that reads a column has what the row has there.
#[verifier::spinoff_prover]
proof fn lemma_reads_at(w: World, t: Term, here: Scope, name: Text)
    requires
        reads(t, name),
    ensures
        worth(w, t, here, at(here.row, name)),
{
    hide(worth);
    assert(worth(w, t, here, one(opentide_semantics::value::column(Value::Map(here.row), name))));
}

/// What those keys read is known of each row.
#[verifier::spinoff_prover]
proof fn lemma_each_known(
    all: crate::told::plans::Names,
    cols: Layout,
    keys: Seq<(Term, bool)>,
    of: Ranked,
    rare: bool,
)
    requires
        sorts_each(keys, of, rare),
        forall|n: Text| #[trigger] place_of(cols, n) == column_of(n),
    ensures
        keys_known(all, keys, |g: Ground, row: Record| rank_values(cols, of, row)),
{
    hide(place_of);
    hide(column_of);
    hide(at);
    hide(is_plain_row);
    hide(names_field);
    hide(reads);
    hide(worth);
    let next = |g: Ground, row: Record| rank_values(cols, of, row);
    let held = |k: int| column_of(each_names(of)[k]);
    assert forall|g: Ground, row: Record, k: int| 0 <= k < keys.len() implies #[trigger] next(
        g,
        row,
    )[k] == at(row, held(k)) by {
        let name = each_names(of)[k];
        assert(place_of(cols, name) == column_of(name));
    }
    assert forall|w: World, here: Scope, k: int|
        has_plans(w, all) && is_plain_row(here.row) && 0 <= k < keys.len() implies #[trigger] worth(
        w,
        keys[k].0,
        here,
        next(ground(w), here.row)[k],
    ) by {
        assert(reads(keys[k].0, held(k)));
        lemma_reads_at(w, keys[k].0, here, held(k));
    }
    assert forall|g: Ground, row: Record, k: int|
        is_plain_row(row) && 0 <= k < keys.len() implies is_flat(#[trigger] next(g, row)[k]) && one(
        next(g, row)[k],
    ) == next(g, row)[k] by {
        lemma_reads_itself(row, held(k));
        lemma_one_twice(cell(row, held(k)));
    }
    assert forall|g: Ground, a: Record, b: Record, k: int|
        #![trigger next(g, a)[k], next(g, b)[k]]
        is_plain_row(a) && is_plain_row(b) && 0 <= k < keys.len() && (forall|name: Text|
            names_field(keys[k].0.formal(), name) ==> #[trigger] column(Value::Map(a), name)
                == column(Value::Map(b), name)) implies next(g, a)[k] == next(g, b)[k] by {
        let n = held(k);
        lemma_reads_itself(a, n);
        lemma_reads_itself(b, n);
        assert(keys[k].0.formal() == field_json(n));
        lemma_field_json(n);
        assert(column(Value::Map(a), n) == column(Value::Map(b), n));
    }
}

/// The groups read in that order.
#[verifier::spinoff_prover]
proof fn lemma_each_run(
    me: Lowering,
    from: Table,
    of: Ranked,
    rare: bool,
    order: Running,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        order is By && sorts_each(keys_of(order), of, rare),
        forall|n: Text| #[trigger] place_of(cols_of(from), n) == column_of(n),
    ensures
        me.elements() == Map::<Text, Text>::empty(),
        order_known(names(me), order, |g: Ground, row: Record| rank_values(cols_of(from), of, row)),
        table_of(
            from.plan.formal(),
            names(me),
            as_told(
                me.whole(),
                cols_of(from),
                order,
                |g: Ground, row: Record| rank_values(cols_of(from), of, row),
                picked_of(me.whole(), cols_of(from), unlimited(of), rare, may),
            ),
        ),
{
    hide(cols_of);
    hide(is_row);
    hide(picks);
    hide(place_of);
    hide(column_of);
    hide(at);
    reveal(flows);
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    let keys = keys_of(order);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(whole, cols, from.order, values, may),
        );
    let next = |g: Ground, row: Record| rank_values(cols, of, row);
    let more = picked_of(whole, cols, unlimited(of), rare, may);
    lemma_each_known(all, cols, keys, of, rare);
    let by = rank_ways(of.by.len(), of.fields.len(), rare);
    assert(ways(keys) =~= by);
    assert forall|g: Ground, rows: Tuples, was: Seq<int>, found: Seq<int>|
        #![trigger may(g, flow_in(cols, rows, was)), may_run(g, order, next, rows, found)]
        (forall|i: int| 0 <= i < rows.len() ==> is_row(g, whole, cols, (#[trigger] rows[i]).row))
            && opentide_semantics::env::is_order(was, rows.len()) && may(
            g,
            flow_in(cols, rows, was),
        ) && may_run(g, order, next, rows, found) implies more(g, flow_in(cols, rows, found)) by {
        let (a, b) = (
            |row: Record| next(g, row),
            |row: Record| rank_values(cols, unlimited(of), row),
        );
        assert(a =~= b);
        let (before, after) = (flow_in(cols, rows, was), flow_in(cols, rows, found));
        let r = lemma_picks(cols, unlimited(of), rare, rows, was, found, after.rows);
        assert(picks(cols, unlimited(of), rare, before.rows, r, after.rows));
    }
    lemma_reordered(
        all,
        whole,
        cols,
        from.plan.formal(),
        from.order,
        values,
        may,
        order,
        next,
        more,
    );
}

/// The first of each `by` of the groups.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_flow(
    me: Lowering,
    from: Table,
    to: Table,
    of: Ranked,
    rare: bool,
    order: Running,
    per: Seq<Term>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        is_each_of(from, to, of, rare, order, per),
        of.by.len() > 0,
        forall|n: Text| #[trigger] place_of(cols_of(from), n) == column_of(n),
    ensures
        flows(me, to, each_of(me.whole(), cols_of(from), of, rare, may)),
{
    hide(cols_of);
    hide(is_row);
    hide(picked_of);
    hide(first_each);
    hide(keeps);
    hide(rank_values);
    hide(order_known);
    hide(sorts_each);
    hide(place_of);
    hide(column_of);
    hide(at);
    let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
    lemma_each_run(me, from, of, rare, order, may);
    let values = |g: Ground, row: Record| rank_values(cols, of, row);
    let run = picked_of(whole, cols, unlimited(of), rare, may);
    let more = each_of(whole, cols, of, rare, may);
    let parts = |g: Ground, row: Record| by_values(cols, of, row);
    assert forall|w: World, here: Scope, k: int|
        has_plans(w, all) && is_row(ground(w), whole, cols, here.row) && 0 <= k
            < per.len() implies #[trigger] worth(
        w,
        per[k],
        here,
        parts(ground(w), here.row)[k],
    ) by {
        assert(is_plain_row(here.row)) by {
            reveal(is_row);
        }
        assert(reads(per[k], column_of(of.by[k])));
        lemma_reads_at(w, per[k], here, column_of(of.by[k]));
        assert(place_of(cols, of.by[k]) == column_of(of.by[k]));
        assert(parts(ground(w), here.row)[k] == at(here.row, place_of(cols, of.by[k])));
    }
    assert forall|g: Ground, f: Flow| #[trigger] run(g, f) && f.cols == cols implies more(
        g,
        Flow { rows: first_each(f.rows, |row: Record| parts(g, row), of.most), cols },
    ) by {
        assert((|row: Record| parts(g, row)) =~= (|row: Record| by_values(cols, of, row)));
    }
    lemma_first_each_told(
        all,
        whole,
        cols,
        from.plan.formal(),
        to.plan.formal(),
        of.most,
        per,
        parts,
        order,
        values,
        run,
        more,
    );
    let tied = Table { order, ..to };
    assert(cols_of(tied) == cols_of(to)) by {
        reveal(cols_of);
    }
    assert(flows(me, tied, more)) by {
        reveal(flows);
    }
    lemma_let_go(me, tied, to, more);
}

} // verus!

/// The keys that the groups are sorted by.
#[verus_spec(r => ensures sorts_each(r@, asks.said(), !top))]
fn sorting(asks: &Asks, top: bool) -> Vec<(Term, bool)> {
    let mut all: Vec<(Term, bool)> = Vec::new();
    let (by, fields) = (asks.by.as_slice(), asks.fields.as_slice());
    proof_decl! { let ghost said = each_names(asks.said()); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            by@ == asks.by@,
            said == each_names(asks.said()),
            all@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> reads((#[trigger] all@[k]).0, column_of(said[k])) && all@[k].0.formal() == field_json(column_of(said[k])) && !all@[k].1,
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        proof! { assert(said[i as int] == by@[i as int]@); }
        all.push((read_column(&own(by[i].as_str())), false));
        i += 1;
    }
    proof! { assert(said[i as int] == asks.count.0@); }
    all.push((read_column(&own(asks.count.0.as_str())), top));
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            fields@ == asks.fields@,
            said == each_names(asks.said()),
            all@.len() == asks.by@.len() + 1 + i,
            forall|k: int| 0 <= k < all@.len() ==> reads((#[trigger] all@[k]).0, column_of(said[k])) && all@[k].0.formal() == field_json(column_of(said[k])) && all@[k].1 == (k >= asks.by@.len() && top),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        proof! { assert(said[asks.by@.len() + 1 + i] == fields@[i as int]@); }
        all.push((read_column(&own(fields[i].as_str())), top));
        i += 1;
    }
    proof! { assert(said.len() == asks.by@.len() + 1 + asks.fields@.len()); }
    all
}

/// The columns of `by`.
#[verus_spec(r =>
    ensures
        r@.len() == asks.by@.len(),
        forall|k: int| 0 <= k < r@.len() ==> reads(#[trigger] r@[k], column_of(asks.said().by[k])),
)]
fn parted(asks: &Asks) -> Vec<Term> {
    let mut all: Vec<Term> = Vec::new();
    let by = asks.by.as_slice();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            by@ == asks.by@,
            all@.len() == i,
            forall|k: int| 0 <= k < all@.len() ==> reads(#[trigger] all@[k], column_of(asks.said().by[k])),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        proof! { assert(asks.said().by[i as int] == by@[i as int]@); }
        all.push(read_column(&own(by[i].as_str())));
        i += 1;
    }
    all
}

/// The first groups of each `by`.
#[verus_spec(r =>
    requires
        asks.by@.len() > 0,
    ensures
        is_some_each(mid, r, asks.said(), !top),
)]
pub(super) fn cut_each(me: &Lowering<'_>, asks: &Asks, top: bool, mid: Table) -> Table {
    proof_decl! { let ghost (groups, rare) = (mid, !top); }
    let sorted = Table {
        order: Running::By(sorting(asks, top)),
        ..mid
    };
    let per = parted(asks);
    let limit = limited(asks.most.0, asks.most.1);
    let order = sorted.running(me.session.profile());
    proof_decl! { let ghost (run, by, most, terms) = (sorted.order, order.formal(), limit.formal(), per@); }
    let plan = sorted.plan.keep(limit, Keys::by(per, Lacking::Drop), order);
    let to = Table {
        plan,
        order: Running::Unknown,
        ..sorted
    };
    proof! {
        let n = asks.said().most;
        assert(runs_by(by, keys_of(run)));
        assert(counts(most, n));
        assert(keeps(to.plan.formal(), groups.plan.formal(), n, each(terms)->List_0, MissingKey::Drop, keys_of(run)));
        assert(is_each_of(groups, to, asks.said(), rare, run, terms));
    }
    to
}
