//! What `top` and `rare` say of the groups of a table.
//!
//! What is proved: the groups of a table in the order of [`full_order`], all of them or the first
//! so many where there is no `by`, are what the meaning's [`ranks`] asks for
//! ([`lemma_first_ranks`]); that order is the one in which a module sorts the texts of `by`,
//! the count and the texts of the fields ([`lemma_rank_stands`]). The shares are in
//! [`super::ranked_share_said`].
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::is_order;
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Key, Order, Record, Text, Value, numbers, texts, then, two_to};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::meaning::stages::rows::at;
use super::meaning::stages::statistics::{
    Asked, Function, How, Of, Ranked, all_groups, cells_of, gives, grouped, groups_order, has_all,
    has_keys, honest, is_number, members, names_of, numbers_order, only_has, rank_order,
    ranked_names, ranking, ranks, with_same,
};
use super::meaning::stages::{Flow, Searched};
use super::meaning::terms::text_of;
use super::meaning::{Layout, can_hold, known_of, place_of};
use super::table::Column;
use crate::told::arranged::lemma_order_has;
use crate::told::rows::stands;

verus! {

// ---- The order
/// How two groups stand in `top` or `rare`: by the texts of `by`, then as they are ranked.
pub open spec fn full_order(n: int, rare: bool, a: (nat, Seq<Text>), b: (nat, Seq<Text>)) -> Order {
    then(
        groups_order(a.1.take(n), b.1.take(n), false),
        rank_order((a.0, a.1.skip(n)), (b.0, b.1.skip(n)), rare),
    )
}

/// Texts that tie are one.
proof fn lemma_texts_tied(a: Text, b: Text)
    requires
        texts(a, b) is Tied,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts_tied(a.skip(1), b.skip(1));
        assert(a[0] == b[0]);
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    } else {
        assert(a =~= b);
    }
}

/// So are groups of as many texts.
proof fn lemma_groups_tied(a: Seq<Text>, b: Seq<Text>)
    requires
        a.len() == b.len(),
        groups_order(a, b, false) is Tied,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_groups_tied(a.drop_last(), b.drop_last());
        lemma_texts_tied(a.last(), b.last());
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    } else {
        assert(a =~= b);
    }
}

/// No two groups tie.
proof fn lemma_full_tied(n: int, rare: bool, a: (nat, Seq<Text>), b: (nat, Seq<Text>))
    requires
        0 <= n <= a.1.len(),
        a.1.len() == b.1.len(),
        full_order(n, rare, a, b) is Tied,
    ensures
        a.1 == b.1,
{
    lemma_groups_tied(a.1.take(n), b.1.take(n));
    lemma_groups_tied(a.1.skip(n), b.1.skip(n));
    assert(a.1 =~= a.1.take(n) + a.1.skip(n));
    assert(b.1 =~= b.1.take(n) + b.1.skip(n));
}

/// A group with how many rows it has.
pub open spec fn with_count(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
) -> (nat, Seq<Text>) {
    (members(rows, cells, k, false).len(), k)
}

/// The first groups of all are those that `top` or `rare` gives.
#[verifier::spinoff_prover]
pub proof fn lemma_first_ranks(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    of: Ranked,
    rare: bool,
    ks: Seq<Seq<Text>>,
    cut: int,
)
    requires
        all_groups(rows, cells, of.by.len() + of.fields.len(), false, ks),
        forall|i: int, j: int|
            0 <= i < j < ks.len() ==> !(full_order(
                of.by.len() as int,
                rare,
                with_count(rows, cells, #[trigger] ks[i]),
                with_count(rows, cells, #[trigger] ks[j]),
            ) is After),
        of.most == 0 ==> cut == ks.len(),
        of.most > 0 ==> of.by.len() == 0 && cut == if of.most < ks.len() {
            of.most as int
        } else {
            ks.len() as int
        },
    ensures
        ranks(rows, cells, of, rare, ks.take(cut)),
{
    hide(members);
    hide(groups_order);
    hide(rank_order);
    let n = of.by.len() as int;
    let some = ks.take(cut);
    let ranked = |k: Seq<Text>| (members(rows, cells, k, false).len(), k.skip(n));
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == n + of.fields.len()
        && members(rows, cells, ks[i], false).len() > 0 by {
        assert(ks.contains(ks[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() implies then(
        groups_order((#[trigger] ks[i]).take(n), (#[trigger] ks[j]).take(n), false),
        rank_order(ranked(ks[i]), ranked(ks[j]), rare),
    ) is Before by {
        let (a, b) = (with_count(rows, cells, ks[i]), with_count(rows, cells, ks[j]));
        if full_order(n, rare, a, b) is Tied {
            lemma_full_tied(n, rare, a, b);
            assert(ks[i] == ks[j]);
        }
    }
    assert forall|k: Seq<Text>| of.most > 0 implies #[trigger] with_same(some, n, k) == some by {
        let keep = |other: Seq<Text>| other.take(n) == k.take(n);
        assert forall|i: int| 0 <= i < some.len() implies keep(#[trigger] some[i]) by {
            assert(some[i].take(0) =~= k.take(0));
        }
        lemma_all_stay(some, keep);
    }
    assert(some.no_duplicates());
    assert forall|k: Seq<Text>|
        k.len() == n + of.fields.len() && members(rows, cells, k, false).len() > 0 && !(
        #[trigger] some.contains(k)) implies {
        &&& of.most > 0 && with_same(some, n, k).len() == of.most
        &&& forall|i: int|
            0 <= i < some.len() && (#[trigger] some[i]).take(n) == k.take(n) ==> rank_order(
                ranked(some[i]),
                ranked(k),
                rare,
            ) is Before
    } by {
        assert(ks.contains(k));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
        if j < cut {
            assert(some[j] == k);
        }
        assert forall|i: int|
            0 <= i < some.len() && (#[trigger] some[i]).take(n) == k.take(n) implies rank_order(
            ranked(some[i]),
            ranked(k),
            rare,
        ) is Before by {
            assert(ks[i] == some[i] && ks[j] == k);
            assert(some[i].take(n) =~= Seq::<Text>::empty());
            assert(k.take(n) =~= Seq::<Text>::empty());
            reveal(groups_order);
        }
    }
}

/// What holds of each stays whole.
proof fn lemma_all_stay<T>(items: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < items.len() ==> keep(#[trigger] items[i]),
    ensures
        items.filter(keep) == items,
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        lemma_all_stay(items.drop_last(), keep);
        assert(items.drop_last().push(items.last()) =~= items);
    } else {
        assert(items.filter(keep) =~= items);
    }
}

// ---- As a module sorts
/// What a module sorts a group by: the texts of `by`, the count, and the texts of the fields.
pub open spec fn rank_keys(n: int, a: (nat, Seq<Text>)) -> Seq<Key> {
    keys_of(a.1.take(n)).push(Key::Number(a.0 as int * two_to(1074) as int)) + keys_of(a.1.skip(n))
}

/// Some texts as keys.
pub open spec fn keys_of(k: Seq<Text>) -> Seq<Key> {
    k.map_values(|t: Text| Key::Str(t))
}

/// The way in which the count and the fields go.
pub open spec fn rank_way(rare: bool) -> (Dir, Place) {
    (
        if rare {
            Dir::Asc
        } else {
            Dir::Desc
        },
        Place::Last,
    )
}

/// The ways of all.
pub open spec fn rank_ways(n: nat, m: nat, rare: bool) -> Seq<(Dir, Place)> {
    Seq::new(
        n + 1 + m,
        |i: int|
            if i < n {
                (Dir::Asc, Place::Last)
            } else {
                rank_way(rare)
            },
    )
}

/// There are such units.
proof fn lemma_units(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_units((n - 1) as nat);
    }
}

/// How the first of `by` stand.
proof fn lemma_by_stands(
    n: nat,
    m: nat,
    rare: bool,
    a: (nat, Seq<Text>),
    b: (nat, Seq<Text>),
    q: nat,
)
    requires
        a.1.len() == n + m,
        b.1.len() == n + m,
        q <= n,
    ensures
        stands(rank_ways(n, m, rare), rank_keys(n as int, a), rank_keys(n as int, b), q)
            == groups_order(a.1.take(q as int), b.1.take(q as int), false),
    decreases q,
{
    let (x, y) = (a.1.take(q as int), b.1.take(q as int));
    if q > 0 {
        let p = (q - 1) as nat;
        lemma_by_stands(n, m, rare, a, b, p);
        assert(x.drop_last() =~= a.1.take(p as int));
        assert(y.drop_last() =~= b.1.take(p as int));
        assert(rank_keys(n as int, a)[p as int] == Key::Str(x.last()));
        assert(rank_keys(n as int, b)[p as int] == Key::Str(y.last()));
        assert(rank_ways(n, m, rare)[p as int] == (Dir::Asc, Place::Last));
    }
}

/// How all of `by`, the count and the first of the fields stand.
#[verifier::spinoff_prover]
proof fn lemma_fields_stand(
    n: nat,
    m: nat,
    rare: bool,
    a: (nat, Seq<Text>),
    b: (nat, Seq<Text>),
    q: nat,
)
    requires
        a.1.len() == n + m,
        b.1.len() == n + m,
        q <= m,
    ensures
        ({
            let (x, y) = (a.1.skip(n as int).take(q as int), b.1.skip(n as int).take(q as int));
            stands(rank_ways(n, m, rare), rank_keys(n as int, a), rank_keys(n as int, b), n + 1 + q)
                == then(
                groups_order(a.1.take(n as int), b.1.take(n as int), false),
                rank_order((a.0, x), (b.0, y), rare),
            )
        }),
    decreases q,
{
    let by = rank_ways(n, m, rare);
    let (ka, kb) = (rank_keys(n as int, a), rank_keys(n as int, b));
    let (x, y) = (a.1.skip(n as int).take(q as int), b.1.skip(n as int).take(q as int));
    let at = n + q;
    assert(by[at as int] == rank_way(rare));
    if q == 0 {
        lemma_by_stands(n, m, rare, a, b, n);
        lemma_units(1074);
        let (u, c, d) = (two_to(1074) as int, a.0 as int, b.0 as int);
        assert(ka[n as int] == Key::Number(c * u) && kb[n as int] == Key::Number(d * u));
        assert(numbers(c * u, d * u) == numbers(c, d)) by (nonlinear_arith)
            requires
                u > 0,
        ;
        assert(numbers(c, d) == numbers_order(a.0, b.0));
        assert(groups_order(x, y, false) is Tied);
    } else {
        let p = (q - 1) as nat;
        lemma_fields_stand(n, m, rare, a, b, p);
        assert(x.drop_last() =~= a.1.skip(n as int).take(p as int));
        assert(y.drop_last() =~= b.1.skip(n as int).take(p as int));
        assert(ka[at as int] == Key::Str(x.last()));
        assert(kb[at as int] == Key::Str(y.last()));
    }
}

/// Groups stand as a module sorts them.
pub proof fn lemma_rank_stands(n: nat, m: nat, rare: bool, a: (nat, Seq<Text>), b: (nat, Seq<Text>))
    requires
        a.1.len() == n + m,
        b.1.len() == n + m,
    ensures
        stands(
            rank_ways(n, m, rare),
            rank_keys(n as int, a),
            rank_keys(n as int, b),
            rank_ways(n, m, rare).len(),
        ) == full_order(n as int, rare, a, b),
{
    lemma_fields_stand(n, m, rare, a, b, m);
    assert(a.1.skip(n as int).take(m as int) =~= a.1.skip(n as int));
    assert(b.1.skip(n as int).take(m as int) =~= b.1.skip(n as int));
}

// ---- The table
/// What a module sorts a row of a group by.
pub open spec fn rank_values(cols: Layout, of: Ranked, row: Record) -> Seq<Value> {
    of.by.map_values(|name: Text| at(row, place_of(cols, name))).push(
        at(row, place_of(cols, of.count)),
    ) + of.fields.map_values(|name: Text| at(row, place_of(cols, name)))
}

/// Whether a row has texts for keys, and a whole number for how many rows it is of.
pub open spec fn is_counted(cols: Layout, of: Ranked, row: Record) -> bool {
    &&& at(row, place_of(cols, of.count)) is Int
    &&& forall|i: int|
        0 <= i < (of.by + of.fields).len() ==> at(
            row,
            place_of(cols, #[trigger] (of.by + of.fields)[i]),
        ) is Str
}

/// Whether some rows are the first of others in an order that goes by what [`rank_values`] has.
pub open spec fn picks(
    cols: Layout,
    of: Ranked,
    rare: bool,
    rows: Seq<Record>,
    found: Seq<int>,
    some: Seq<Record>,
) -> bool {
    let by = rank_ways(of.by.len(), of.fields.len(), rare);
    &&& is_order(found, rows.len())
    &&& forall|i: int, j: int|
        #![trigger found[i], found[j]]
        0 <= i < j < found.len() ==> !(stands(
            by,
            as_keys(rank_values(cols, of, rows[found[i]])),
            as_keys(rank_values(cols, of, rows[found[j]])),
            by.len(),
        ) is After)
    &&& some.len() == if 0 < of.most < rows.len() {
        of.most
    } else {
        rows.len()
    }
    &&& forall|i: int| 0 <= i < some.len() ==> #[trigger] some[i] == rows[found[i]]
}

/// The one thing that the groups are asked: how many rows each has.
pub(in crate::spl) open spec fn counts_all(of: Ranked, text: Text) -> Asked {
    Asked { name: of.count, function: Function::Count, of: Of::Rows, text }
}

/// How the groups are made.
pub(in crate::spl) open spec fn plainly() -> How {
    How { all: false, once: false, chart: false }
}

/// A row's keys are those of its group.
#[verifier::spinoff_prover]
proof fn lemma_row_keys(cols: Layout, of: Ranked, row: Record, k: Seq<Text>, count: nat)
    requires
        is_counted(cols, of, row),
        k.len() == of.by.len() + of.fields.len(),
        has_keys(cols, of.by + of.fields, k, row),
        is_number(at(row, place_of(cols, of.count)), (count as int, 1)),
    ensures
        as_keys(rank_values(cols, of, row)) == rank_keys(of.by.len() as int, (count, k)),
{
    let by = of.by + of.fields;
    let n = of.by.len() as int;
    let (made, keys) = (rank_values(cols, of, row), rank_keys(n, (count, k)));
    assert forall|i: int| 0 <= i < by.len() implies at(row, place_of(cols, #[trigger] by[i]))
        == Value::Str(k[i]) by {
        assert(text_of(at(row, place_of(cols, by[i]))) == Some(k[i]));
    }
    assert(made.len() == keys.len());
    assert forall|i: int| 0 <= i < made.len() implies as_keys(made)[i] == #[trigger] keys[i] by {
        if i < n {
            assert(by[i] == of.by[i]);
        } else if i > n {
            assert(by[i - 1] == of.fields[i - n - 1]);
        }
    }
    assert(as_keys(made) =~= keys);
}

/// The groups in the order that they are found in are all, each once.
proof fn lemma_found_groups(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    n: nat,
    ks: Seq<Seq<Text>>,
    found: Seq<int>,
)
    requires
        all_groups(rows, cells, n, false, ks),
        is_order(found, ks.len()),
    ensures
        all_groups(rows, cells, n, false, Seq::new(ks.len(), |i: int| ks[found[i]])),
{
    hide(members);
    let all = Seq::new(ks.len(), |i: int| ks[found[i]]);
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies all[i] != all[j] by {
        assert(found[i] != found[j]);
    }
    assert forall|k: Seq<Text>| #[trigger] all.contains(k) <==> ks.contains(k) by {
        if all.contains(k) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == k;
            assert(ks[found[i]] == k);
        }
        if ks.contains(k) {
            let j = choose|j: int| 0 <= j < ks.len() && ks[j] == k;
            lemma_order_has(found, ks.len(), j);
            let i = choose|i: int| 0 <= i < found.len() && found[i] == j;
            assert(all[i] == k);
        }
    }
}

/// The groups that are picked of a table of all are those that `top` or `rare` gives.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ranked_rows(
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    cols: Layout,
    of: Ranked,
    rare: bool,
    had: Seq<Seq<Text>>,
    mid: Seq<Record>,
    found: Seq<int>,
    some: Seq<Record>,
) -> (ks: Seq<Seq<Text>>)
    requires
        all_groups(rows, cells, of.by.len() + of.fields.len(), false, had),
        had.len() == mid.len(),
        of.most > 0 ==> of.by.len() == 0,
        forall|i: int|
            0 <= i < mid.len() ==> {
                &&& is_counted(cols, of, #[trigger] mid[i])
                &&& has_keys(cols, of.by + of.fields, had[i], mid[i])
                &&& is_number(
                    at(mid[i], place_of(cols, of.count)),
                    (members(rows, cells, had[i], false).len() as int, 1),
                )
            },
        picks(cols, of, rare, mid, found, some),
    ensures
        ranks(rows, cells, of, rare, ks),
        ks.len() == some.len() <= mid.len() == found.len(),
        forall|i: int|
            0 <= i < ks.len() ==> #[trigger] ks[i] == had[found[i]] && some[i] == mid[found[i]] && 0
                <= found[i] < mid.len(),
{
    hide(members);
    hide(stands);
    hide(rank_keys);
    hide(rank_values);
    hide(rank_ways);
    hide(full_order);
    hide(has_keys);
    hide(ranks);
    let by = of.by + of.fields;
    let (n, m) = (of.by.len(), of.fields.len());
    let all = Seq::new(had.len(), |i: int| had[found[i]]);
    lemma_found_groups(rows, cells, by.len(), had, found);
    let count = |k: Seq<Text>| members(rows, cells, k, false).len();
    assert forall|i: int| 0 <= i < all.len() implies as_keys(
        rank_values(cols, of, mid[#[trigger] found[i]]),
    ) == rank_keys(n as int, with_count(rows, cells, all[i])) && all[i].len() == n + m by {
        let (k, row) = (had[found[i]], mid[found[i]]);
        assert(had.contains(k));
        assert(has_keys(cols, by, k, row));
        lemma_row_keys(cols, of, row, k, count(k));
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies !(full_order(
        n as int,
        rare,
        with_count(rows, cells, #[trigger] all[i]),
        with_count(rows, cells, #[trigger] all[j]),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        lemma_rank_stands(
            n,
            m,
            rare,
            with_count(rows, cells, all[i]),
            with_count(rows, cells, all[j]),
        );
    }
    lemma_first_ranks(rows, cells, of, rare, all, some.len() as int);
    let ks = all.take(some.len() as int);
    assert forall|i: int| 0 <= i < ks.len() implies #[trigger] ks[i] == had[found[i]] && some[i]
        == mid[found[i]] && 0 <= found[i] < mid.len() by {
        assert(ks[i] == all[i]);
    }
    ks
}

/// The table of the groups, sorted and cut, is what `top` or `rare` gives, where no share is
/// asked and a cut has no `by`.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_ranking(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    text: Text,
    mid: Flow,
    after: Flow,
    found: Seq<int>,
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
        of.most > 0 ==> of.by.len() == 0,
        of.fields.len() > 0,
        after.cols == mid.cols,
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
        picks(mid.cols, of, rare, mid.rows, found, after.rows),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(members);
    hide(stands);
    hide(rank_keys);
    hide(rank_values);
    hide(rank_ways);
    hide(full_order);
    hide(has_keys);
    hide(only_has);
    hide(ranks);
    let by = of.by + of.fields;
    let (n, m) = (of.by.len(), of.fields.len());
    let asks = seq![counts_all(of, text)];
    let cells = cells_of(s, before.cols, by);
    let cols = mid.cols;
    assert(names_of(asks) =~= seq![of.count]);
    assert(ranked_names(of) =~= seq![of.count]);
    assert(asks[0] == counts_all(of, text));
    let had = choose|had: Seq<Seq<Text>>| #[trigger]
        all_groups(before.rows, cells, by.len(), false, had) && had.len() == mid.rows.len()
            && forall|i: int|
            0 <= i < had.len() ==> {
                &&& has_keys(cols, by, #[trigger] had[i], mid.rows[i])
                &&& has_all(
                    s,
                    before.cols,
                    members(before.rows, cells, had[i], false),
                    false,
                    asks,
                    cols,
                    mid.rows[i],
                )
            };
    let all = Seq::new(had.len(), |i: int| had[found[i]]);
    lemma_found_groups(before.rows, cells, by.len(), had, found);
    let count = |k: Seq<Text>| members(before.rows, cells, k, false).len();
    assert forall|i: int| 0 <= i < all.len() implies as_keys(
        rank_values(cols, of, mid.rows[#[trigger] found[i]]),
    ) == rank_keys(n as int, with_count(before.rows, cells, all[i])) && has_keys(
        cols,
        by,
        all[i],
        mid.rows[found[i]],
    ) && is_number(at(mid.rows[found[i]], place_of(cols, of.count)), (count(all[i]) as int, 1))
        && all[i].len() == n + m by {
        let (k, row) = (had[found[i]], mid.rows[found[i]]);
        assert(had.contains(k));
        assert(has_keys(cols, by, k, row));
        assert(gives(
            s,
            before.cols,
            members(before.rows, cells, k, false),
            false,
            asks[0],
            at(row, place_of(cols, asks[0].name)),
        ));
        lemma_row_keys(cols, of, row, k, count(k));
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies !(full_order(
        n as int,
        rare,
        with_count(before.rows, cells, #[trigger] all[i]),
        with_count(before.rows, cells, #[trigger] all[j]),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        lemma_rank_stands(
            n,
            m,
            rare,
            with_count(before.rows, cells, all[i]),
            with_count(before.rows, cells, all[j]),
        );
    }
    lemma_first_ranks(before.rows, cells, of, rare, all, after.rows.len() as int);
    let ks = all.take(after.rows.len() as int);
    assert forall|i: int| 0 <= i < ks.len() implies {
        let (k, row) = (#[trigger] ks[i], after.rows[i]);
        &&& only_has(cols, row, by + ranked_names(of))
        &&& has_keys(cols, by, k, row)
        &&& is_number(at(row, place_of(cols, of.count)), (count(k) as int, 1))
    } by {
        assert(after.rows[i] == mid.rows[found[i]]);
        assert(ks[i] == all[i]);
    }
    assert(ranks(before.rows, cells, of, rare, ks));
    assert forall|i: int| 0 <= i < by.len() implies honest(
        known_of(cols, #[trigger] by[i]),
        known_of(before.cols, by[i]).kind is Str,
        known_of(before.cols, by[i]).evaluated,
        after.rows,
        place_of(cols, by[i]),
    ) by {
        assert(honest(
            known_of(cols, by[i]),
            known_of(before.cols, by[i]).kind is Str,
            known_of(before.cols, by[i]).evaluated,
            mid.rows,
            place_of(cols, by[i]),
        ));
        lemma_fewer_honest(
            known_of(cols, by[i]),
            known_of(before.cols, by[i]).kind is Str,
            known_of(before.cols, by[i]).evaluated,
            mid.rows,
            after.rows,
            place_of(cols, by[i]),
            found,
        );
    }
    lemma_fewer_honest(
        known_of(cols, of.count),
        false,
        false,
        mid.rows,
        after.rows,
        place_of(cols, of.count),
        found,
    );
}

/// What is known of the columns of some rows is so of those that are picked.
pub(in crate::spl) proof fn lemma_fewer_honest(
    of: Column,
    text: bool,
    evaluated: bool,
    rows: Seq<Record>,
    some: Seq<Record>,
    place: Text,
    found: Seq<int>,
)
    requires
        honest(of, text, evaluated, rows, place),
        is_order(found, rows.len()),
        some.len() <= rows.len(),
        forall|i: int| 0 <= i < some.len() ==> #[trigger] some[i] == rows[found[i]],
    ensures
        honest(of, text, evaluated, some, place),
{
    assert forall|i: int| 0 <= i < some.len() implies can_hold(
        of,
        at(#[trigger] some[i], place),
    ) by {
        assert(can_hold(of, at(rows[found[i]], place)));
    }
}

} // verus!
