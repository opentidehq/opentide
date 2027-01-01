//! That a `join` puts the rows of its queries together on their keys.
//!
//! [`joined_by`] is what the plan of the first queries gives: the rows after the last of them,
//! by the steps of the meaning. Each [`super::Making::pair`] is one step more.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Branch, Join, Keeps};
use opentide_semantics::env::{Table as Tuples, Tuple, is_order};
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::nodes::paired;
use opentide_semantics::value::{Key, Record, Text, Value, column, holds, key, one, value_at};
use opentide_semantics::words::{Clash, Dir, MissingKey, Place};
use vstd::prelude::*;

use super::flows::{Knows, flow_of, new_table};
use super::meaning::combine::{
    first_match, given_names, given_value, gives_at, gives_row, has_keys, is_pair, join_is_box,
    matched, pair_row, step_at, step_of, stepped,
};
use super::meaning::{Flow, Hunted, cell, in_turn, pipeline, seen};
use super::picked_told::lemma_picks_first;
use super::rows_told::texts_of;
use super::union_told::gives_rows;
use crate::told::best::is_best_of_each;
use crate::told::groups::{has_key, in_a_group};
use crate::told::rows::is_sorted;
use crate::told::windowed::ones;
use crate::told::joined::{
    has_pair, is_out, is_pair as is_pair_of, lemma_one_is_key, lemma_pair_columns, pairs_for,
    pairs_of, without_pair,
};
use crate::told::kept;

verus! {

// ---- The rows after the first queries
/// Whether these are the tables of the first `n` queries of a `join`, and the rows after each.
pub open spec fn first_steps(
    s: Hunted,
    of: Join,
    n: int,
    subs: Seq<Flow>,
    steps: Seq<Seq<Record>>,
) -> bool {
    &&& 0 < n == subs.len() == steps.len()
    &&& forall|i: int| 0 <= i < n ==> pipeline(s, of.queries@[i].hunt, false, #[trigger] subs[i])
    &&& steps[0].len() == subs[0].rows.len()
    &&& forall|r: int|
        0 <= r < steps[0].len() ==> gives_row(s, of.queries@[0], subs[0], r, #[trigger] steps[0][r])
    &&& forall|i: int| 1 <= i < n ==> #[trigger] step_at(s, of, subs, steps, i)
}

/// The columns of the rows of a table.
pub open spec fn records(f: Flow) -> Seq<Record> {
    Seq::new(f.rows.len(), |k: int| f.rows[k].cols)
}

/// What the first `n` queries of a `join` may give, joined.
pub open spec fn joined_by(of: Join, n: int) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow|
        exists|subs: Seq<Flow>, steps: Seq<Seq<Record>>| #[trigger]
            first_steps(s, of, n, subs, steps) && steps[n - 1] == records(f)
}


// ---- Numbers that a test picks
/// The numbers below `n` that `f` is true of, in their order.
pub open spec fn chosen(n: nat, f: spec_fn(int) -> bool) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if f(n - 1) {
        chosen((n - 1) as nat, f).push(n - 1)
    } else {
        chosen((n - 1) as nat, f)
    }
}

proof fn lemma_chosen(n: nat, f: spec_fn(int) -> bool)
    ensures
        forall|k: int|
            0 <= k < chosen(n, f).len() ==> 0 <= #[trigger] chosen(n, f)[k] < n && f(
                chosen(n, f)[k],
            ),
        forall|k: int, l: int|
            0 <= k < l < chosen(n, f).len() ==> #[trigger] chosen(n, f)[k] < #[trigger] chosen(
                n,
                f,
            )[l],
        forall|x: int| 0 <= x < n && #[trigger] f(x) ==> chosen(n, f).contains(x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_chosen(m, f);
        let (before, all) = (chosen(m, f), chosen(n, f));
        assert forall|x: int| 0 <= x < n && #[trigger] f(x) implies all.contains(x) by {
            if x < m {
                let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                assert(all[k] == x);
            } else {
                assert(all[before.len() as int] == x);
            }
        }
    }
}

/// The rows of a table that a test keeps are those of the numbers that it picks.
proof fn lemma_kept_chosen(rows: Tuples, f: spec_fn(Record) -> bool)
    ensures
        kept(rows, f) == chosen(rows.len(), |k: int| f(rows[k].row)).map_values(|k: int| rows[k]),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let pick = |k: int| f(rows[k].row);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        let m = rest.len();
        lemma_kept_chosen(rest, f);
        let less = |k: int| f(rest[k].row);
        lemma_chosen(m, less);
        lemma_chosen_same(m, less, pick);
        assert(chosen(m, less).map_values(|k: int| rest[k]) =~= chosen(m, pick).map_values(
            |k: int| rows[k],
        ));
        if f(rows.last().row) {
            assert(chosen(rows.len(), pick).map_values(|k: int| rows[k]) =~= chosen(
                m,
                pick,
            ).map_values(|k: int| rows[k]).push(rows.last()));
        }
        assert(kept(rows, f) =~= chosen(rows.len(), pick).map_values(|k: int| rows[k]));
    } else {
        assert(kept(rows, f) =~= chosen(rows.len(), pick).map_values(|k: int| rows[k]));
    }
}

proof fn lemma_chosen_same(n: nat, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|x: int| 0 <= x < n ==> #[trigger] f(x) == g(x),
    ensures
        chosen(n, f) == chosen(n, g),
    decreases n,
{
    if n > 0 {
        lemma_chosen_same((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

// ---- Each pair once
/// Whether `rows` are the rows of the pairs that `want` is true of, each once, `from` saying
/// which is where.
pub open spec fn covers(
    rows: Seq<Record>,
    from: Seq<(int, int)>,
    want: spec_fn((int, int)) -> bool,
    ok: spec_fn((int, int), Record) -> bool,
) -> bool {
    &&& from.len() == rows.len()
    &&& forall|k: int|
        0 <= k < from.len() ==> want(#[trigger] from[k]) && ok(from[k], rows[k])
    &&& forall|k: int, l: int| 0 <= k < l < from.len() ==> #[trigger] from[k] != #[trigger] from[l]
    &&& forall|p: (int, int)| #[trigger] want(p) ==> from.contains(p)
}

/// The rows of the numbers that a test picks, where the pairs wanted are theirs.
proof fn lemma_covers_chosen(
    n: nat,
    f: spec_fn(int) -> bool,
    pair: spec_fn(int) -> (int, int),
    row: spec_fn(int) -> Record,
    want: spec_fn((int, int)) -> bool,
    ok: spec_fn((int, int), Record) -> bool,
)
    requires
        forall|x: int| 0 <= x < n && #[trigger] f(x) ==> want(pair(x)) && ok(pair(x), row(x)),
        forall|x: int, y: int| 0 <= x < y < n ==> #[trigger] pair(x) != #[trigger] pair(y),
        forall|p: (int, int)| #[trigger]
            want(p) ==> exists|x: int| 0 <= x < n && #[trigger] f(x) && pair(x) == p,
    ensures
        covers(chosen(n, f).map_values(row), chosen(n, f).map_values(pair), want, ok),
{
    lemma_chosen(n, f);
    let picks = chosen(n, f);
    let from = picks.map_values(pair);
    assert forall|k: int, l: int| 0 <= k < l < from.len() implies #[trigger] from[k]
        != #[trigger] from[l] by {
        assert(picks[k] < picks[l]);
        assert(pair(picks[k]) != pair(picks[l]));
    }
    assert forall|p: (int, int)| #[trigger] want(p) implies from.contains(p) by {
        let x = choose|x: int| 0 <= x < n && #[trigger] f(x) && pair(x) == p;
        assert(picks.contains(x));
        let k = choose|k: int| 0 <= k < picks.len() && picks[k] == x;
        assert(from[k] == p);
    }
}

/// The rows of two kinds of pairs, one kind after the other.
proof fn lemma_covers_both(
    r1: Seq<Record>,
    f1: Seq<(int, int)>,
    w1: spec_fn((int, int)) -> bool,
    r2: Seq<Record>,
    f2: Seq<(int, int)>,
    w2: spec_fn((int, int)) -> bool,
    want: spec_fn((int, int)) -> bool,
    ok: spec_fn((int, int), Record) -> bool,
)
    requires
        covers(r1, f1, w1, ok),
        covers(r2, f2, w2, ok),
        forall|p: (int, int)| !(#[trigger] w1(p) && w2(p)),
        forall|p: (int, int)| #[trigger] want(p) == (w1(p) || w2(p)),
    ensures
        covers(r1 + r2, f1 + f2, want, ok),
{
    let (rows, from) = (r1 + r2, f1 + f2);
    let n = f1.len() as int;
    assert forall|k: int| 0 <= k < from.len() implies want(#[trigger] from[k]) && ok(
        from[k],
        rows[k],
    ) by {
        if k < n {
            assert(from[k] == f1[k] && rows[k] == r1[k]);
            assert(w1(f1[k]));
        } else {
            assert(from[k] == f2[k - n] && rows[k] == r2[k - n]);
            assert(w2(f2[k - n]));
        }
    }
    assert forall|k: int, l: int| 0 <= k < l < from.len() implies #[trigger] from[k]
        != #[trigger] from[l] by {
        if l < n {
            assert(from[k] == f1[k] && from[l] == f1[l]);
        } else if k >= n {
            assert(from[k] == f2[k - n] && from[l] == f2[l - n]);
        } else {
            assert(from[k] == f1[k] && from[l] == f2[l - n]);
            assert(w1(f1[k]) && w2(f2[l - n]));
        }
    }
    assert forall|p: (int, int)| #[trigger] want(p) implies from.contains(p) by {
        if w1(p) {
            let k = choose|k: int| 0 <= k < f1.len() && f1[k] == p;
            assert(from[k] == p);
        } else {
            assert(w2(p));
            let k = choose|k: int| 0 <= k < f2.len() && f2[k] == p;
            assert(from[n + k] == p);
        }
    }
}

/// The pairs of each left row one after the other: `wants(l, ..)` are those of the row `l`.
proof fn lemma_covers_each(
    n: nat,
    rows: Seq<Seq<Record>>,
    from: Seq<Seq<(int, int)>>,
    wants: spec_fn(int, (int, int)) -> bool,
    want: spec_fn((int, int)) -> bool,
    ok: spec_fn((int, int), Record) -> bool,
)
    requires
        n <= rows.len(),
        n <= from.len(),
        forall|l: int|
            0 <= l < n ==> covers(#[trigger] rows[l], from[l], |p: (int, int)| wants(l, p), ok),
        forall|l: int, p: (int, int)| #[trigger] wants(l, p) ==> p.0 == l,
        forall|p: (int, int)| #[trigger] want(p) == (0 <= p.0 < n && wants(p.0, p)),
    ensures
        covers(rows.take(n as int).flatten(), from.take(n as int).flatten(), want, ok),
    decreases n,
{
    if n == 0 {
        assert(rows.take(0).flatten() =~= Seq::<Record>::empty());
        assert(from.take(0).flatten() =~= Seq::<(int, int)>::empty());
        assert forall|p: (int, int)| !#[trigger] want(p) by {}
    } else {
        let m = (n - 1) as int;
        let before = |p: (int, int)| 0 <= p.0 < m && wants(p.0, p);
        lemma_covers_each(m as nat, rows, from, wants, before, ok);
        let last = |p: (int, int)| wants(m, p);
        assert(covers(rows[m], from[m], last, ok));
        assert forall|p: (int, int)| !(#[trigger] before(p) && last(p)) by {
            if before(p) && last(p) {
                assert(p.0 == m);
            }
        }
        assert forall|p: (int, int)| #[trigger] want(p) == (before(p) || last(p)) by {
            if last(p) {
                assert(p.0 == m);
            }
            if want(p) && p.0 == m {
                assert(last(p));
            }
        }
        lemma_covers_both(
            rows.take(m).flatten(), from.take(m).flatten(), before, rows[m], from[m], last,
            want, ok,
        );
        rows.take(m).lemma_flatten_push(rows[m]);
        from.take(m).lemma_flatten_push(from[m]);
        assert(rows.take(m).push(rows[m]) =~= rows.take(n as int));
        assert(from.take(m).push(from[m]) =~= from.take(n as int));
    }
}

/// The columns of each table, one table after the other.
proof fn lemma_columns_flat(of: Seq<Tuples>)
    ensures
        cols(of.flatten()) == of.map_values(|t: Tuples| cols(t)).flatten(),
    decreases of.len(),
{
    let each = |t: Tuples| cols(t);
    if of.len() == 0 {
        assert(cols(of.flatten()) =~= of.map_values(each).flatten());
    } else {
        let (rest, last) = (of.drop_last(), of.last());
        lemma_columns_flat(rest);
        rest.lemma_flatten_push(last);
        rest.map_values(each).lemma_flatten_push(cols(last));
        assert(rest.push(last) =~= of);
        assert(rest.map_values(each).push(cols(last)) =~= of.map_values(each));
        assert(cols(rest.flatten() + last) =~= cols(rest.flatten()) + cols(last));
    }
}

/// The columns of the rows of a plan.
pub open spec fn cols(rows: Tuples) -> Seq<Record> {
    rows.map_values(|t: Tuple| t.row)
}

// ---- The keys of the two sides
/// What the key terms of one side give on a row: "a list of one value is that value".
pub open spec fn key_values(names: Seq<String>) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(names.len(), |k: int| one(cell(row, names[k]@)))
}

/// Whether a row has each key that the query at `i` gives the row of this number.
pub open spec fn keyed_as(
    s: Hunted,
    of: Branch,
    keys: Seq<String>,
    sub: Flow,
    r: int,
    row: Record,
) -> bool {
    forall|k: int|
        0 <= k < keys.len() ==> holds(row, (#[trigger] keys[k])@) && value_at(row, keys[k]@)
            == given_value(s, of, sub, r, keys[k]@)
}

/// Two rows are a pair of the plan where they match.
proof fn lemma_matched(
    s: Hunted,
    of: Branch,
    first: Seq<String>,
    keys: Seq<String>,
    left: Record,
    sub: Flow,
    r: int,
    row: Record,
)
    requires
        first.len() == keys.len(),
        keyed_as(s, of, keys, sub, r, row),
    ensures
        is_pair_of(MissingKey::Same, key_values(first)(left), key_values(keys)(row)) == matched(
            s,
            of,
            first,
            keys,
            left,
            sub,
            r,
        ),
{
    let (a, b) = (key_values(first)(left), key_values(keys)(row));
    assert forall|k: int| 0 <= k < keys.len() implies key(#[trigger] a[k]) == key(
        one(cell(left, first[k]@)),
    ) && key(b[k]) == key(one(given_value(s, of, sub, r, keys[k]@))) by {
        assert(holds(row, keys[k]@));
        assert(cell(row, keys[k]@) == value_at(row, keys[k]@)) by {
            reveal(column);
        }
        lemma_one_is_key(one(cell(left, first[k]@)));
    }
    if matched(s, of, first, keys, left, sub, r) {
        assert(as_keys(a) =~= as_keys(b)) by {
            assert forall|k: int| 0 <= k < a.len() implies #[trigger] as_keys(a)[k] == as_keys(
                b,
            )[k] by {
                assert(key(one(cell(left, first[k]@))) == key(
                    one(given_value(s, of, sub, r, keys[k]@)),
                ));
            }
        }
    }
    if as_keys(a) == as_keys(b) {
        assert forall|k: int| 0 <= k < keys.len() && k < first.len() implies key(
            one(cell(left, (#[trigger] first[k])@)),
        ) == key(one(given_value(s, of, sub, r, keys[k]@))) by {
            assert(as_keys(a)[k] == as_keys(b)[k]);
        }
    }
}

// ---- The rows of one step
/// The pairs of a join, then each row of the left that has none where those are kept, then each
/// row of `alone` that none of the left is a pair with, where those are.
pub open spec fn step_rows(
    keeps: Keeps,
    left: Tuples,
    right: Tuples,
    alone: Tuples,
    lv: spec_fn(Record) -> Seq<Value>,
    rv: spec_fn(Record) -> Seq<Value>,
) -> Tuples {
    let pairs = pairs_of(MissingKey::Same, left, right, lv, rv, Clash::Left);
    let without = without_pair(MissingKey::Same, left, right, lv, rv);
    let others = without_pair(MissingKey::Same, alone, left, rv, lv);
    match keeps {
        Keeps::None => pairs,
        Keeps::Left => pairs + without,
        Keeps::Both => pairs + without + others,
    }
}

/// Which rows of the right a row of the left is a pair with: those that `src` numbers and that
/// it matches. One order of the table serves every row.
pub open spec fn partners(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    turn: Seq<int>,
    src: Seq<int>,
) -> bool {
    let branch = of.queries@[i];
    let (first, keys) = (of.on@[0]@, of.on@[i]@);
    &&& forall|j: int| 0 <= j < src.len() ==> 0 <= #[trigger] src[j] < sub.rows.len()
    &&& forall|j: int, k: int| 0 <= j < k < src.len() ==> #[trigger] src[j] != #[trigger] src[k]
    &&& forall|l: int, r: int|
        0 <= l < left.len() && 0 <= r < sub.rows.len() && #[trigger] matched(
            s,
            branch,
            first,
            keys,
            left[l],
            sub,
            r,
        ) ==> {
            &&& (of.every || first_match(s, branch, first, keys, left[l], sub, turn, r))
                == src.contains(r)
            &&& exists|j: int|
                0 <= j < src.len() && matched(
                    s,
                    branch,
                    first,
                    keys,
                    left[l],
                    sub,
                    #[trigger] src[j],
                )
        }
}

/// Whether the row at `j` of the plan stands for that of the number `r` of the query's table.
pub open spec fn stands_for(
    s: Hunted,
    of: Branch,
    keys: Seq<String>,
    sub: Flow,
    r: int,
    row: Record,
) -> bool {
    &&& keyed_as(s, of, keys, sub, r, row)
    &&& gives_row(s, of, sub, r, row)
}

/// The rows of the pairs, the rows without one and the rows alone are a step of the meaning.
#[verifier::spinoff_prover]
proof fn lemma_step(
    s: Hunted,
    of: Join,
    i: int,
    left: Tuples,
    sub: Flow,
    turn: Seq<int>,
    src: Seq<int>,
    right: Tuples,
    alone: Tuples,
)
    requires
        1 <= i < of.queries@.len(),
        of.on@.len() == of.queries@.len(),
        of.on@[0]@.len() == of.on@[i]@.len(),
        in_turn(sub, turn),
        partners(s, of, i, cols(left), sub, turn, src),
        right.len() == src.len(),
        forall|j: int|
            0 <= j < right.len() ==> stands_for(
                s,
                of.queries@[i],
                of.on@[i]@,
                sub,
                src[j],
                (#[trigger] right[j]).row,
            ),
        of.keeps is Both ==> alone.len() == sub.rows.len() && forall|r: int|
            0 <= r < alone.len() ==> stands_for(
                s,
                of.queries@[i],
                of.on@[i]@,
                sub,
                r,
                (#[trigger] alone[r]).row,
            ),
    ensures
        stepped(
            s,
            of,
            i,
            cols(left),
            sub,
            cols(
                step_rows(
                    of.keeps,
                    left,
                    right,
                    alone,
                    key_values(of.on@[0]@),
                    key_values(of.on@[i]@),
                ),
            ),
        ),
{
    let branch = of.queries@[i];
    let (first, keys) = (of.on@[0]@, of.on@[i]@);
    let (lv, rv) = (key_values(first), key_values(keys));
    let a = cols(left);
    let (n, m) = (left.len(), sub.rows.len());
    let meets = |l: int, r: int| matched(s, branch, first, keys, a[l], sub, r);
    let want = |p: (int, int)| is_pair(s, of, i, a, sub, turn, p);
    let ok = |p: (int, int), row: Record| pair_row(s, branch, a, sub, p, row);
    // The pairs of each left row.
    let hit = |l: int| |j: int| meets(l, src[j]);
    let froms = Seq::new(
        n,
        |l: int| chosen(src.len(), hit(l)).map_values(|j: int| (l, src[j])),
    );
    let tables = Seq::new(
        n,
        |l: int| pairs_for(MissingKey::Same, left[l], right, lv, rv, Clash::Left),
    );
    let rows = tables.map_values(|t: Tuples| cols(t));
    let wants = |l: int, p: (int, int)| p.0 == l && 0 <= p.1 < m && want(p);
    assert forall|l: int| 0 <= l < n implies covers(
        #[trigger] rows[l],
        froms[l],
        |p: (int, int)| wants(l, p),
        ok,
    ) by {
        let one = left[l];
        let test = |row: Record| is_pair_of(MissingKey::Same, lv(one.row), rv(row));
        let both = |j: int|
            paired(one.row, right[j].row, Clash::Left);
        lemma_kept_chosen(right, test);
        assert forall|j: int| 0 <= j < right.len() implies #[trigger] hit(l)(j) == test(
            right[j].row,
        ) by {
            assert(stands_for(s, branch, keys, sub, src[j], right[j].row));
            assert(one.row == a[l]);
            lemma_matched(s, branch, first, keys, a[l], sub, src[j], right[j].row);
        }
        lemma_chosen_same(src.len(), hit(l), |j: int| test(right[j].row));
        lemma_chosen(src.len(), hit(l));
        assert(rows[l] =~= chosen(src.len(), hit(l)).map_values(both));
        assert forall|j: int| 0 <= j < src.len() && #[trigger] hit(l)(j) implies wants(
            l,
            (l, src[j]),
        ) && ok((l, src[j]), both(j)) by {
            let r = src[j];
            assert(meets(l, r));
            assert(src.contains(r));
            assert(want((l, r)));
            assert(stands_for(s, branch, keys, sub, r, right[j].row));
            lemma_both_row(s, branch, a, sub, l, r, right[j].row);
        }
        assert forall|p: (int, int)| #[trigger] wants(l, p) implies exists|j: int|
            0 <= j < src.len() && #[trigger] hit(l)(j) && (l, src[j]) == p by {
            assert(meets(l, p.1));
            assert(src.contains(p.1));
            let j = choose|j: int| 0 <= j < src.len() && src[j] == p.1;
            assert(hit(l)(j));
        }
        lemma_covers_chosen(
            src.len(), hit(l), |j: int| (l, src[j]), both, |p: (int, int)| wants(l, p), ok,
        );
    }
    let paired_want = |p: (int, int)| 0 <= p.0 < n && wants(p.0, p);
    lemma_covers_each(n, rows, froms, wants, paired_want, ok);
    assert(rows.take(n as int) =~= rows);
    assert(froms.take(n as int) =~= froms);
    lemma_columns_flat(tables);
    let pairs = pairs_of(MissingKey::Same, left, right, lv, rv, Clash::Left);
    assert(pairs == tables.flatten());
    assert(cols(pairs) == rows.flatten());
    // The left rows that have none.
    let lacking = |l: int| forall|r: int| 0 <= r < m ==> !#[trigger] meets(l, r);
    let without_from = chosen(n, lacking).map_values(|l: int| (l, -1int));
    let without = without_pair(MissingKey::Same, left, right, lv, rv);
    let without_want = |p: (int, int)| 0 <= p.0 < n && p.1 == -1 && want(p);
    {
        let test = |row: Record|
            !is_out(MissingKey::Same, lv(row)) && !has_pair(MissingKey::Same, lv(row), right, rv);
        lemma_kept_chosen(left, test);
        assert forall|l: int| 0 <= l < n implies #[trigger] lacking(l) == test(left[l].row) by {
            assert(left[l].row == a[l]);
            assert forall|j: int| 0 <= j < right.len() implies is_pair_of(
                MissingKey::Same,
                lv(a[l]),
                #[trigger] rv(right[j].row),
            ) == meets(l, src[j]) by {
                assert(stands_for(s, branch, keys, sub, src[j], right[j].row));
                lemma_matched(s, branch, first, keys, a[l], sub, src[j], right[j].row);
            }
            if has_pair(MissingKey::Same, lv(a[l]), right, rv) {
                let j = choose|j: int|
                    0 <= j < right.len() && is_pair_of(
                        MissingKey::Same,
                        lv(a[l]),
                        #[trigger] rv(right[j].row),
                    );
                assert(meets(l, src[j]));
            }
            if !lacking(l) {
                let r = choose|r: int| 0 <= r < m && #[trigger] meets(l, r);
                let j = choose|j: int| 0 <= j < src.len() && meets(l, #[trigger] src[j]);
                assert(is_pair_of(MissingKey::Same, lv(a[l]), rv(right[j].row)));
            }
        }
        lemma_chosen_same(n, lacking, |l: int| test(left[l].row));
        lemma_chosen(n, lacking);
        assert(cols(without) =~= chosen(n, lacking).map_values(|l: int| a[l]));
        if !(of.keeps is None) {
            assert forall|l: int| 0 <= l < n && #[trigger] lacking(l) implies without_want(
                (l, -1int),
            ) && ok((l, -1int), a[l]) by {
                assert forall|j: int| 0 <= j < m implies !#[trigger] matched(
                    s,
                    branch,
                    first,
                    keys,
                    a[l],
                    sub,
                    j,
                ) by {
                    assert(!meets(l, j));
                }
            }
            assert forall|p: (int, int)| #[trigger] without_want(p) implies exists|l: int|
                0 <= l < n && #[trigger] lacking(l) && (l, -1int) == p by {
                assert forall|r: int| 0 <= r < m implies !#[trigger] meets(p.0, r) by {
                    assert(!matched(s, branch, first, keys, a[p.0], sub, r));
                }
                assert(lacking(p.0));
            }
            lemma_covers_chosen(n, lacking, |l: int| (l, -1int), |l: int| a[l], without_want, ok);
        }
    }
    // The rows of the right alone.
    let others = without_pair(MissingKey::Same, alone, left, rv, lv);
    let single = |r: int| forall|l: int| 0 <= l < n ==> !#[trigger] meets(l, r);
    let others_from = chosen(m, single).map_values(|r: int| (-1int, r));
    let others_want = |p: (int, int)| p.0 == -1 && 0 <= p.1 < m && want(p);
    if of.keeps is Both {
        let test = |row: Record|
            !is_out(MissingKey::Same, rv(row)) && !has_pair(MissingKey::Same, rv(row), left, lv);
        let of_row = |r: int| alone[r].row;
        lemma_kept_chosen(alone, test);
        assert forall|r: int| 0 <= r < m implies #[trigger] single(r) == test(alone[r].row) by {
            assert(stands_for(s, branch, keys, sub, r, alone[r].row));
            assert forall|l: int| 0 <= l < n implies is_pair_of(
                MissingKey::Same,
                rv(alone[r].row),
                #[trigger] lv(left[l].row),
            ) == meets(l, r) by {
                assert(left[l].row == a[l]);
                lemma_matched(s, branch, first, keys, a[l], sub, r, alone[r].row);
            }
            if has_pair(MissingKey::Same, rv(alone[r].row), left, lv) {
                let l = choose|l: int|
                    0 <= l < left.len() && is_pair_of(
                        MissingKey::Same,
                        rv(alone[r].row),
                        #[trigger] lv(left[l].row),
                    );
                assert(meets(l, r));
            }
            if !single(r) {
                let l = choose|l: int| 0 <= l < n && #[trigger] meets(l, r);
                assert(is_pair_of(MissingKey::Same, rv(alone[r].row), lv(left[l].row)));
            }
        }
        lemma_chosen_same(m, single, |r: int| test(alone[r].row));
        lemma_chosen(m, single);
        assert(cols(others) =~= chosen(m, single).map_values(of_row));
        assert forall|r: int| 0 <= r < m && #[trigger] single(r) implies others_want((-1int, r))
            && ok((-1int, r), of_row(r)) by {
            assert forall|l: int| 0 <= l < a.len() implies !matched(
                s,
                branch,
                first,
                keys,
                #[trigger] a[l],
                sub,
                r,
            ) by {
                assert(!meets(l, r));
            }
            assert(stands_for(s, branch, keys, sub, r, alone[r].row));
            lemma_alone_row(s, branch, a, sub, r, alone[r].row);
        }
        assert forall|p: (int, int)| #[trigger] others_want(p) implies exists|r: int|
            0 <= r < m && #[trigger] single(r) && (-1int, r) == p by {
            assert forall|l: int| 0 <= l < n implies !#[trigger] meets(l, p.1) by {
                assert(!matched(s, branch, first, keys, a[l], sub, p.1));
            }
            assert(single(p.1));
        }
        lemma_covers_chosen(m, single, |r: int| (-1int, r), of_row, others_want, ok);
    }
    // Together.
    let all = step_rows(of.keeps, left, right, alone, lv, rv);
    let from = match of.keeps {
        Keeps::None => froms.flatten(),
        Keeps::Left => froms.flatten() + without_from,
        Keeps::Both => froms.flatten() + without_from + others_from,
    };
    let first_two = |p: (int, int)| paired_want(p) || without_want(p);
    if of.keeps is None {
        assert forall|p: (int, int)| #[trigger] want(p) == paired_want(p) by {}
        assert(covers(cols(all), from, want, ok));
    } else {
        assert forall|p: (int, int)| !(#[trigger] paired_want(p) && without_want(p)) by {}
        if of.keeps is Left {
            assert forall|p: (int, int)| #[trigger] want(p) == (paired_want(p) || without_want(
                p,
            )) by {}
            lemma_covers_both(
                cols(pairs), froms.flatten(), paired_want, cols(without), without_from,
                without_want, want, ok,
            );
            assert(cols(all) =~= cols(pairs) + cols(without));
        } else {
            assert forall|p: (int, int)| #[trigger]
                first_two(p) == (paired_want(p) || without_want(p)) by {}
            lemma_covers_both(
                cols(pairs), froms.flatten(), paired_want, cols(without), without_from,
                without_want, first_two, ok,
            );
            assert forall|p: (int, int)| !(#[trigger] first_two(p) && others_want(p)) by {}
            assert forall|p: (int, int)| #[trigger] want(p) == (first_two(p) || others_want(
                p,
            )) by {}
            lemma_covers_both(
                cols(pairs) + cols(without), froms.flatten() + without_from, first_two,
                cols(others), others_from, others_want, want, ok,
            );
            assert(cols(all) =~= cols(pairs) + cols(without) + cols(others));
        }
    }
    assert(covers(cols(all), from, want, ok));
    assert forall|k: int| 0 <= k < from.len() implies is_pair(
        s,
        of,
        i,
        a,
        sub,
        turn,
        #[trigger] from[k],
    ) && pair_row(s, branch, a, sub, from[k], cols(all)[k]) by {
        assert(want(from[k]) && ok(from[k], cols(all)[k]));
    }
    assert forall|p: (int, int)| #[trigger] is_pair(s, of, i, a, sub, turn, p) implies from.contains(
        p,
    ) by {
        assert(want(p));
    }
    assert(step_of(s, of, i, a, sub, turn, from, cols(all)));
}

/// The columns of a pair of two rows.
proof fn lemma_both_row(
    s: Hunted,
    of: Branch,
    left: Seq<Record>,
    sub: Flow,
    l: int,
    r: int,
    row: Record,
)
    requires
        0 <= l < left.len(),
        0 <= r,
        gives_row(s, of, sub, r, row),
    ensures
        pair_row(s, of, left, sub, (l, r), paired(left[l], row, Clash::Left)),
{
    let both = paired(left[l], row, Clash::Left);
    assert forall|name: Text| seen(name) implies {
        let a = value_at(left[l], name);
        let b = given_value(s, of, sub, r, name);
        let v = #[trigger] value_at(both, name);
        if b is Missing {
            v == a
        } else if a is Missing {
            v == b
        } else {
            v == a || v == b
        }
    } by {
        lemma_pair_columns(left[l], row, Clash::Left, name);
        assert(value_at(row, name) == given_value(s, of, sub, r, name));
    }
}

/// The columns of a row of the right alone.
proof fn lemma_alone_row(
    s: Hunted,
    of: Branch,
    left: Seq<Record>,
    sub: Flow,
    r: int,
    row: Record,
)
    requires
        0 <= r,
        gives_row(s, of, sub, r, row),
    ensures
        pair_row(s, of, left, sub, (-1int, r), row),
{
    assert forall|name: Text| seen(name) implies #[trigger] value_at(row, name) == given_value(
        s,
        of,
        sub,
        r,
        name,
    ) by {}
}


// ---- Which rows of a query's table the rows so far take
/// The keys of the row of this number.
pub open spec fn key_at(rows: Tuples, keys: Seq<String>, r: int) -> Seq<Key> {
    as_keys(key_values(keys)(rows[r].row))
}

/// Whether `src` numbers the first row of each key in the order `turn`: of each key one, and
/// no row before it in that order has its key.
pub open spec fn firsts(rows: Tuples, keys: Seq<String>, turn: Seq<int>, src: Seq<int>) -> bool {
    &&& forall|j: int| 0 <= j < src.len() ==> 0 <= #[trigger] src[j] < rows.len()
    &&& forall|r: int| 0 <= r < rows.len() ==> #[trigger] has_first(rows, keys, src, r)
    &&& forall|j: int, k: int|
        0 <= j < k < src.len() ==> key_at(rows, keys, #[trigger] src[j]) != key_at(
            rows,
            keys,
            #[trigger] src[k],
        )
    &&& forall|j: int, a: int, b: int|
        #![trigger src[j], turn[a], turn[b]]
        0 <= j < src.len() && 0 <= a < b < turn.len() && turn[b] == src[j] ==> key_at(
            rows,
            keys,
            turn[a],
        ) != key_at(rows, keys, src[j])
}

/// Whether one that `src` numbers has the key of the row `r`.
pub open spec fn has_first(rows: Tuples, keys: Seq<String>, src: Seq<int>, r: int) -> bool {
    exists|j: int| 0 <= j < src.len() && key_at(rows, keys, #[trigger] src[j]) == key_at(
        rows,
        keys,
        r,
    )
}

/// An order of as many rows has each of them.
proof fn lemma_order_has(turn: Seq<int>, n: nat, r: int)
    requires
        is_order(turn, n),
        0 <= r < n,
    ensures
        turn.contains(r),
{
    assert(turn.no_duplicates());
    turn.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    assert forall|x: int| turn.to_set().contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < turn.len() && turn[i] == x;
        assert(0 <= turn[i] < n);
    }
    vstd::set_lib::lemma_subset_equality(turn.to_set(), all);
    assert(all.contains(r));
    assert(turn.to_set().contains(r));
}

/// Every match: the rows of the plan are those of the table.
proof fn lemma_every_partners(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    turn: Seq<int>,
)
    requires
        of.every,
    ensures
        partners(s, of, i, left, sub, turn, Seq::new(sub.rows.len(), |j: int| j)),
{
    let src = Seq::new(sub.rows.len(), |j: int| j);
    let branch = of.queries@[i];
    let (first, keys) = (of.on@[0]@, of.on@[i]@);
    assert forall|l: int, r: int|
        0 <= l < left.len() && 0 <= r < sub.rows.len() && #[trigger] matched(
            s,
            branch,
            first,
            keys,
            left[l],
            sub,
            r,
        ) implies {
        &&& (of.every || first_match(s, branch, first, keys, left[l], sub, turn, r))
            == src.contains(r)
        &&& exists|j: int|
            0 <= j < src.len() && matched(
                s,
                branch,
                first,
                keys,
                left[l],
                sub,
                #[trigger] src[j],
            )
    } by {
        assert(src[r] == r);
        assert(src.contains(r));
    }
}

/// Where `meets` are the rows of one key, the first of them in the order is the one that `src`
/// numbers.
proof fn lemma_first_of_key(
    rows: Tuples,
    keys: Seq<String>,
    turn: Seq<int>,
    src: Seq<int>,
    mine: Seq<Key>,
    meets: spec_fn(int) -> bool,
    r: int,
) -> (j: int)
    requires
        is_order(turn, rows.len()),
        firsts(rows, keys, turn, src),
        0 <= r < rows.len(),
        meets(r),
        forall|x: int|
            0 <= x < rows.len() ==> #[trigger] meets(x) == (key_at(rows, keys, x) == mine),
    ensures
        0 <= j < src.len(),
        meets(src[j]),
        src.contains(r) == exists|a: int|
            0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
                0 <= c < a ==> !meets(#[trigger] turn[c]),
{
    let m = rows.len();
    assert(has_first(rows, keys, src, r));
    let j = choose|j: int|
        0 <= j < src.len() && key_at(rows, keys, #[trigger] src[j]) == key_at(rows, keys, r);
    assert(0 <= src[j] < m);
    assert(meets(src[j]));
    lemma_order_has(turn, m, src[j]);
    let b = choose|b: int| 0 <= b < turn.len() && turn[b] == src[j];
    if src.contains(r) {
        let h = choose|h: int| 0 <= h < src.len() && src[h] == r;
        assert(h == j) by {
            if h < j {
                assert(key_at(rows, keys, src[h]) != key_at(rows, keys, src[j]));
            } else if j < h {
                assert(key_at(rows, keys, src[j]) != key_at(rows, keys, src[h]));
            }
        }
        assert(turn[b] == r);
        assert forall|c: int| 0 <= c < b implies !meets(#[trigger] turn[c]) by {
            assert(0 <= turn[c] < m);
            assert(key_at(rows, keys, turn[c]) != key_at(rows, keys, src[j]));
        }
    }
    if exists|a: int|
        0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
            0 <= c < a ==> !meets(#[trigger] turn[c]) {
        let a = choose|a: int|
            0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
                0 <= c < a ==> !meets(#[trigger] turn[c]);
        if src[j] != r {
            if b < a {
                assert(!meets(turn[b]));
            } else {
                assert(a < b);
                assert(key_at(rows, keys, turn[a]) != key_at(rows, keys, src[j]));
            }
        }
        assert(src[j] == r);
    }
    j
}

/// The first match: the rows of the plan are the first of each key.
#[verifier::spinoff_prover]
proof fn lemma_first_partners(
    s: Hunted,
    of: Join,
    i: int,
    left: Seq<Record>,
    sub: Flow,
    turn: Seq<int>,
    src: Seq<int>,
    rows: Tuples,
)
    requires
        !of.every,
        of.on@[0]@.len() == of.on@[i]@.len(),
        is_order(turn, sub.rows.len()),
        rows.len() == sub.rows.len(),
        firsts(rows, of.on@[i]@, turn, src),
        forall|r: int|
            0 <= r < rows.len() ==> keyed_as(
                s,
                of.queries@[i],
                of.on@[i]@,
                sub,
                r,
                (#[trigger] rows[r]).row,
            ),
    ensures
        partners(s, of, i, left, sub, turn, src),
{
    let branch = of.queries@[i];
    let (first, keys) = (of.on@[0]@, of.on@[i]@);
    let m = sub.rows.len();
    assert forall|j: int, k: int| 0 <= j < k < src.len() implies #[trigger] src[j]
        != #[trigger] src[k] by {
        assert(key_at(rows, keys, src[j]) != key_at(rows, keys, src[k]));
    }
    assert forall|l: int, r: int|
        0 <= l < left.len() && 0 <= r < m && #[trigger] matched(
            s,
            branch,
            first,
            keys,
            left[l],
            sub,
            r,
        ) implies {
        &&& (of.every || first_match(s, branch, first, keys, left[l], sub, turn, r))
            == src.contains(r)
        &&& exists|j: int|
            0 <= j < src.len() && matched(
                s,
                branch,
                first,
                keys,
                left[l],
                sub,
                #[trigger] src[j],
            )
    } by {
        let mine = as_keys(key_values(first)(left[l]));
        let meets = |x: int| matched(s, branch, first, keys, left[l], sub, x);
        // A row matches where it has the key of the left one.
        assert forall|x: int| 0 <= x < m implies #[trigger] meets(x) == (key_at(rows, keys, x)
            == mine) by {
            assert(keyed_as(s, branch, keys, sub, x, rows[x].row));
            lemma_matched(s, branch, first, keys, left[l], sub, x, rows[x].row);
        }
        assert(meets(r));
        let j = lemma_first_of_key(rows, keys, turn, src, mine, meets, r);
        assert(matched(s, branch, first, keys, left[l], sub, src[j]));
        assert(first_match(s, branch, first, keys, left[l], sub, turn, r) == exists|a: int|
            0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
                0 <= c < a ==> !meets(#[trigger] turn[c])) by {
            if first_match(s, branch, first, keys, left[l], sub, turn, r) {
                let a = choose|a: int|
                    0 <= a < turn.len() && #[trigger] turn[a] == r && matched(
                        s,
                        branch,
                        first,
                        keys,
                        left[l],
                        sub,
                        r,
                    ) && forall|c: int|
                        0 <= c < a ==> !matched(
                            s,
                            branch,
                            first,
                            keys,
                            left[l],
                            sub,
                            #[trigger] turn[c],
                        );
                assert forall|c: int| 0 <= c < a implies !meets(#[trigger] turn[c]) by {}
                assert(turn[a] == r);
            }
            if exists|a: int|
                0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
                    0 <= c < a ==> !meets(#[trigger] turn[c]) {
                let a = choose|a: int|
                    0 <= a < turn.len() && #[trigger] turn[a] == r && forall|c: int|
                        0 <= c < a ==> !meets(#[trigger] turn[c]);
                assert forall|c: int| 0 <= c < a implies !matched(
                    s,
                    branch,
                    first,
                    keys,
                    left[l],
                    sub,
                    #[trigger] turn[c],
                ) by {
                    assert(!meets(turn[c]));
                }
                assert(turn[a] == r);
            }
        }
    }
}

/// The picks of a `keep` of one row of each key are the first of each key in one order.
proof fn lemma_best_firsts(
    rows: Tuples,
    keys: Seq<String>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    of_key: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    picks: Seq<int>,
    out: Tuples,
) -> (turn: Seq<int>)
    requires
        is_best_of_each(rows, of_key, by, values, groups, picks, out),
        forall|row: Record| #[trigger] of_key(row) == seq![ones(key_values(keys)(row))],
        forall|row: Record| (#[trigger] values(row)).len() == by.len(),
    ensures
        is_order(turn, rows.len()),
        is_sorted(rows, turn, by, values),
        firsts(rows, keys, turn, picks),
        out == those(rows, picks),
{
    assert forall|row: Record| (#[trigger] of_key(row)).len() == 1 by {}
    let turn = lemma_picks_first(rows, of_key, by, values, groups, picks, out);
    assert forall|row: Record| as_keys(#[trigger] ones(key_values(keys)(row))) == as_keys(
        key_values(keys)(row),
    ) by {
        let values = key_values(keys)(row);
        assert(as_keys(ones(values)) =~= as_keys(values)) by {
            assert forall|k: int| 0 <= k < values.len() implies key(one(#[trigger] values[k]))
                == key(values[k]) by {
                lemma_one_is_key(values[k]);
            }
        }
    }
    // A row is in a group where it has its key.
    assert forall|g: int, r: int| 0 <= g < groups.len() && 0 <= r < rows.len() implies (
    #[trigger] groups[g].rows.contains(r) <==> key_at(rows, keys, r) == as_keys(
        groups[g].values,
    )) by {
        let mine = of_key(rows[r].row);
        assert(mine == seq![ones(key_values(keys)(rows[r].row))]);
        assert(has_key(mine, groups[g].values) == (key_at(rows, keys, r) == as_keys(
            groups[g].values,
        ))) by {
            if key_at(rows, keys, r) == as_keys(groups[g].values) {
                assert(as_keys(mine[0]) == as_keys(groups[g].values));
            }
        }
    }
    assert forall|g: int| 0 <= g < groups.len() implies 0 <= #[trigger] picks[g] < rows.len()
        && key_at(rows, keys, picks[g]) == as_keys(groups[g].values) by {
        assert(groups[g].rows.contains(picks[g]));
    }
    assert forall|r: int| 0 <= r < rows.len() implies #[trigger] has_first(rows, keys, picks, r) by {
        let mine = of_key(rows[r].row);
        assert(mine.len() == 1);
        assert(in_a_group(groups, mine[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(mine[0]);
        assert(key_at(rows, keys, picks[g]) == key_at(rows, keys, r));
    }
    assert forall|j: int, k: int| 0 <= j < k < picks.len() implies key_at(
        rows,
        keys,
        #[trigger] picks[j],
    ) != key_at(rows, keys, #[trigger] picks[k]) by {
        assert(as_keys(groups[j].values) != as_keys(groups[k].values));
    }
    assert forall|j: int, a: int, b: int|
        #![trigger picks[j], turn[a], turn[b]]
        0 <= j < picks.len() && 0 <= a < b < turn.len() && turn[b] == picks[j] implies key_at(
        rows,
        keys,
        turn[a],
    ) != key_at(rows, keys, picks[j]) by {
        assert(!groups[j].rows.contains(turn[a]));
        assert(0 <= turn[a] < rows.len());
    }
    turn
}

// ---- The rows of a query's table
/// What stays of a row of a query whose columns of its order are left out.
pub open spec fn projected(names: Option<Seq<String>>, row: Record, out: Record) -> bool {
    match names {
        None => out == row,
        Some(names) => forall|name: Text|
            {
                &&& #[trigger] holds(out, name) == (holds(row, name) && texts_of(names).contains(
                    name,
                ))
                &&& value_at(out, name) == if texts_of(names).contains(name) {
                    value_at(row, name)
                } else {
                    Value::Missing
                }
            },
    }
}

/// The rows of a query's table stand for themselves, and have their keys.
proof fn lemma_right_rows(s: Hunted, of: Join, i: int, sub: Flow, known: Knows, rows: Tuples)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        gives_rows(s, of.queries@[i], sub, flow_of(s, known, rows)),
    ensures
        rows.len() == sub.rows.len(),
        forall|r: int|
            0 <= r < rows.len() ==> stands_for(
                s,
                of.queries@[i],
                of.on@[i]@,
                sub,
                r,
                (#[trigger] rows[r]).row,
            ),
{
    let branch = of.queries@[i];
    let keys = of.on@[i]@;
    let f = flow_of(s, known, rows);
    assert(has_keys(of, i));
    assert forall|r: int| 0 <= r < rows.len() implies stands_for(
        s,
        branch,
        keys,
        sub,
        r,
        (#[trigger] rows[r]).row,
    ) by {
        assert(f.rows[r].cols == rows[r].row);
        assert(gives_row(s, branch, sub, r, f.rows[r].cols));
        assert forall|k: int| 0 <= k < keys.len() implies holds(rows[r].row, (#[trigger] keys[k])@)
            && value_at(rows[r].row, keys[k]@) == given_value(s, branch, sub, r, keys[k]@) by {
            assert(given_names(branch).contains(keys[k]@));
            let j = choose|j: int|
                0 <= j < given_names(branch).len() && given_names(branch)[j] == keys[k]@;
            assert(holds(f.rows[r].cols, given_names(branch)[j]));
            assert(given_names(branch)[j].len() > 0 && given_names(branch)[j][0] != '$');
            assert(seen(keys[k]@));
        }
    }
}

/// Without the columns of its order a row stands for the same one.
proof fn lemma_projected_stands(
    s: Hunted,
    of: Join,
    i: int,
    sub: Flow,
    r: int,
    names: Option<Seq<String>>,
    row: Record,
    out: Record,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        stands_for(s, of.queries@[i], of.on@[i]@, sub, r, row),
        projected(names, row, out),
        names matches Some(names) ==> texts_of(names) == given_names(of.queries@[i]),
    ensures
        stands_for(s, of.queries@[i], of.on@[i]@, sub, r, out),
{
    let branch = of.queries@[i];
    let keys = of.on@[i]@;
    assert(has_keys(of, i));
    if let Some(names) = names {
        assert forall|k: int| 0 <= k < keys.len() implies holds(out, (#[trigger] keys[k])@)
            && value_at(out, keys[k]@) == given_value(s, branch, sub, r, keys[k]@) by {
            assert(given_names(branch).contains(keys[k]@));
            assert(holds(row, keys[k]@));
            assert(holds(out, keys[k]@));
        }
        assert forall|name: Text| seen(name) implies #[trigger] value_at(out, name) == given_value(
            s,
            branch,
            sub,
            r,
            name,
        ) by {
            assert(holds(out, name) == (holds(row, name) && texts_of(names).contains(name)));
            if !texts_of(names).contains(name) {
                assert forall|j: int| !#[trigger] gives_at(branch, name, j) by {
                    if gives_at(branch, name, j) {
                        assert(given_names(branch)[j] == name);
                    }
                }
            } else {
                assert(value_at(row, name) == given_value(s, branch, sub, r, name));
            }
        }
    }
}

// ---- The rows after one query more
/// The rows of a step after what the queries before it may give are what those and it may.
proof fn lemma_one_more(
    s: Hunted,
    of: Join,
    i: int,
    left: Tuples,
    sub: Flow,
    out: Tuples,
)
    requires
        1 <= i < of.queries@.len(),
        joined_by(of, i)(s, flow_of(s, new_table(true), left)),
        pipeline(s, of.queries@[i].hunt, false, sub),
        stepped(s, of, i, cols(left), sub, cols(out)),
    ensures
        joined_by(of, i + 1)(s, flow_of(s, new_table(true), out)),
{
    let before = flow_of(s, new_table(true), left);
    let (subs, steps) = choose|subs: Seq<Flow>, steps: Seq<Seq<Record>>| #[trigger]
        first_steps(s, of, i, subs, steps) && steps[i - 1] == records(before);
    assert(records(before) =~= cols(left));
    let after = flow_of(s, new_table(true), out);
    assert(records(after) =~= cols(out));
    let (more, rows) = (subs.push(sub), steps.push(cols(out)));
    assert forall|j: int| 0 <= j < i + 1 implies pipeline(
        s,
        of.queries@[j].hunt,
        false,
        #[trigger] more[j],
    ) by {
        if j < i {
            assert(more[j] == subs[j]);
        }
    }
    assert(rows[0] == steps[0] && more[0] == subs[0]);
    assert forall|j: int| 1 <= j < i + 1 implies #[trigger] step_at(s, of, more, rows, j) by {
        if j < i {
            assert(step_at(s, of, subs, steps, j));
            assert(rows[j - 1] == steps[j - 1] && rows[j] == steps[j] && more[j] == subs[j]);
        } else {
            assert(rows[j - 1] == cols(left) && rows[j] == cols(out) && more[j] == sub);
        }
    }
    assert(first_steps(s, of, i + 1, more, rows));
    assert(rows[i] == records(after));
}

} // verus!
