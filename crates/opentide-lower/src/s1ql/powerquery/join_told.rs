//! That a `join` puts the rows of its queries together on their keys.
//!
//! [`joined_by`] is what the plan of the first queries gives: the rows after the last of them,
//! by the steps of the meaning. Each [`super::Making::pair`] is one step more.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Branch, Join, Keeps};
use opentide_semantics::env::{Table as Tuples, Tuple};
use opentide_semantics::keys::as_keys;
use opentide_semantics::nodes::paired;
use opentide_semantics::value::{Record, Text, Value, column, holds, key, one, value_at};
use opentide_semantics::words::{Clash, MissingKey};
use vstd::prelude::*;

use super::meaning::combine::{
    first_match, given_value, gives_row, is_pair, matched, pair_row, step_at, step_of, stepped,
};
use super::meaning::{Flow, Hunted, cell, in_turn, pipeline, seen};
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

} // verus!
