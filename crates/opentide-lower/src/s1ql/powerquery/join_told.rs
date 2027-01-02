//! That a `join` puts the rows of its queries together on their keys.
//!
//! [`joined_by`] is what the plan of the first queries gives: the rows after the last of them,
//! by the steps of the meaning. Each [`super::Making::pair`] is one step more.
//!
//! Only ghost code: a normal build has none of it.
use super::flows::{
    Hunting, Knows, carries, flow_of, flows, has_all, hunted, is_plain, lemma_flows_at,
    lemma_has_less, lemma_more_flows, new_table, once_table, orders, plain, rank_of, ways_of,
};
use super::meaning::combine::{
    first_match, given_names, given_value, gives_at, gives_row, has_keys, has_rows, is_pair,
    join_is_box, join_steps, joined, matched, pair_row, step_at, step_of, stepped,
};
use super::meaning::{
    Flow, Hunted, alike, all_given, cell, in_turn, is_new, keys_of, pipeline, seen, some_tables,
};
use super::order_told::reads_column;
use super::picked_told::lemma_picks_first;
use super::rows_told::{kept_only, lemma_staying_value, none, texts_of};
use super::union_told::{all_plain, given_by, gives_rows, is_ranked, stands_as};
use super::whole::{from_start, lemma_less};
use crate::form::{From, Keys, Order, Plan, Term, Value as _};
use crate::made::nodes::{
    by_whom, each_equal, equal, is_node, lemma_count, lemma_join_says, lemma_keep_says,
    lemma_map_says, lemma_order, lemma_order_key, lemma_set, lemma_union_says, says_order,
};
use crate::made::{Reads as _, dressed, each, each_pair, lemma_dressed_plan, says_plan, says_term};
use crate::session::refers;
use crate::told::arranged::lemma_some_order;
use crate::told::best::{is_best_of_each, lemma_best_rows};
use crate::told::groups::{has_key, in_a_group, keys_by, lemma_one_key_in};
use crate::told::joined::{
    all_pairs, has_left, has_pair, is_out, is_pair as is_pair_of, lemma_join_exists,
    lemma_join_tables, lemma_one_is_key, lemma_pair_columns, missing_is, pairs_for, pairs_of,
    right_without, without_pair,
};
use crate::told::plans::{Names, ground, lemma_a_ref, lemma_node};
use crate::told::rows::{directions, is_sorted, lemma_map_on, stands, within};
use crate::told::windowed::{input_at, lemma_union_rows, ones};
use crate::told::{gives, kept, worth};
use opentide_s1ql::hunt::{Branch, Join, Keeps, Start};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{
    Crumb, RunId, Scope, Site, Stop, Table as Tuples, Tuple, is_order, taken,
};
use opentide_semantics::equation::ref_is;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::keys::{Group, as_keys, those};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::nodes::{moved, paired, renamed, staying};
use opentide_semantics::value::{
    Key, Record, Text, Value, column, holds, key, one, over, value_at,
};
use opentide_semantics::words::{
    Clash, Dir, JoinKind, KeepTies, ListKey, MissingKey, PastKeep, Place,
};
use opentide_semantics::{form, json as formal, module as means};
use vstd::prelude::*;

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
    &&& forall|k: int| 0 <= k < from.len() ==> want(#[trigger] from[k]) && ok(from[k], rows[k])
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
            rows.take(m).flatten(),
            from.take(m).flatten(),
            before,
            rows[m],
            from[m],
            last,
            want,
            ok,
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
    let froms = Seq::new(n, |l: int| chosen(src.len(), hit(l)).map_values(|j: int| (l, src[j])));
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
        let both = |j: int| paired(one.row, right[j].row, Clash::Left);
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
            src.len(),
            hit(l),
            |j: int| (l, src[j]),
            both,
            |p: (int, int)| wants(l, p),
            ok,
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
            assert forall|p: (int, int)| #[trigger]
                want(p) == (paired_want(p) || without_want(p)) by {}
            lemma_covers_both(
                cols(pairs),
                froms.flatten(),
                paired_want,
                cols(without),
                without_from,
                without_want,
                want,
                ok,
            );
            assert(cols(all) =~= cols(pairs) + cols(without));
        } else {
            assert forall|p: (int, int)| #[trigger]
                first_two(p) == (paired_want(p) || without_want(p)) by {}
            lemma_covers_both(
                cols(pairs),
                froms.flatten(),
                paired_want,
                cols(without),
                without_from,
                without_want,
                first_two,
                ok,
            );
            assert forall|p: (int, int)| !(#[trigger] first_two(p) && others_want(p)) by {}
            assert forall|p: (int, int)| #[trigger]
                want(p) == (first_two(p) || others_want(p)) by {}
            lemma_covers_both(
                cols(pairs) + cols(without),
                froms.flatten() + without_from,
                first_two,
                cols(others),
                others_from,
                others_want,
                want,
                ok,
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
    assert forall|p: (int, int)| #[trigger]
        is_pair(s, of, i, a, sub, turn, p) implies from.contains(p) by {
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
proof fn lemma_alone_row(s: Hunted, of: Branch, left: Seq<Record>, sub: Flow, r: int, row: Record)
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
    exists|j: int|
        0 <= j < src.len() && key_at(rows, keys, #[trigger] src[j]) == key_at(rows, keys, r)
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
    assert forall|x: int| turn.to_set().contains(x) implies #[trigger] all.contains(x) by {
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
            0 <= j < src.len() && matched(s, branch, first, keys, left[l], sub, #[trigger] src[j])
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
            0 <= j < src.len() && matched(s, branch, first, keys, left[l], sub, #[trigger] src[j])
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
    assert forall|row: Record|
        as_keys(#[trigger] ones(key_values(keys)(row))) == as_keys(key_values(keys)(row)) by {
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
    assert forall|r: int| 0 <= r < rows.len() implies #[trigger] has_first(
        rows,
        keys,
        picks,
        r,
    ) by {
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
proof fn lemma_one_more(s: Hunted, of: Join, i: int, left: Tuples, sub: Flow, out: Tuples)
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

// ---- What the nodes are read as
/// Whether the keys of a `join` are the columns `first` of one side and `keys` of the other, a
/// missing one matching a missing one and a list being one value.
pub open spec fn on_says(on: Keys<(Term, Term)>, first: Seq<String>, keys: Seq<String>) -> bool {
    &&& on.of().len() == first.len() == keys.len()
    &&& forall|k: int|
        0 <= k < first.len() ==> reads_column((#[trigger] on.of()[k]).0, first[k]@) && reads_column(
            on.of()[k].1,
            keys[k]@,
        )
    &&& on.options() == if first.len() == 0 {
        Seq::<(Text, formal::Json)>::empty()
    } else {
        seq![("missing_key"@, MissingKey::Same.formal()), ("list_key"@, ListKey::Whole.formal())]
    }
}

/// The members of a `join`.
pub open spec fn join_members(
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
) -> Seq<(Text, formal::Json)> {
    seq![("kind"@, kind.formal()), ("left"@, left), ("right"@, right), ("on"@, each_equal(on.of()))]
        + on.options()
}

/// Whether a plan is the `join` that is written.
pub open spec fn is_join(
    w: World,
    p: means::Plan,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
) -> bool {
    p matches means::Plan::Join {
        kind: k,
        left: l,
        right: r,
        on: said,
        missing,
        list,
        condition,
        names,
        clash,
    } && {
        &&& k == kind
        &&& says_plan(left, *l)
        &&& says_plan(right, *r)
        &&& said.len() == on.of().len()
        &&& forall|i: int|
            0 <= i < said.len() ==> says_term((#[trigger] on.of()[i]).0.formal(), said[i].0)
                && says_term(on.of()[i].1.formal(), said[i].1)
        &&& missing_is(w, missing, MissingKey::Same)
        &&& taken(w.env, list) is Whole
        &&& condition is None
        &&& names == Map::<Text, Text>::empty()
        &&& taken(w.env, clash) == Clash::Left
    }
}

/// A `join` is read as one.
#[verifier::spinoff_prover]
proof fn lemma_join_node(
    w: World,
    p: means::Plan,
    j: formal::Json,
    bare: formal::Json,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
    first: Seq<String>,
    keys: Seq<String>,
)
    requires
        on_says(on, first, keys),
        is_node(bare, "join"@, join_members(kind, left, right, on)),
        dressed(j, bare),
        says_plan(j, p),
    ensures
        is_join(w, p, kind, left, right, on),
{
    lemma_dressed_plan(j, bare, p);
    let members = join_members(kind, left, right, on);
    reveal_strlit("node");
    reveal_strlit("kind");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("on");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("where");
    reveal_strlit("names");
    reveal_strlit("clash");
    assert("node"@.len() == 4 && "kind"@.len() == 4 && "left"@.len() == 4 && "on"@.len() == 2);
    assert("right"@.len() == 5 && "where"@.len() == 5 && "names"@.len() == 5 && "clash"@.len()
        == 5);
    assert("missing_key"@.len() == 11 && "list_key"@.len() == 8);
    assert("node"@[0] == 'n' && "kind"@[0] == 'k' && "left"@[0] == 'l');
    assert("right"@[0] == 'r' && "where"@[0] == 'w' && "names"@[0] == 'n' && "clash"@[0] == 'c');
    assert(members[0].0 == "kind"@ && members[1].0 == "left"@ && members[2].0 == "right"@
        && members[3].0 == "on"@);
    if first.len() > 0 {
        assert(members.len() == 6 && members[4].0 == "missing_key"@ && members[5].0 == "list_key"@);
    } else {
        assert(members.len() == 4);
    }
    lemma_node(bare, "join"@, members);
    assert(get(bare, "kind"@) == Some(kind.formal()));
    assert(get(bare, "left"@) == Some(left));
    assert(get(bare, "right"@) == Some(right));
    assert(get(bare, "on"@) == Some(each_equal(on.of())));
    assert(get(bare, "where"@) is None);
    assert(get(bare, "names"@) is None);
    assert(get(bare, "clash"@) is None);
    lemma_join_says(bare, p);
    kind.lemma_reads();
    if let means::Plan::Join { on: said, missing, list, .. } = p {
        let written = each_equal(on.of())->List_0;
        assert forall|i: int| 0 <= i < said.len() implies says_term(
            (#[trigger] on.of()[i]).0.formal(),
            said[i].0,
        ) && says_term(on.of()[i].1.formal(), said[i].1) by {
            assert(written[i] == equal(on.of()[i]));
            assert(equal(on.of()[i])->List_0 =~= seq![
                on.of()[i].0.formal(),
                on.of()[i].1.formal(),
            ]);
        }
        if first.len() > 0 {
            assert(get(bare, "missing_key"@) == Some(MissingKey::Same.formal()));
            assert(get(bare, "list_key"@) == Some(ListKey::Whole.formal()));
            lemma_set::<MissingKey>(MissingKey::Same, missing->0);
            lemma_set::<ListKey>(ListKey::Whole, list);
        } else {
            assert(get(bare, "missing_key"@) is None);
            assert(get(bare, "list_key"@) is None);
        }
    }
}

/// The key terms of a `join` give the values of its keys.
proof fn lemma_join_terms(
    w: World,
    p: means::Plan,
    kind: JoinKind,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
    first: Seq<String>,
    keys: Seq<String>,
)
    requires
        on_says(on, first, keys),
        is_join(w, p, kind, left, right, on),
    ensures
        p matches means::Plan::Join { on: said, .. } && {
            &&& forall|here: Scope, k: int|
                0 <= k < said.len() ==> #[trigger] gives(
                    w,
                    said[k].0,
                    here,
                    key_values(first)(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                0 <= k < said.len() ==> #[trigger] gives(
                    w,
                    said[k].1,
                    here,
                    key_values(keys)(here.row)[k],
                )
        },
{
    if let means::Plan::Join { on: said, .. } = p {
        assert forall|here: Scope, k: int| 0 <= k < said.len() implies #[trigger] gives(
            w,
            said[k].0,
            here,
            key_values(first)(here.row)[k],
        ) by {
            let term = on.of()[k].0;
            assert(says_term(term.formal(), said[k].0));
            assert(worth(w, term, here, one(cell(here.row, first[k]@))));
        }
        assert forall|here: Scope, k: int| 0 <= k < said.len() implies #[trigger] gives(
            w,
            said[k].1,
            here,
            key_values(keys)(here.row)[k],
        ) by {
            let term = on.of()[k].1;
            assert(reads_column(on.of()[k].0, first[k]@));
            assert(says_term(on.of()[k].0.formal(), said[k].0));
            assert(says_term(term.formal(), said[k].1));
            assert(worth(w, term, here, one(cell(here.row, keys[k]@))));
        }
    }
}

/// With no new names, a right row keeps its columns.
proof fn lemma_unrenamed(row: Record)
    ensures
        renamed(row, Map::<Text, Text>::empty()) == row,
{
    let names = Map::<Text, Text>::empty();
    lemma_none_moved(row);
    let others = row.filter(|c: (Text, Value)| !names.contains_key(c.0));
    assert(others == row);
    assert(moved(row, names) =~= Record::empty());
    assert(Record::empty().filter(
        |c: (Text, Value)| !(value_at(Record::empty(), c.0) is Missing) || !holds(others, c.0),
    ) =~= Record::empty()) by {
        reveal(Seq::filter);
    }
}

proof fn lemma_none_moved(row: Record)
    ensures
        row.filter(|c: (Text, Value)| !Map::<Text, Text>::empty().contains_key(c.0)) == row,
        row.filter(|c: (Text, Value)| Map::<Text, Text>::empty().contains_key(c.0)).len() == 0,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_none_moved(row.drop_last());
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// The rows of a `join` of this kind that keeps what `keeps` says.
pub open spec fn kind_of_keeps(keeps: Keeps) -> JoinKind {
    match keeps {
        Keeps::None => JoinKind::Inner,
        Keeps::Left => JoinKind::Left,
        Keeps::Both => JoinKind::Full,
    }
}

/// What the `join` gives of the rows of its two sides.
#[verifier::spinoff_prover]
proof fn lemma_join_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    keeps: Keeps,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
    first: Seq<String>,
    keys: Seq<String>,
    a: Tuples,
    b: Tuples,
)
    requires
        on_says(on, first, keys),
        is_join(w, p, kind_of_keeps(keeps), left, right, on),
        gives_table(w, *p->Join_left, at.part(0)) == Ok::<Tuples, Stop>(a),
        gives_table(w, *p->Join_right, at.part(1)) == Ok::<Tuples, Stop>(b),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            step_rows(keeps, a, b, b, key_values(first), key_values(keys)),
        ),
{
    let (lv, rv) = (key_values(first), key_values(keys));
    let good = |row: Record| true;
    lemma_join_terms(w, p, kind_of_keeps(keeps), left, right, on, first, keys);
    lemma_join_tables(w, p, at, MissingKey::Same, lv, rv, good, good);
    let names = Map::<Text, Text>::empty();
    let clash = Clash::Left;
    // The pairs, with no new names.
    let pairs = pairs_of(MissingKey::Same, a, b, lv, rv, clash);
    assert(all_pairs(MissingKey::Same, a, b, lv, rv, names, clash) =~= pairs) by {
        let one = Seq::new(
            a.len(),
            |i: int|
                kept(
                    b,
                    |row: Record| is_pair_of(MissingKey::Same, lv(a[i].row), rv(row)),
                ).map_values(
                    |r: Tuple|
                        Tuple {
                            row: paired(a[i].row, renamed(r.row, names), clash),
                            behind: a[i].behind.union(r.behind),
                        },
                ),
        );
        let other = Seq::new(a.len(), |i: int| pairs_for(MissingKey::Same, a[i], b, lv, rv, clash));
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] one[i] == other[i] by {
            let test = |row: Record| is_pair_of(MissingKey::Same, lv(a[i].row), rv(row));
            assert forall|r: Tuple| #[trigger] renamed(r.row, names) == r.row by {
                lemma_unrenamed(r.row);
            }
            assert(one[i] =~= other[i]);
        }
        assert(one =~= other);
    }
    // The rows of the right alone.
    let alone = right_without(MissingKey::Same, a, b, lv, rv, names);
    assert(alone =~= without_pair(MissingKey::Same, b, a, rv, lv)) by {
        let one = |row: Record|
            !is_out(MissingKey::Same, rv(row)) && !has_left(MissingKey::Same, rv(row), a, lv);
        let other = |row: Record|
            !is_out(MissingKey::Same, rv(row)) && !has_pair(MissingKey::Same, rv(row), a, lv);
        assert forall|row: Record| #[trigger] one(row) == other(row) by {
            if has_left(MissingKey::Same, rv(row), a, lv) {
                let i = choose|i: int|
                    0 <= i < a.len() && is_pair_of(
                        MissingKey::Same,
                        #[trigger] lv(a[i].row),
                        rv(row),
                    );
                assert(is_pair_of(MissingKey::Same, rv(row), lv(a[i].row)));
            }
            if has_pair(MissingKey::Same, rv(row), a, lv) {
                let i = choose|i: int|
                    0 <= i < a.len() && is_pair_of(
                        MissingKey::Same,
                        rv(row),
                        #[trigger] lv(a[i].row),
                    );
                assert(is_pair_of(MissingKey::Same, lv(a[i].row), rv(row)));
            }
        }
        assert(one =~= other);
        let kept_rows = kept(b, one);
        assert forall|i: int| 0 <= i < kept_rows.len() implies Tuple {
            row: renamed((#[trigger] kept_rows[i]).row, names),
            behind: kept_rows[i].behind,
        } == kept_rows[i] by {
            lemma_unrenamed(kept_rows[i].row);
        }
    }
}

/// What the `anti` join of the rows of the right that none of the left is a pair with gives.
proof fn lemma_anti_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
    first: Seq<String>,
    keys: Seq<String>,
    a: Tuples,
    b: Tuples,
)
    requires
        on_says(on, first, keys),
        is_join(w, p, JoinKind::Anti, left, right, on),
        gives_table(w, *p->Join_left, at.part(0)) == Ok::<Tuples, Stop>(a),
        gives_table(w, *p->Join_right, at.part(1)) == Ok::<Tuples, Stop>(b),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, Stop>(
            without_pair(MissingKey::Same, a, b, key_values(first), key_values(keys)),
        ),
{
    let good = |row: Record| true;
    lemma_join_terms(w, p, JoinKind::Anti, left, right, on, first, keys);
    lemma_join_exists(w, p, at, MissingKey::Same, key_values(first), key_values(keys), good, good);
}

/// Whether a plan is the other with these columns alone, or the other where none are named.
pub open spec fn without_says(
    j: formal::Json,
    from: formal::Json,
    names: Option<Seq<String>>,
) -> bool {
    match names {
        None => j == from,
        Some(names) => exists|bare: formal::Json|
            #![trigger dressed(j, bare)]
            dressed(j, bare) && is_node(
                bare,
                "map"@,
                seq![
                    ("input"@, from),
                    ("set"@, each_pair(Seq::<(String, Term)>::empty())),
                    ("keep"@, each(names)),
                ],
            ),
    }
}

/// What it gives of the rows of the other.
#[verifier::spinoff_prover]
proof fn lemma_without(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    from: formal::Json,
    names: Option<Seq<String>>,
) -> (r: (means::Plan, Scope))
    requires
        without_says(j, from, names),
        says_plan(j, p),
        plain(at),
    ensures
        says_plan(from, r.0),
        plain(r.1),
        gives_table(w, r.0, r.1) matches Ok(rows) ==> (gives_table(w, p, at) matches Ok(out)
            && out.len() == rows.len() && forall|k: int|
            0 <= k < rows.len() ==> projected(names, rows[k].row, (#[trigger] out[k]).row)),
{
    match names {
        None => (p, at),
        Some(names) => {
            let set = Seq::<(String, Term)>::empty();
            let bare = choose|bare: formal::Json|
                #![trigger dressed(j, bare)]
                dressed(j, bare) && is_node(
                    bare,
                    "map"@,
                    seq![("input"@, from), ("set"@, each_pair(set)), ("keep"@, each(names))],
                );
            let members = seq![("input"@, from), ("set"@, each_pair(set)), ("keep"@, each(names))];
            lemma_dressed_plan(j, bare, p);
            reveal_strlit("node");
            reveal_strlit("input");
            reveal_strlit("set");
            reveal_strlit("keep");
            reveal_strlit("keep_like");
            reveal_strlit("drop");
            reveal_strlit("drop_like");
            assert("input"@.len() == 5 && "node"@.len() == 4 && "set"@.len() == 3 && "keep"@.len()
                == 4 && "drop"@.len() == 4);
            assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
            assert("keep_like"@.len() == 9 && "drop_like"@.len() == 9);
            assert("keep_like"@[0] == 'k' && "drop_like"@[0] == 'd');
            assert(members[0].0 == "input"@ && members[1].0 == "set"@ && members[2].0 == "keep"@);
            lemma_node(bare, "map"@, members);
            assert(get(bare, "input"@) == Some(from));
            assert(get(bare, "set"@) == Some(each_pair(set)));
            assert(get(bare, "keep"@) == Some(each(names)));
            assert(get(bare, "keep_like"@) is None);
            assert(get(bare, "drop"@) is None);
            assert(get(bare, "drop_like"@) is None);
            lemma_map_says(bare, p);
            if let means::Plan::Map { input, set: built, keep, drop } = p {
                let below = at.part(0);
                assert(each_pair(set)->List_0 =~= Seq::empty());
                assert(built.len() == 0);
                let of = keep->0;
                assert(of.names =~= texts_of(names)) by {
                    assert(form::names(each(names)) == Some(of.names));
                    let all = each(names)->List_0;
                    assert forall|i: int| 0 <= i < names.len() implies #[trigger] of.names[i]
                        == names[i]@ by {
                        assert(all[i] == formal::Json::Str(names[i]@));
                    }
                }
                assert(of.like =~= Seq::empty());
                assert(drop.names =~= Seq::empty() && drop.like =~= Seq::empty());
                assert(keep == kept_only(Some(texts_of(names))));
                assert(drop == none());
                if let Ok(rows) = gives_table(w, *input, below) {
                    let values = |row: Record| Seq::<Value>::empty();
                    let good = |row: Record| true;
                    lemma_map_on(w, p, at, values, good);
                    let out = gives_table(w, p, at)->Ok_0;
                    assert forall|k: int| 0 <= k < rows.len() implies projected(
                        Some(names),
                        rows[k].row,
                        (#[trigger] out[k]).row,
                    ) by {
                        let row = rows[k].row;
                        let stay = staying(row, keep, drop);
                        assert(Seq::new(built.len(), |i: int| (built[i].0, values(row)[i]))
                            =~= Record::empty());
                        assert(over(stay, Record::empty()) == stay);
                        assert(out[k].row == stay);
                        assert forall|name: Text|
                            {
                                &&& #[trigger] holds(stay, name) == (holds(row, name) && texts_of(
                                    names,
                                ).contains(name))
                                &&& value_at(stay, name) == if texts_of(names).contains(name) {
                                    value_at(row, name)
                                } else {
                                    Value::Missing
                                }
                            } by {
                            lemma_staying_value(row, Some(texts_of(names)), name);
                        }
                    }
                }
                (*input, below)
            } else {
                (p, at)
            }
        },
    }
}

// ---- The `keep` of one row of each key
/// The members of that `keep`.
pub open spec fn keep_members(from: formal::Json, per: Keys<Term>, order: Order) -> Seq<
    (Text, formal::Json),
> {
    seq![("input"@, from), ("n"@, by_whom(1u32.formal(), From::Engine)), ("per"@, each(per.of()))]
        + per.options() + seq![("order"@, order.formal())]
}

/// Whether `per` are the columns `keys`, a missing one matching a missing one.
pub open spec fn per_says(per: Keys<Term>, keys: Seq<String>) -> bool {
    &&& per.of().len() == keys.len()
    &&& forall|k: int| 0 <= k < keys.len() ==> reads_column(#[trigger] per.of()[k], keys[k]@)
    &&& per.options() == if keys.len() == 0 {
        Seq::<(Text, formal::Json)>::empty()
    } else {
        seq![("missing_key"@, MissingKey::Same.formal())]
    }
}

/// Whether a plan is that `keep` of another, with its place in the query.
pub open spec fn keeps_first(
    j: formal::Json,
    from: formal::Json,
    order: Order,
    keys: Seq<String>,
) -> bool {
    exists|per: Keys<Term>, bare: formal::Json|
        #![trigger is_node(bare, "keep"@, keep_members(from, per, order))]
        per_says(per, keys) && is_node(bare, "keep"@, keep_members(from, per, order)) && dressed(
            j,
            bare,
        )
}

/// The names that a plan is told to keep.
pub open spec fn listed_of(names: Option<&Vec<String>>) -> Option<Seq<String>> {
    match names {
        Some(names) => Some(names@),
        None => None,
    }
}

/// Whether a plan takes of each key the first row of `from`, without the columns of its order.
pub open spec fn first_says(
    j: formal::Json,
    from: formal::Json,
    order: Order,
    names: Option<Seq<String>>,
    keys: Seq<String>,
) -> bool {
    exists|kept: formal::Json|
        #![trigger keeps_first(kept, from, order, keys)]
        keeps_first(kept, from, order, keys) && without_says(j, kept, names)
}

/// That `keep` is read as one.
#[verifier::spinoff_prover]
proof fn lemma_keep_node(
    w: World,
    p: means::Plan,
    j: formal::Json,
    from: formal::Json,
    order: Order,
    per: Keys<Term>,
    bare: formal::Json,
    keys: Seq<String>,
)
    requires
        per_says(per, keys),
        is_node(bare, "keep"@, keep_members(from, per, order)),
        dressed(j, bare),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input, n, per: by, order: said, ties, past } && {
            &&& says_plan(from, *input)
            &&& taken(w.env, n) == 1
            &&& by.terms.len() == keys.len()
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term((#[trigger] per.of()[k]).formal(), by.terms[k])
            &&& by.missing matches Some(missing) ==> taken(w.env, missing) is Same
            &&& taken(w.env, by.list) is Whole
            &&& says_order(order.formal(), said)
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
        },
{
    lemma_dressed_plan(j, bare, p);
    let members = keep_members(from, per, order);
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3);
    assert("order"@.len() == 5 && "ties"@.len() == 4 && "past"@.len() == 4);
    assert("missing_key"@.len() == 11 && "list_key"@.len() == 8);
    assert("node"@[0] == 'n' && "ties"@[0] == 't' && "past"@[0] == 'p');
    assert("input"@[0] == 'i' && "order"@[0] == 'o');
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@);
    if keys.len() > 0 {
        assert(members.len() == 5 && members[3].0 == "missing_key"@ && members[4].0 == "order"@);
    } else {
        assert(members.len() == 4 && members[3].0 == "order"@);
    }
    let count = by_whom(1u32.formal(), From::Engine);
    assert(get(bare, "input"@) == Some(from) && get(bare, "n"@) == Some(count) && get(bare, "per"@)
        == Some(each(per.of())) && get(bare, "order"@) == Some(order.formal()) && get(
        bare,
        "ties"@,
    ) is None && get(bare, "past"@) is None && get(bare, "list_key"@) is None && (keys.len() > 0
        ==> get(bare, "missing_key"@) == Some(MissingKey::Same.formal())) && (keys.len() == 0
        ==> get(bare, "missing_key"@) is None)) by {
        lemma_node(bare, "keep"@, members);
        if keys.len() > 0 {
            assert(members[3].1 == MissingKey::Same.formal() && members[4].1 == order.formal());
        } else {
            assert(members[3].1 == order.formal());
        }
    }
    assert(get(bare, "node"@) == Some(formal::Json::Str("keep"@))) by {
        lemma_node(bare, "keep"@, members);
    }
    lemma_keep_says(bare, p);
    lemma_count(1u32, p->Keep_n);
    if let means::Plan::Keep { per: by, .. } = p {
        let all = each(per.of())->List_0;
        assert forall|k: int| 0 <= k < keys.len() implies says_term(
            (#[trigger] per.of()[k]).formal(),
            by.terms[k],
        ) by {
            assert(all[k] == per.of()[k].formal());
        }
        if keys.len() > 0 {
            lemma_set::<MissingKey>(MissingKey::Same, by.missing->0);
        }
    }
}

/// What that `keep` gives of the rows of its table: of each key the first in one order that
/// is the table's.
#[verifier::spinoff_prover]
proof fn lemma_keep_gives(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    from: formal::Json,
    order: Order,
    per: Keys<Term>,
    bare: formal::Json,
    keys: Seq<String>,
    plans: Names,
    hunting: Hunting,
    known: Knows,
    rows: Tuples,
) -> (r: (Seq<int>, Seq<int>))
    requires
        per_says(per, keys),
        is_node(bare, "keep"@, keep_members(from, per, order)),
        dressed(j, bare),
        says_plan(j, p),
        carries(w, plans),
        orders(order, plans, hunting, known),
        gives_table(w, *p->Keep_input, at.part(0)) == Ok::<Tuples, Stop>(rows),
    ensures
        is_order(r.0, rows.len()),
        is_sorted(
            rows,
            r.0,
            ways_of(hunted(ground(w), hunting), known),
            |row: Record| rank_of(hunted(ground(w), hunting), known, row),
        ),
        firsts(rows, keys, r.0, r.1),
        gives_table(w, p, at) == Ok::<Tuples, Stop>(those(rows, r.1)),
{
    lemma_keep_node(w, p, j, from, order, per, bare, keys);
    let s = hunted(ground(w), hunting);
    let lv = key_values(keys);
    let values = |row: Record| rank_of(s, known, row);
    let good = |row: Record| true;
    if let means::Plan::Keep { input, per: by, order: said, .. } = p {
        lemma_order(order, said);
        let ranks = said->Set_0;
        assert(directions(w.env, ranks) == ways_of(s, known));
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < by.terms.len() implies #[trigger] gives(
            w,
            by.terms[k],
            here,
            lv(here.row)[k],
        ) by {
            let term = per.of()[k];
            assert(reads_column(term, keys[k]@));
            assert(says_term(term.formal(), by.terms[k]));
            assert(worth(w, term, here, one(cell(here.row, keys[k]@))));
        }
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < ranks.len() implies #[trigger] gives(
            w,
            ranks[k].by,
            here,
            values(here.row)[k],
        ) by {
            lemma_order_key(order.0@[k], ranks[k]);
            assert(worth(w, order.0@[k].0, here, rank_of(s, known, here.row)[k]));
        }
        assert forall|row: Record| (#[trigger] values(row)).len() == ranks.len() by {}
        let of_key = keys_by(w.env, by, lv);
        assert forall|row: Record| #[trigger] of_key(row) == seq![ones(lv(row))] by {
            lemma_one_key_in(lv(row));
        }
        lemma_best_rows(w, p, at, lv, values, good);
        let out = gives_table(w, p, at)->Ok_0;
        let (groups, picks) = choose|groups: Seq<Group>, picks: Seq<int>| #[trigger]
            is_best_of_each(rows, of_key, directions(w.env, ranks), values, groups, picks, out);
        let turn = lemma_best_firsts(
            rows,
            keys,
            directions(w.env, ranks),
            values,
            of_key,
            groups,
            picks,
            out,
        );
        (turn, picks)
    } else {
        (Seq::empty(), Seq::empty())
    }
}

// ---- The two tables of a step
/// An order of the table is the meaning's, where the table stands as the plan's rows do.
proof fn lemma_in_turn(s: Hunted, known: Knows, rows: Tuples, sub: Flow, turn: Seq<int>)
    requires
        stands_as(sub, flow_of(s, known, rows)),
        is_order(turn, rows.len()),
        is_sorted(rows, turn, ways_of(s, known), |row: Record| rank_of(s, known, row)),
    ensures
        in_turn(sub, turn),
{
    let f = flow_of(s, known, rows);
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(#[trigger] stands(
        sub.ways,
        keys_of(sub.rows[turn[i]].rank),
        keys_of(sub.rows[turn[j]].rank),
        sub.ways.len(),
    ) is After) by {
        assert(0 <= turn[i] < rows.len() && 0 <= turn[j] < rows.len());
        assert(f.rows[turn[i]].rank == sub.rows[turn[i]].rank);
        assert(f.rows[turn[j]].rank == sub.rows[turn[j]].rank);
        assert(rows[turn[i]].row == rows[turn[i]].row);
    }
}

/// A table that has a number of rows has an order.
proof fn lemma_a_turn(f: Flow) -> (turn: Seq<int>)
    ensures
        in_turn(f, turn),
{
    let rows = Seq::new(
        f.rows.len(),
        |r: int| Tuple { row: seq![(Seq::<char>::empty(), Value::Int(r))], behind: Set::empty() },
    );
    let values = |row: Record| f.rows[row[0].1->Int_0].rank;
    let turn = lemma_some_order(rows, f.ways, values);
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(#[trigger] stands(
        f.ways,
        keys_of(f.rows[turn[i]].rank),
        keys_of(f.rows[turn[j]].rank),
        f.ways.len(),
    ) is After) by {
        assert(0 <= turn[i] < rows.len() && 0 <= turn[j] < rows.len());
        assert(values(rows[turn[i]].row) == f.rows[turn[i]].rank);
        assert(values(rows[turn[j]].row) == f.rows[turn[j]].rank);
    }
    turn
}

/// The rows of a `join` that takes every match, of the tables of its two sides.
proof fn lemma_every_step(s: Hunted, of: Join, i: int, left: Tuples, known: Knows, right: Tuples)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        of.every,
        joined_by(of, i)(s, flow_of(s, new_table(true), left)),
        given_by(of.queries@[i], false)(s, flow_of(s, known, right)),
    ensures
        joined_by(of, i + 1)(
            s,
            flow_of(
                s,
                new_table(true),
                step_rows(
                    of.keeps,
                    left,
                    right,
                    right,
                    key_values(of.on@[0]@),
                    key_values(of.on@[i]@),
                ),
            ),
        ),
{
    let branch = of.queries@[i];
    let sub = choose|sub: Flow| #[trigger]
        pipeline(s, branch.hunt, false, sub) && gives_rows(
            s,
            branch,
            sub,
            flow_of(s, known, right),
        );
    let turn = lemma_a_turn(sub);
    let src = Seq::new(sub.rows.len(), |j: int| j);
    lemma_right_rows(s, of, i, sub, known, right);
    lemma_every_partners(s, of, i, cols(left), sub, turn);
    assert(has_keys(of, i));
    assert forall|j: int| 0 <= j < right.len() implies stands_for(
        s,
        branch,
        of.on@[i]@,
        sub,
        src[j],
        (#[trigger] right[j]).row,
    ) by {
        assert(src[j] == j);
    }
    lemma_step(s, of, i, left, sub, turn, src, right, right);
    let out = step_rows(
        of.keeps,
        left,
        right,
        right,
        key_values(of.on@[0]@),
        key_values(of.on@[i]@),
    );
    lemma_one_more(s, of, i, left, sub, out);
}

/// The same of one that takes the first match: `right` is what the `keep` gives of the query's
/// table, without the columns of its order, and `alone` that table without them.
#[verifier::spinoff_prover]
proof fn lemma_first_step(
    s: Hunted,
    of: Join,
    i: int,
    left: Tuples,
    known: Knows,
    rows: Tuples,
    turn: Seq<int>,
    src: Seq<int>,
    names: Option<Seq<String>>,
    right: Tuples,
    alone: Tuples,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        !of.every,
        joined_by(of, i)(s, flow_of(s, new_table(true), left)),
        given_by(of.queries@[i], true)(s, flow_of(s, known, rows)),
        names matches Some(names) ==> texts_of(names) == given_names(of.queries@[i]),
        is_order(turn, rows.len()),
        is_sorted(rows, turn, ways_of(s, known), |row: Record| rank_of(s, known, row)),
        firsts(rows, of.on@[i]@, turn, src),
        right.len() == src.len(),
        forall|j: int|
            0 <= j < right.len() ==> projected(names, rows[src[j]].row, (#[trigger] right[j]).row),
        of.keeps is Both ==> alone.len() == rows.len() && forall|r: int|
            0 <= r < alone.len() ==> projected(names, rows[r].row, (#[trigger] alone[r]).row),
    ensures
        joined_by(of, i + 1)(
            s,
            flow_of(
                s,
                new_table(true),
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
    let keys = of.on@[i]@;
    let sub = choose|sub: Flow| #[trigger]
        pipeline(s, branch.hunt, false, sub) && gives_rows(s, branch, sub, flow_of(s, known, rows))
            && (true ==> stands_as(sub, flow_of(s, known, rows)));
    lemma_right_rows(s, of, i, sub, known, rows);
    lemma_in_turn(s, known, rows, sub, turn);
    assert(has_keys(of, i));
    assert forall|r: int| 0 <= r < rows.len() implies keyed_as(
        s,
        branch,
        keys,
        sub,
        r,
        (#[trigger] rows[r]).row,
    ) by {
        assert(stands_for(s, branch, keys, sub, r, rows[r].row));
    }
    lemma_first_partners(s, of, i, cols(left), sub, turn, src, rows);
    assert forall|j: int| 0 <= j < right.len() implies stands_for(
        s,
        branch,
        keys,
        sub,
        src[j],
        (#[trigger] right[j]).row,
    ) by {
        assert(0 <= src[j] < rows.len());
        assert(stands_for(s, branch, keys, sub, src[j], rows[src[j]].row));
        lemma_projected_stands(s, of, i, sub, src[j], names, rows[src[j]].row, right[j].row);
    }
    if of.keeps is Both {
        assert forall|r: int| 0 <= r < alone.len() implies stands_for(
            s,
            branch,
            keys,
            sub,
            r,
            (#[trigger] alone[r]).row,
        ) by {
            assert(stands_for(s, branch, keys, sub, r, rows[r].row));
            lemma_projected_stands(s, of, i, sub, r, names, rows[r].row, alone[r].row);
        }
    }
    lemma_step(s, of, i, left, sub, turn, src, right, alone);
    let out = step_rows(
        of.keeps,
        left,
        right,
        alone,
        key_values(of.on@[0]@),
        key_values(of.on@[i]@),
    );
    lemma_one_more(s, of, i, left, sub, out);
}

// ---- A plan under a name that is evaluated once
/// Every `ref` to the last plan of some names gives the one table that the plan does.
#[verifier::spinoff_prover]
proof fn lemma_once_read(
    w: World,
    p: means::Plan,
    at: Scope,
    r: formal::Json,
    name: Text,
    j: formal::Json,
    less: Names,
    more: Names,
    of: Hunting,
    known: Knows,
    may: spec_fn(Hunted, Flow) -> bool,
)
    requires
        flows(j, less, of, known, may),
        refers(r, name),
        has_all(more, less),
        more.plans == less.plans.push((name, j)),
        more.once == less.once.push(name),
        carries(w, more),
        says_plan(r, p),
        plain(at),
    ensures
        w.left > 0,
        gives_table(w, p, at) == once_table(w, (w.left - 1) as nat, name, RunId::Nth(0)),
        gives_table(w, p, at) matches Ok(rows) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), known, rows),
        ),
{
    lemma_a_ref(r, name, p);
    ref_is(w, p, at);
    let last = more.plans.len() - 1;
    assert(more.plans[last] == (name, j));
    assert(more.once[more.once.len() - 1] == name);
    assert(w.module.once.contains(name));
    assert(w.module.plans.contains_key(name) && says_plan(j, w.module.plans[name]));
    let deeper = w.deeper();
    lemma_deeper_carries(w, more, less);
    let there = Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] });
    assert(plain(there)) by {
        assert(there.elements =~= Map::<Text, Value>::empty());
    }
    lemma_flows_at(deeper, w.module.plans[name], there, j, less, of, known, may);
    let left = (w.left - 1) as nat;
    assert(World { left, ..w } == deeper);
    assert(once_table(w, left, name, at.site.run) == once_table(w, left, name, RunId::Nth(0)));
    assert(ground(deeper) == ground(w));
}

/// One `ref` deeper a module still has the plans before the last.
proof fn lemma_deeper_carries(w: World, more: Names, less: Names)
    requires
        carries(w, more),
        has_all(more, less),
        more.plans.len() == less.plans.len() + 1,
    ensures
        w.left > 0,
        carries(w.deeper(), less),
        ground(w.deeper()) == ground(w),
{
    let deeper = w.deeper();
    lemma_has_less(w, more, less);
    assert forall|i: int| 0 <= i < less.once.len() implies deeper.module.once.contains(
        #[trigger] less.once[i],
    ) by {
        assert(w.module.once.contains(less.once[i]));
    }
    assert forall|i: int| 0 <= i < less.plans.len() implies {
        let one = #[trigger] less.plans[i];
        deeper.module.plans.contains_key(one.0) && says_plan(one.1, deeper.module.plans[one.0])
    } by {
        assert(less.plans[i] == more.plans[i]);
    }
    assert forall|left: nat, name: Text, a: RunId, b: RunId|
        w.module.once.contains(name) && w.module.plans.contains_key(
            name,
        ) implies #[trigger] once_table(deeper, left, name, a) == #[trigger] once_table(
        deeper,
        left,
        name,
        b,
    ) by {
        assert(World { left, ..deeper } == World { left, ..w });
        assert(once_table(w, left, name, a) == once_table(w, left, name, b));
    }
}

// ---- What the plan of one query more gives
/// A `join` of the rows so far with a table that takes every match.
pub proof fn lemma_every_case(
    r: formal::Json,
    bare: formal::Json,
    left: formal::Json,
    right: formal::Json,
    on: Keys<(Term, Term)>,
    plans: Names,
    hunting: Hunting,
    of: Join,
    i: int,
    known: Knows,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        of.every,
        on_says(on, of.on@[0]@, of.on@[i]@),
        is_node(bare, "join"@, join_members(kind_of_keeps(of.keeps), left, right, on)),
        dressed(r, bare),
        flows(left, plans, hunting, new_table(true), joined_by(of, i)),
        flows(right, plans, hunting, known, given_by(of.queries@[i], false)),
    ensures
        flows(r, plans, hunting, new_table(true), joined_by(of, i + 1)),
{
    reveal(flows);
    let kind = kind_of_keeps(of.keeps);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, plans) && plain(at) && #[trigger] says_plan(r, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && joined_by(of, i + 1)(
        hunted(ground(w), hunting),
        flow_of(hunted(ground(w), hunting), new_table(true), rows),
    )) by {
        let s = hunted(ground(w), hunting);
        lemma_join_node(w, p, r, bare, kind, left, right, on, of.on@[0]@, of.on@[i]@);
        let l = *p->Join_left;
        let rr = *p->Join_right;
        assert(plain(at.part(0)) && plain(at.part(1)));
        lemma_flows_at(w, l, at.part(0), left, plans, hunting, new_table(true), joined_by(of, i));
        lemma_flows_at(
            w,
            rr,
            at.part(1),
            right,
            plans,
            hunting,
            known,
            given_by(of.queries@[i], false),
        );
        let a = gives_table(w, l, at.part(0))->Ok_0;
        let b = gives_table(w, rr, at.part(1))->Ok_0;
        lemma_join_gives(w, p, at, of.keeps, left, right, on, of.on@[0]@, of.on@[i]@, a, b);
        lemma_every_step(s, of, i, a, known, b);
    }
}

/// A `join` of the rows so far with the first of each key of a table, which keeps no row of
/// that table alone.
#[verifier::spinoff_prover]
pub proof fn lemma_first_case(
    r: formal::Json,
    bare: formal::Json,
    left: formal::Json,
    right: formal::Json,
    first: formal::Json,
    order: Order,
    names: Option<Seq<String>>,
    on: Keys<(Term, Term)>,
    plans: Names,
    hunting: Hunting,
    of: Join,
    i: int,
    known: Knows,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        !of.every,
        !(of.keeps is Both),
        on_says(on, of.on@[0]@, of.on@[i]@),
        first_says(first, right, order, names, of.on@[i]@),
        names matches Some(names) ==> texts_of(names) == given_names(of.queries@[i]),
        is_node(bare, "join"@, join_members(kind_of_keeps(of.keeps), left, first, on)),
        dressed(r, bare),
        flows(left, plans, hunting, new_table(true), joined_by(of, i)),
        flows(right, plans, hunting, known, given_by(of.queries@[i], true)),
        orders(order, plans, hunting, known),
    ensures
        flows(r, plans, hunting, new_table(true), joined_by(of, i + 1)),
{
    reveal(flows);
    let kind = kind_of_keeps(of.keeps);
    let keys = of.on@[i]@;
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, plans) && plain(at) && #[trigger] says_plan(r, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && joined_by(of, i + 1)(
        hunted(ground(w), hunting),
        flow_of(hunted(ground(w), hunting), new_table(true), rows),
    )) by {
        let s = hunted(ground(w), hunting);
        lemma_join_node(w, p, r, bare, kind, left, first, on, of.on@[0]@, keys);
        let l = *p->Join_left;
        let fp = *p->Join_right;
        assert(plain(at.part(0)) && plain(at.part(1)));
        lemma_flows_at(w, l, at.part(0), left, plans, hunting, new_table(true), joined_by(of, i));
        let a = gives_table(w, l, at.part(0))->Ok_0;
        let kept_j = choose|kept_j: formal::Json|
            #![trigger keeps_first(kept_j, right, order, keys)]
            keeps_first(kept_j, right, order, keys) && without_says(first, kept_j, names);
        let (kp, there) = lemma_without(w, fp, at.part(1), first, kept_j, names);
        let (per, keep_bare) = choose|per: Keys<Term>, keep_bare: formal::Json|
            #![trigger is_node(keep_bare, "keep"@, keep_members(right, per, order))]
            per_says(per, keys) && is_node(keep_bare, "keep"@, keep_members(right, per, order))
                && dressed(kept_j, keep_bare);
        lemma_keep_node(w, kp, kept_j, right, order, per, keep_bare, keys);
        let q = *kp->Keep_input;
        assert(plain(there.part(0)));
        lemma_flows_at(
            w,
            q,
            there.part(0),
            right,
            plans,
            hunting,
            known,
            given_by(of.queries@[i], true),
        );
        let rows = gives_table(w, q, there.part(0))->Ok_0;
        let (turn, src) = lemma_keep_gives(
            w,
            kp,
            there,
            kept_j,
            right,
            order,
            per,
            keep_bare,
            keys,
            plans,
            hunting,
            known,
            rows,
        );
        let b = gives_table(w, fp, at.part(1))->Ok_0;
        lemma_join_gives(w, p, at, of.keeps, left, first, on, of.on@[0]@, keys, a, b);
        assert forall|j: int| 0 <= j < b.len() implies projected(
            names,
            rows[src[j]].row,
            (#[trigger] b[j]).row,
        ) by {
            assert(those(rows, src)[j] == rows[src[j]]);
        }
        lemma_first_step(s, of, i, a, known, rows, turn, src, names, b, b);
    }
}

/// Whether a plan is a `ref` of this name, with its place in the query.
pub open spec fn refers_placed(j: formal::Json, name: Text) -> bool {
    exists|bare: formal::Json| #![trigger dressed(j, bare)] dressed(j, bare) && refers(bare, name)
}

/// A `union` of two plans as it is written.
pub open spec fn unites(j: formal::Json, one: formal::Json, other: formal::Json) -> bool {
    exists|bare: formal::Json|
        #![trigger dressed(j, bare)]
        dressed(j, bare) && is_node(
            bare,
            "union"@,
            seq![("inputs"@, formal::Json::List(seq![one, other]))],
        )
}

/// What it gives of the tables of the two.
#[verifier::spinoff_prover]
proof fn lemma_union_node(
    w: World,
    p: means::Plan,
    j: formal::Json,
    one: formal::Json,
    other: formal::Json,
)
    requires
        unites(j, one, other),
        says_plan(j, p),
    ensures
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2
            && says_plan(one, inputs[0]) && says_plan(other, inputs[1]),
{
    let list = formal::Json::List(seq![one, other]);
    let members = seq![("inputs"@, list)];
    let bare = choose|bare: formal::Json|
        #![trigger dressed(j, bare)]
        dressed(j, bare) && is_node(bare, "union"@, members);
    lemma_dressed_plan(j, bare, p);
    reveal_strlit("node");
    reveal_strlit("inputs");
    reveal_strlit("tag");
    assert("node"@.len() == 4 && "inputs"@.len() == 6 && "tag"@.len() == 3);
    assert(members[0].0 == "inputs"@);
    lemma_node(bare, "union"@, members);
    assert(get(bare, "inputs"@) == Some(list));
    assert(get(bare, "tag"@) is None);
    lemma_union_says(bare, p);
    if let means::Plan::Union { inputs, tag } = p {
        assert(list->List_0[0] == one && list->List_0[1] == other);
    }
}

/// What an outer `join` that takes one match is written as: `left` and `right` under names, the
/// rows of the first with the first matches of the second, and the rows of the second that none
/// of the first is a pair with.
pub ghost struct Outer {
    pub left: formal::Json,
    pub right: formal::Json,
    pub left_ref: formal::Json,
    pub right_ref: formal::Json,
    pub first: formal::Json,
    pub joined: formal::Json,
    pub joined_bare: formal::Json,
    pub right_again: formal::Json,
    pub right_alone: formal::Json,
    pub left_again: formal::Json,
    pub alone: formal::Json,
    pub alone_bare: formal::Json,
}

/// Whether the parts of an outer `join` are put together as they are written.
pub open spec fn is_outer(
    o: Outer,
    order: Order,
    names: Option<Seq<String>>,
    on: Keys<(Term, Term)>,
    back: Keys<(Term, Term)>,
    first_keys: Seq<String>,
    keys: Seq<String>,
) -> bool {
    &&& on_says(on, first_keys, keys)
    &&& on_says(back, keys, first_keys)
    &&& first_says(o.first, o.right_ref, order, names, keys)
    &&& is_node(o.joined_bare, "join"@, join_members(JoinKind::Left, o.left_ref, o.first, on))
    &&& dressed(o.joined, o.joined_bare)
    &&& without_says(o.right_alone, o.right_again, names)
    &&& is_node(
        o.alone_bare,
        "join"@,
        join_members(JoinKind::Anti, o.right_alone, o.left_again, back),
    )
    &&& dressed(o.alone, o.alone_bare)
}

/// An outer `join` that takes one match is one query more of the meaning's.
#[verifier::spinoff_prover]
pub proof fn lemma_outer_case(
    r: formal::Json,
    o: Outer,
    left_name: Text,
    right_name: Text,
    order: Order,
    names: Option<Seq<String>>,
    on: Keys<(Term, Term)>,
    back: Keys<(Term, Term)>,
    before: Names,
    mid: Names,
    plans: Names,
    hunting: Hunting,
    of: Join,
    i: int,
    known: Knows,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        !of.every,
        of.keeps is Both,
        is_outer(o, order, names, on, back, of.on@[0]@, of.on@[i]@),
        names matches Some(names) ==> texts_of(names) == given_names(of.queries@[i]),
        refers(o.left_ref, left_name),
        refers_placed(o.left_again, left_name),
        refers(o.right_ref, right_name),
        refers_placed(o.right_again, right_name),
        unites(r, o.joined, o.alone),
        has_all(mid, before),
        mid.plans == before.plans.push((left_name, o.left)),
        mid.once == before.once.push(left_name),
        has_all(plans, mid),
        plans.plans == mid.plans.push((right_name, o.right)),
        plans.once == mid.once.push(right_name),
        flows(o.left, before, hunting, new_table(true), joined_by(of, i)),
        flows(o.right, mid, hunting, known, given_by(of.queries@[i], true)),
        orders(order, plans, hunting, known),
    ensures
        flows(r, plans, hunting, new_table(true), joined_by(of, i + 1)),
{
    reveal(flows);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, plans) && plain(at) && #[trigger] says_plan(r, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && joined_by(of, i + 1)(
        hunted(ground(w), hunting),
        flow_of(hunted(ground(w), hunting), new_table(true), rows),
    )) by {
        lemma_outer_at(
            w,
            p,
            at,
            r,
            o,
            left_name,
            right_name,
            order,
            names,
            on,
            back,
            before,
            mid,
            plans,
            hunting,
            of,
            i,
            known,
        );
    }
}

/// The same of one plan at one place.
#[verifier::spinoff_prover]
proof fn lemma_outer_at(
    w: World,
    p: means::Plan,
    at: Scope,
    r: formal::Json,
    o: Outer,
    left_name: Text,
    right_name: Text,
    order: Order,
    names: Option<Seq<String>>,
    on: Keys<(Term, Term)>,
    back: Keys<(Term, Term)>,
    before: Names,
    mid: Names,
    plans: Names,
    hunting: Hunting,
    of: Join,
    i: int,
    known: Knows,
)
    requires
        1 <= i < of.queries@.len(),
        !join_is_box(of),
        !of.every,
        of.keeps is Both,
        is_outer(o, order, names, on, back, of.on@[0]@, of.on@[i]@),
        names matches Some(names) ==> texts_of(names) == given_names(of.queries@[i]),
        refers(o.left_ref, left_name),
        refers_placed(o.left_again, left_name),
        refers(o.right_ref, right_name),
        refers_placed(o.right_again, right_name),
        unites(r, o.joined, o.alone),
        has_all(mid, before),
        mid.plans == before.plans.push((left_name, o.left)),
        mid.once == before.once.push(left_name),
        has_all(plans, mid),
        plans.plans == mid.plans.push((right_name, o.right)),
        plans.once == mid.once.push(right_name),
        flows(o.left, before, hunting, new_table(true), joined_by(of, i)),
        flows(o.right, mid, hunting, known, given_by(of.queries@[i], true)),
        orders(order, plans, hunting, known),
        carries(w, plans),
        plain(at),
        says_plan(r, p),
    ensures
        gives_table(w, p, at) matches Ok(rows) && joined_by(of, i + 1)(
            hunted(ground(w), hunting),
            flow_of(hunted(ground(w), hunting), new_table(true), rows),
        ),
{
    let s = hunted(ground(w), hunting);
    let (first_keys, keys) = (of.on@[0]@, of.on@[i]@);
    let left_may = joined_by(of, i);
    let right_may = given_by(of.queries@[i], true);
    lemma_has_less(w, plans, mid);
    lemma_union_node(w, p, r, o.joined, o.alone);
    let (jp, ap) = (p->Union_inputs[0], p->Union_inputs[1]);
    let (at_j, at_a) = (input_at(at, 0), input_at(at, 1));
    assert(plain(at_j) && plain(at_a));
    // The first matches.
    lemma_join_node(
        w,
        jp,
        o.joined,
        o.joined_bare,
        JoinKind::Left,
        o.left_ref,
        o.first,
        on,
        first_keys,
        keys,
    );
    let (lp, fp) = (*jp->Join_left, *jp->Join_right);
    assert(plain(at_j.part(0)) && plain(at_j.part(1)));
    lemma_once_read(
        w,
        lp,
        at_j.part(0),
        o.left_ref,
        left_name,
        o.left,
        before,
        mid,
        hunting,
        new_table(true),
        left_may,
    );
    let a = gives_table(w, lp, at_j.part(0))->Ok_0;
    let kept_j = choose|kept_j: formal::Json|
        #![trigger keeps_first(kept_j, o.right_ref, order, keys)]
        keeps_first(kept_j, o.right_ref, order, keys) && without_says(o.first, kept_j, names);
    let (kp, there) = lemma_without(w, fp, at_j.part(1), o.first, kept_j, names);
    let (per, keep_bare) = choose|per: Keys<Term>, keep_bare: formal::Json|
        #![trigger is_node(keep_bare, "keep"@, keep_members(o.right_ref, per, order))]
        per_says(per, keys) && is_node(keep_bare, "keep"@, keep_members(o.right_ref, per, order))
            && dressed(kept_j, keep_bare);
    lemma_keep_node(w, kp, kept_j, o.right_ref, order, per, keep_bare, keys);
    let q = *kp->Keep_input;
    assert(plain(there.part(0)));
    lemma_once_read(
        w,
        q,
        there.part(0),
        o.right_ref,
        right_name,
        o.right,
        mid,
        plans,
        hunting,
        known,
        right_may,
    );
    let rows = gives_table(w, q, there.part(0))->Ok_0;
    let (turn, src) = lemma_keep_gives(
        w,
        kp,
        there,
        kept_j,
        o.right_ref,
        order,
        per,
        keep_bare,
        keys,
        plans,
        hunting,
        known,
        rows,
    );
    let b = gives_table(w, fp, at_j.part(1))->Ok_0;
    lemma_join_gives(w, jp, at_j, Keeps::Left, o.left_ref, o.first, on, first_keys, keys, a, b);
    // The rows of the right alone.
    lemma_join_node(
        w,
        ap,
        o.alone,
        o.alone_bare,
        JoinKind::Anti,
        o.right_alone,
        o.left_again,
        back,
        keys,
        first_keys,
    );
    let (wp, gp) = (*ap->Join_left, *ap->Join_right);
    assert(plain(at_a.part(0)) && plain(at_a.part(1)));
    let (again, here) = lemma_without(w, wp, at_a.part(0), o.right_alone, o.right_again, names);
    let right_bare = choose|bare: formal::Json|
        #![trigger dressed(o.right_again, bare)]
        dressed(o.right_again, bare) && refers(bare, right_name);
    lemma_dressed_plan(o.right_again, right_bare, again);
    lemma_once_read(
        w,
        again,
        here,
        right_bare,
        right_name,
        o.right,
        mid,
        plans,
        hunting,
        known,
        right_may,
    );
    let left_bare = choose|bare: formal::Json|
        #![trigger dressed(o.left_again, bare)]
        dressed(o.left_again, bare) && refers(bare, left_name);
    lemma_dressed_plan(o.left_again, left_bare, gp);
    lemma_once_read(
        w,
        gp,
        at_a.part(1),
        left_bare,
        left_name,
        o.left,
        before,
        mid,
        hunting,
        new_table(true),
        left_may,
    );
    let alone = gives_table(w, wp, at_a.part(0))->Ok_0;
    lemma_anti_gives(w, ap, at_a, o.right_alone, o.left_again, back, keys, first_keys, alone, a);
    // Together.
    let (lv, rv) = (key_values(first_keys), key_values(keys));
    let one = step_rows(Keeps::Left, a, b, b, lv, rv);
    let other = without_pair(MissingKey::Same, alone, a, rv, lv);
    let tables = seq![one, other];
    assert forall|k: int| 0 <= k < p->Union_inputs.len() implies #[trigger] gives_table(
        w,
        p->Union_inputs[k],
        input_at(at, k as nat),
    ) == Ok::<Tuples, Stop>(tables[k]) by {
        if k == 0 {
        } else {
            assert(k == 1);
        }
    }
    lemma_union_rows(w, p, at, tables);
    assert(tables.flatten() =~= one + other) by {
        seq![one].lemma_flatten_push(other);
        assert(seq![one].push(other) =~= tables);
        assert(seq![one] =~= Seq::<Tuples>::empty().push(one));
        Seq::<Tuples>::empty().lemma_flatten_push(one);
        assert(Seq::<Tuples>::empty().flatten() =~= Seq::empty());
    }
    assert(step_rows(of.keeps, a, b, alone, lv, rv) == one + other);
    assert forall|j: int| 0 <= j < b.len() implies projected(
        names,
        rows[src[j]].row,
        (#[trigger] b[j]).row,
    ) by {
        assert(those(rows, src)[j] == rows[src[j]]);
    }
    lemma_first_step(s, of, i, a, known, rows, turn, src, names, b, alone);
}

// ---- The first query, and the last
/// What the plan of the first query gives is what the first query of the join may.
pub proof fn lemma_first_query(j: formal::Json, names: Names, hunting: Hunting, of: Join)
    requires
        of.queries@.len() >= 1,
        flows(j, names, hunting, new_table(true), given_by(of.queries@[0], false)),
    ensures
        flows(j, names, hunting, new_table(true), joined_by(of, 1)),
{
    let may = given_by(of.queries@[0], false);
    assert forall|s: Hunted, f: Flow| #[trigger] may(s, f) implies joined_by(of, 1)(s, f) by {
        let sub = choose|sub: Flow| #[trigger]
            pipeline(s, of.queries@[0].hunt, false, sub) && gives_rows(s, of.queries@[0], sub, f)
                && (false ==> stands_as(sub, f));
        let (subs, steps) = (seq![sub], seq![records(f)]);
        assert forall|r: int| 0 <= r < steps[0].len() implies gives_row(
            s,
            of.queries@[0],
            subs[0],
            r,
            #[trigger] steps[0][r],
        ) by {
            assert(steps[0][r] == f.rows[r].cols);
        }
        assert(first_steps(s, of, 1, subs, steps));
    }
    lemma_less(j, names, hunting, new_table(true), may, joined_by(of, 1));
}

/// The rows after the last query are a new table of what the `join` may give.
pub proof fn lemma_last_query(j: formal::Json, names: Names, hunting: Hunting, of: Join)
    requires
        !join_is_box(of),
        flows(j, names, hunting, new_table(true), joined_by(of, of.queries@.len() as int)),
    ensures
        flows(j, names, hunting, new_table(true), from_start(Start::Join(of))),
{
    reveal(flows);
    let n = of.queries@.len() as int;
    let may = from_start(Start::Join(of));
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(j, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && may(
        hunted(ground(w), hunting),
        flow_of(hunted(ground(w), hunting), new_table(true), rows),
    )) by {
        let s = hunted(ground(w), hunting);
        let rows = gives_table(w, p, at)->Ok_0;
        let f = flow_of(s, new_table(true), rows);
        assert(joined_by(of, n)(s, f));
        let (subs, steps) = choose|subs: Seq<Flow>, steps: Seq<Seq<Record>>| #[trigger]
            first_steps(s, of, n, subs, steps) && steps[n - 1] == records(f);
        assert(join_steps(s, of, subs, steps));
        assert(has_rows(f, steps.last())) by {
            assert forall|k: int| 0 <= k < steps.last().len() implies alike(
                (#[trigger] f.rows[k]).cols,
                steps.last()[k],
            ) by {
                assert(steps.last()[k] == records(f)[k]);
            }
        }
        assert(is_new(f));
        assert(joined(s, of, subs, f));
        assert(all_given(s, of.queries@, subs));
        assert(some_tables(subs));
    }
}

// ---- What a `join` that is lowered has
/// Each name that the query at `i` gives is one that a command may give a column.
pub proof fn lemma_join_names(of: Join, i: int)
    requires
        !join_is_box(of),
        0 <= i < of.queries@.len(),
    ensures
        all_plain(given_names(of.queries@[i])),
{
    assert(has_keys(of, i));
    assert forall|j: int| 0 <= j < given_names(of.queries@[i]).len() implies is_plain(
        #[trigger] given_names(of.queries@[i])[j],
    ) by {}
}

// ---- Names for more plans
/// What is said of a plan of a query holds with names for more plans.
pub proof fn lemma_more_ranked(
    plan: Plan,
    order: Order,
    names: Option<Vec<String>>,
    less: Names,
    more: Names,
    hunting: Hunting,
    of: Branch,
    ordered: bool,
)
    requires
        is_ranked(plan, order, names, less, hunting, of, ordered),
        has_all(more, less),
    ensures
        is_ranked(plan, order, names, more, hunting, of, ordered),
{
    let known = choose|known: Knows| #[trigger]
        flows(plan.formal(), less, hunting, known, given_by(of, ordered)) && (ordered ==> orders(
            order,
            less,
            hunting,
            known,
        ));
    lemma_more_flows(plan.formal(), less, more, hunting, known, given_by(of, ordered));
    if ordered {
        lemma_more_orders(order, less, more, hunting, known);
    }
}

/// The same of an order.
pub proof fn lemma_more_orders(
    order: Order,
    less: Names,
    more: Names,
    hunting: Hunting,
    known: Knows,
)
    requires
        orders(order, less, hunting, known),
        has_all(more, less),
    ensures
        orders(order, more, hunting, known),
{
    assert forall|w: World| #[trigger] carries(w, more) implies carries(w, less) by {
        lemma_has_less(w, more, less);
    }
}

} // verus!
