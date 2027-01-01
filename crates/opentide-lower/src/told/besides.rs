//! What a `window` gives each row whose rows without a key stand alone, and whose aggregates are
//! known by what each says of some rows ([`Told`]).
//!
//! What is proved: each row of the input comes out once, with the values of the aggregates set
//! over it ([`besides`]). A row that lacks a key has none of them. To another one each aggregate
//! says of the rows of its frame, in the part of the rows with its key, which has one order
//! ([`lemma_besides`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{AggregateOf, aggregate};
use opentide_semantics::env::{Fate, Stop, Table, Tuple, is_order, taken};
use opentide_semantics::equation::window_is;
use opentide_semantics::keys::{
    Group, KeyedBy, Placed, RowKey, as_keys, grouped_by, keys_of, lacks, ordered, row_keys,
};
use opentide_semantics::meaning::{aggs as meant_aggs, by as meant_by, keyed};
use opentide_semantics::nodes;
use opentide_semantics::value::{Key, Record, over};
use opentide_semantics::words::{Dir, MissingKey, Place};
use vstd::prelude::*;

use super::repeated::{
    Told, are_groups, copies, each_told, is_there, lemma_joins_all, rows_of, times_of,
};
use super::rows::{directions, is_sorted, within};
use super::windowed::{lemma_keys_ones, lemma_one_key, lemma_whole_ways, ones};
use super::windows::{
    all_rows_are, frame_rows, lemma_framed, lemma_read, lemma_sorted_members, lemma_window_node,
    made_row, rows_alone,
};
use super::*;

verus! {

// ---- What is said
/// What the keys of a window read of a row, as one key.
pub open spec fn key_at(keys: spec_fn(Record) -> Seq<Value>, rows: Table, r: int) -> Seq<Key> {
    as_keys(keys(rows[r].row))
}

/// Whether a row has every key.
pub open spec fn has_all(keys: spec_fn(Record) -> Seq<Value>, rows: Table, r: int) -> bool {
    !lacks(ones(keys(rows[r].row)))
}

/// Whether these are the rows with a key, each once, in an order.
pub open spec fn is_part(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    k: Seq<Key>,
    part: Seq<int>,
) -> bool {
    &&& part.no_duplicates()
    &&& forall|j: int| #[trigger]
        part.contains(j) <==> 0 <= j < rows.len() && has_all(keys, rows, j) && key_at(keys, rows, j)
            == k
    &&& is_sorted(rows, part, ways, values)
}

/// The rows of the frame of a row at a place.
pub open spec fn framed_at(e: Env, frame: means::Frame, rows: Table, part: Seq<int>, i: int) -> Seq<
    int,
> {
    frame_rows(e, frame, rows, |row: Record| Value::Missing, part, i)
}

/// Whether these are the values of the aggregates beside a row.
pub open spec fn is_said_beside(
    e: Env,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    frame: means::Frame,
    told: Told,
    part: Seq<int>,
    r: int,
    said: Seq<Value>,
) -> bool {
    if has_all(keys, rows, r) {
        exists|i: int|
            0 <= i < part.len() && #[trigger] part[i] == r && forall|k: int|
                0 <= k < said.len() ==> told(
                    k,
                    rows,
                    framed_at(e, frame, rows, part, i),
                    #[trigger] said[k],
                )
    } else {
        forall|k: int| 0 <= k < said.len() ==> (#[trigger] said[k]) is Missing
    }
}

/// A row with the values of the aggregates.
pub open spec fn row_beside(row: Record, aggs: Seq<means::Aggregate>, said: Seq<Value>) -> Record {
    over(row, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])))
}

/// Whether a row comes out so.
pub open spec fn is_beside(
    e: Env,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    told: Told,
    part: Seq<int>,
    r: int,
    t: Tuple,
) -> bool {
    &&& t.behind == rows[r].behind
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && t.row == row_beside(rows[r].row, aggs, said) && is_said_beside(
            e,
            rows,
            keys,
            frame,
            told,
            part,
            r,
            said,
        )
}

/// Whether the rows come out so: `from` says which each was, and `parts` has the rows of a key in
/// their order.
pub open spec fn besides(
    e: Env,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    told: Told,
    from: Seq<int>,
    parts: spec_fn(Seq<Key>) -> Seq<int>,
    out: Table,
) -> bool {
    &&& out.len() == rows.len()
    &&& is_order(from, rows.len())
    &&& forall|i: int|
        0 <= i < out.len() ==> is_beside(
            e,
            rows,
            keys,
            aggs,
            frame,
            told,
            parts(key_at(keys, rows, from[i])),
            from[i],
            #[trigger] out[i],
        )
    &&& forall|r: int|
        0 <= r < rows.len() && #[trigger] has_all(keys, rows, r) ==> is_part(
            rows,
            keys,
            ways,
            values,
            key_at(keys, rows, r),
            parts(key_at(keys, rows, r)),
        )
}

// ---- The groups
/// The one key of a row, or none.
pub open spec fn key_if(keys: spec_fn(Record) -> Seq<Value>, rows: Table) -> spec_fn(int) -> Seq<
    Seq<Value>,
> {
    |r: int|
        if has_all(keys, rows, r) {
            seq![ones(keys(rows[r].row))]
        } else {
            Seq::empty()
        }
}

/// The numbers of the first `n` rows that lack a key.
pub open spec fn left_alone(keys: spec_fn(Record) -> Seq<Value>, rows: Table, n: nat) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else if has_all(keys, rows, n - 1) {
        left_alone(keys, rows, (n - 1) as nat)
    } else {
        left_alone(keys, rows, (n - 1) as nat).push(n - 1)
    }
}

/// They are those, each once.
proof fn lemma_left_alone(keys: spec_fn(Record) -> Seq<Value>, rows: Table, n: nat)
    ensures
        left_alone(keys, rows, n).no_duplicates(),
        forall|j: int| #[trigger]
            left_alone(keys, rows, n).contains(j) <==> 0 <= j < n && !has_all(keys, rows, j),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let before = left_alone(keys, rows, i as nat);
        lemma_left_alone(keys, rows, i as nat);
        if !has_all(keys, rows, i) {
            lemma_pushed(before, i);
        }
    }
}

/// One more number that was not there.
proof fn lemma_pushed(of: Seq<int>, x: int)
    requires
        of.no_duplicates(),
        !of.contains(x),
    ensures
        of.push(x).no_duplicates(),
        forall|j: int| #[trigger] of.push(x).contains(j) <==> of.contains(j) || j == x,
{
    let all = of.push(x);
    assert forall|j: int| #[trigger] all.contains(j) <==> of.contains(j) || j == x by {
        if of.contains(j) {
            let k = choose|k: int| 0 <= k < of.len() && of[k] == j;
            assert(all[k] == j);
        }
        assert(all[of.len() as int] == x);
        if all.contains(j) && j != x {
            let k = choose|k: int| 0 <= k < all.len() && all[k] == j;
            assert(of[k] == j);
        }
    }
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        if i < of.len() {
            assert(of.contains(of[i]));
        }
        if j < of.len() {
            assert(of.contains(of[j]));
        }
    }
}

/// The rows of a key, each once.
proof fn lemma_rows_of(keys: spec_fn(Record) -> Seq<Value>, rows: Table, n: nat, k: Seq<Key>)
    ensures
        rows_of(key_if(keys, rows), n, k).no_duplicates(),
        forall|j: int| #[trigger]
            rows_of(key_if(keys, rows), n, k).contains(j) <==> 0 <= j < n && has_all(keys, rows, j)
                && key_at(keys, rows, j) == k,
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        let one = key_if(keys, rows);
        let before = rows_of(one, i as nat, k);
        lemma_rows_of(keys, rows, i as nat, k);
        reveal_with_fuel(times_of, 2);
        lemma_keys_ones(keys(rows[i].row));
        let times = times_of(one(i), k);
        assert(one(i).len() > 0 ==> one(i).drop_last() =~= Seq::empty());
        if has_all(keys, rows, i) && key_at(keys, rows, i) == k {
            assert(times == 1);
            assert(before + copies(times, i) =~= before.push(i));
            lemma_pushed(before, i);
        } else {
            assert(times == 0);
            assert(before + copies(times, i) =~= before);
        }
    }
}

/// The key of a row, where one that lacks a key stands alone.
proof fn lemma_alone_keys(by: KeyedBy, values: Seq<Value>)
    requires
        by.list is Whole,
        by.missing is Alone || values.len() == 0,
    ensures
        keys_of(by, values) == seq![
            if lacks(ones(values)) {
                None
            } else {
                Some(ones(values))
            },
        ],
{
    lemma_whole_ways(by.list, values);
    let one = ones(values);
    lemma_one_key(one);
    if values.len() == 0 {
        assert(!lacks(one));
        super::windowed::lemma_one_present(one, |k: Seq<Value>| !lacks(k));
    }
    assert(keys_of(by, values) =~= seq![
        if lacks(ones(values)) {
            None
        } else {
            Some(ones(values))
        },
    ]);
}

/// The groups of the first `n` rows, and those that stand alone.
proof fn lemma_grouped(
    by: KeyedBy,
    rows: Table,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    n: nat,
)
    requires
        by.list is Whole,
        by.missing is Alone || forall|i: int|
            0 <= i < rows.len() ==> keys((#[trigger] rows[i]).row).len() == 0,
        n <= rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> row_keys(by, at.on(i as nat, (#[trigger] rows[i]).row)) == Ok::<
                Seq<RowKey>,
                Stop,
            >(keys_of(by, keys(rows[i].row))),
    ensures
        grouped_by(by, rows, at, n) matches Ok(found) && found.alone == left_alone(keys, rows, n)
            && are_groups(
            found.groups,
            |k: Seq<Key>| rows_of(key_if(keys, rows), n, k),
            |k: Seq<Value>| true,
        ),
    decreases n,
{
    let ks = key_if(keys, rows);
    let good = |k: Seq<Value>| true;
    let of = |k: Seq<Key>| rows_of(ks, n, k);
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_grouped(by, rows, at, keys, i);
        let before = grouped_by(by, rows, at, i)->Ok_0;
        let less = |k: Seq<Key>| rows_of(ks, i, k);
        assert(rows[i as int] == rows[i as int]);
        lemma_alone_keys(by, keys(rows[i as int].row));
        let found = keys_of(by, keys(rows[i as int].row));
        let more = |k: Seq<Key>| less(k) + copies(times_of(ks(i as int), k), i as int);
        assert(more =~= of);
        if has_all(keys, rows, i as int) {
            lemma_joins_all(before, less, good, ks(i as int), i as int);
            assert(ks(i as int).map_values(|k: Seq<Value>| Some(k)) =~= found);
        } else {
            reveal_with_fuel(opentide_semantics::keys::with_row, 2);
            assert(found.drop_last() =~= Seq::<RowKey>::empty());
            assert forall|k: Seq<Key>| #[trigger] of(k) == less(k) by {
                assert(copies(0, i as int) =~= Seq::empty());
                assert(less(k) + Seq::<int>::empty() =~= less(k));
            }
            assert(of =~= less);
        }
    }
}

// ---- One list of several
/// What a list of lists holds: each once, and what each list does.
proof fn lemma_flat_once(of: Seq<Seq<int>>)
    requires
        forall|g: int| 0 <= g < of.len() ==> (#[trigger] of[g]).no_duplicates(),
        forall|g: int, h: int, x: int|
            0 <= g < h < of.len() && #[trigger] of[g].contains(x) ==> !#[trigger] of[h].contains(x),
    ensures
        of.flatten().no_duplicates(),
        forall|x: int| #[trigger]
            of.flatten().contains(x) <==> exists|g: int|
                0 <= g < of.len() && (#[trigger] of[g]).contains(x),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::empty());
    } else {
        let (front, last) = (of.drop_last(), of.last());
        let n = of.len() - 1;
        assert(front.push(last) =~= of);
        front.lemma_flatten_push(last);
        assert forall|g: int| 0 <= g < front.len() implies (
        #[trigger] front[g]).no_duplicates() by {
            assert(front[g] == of[g]);
        }
        assert forall|g: int, h: int, x: int|
            0 <= g < h < front.len() && #[trigger] front[g].contains(
                x,
            ) implies !#[trigger] front[h].contains(x) by {
            assert(of[g].contains(x));
            assert(front[h] == of[h]);
        }
        lemma_flat_once(front);
        let before = front.flatten();
        assert(last == of[n]);
        assert forall|x: int| before.contains(x) implies !last.contains(x) by {
            let g = choose|g: int| 0 <= g < front.len() && (#[trigger] front[g]).contains(x);
            assert(of[g].contains(x));
            assert(!of[n].contains(x));
        }
        lemma_joined_once(before, last);
        assert forall|x: int| #[trigger]
            of.flatten().contains(x) <==> exists|g: int|
                0 <= g < of.len() && (#[trigger] of[g]).contains(x) by {
            if before.contains(x) {
                let g = choose|g: int| 0 <= g < front.len() && (#[trigger] front[g]).contains(x);
                assert(of[g].contains(x));
            }
            if last.contains(x) {
                assert(of[n].contains(x));
            }
            if exists|g: int| 0 <= g < of.len() && (#[trigger] of[g]).contains(x) {
                let g = choose|g: int| 0 <= g < of.len() && (#[trigger] of[g]).contains(x);
                if g < n {
                    assert(front[g].contains(x));
                }
            }
        }
    }
}

/// Two lists with nothing in common.
proof fn lemma_joined_once(a: Seq<int>, b: Seq<int>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|x: int| a.contains(x) ==> !b.contains(x),
    ensures
        (a + b).no_duplicates(),
        forall|x: int| #[trigger] (a + b).contains(x) <==> a.contains(x) || b.contains(x),
{
    let all = a + b;
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i]
        != all[j] by {
        if i < a.len() {
            assert(a.contains(a[i]));
        } else {
            assert(b.contains(b[i - a.len()]));
        }
        if j < a.len() {
            assert(a.contains(a[j]));
        } else {
            assert(b.contains(b[j - a.len()]));
        }
    }
    assert forall|x: int| #[trigger] all.contains(x) <==> a.contains(x) || b.contains(x) by {
        if a.contains(x) {
            let k = choose|k: int| 0 <= k < a.len() && a[k] == x;
            assert(all[k] == x);
        }
        if b.contains(x) {
            let k = choose|k: int| 0 <= k < b.len() && b[k] == x;
            assert(all[a.len() + k] == x);
        }
        if all.contains(x) {
            let k = choose|k: int| 0 <= k < all.len() && all[k] == x;
            if k < a.len() {
                assert(a[k] == x);
            } else {
                assert(b[k - a.len()] == x);
            }
        }
    }
}

/// What is so of each pair of two lists of lists is so of the lists made one.
proof fn lemma_flat_pairs(of: Seq<Seq<int>>, outs: Seq<Table>, so: spec_fn(int, Tuple) -> bool)
    requires
        of.len() == outs.len(),
        forall|g: int| 0 <= g < of.len() ==> (#[trigger] outs[g]).len() == of[g].len(),
        forall|g: int, i: int|
            0 <= g < of.len() && 0 <= i < of[g].len() ==> so(of[g][i], #[trigger] outs[g][i]),
    ensures
        outs.flatten().len() == of.flatten().len(),
        forall|i: int|
            0 <= i < of.flatten().len() ==> so(of.flatten()[i], #[trigger] outs.flatten()[i]),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::empty());
        assert(outs.flatten() =~= Seq::empty());
    } else {
        let n = of.len() - 1;
        let (a, b) = (of.drop_last(), outs.drop_last());
        assert(a.push(of.last()) =~= of);
        assert(b.push(outs.last()) =~= outs);
        a.lemma_flatten_push(of.last());
        b.lemma_flatten_push(outs.last());
        assert forall|g: int| 0 <= g < a.len() implies (#[trigger] b[g]).len() == a[g].len() by {
            assert(b[g] == outs[g]);
        }
        assert forall|g: int, i: int| 0 <= g < a.len() && 0 <= i < a[g].len() implies so(
            a[g][i],
            #[trigger] b[g][i],
        ) by {
            assert(b[g][i] == outs[g][i]);
        }
        lemma_flat_pairs(a, b, so);
        let (x, y) = (of.flatten(), outs.flatten());
        let m = a.flatten().len();
        assert(outs[n].len() == of[n].len());
        assert forall|i: int| 0 <= i < x.len() implies so(x[i], #[trigger] y[i]) by {
            if i < m {
                assert(y[i] == b.flatten()[i]);
            } else {
                assert(y[i] == outs[n][i - m]);
                assert(x[i] == of[n][i - m]);
            }
        }
    }
}

/// Numbers that are each below `n` once are an order of them.
proof fn lemma_is_order(of: Seq<int>, n: nat)
    requires
        of.no_duplicates(),
        forall|j: int| #[trigger] of.contains(j) <==> 0 <= j < n,
    ensures
        is_order(of, n),
{
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    of.unique_seq_to_set();
    assert(of.to_set() =~= all);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] of[i] < n by {
        assert(of.contains(of[i]));
    }
}

// ---- One row
/// Whether an aggregate reads the rows of its frame, and not a place.
pub open spec fn reads_frame(a: means::Aggregate) -> bool {
    !(a.agg is RowNumber) && !(a.agg is Rank) && !(a.agg is Lag) && !(a.agg is Lead)
}

/// What the node makes of the row at place `i` of a part.
#[verifier::spinoff_prover]
proof fn lemma_row_made(
    w: World,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    ways: Seq<opentide_semantics::keys::By>,
    rows: Table,
    turn: Seq<Placed>,
    i: int,
    at: Scope,
    top: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    told: Told,
    good: spec_fn(Record) -> bool,
)
    requires
        within(top, at),
        each_told(w, aggs, at, good, told),
        frame is All || frame is Rows,
        forall|k: int| 0 <= k < aggs.len() ==> reads_frame(#[trigger] aggs[k]),
        all_rows_are(rows, good),
        0 <= i < turn.len(),
        forall|j: int| 0 <= j < turn.len() ==> 0 <= (#[trigger] turn[j]).row < rows.len(),
        has_all(keys, rows, turn[i].row),
    ensures
        made_row(
            w.env,
            meant_aggs(w, aggs),
            opentide_semantics::meaning::frame(w, frame),
            ways,
            rows,
            turn,
            i,
            top,
        ) matches Ok(out) && out.len() == 1 && is_beside(
            w.env,
            rows,
            keys,
            aggs,
            frame,
            told,
            turn.map_values(|x: Placed| x.row),
            turn[i].row,
            out[0],
        ),
{
    let made = meant_aggs(w, aggs);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let part = turn.map_values(|x: Placed| x.row);
    let here = top.part(3).part(turn[i].row as nat);
    let span = |row: Record| Value::Missing;
    let f = |a: int|
        nodes::windowed(w.env, made[a], framing, ways, rows, turn, i, top.part(1).site, here);
    let n = aggs.len();
    let members = framed_at(w.env, frame, rows, part, i);
    reveal(opentide_semantics::meaning::aggs);
    assert(made.len() == n);
    assert(within(here, at));
    lemma_framed(w, frame, rows, turn, i, at, here.part(0), span, good);
    assert(super::repeated::all_in(rows, members, good)) by {
        assert forall|k: int| 0 <= k < members.len() implies 0 <= #[trigger] members[k]
            < rows.len() by {
            assert(part.contains(members[k])) by {
                lemma_framed_in(w.env, frame, rows, part, i, k);
            }
            let j = choose|j: int| 0 <= j < part.len() && part[j] == members[k];
            assert(0 <= turn[j].row < rows.len());
        }
    }
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) matches Ok(v) && told(
        k,
        rows,
        members,
        v,
    ) && made[k].agg.name == aggs[k].name by {
        reveal(opentide_semantics::meaning::agg);
        reveal(each_told);
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
        assert(made[k].agg == aggs[k]);
        assert(reads_frame(aggs[k]));
        assert(within(here.part(1), at));
        let got = aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            rows,
            members,
            top.part(1).site,
            here.part(1),
        );
        assert(got matches Ok(v) && told(k, rows, members, v));
        assert(f(k) == got);
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    let t = rows[turn[i].row];
    assert forall|k: int| 0 <= k < said.len() implies told(
        k,
        rows,
        members,
        #[trigger] said[k],
    ) by {
        assert(f(k) == Ok::<Value, Stop>(said[k]));
    }
    assert(Seq::new(made.len(), |a: int| (made[a].agg.name, said[a])) =~= Seq::new(
        n,
        |k: int| (aggs[k].name, said[k]),
    )) by {
        assert forall|k: int| 0 <= k < n implies (#[trigger] made[k]).agg.name == aggs[k].name by {
            assert(f(k) is Ok);
        }
    }
    assert(said.len() == n);
    assert(part[i] == turn[i].row);
    let out = Tuple { row: row_beside(t.row, aggs, said), ..t };
    assert(made_row(w.env, made, framing, ways, rows, turn, i, top) == Ok::<Table, Stop>(
        seq![out],
    ));
}

/// The rows of a frame are of its part.
pub proof fn lemma_framed_in(
    e: Env,
    frame: means::Frame,
    rows: Table,
    part: Seq<int>,
    i: int,
    k: int,
)
    requires
        frame is All || frame is Rows,
        0 <= k < framed_at(e, frame, rows, part, i).len(),
    ensures
        part.contains(framed_at(e, frame, rows, part, i)[k]),
{
    let some = framed_at(e, frame, rows, part, i);
    if let means::Frame::Rows(from, to) = frame {
        let first = match from {
            Some(a) => super::windows::held_to(i + a, part.len()),
            None => 0,
        };
        assert(some[k] == part[first + k]);
    } else {
        assert(some[k] == part[k]);
    }
}

// ---- The node
/// Each row stands alone or in one part, and once.
#[verifier::spinoff_prover]
proof fn lemma_all_once(
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    sides: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
    parts: spec_fn(Seq<Key>) -> Seq<int>,
    alone: Seq<int>,
    some: Seq<Seq<int>>,
)
    requires
        alone == left_alone(keys, rows, rows.len()),
        are_groups(
            groups,
            |k: Seq<Key>| rows_of(key_if(keys, rows), rows.len(), k),
            |k: Seq<Value>| true,
        ),
        forall|k: Seq<Key>| is_part(rows, keys, sides, values, k, #[trigger] parts(k)),
        some.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] some[g]) == parts(as_keys(groups[g].values)),
    ensures
        is_order(alone + some.flatten(), rows.len()),
{
    let n = rows.len();
    let ks = key_if(keys, rows);
    let key = |g: int| as_keys(groups[g].values);
    assert forall|g: int| 0 <= g < some.len() implies (#[trigger] some[g]).no_duplicates() by {
        assert(some[g] == parts(key(g)));
    }
    assert forall|g: int, h: int, x: int|
        0 <= g < h < some.len() && #[trigger] some[g].contains(
            x,
        ) implies !#[trigger] some[h].contains(x) by {
        assert(some[g] == parts(key(g)));
        assert(some[h] == parts(key(h)));
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
    }
    lemma_flat_once(some);
    lemma_left_alone(keys, rows, n);
    let from = alone + some.flatten();
    assert forall|x: int| #[trigger] alone.contains(x) implies !some.flatten().contains(x) by {
        if some.flatten().contains(x) {
            let g = choose|g: int| 0 <= g < some.len() && (#[trigger] some[g]).contains(x);
            assert(some[g] == parts(key(g)));
        }
    }
    lemma_joined_once(alone, some.flatten());
    assert forall|j: int| #[trigger] from.contains(j) <==> 0 <= j < n by {
        if some.flatten().contains(j) {
            let g = choose|g: int| 0 <= g < some.len() && (#[trigger] some[g]).contains(j);
            assert(some[g] == parts(key(g)));
        }
        if 0 <= j < n && has_all(keys, rows, j) {
            let k = key_at(keys, rows, j);
            let of_key = |k: Seq<Key>| rows_of(ks, n, k);
            lemma_rows_of(keys, rows, n, k);
            assert(of_key(k).contains(j));
            assert(of_key(k).len() > 0);
            assert(is_there(groups, k));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == k;
            assert(some[g] == parts(k));
            assert(some[g].contains(j));
        }
    }
    lemma_is_order(from, n);
}

/// The rows of a key, as the node has them in its order.
spec fn turn_of(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    here: Scope,
    k: Seq<Key>,
) -> Seq<Placed> {
    ordered(w.env, meant_by(w, of), rows, rows_of(key_if(keys, rows), rows.len(), k), here)->Ok_0
}

/// Their numbers.
spec fn numbers_of(turn: Seq<Placed>) -> Seq<int> {
    turn.map_values(|x: Placed| x.row)
}

/// They are the rows with the key, in the order.
#[verifier::spinoff_prover]
proof fn lemma_turn_of(
    w: World,
    of: Seq<means::OrderKey>,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    at: Scope,
    here: Scope,
    good: spec_fn(Record) -> bool,
    k: Seq<Key>,
)
    requires
        within(here, at),
        forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < of.len() ==> #[trigger] gives(
                w,
                of[k].by,
                here,
                values(here.row)[k],
            ),
        forall|row: Record| #[trigger] values(row).len() == of.len(),
        all_rows_are(rows, good),
    ensures
        ({
            let turn = turn_of(w, of, rows, keys, here, k);
            &&& ordered(
                w.env,
                meant_by(w, of),
                rows,
                rows_of(key_if(keys, rows), rows.len(), k),
                here,
            ) == Ok::<Seq<Placed>, Stop>(turn)
            &&& is_part(rows, keys, directions(w.env, of), values, k, numbers_of(turn))
            &&& forall|j: int|
                0 <= j < turn.len() ==> {
                    let r = (#[trigger] turn[j]).row;
                    0 <= r < rows.len() && has_all(keys, rows, r) && key_at(keys, rows, r) == k
                }
        }),
{
    hide(ordered);
    let members = rows_of(key_if(keys, rows), rows.len(), k);
    lemma_rows_of(keys, rows, rows.len(), k);
    assert forall|i: int| 0 <= i < members.len() implies 0 <= #[trigger] members[i]
        < rows.len() by {
        assert(members.contains(members[i]));
    }
    lemma_sorted_members(w, of, rows, members, at, here, values, good);
    let turn = turn_of(w, of, rows, keys, here, k);
    let part = numbers_of(turn);
    assert forall|j: int| 0 <= j < turn.len() implies part.contains((#[trigger] turn[j]).row) by {
        assert(part[j] == turn[j].row);
    }
}

/// What the node gives.
#[verifier::spinoff_prover]
pub proof fn lemma_besides(
    w: World,
    p: means::Plan,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    told: Told,
    good: spec_fn(Record) -> bool,
    rows: Table,
) -> (r: (Seq<int>, spec_fn(Seq<Key>) -> Seq<int>))
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.terms.len() > 0 ==> (partition.missing matches Some(m) && taken(
                w.env,
                m,
            ) is Alone)
            &&& taken(w.env, partition.list) is Whole
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < partition.terms.len()
                    ==> #[trigger] gives(w, partition.terms[k], here, keys(here.row)[k])
            &&& order is Set
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& before is None && after is None
            &&& frame is All || frame is Rows
            &&& forall|k: int| 0 <= k < aggs.len() ==> reads_frame(#[trigger] aggs[k])
            &&& each_told(w, aggs, at, good, told)
        },
        forall|row: Record| #[trigger] keys(row).len() == p->Window_partition.terms.len(),
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        table(w, *p->Window_input, at.part(0)) == Ok::<Table, Stop>(rows),
        all_rows_are(rows, good),
    ensures
        table(w, p, at) matches Ok(out) && besides(
            w.env,
            rows,
            keys,
            directions(w.env, p->Window_order->Set_0),
            values,
            p->Window_aggs,
            p->Window_frame,
            told,
            r.0,
            r.1,
            out,
        ),
{
    hide(grouped_by);
    hide(ordered);
    hide(is_beside);
    hide(are_groups);
    hide(is_part);
    window_is(w, p, at);
    let of = p->Window_order->Set_0;
    let (frame, aggs) = (p->Window_frame, p->Window_aggs);
    let top = at.part(9);
    let by = keyed(w, p->Window_partition);
    let here = top.part(1);
    lemma_node_groups(w, p->Window_partition, rows, at, keys, good);
    let found = grouped_by(by, rows, top.part(0), rows.len())->Ok_0;
    let parts = |k: Seq<Key>| numbers_of(turn_of(w, of, rows, keys, here, k));
    assert forall|k: Seq<Key>|
        is_part(rows, keys, directions(w.env, of), values, k, #[trigger] parts(k)) by {
        lemma_turn_of(w, of, rows, keys, values, at, here, good, k);
    }
    let (from, out) = lemma_made_rows(
        w,
        p,
        at,
        rows,
        keys,
        values,
        told,
        good,
        found.groups,
        found.alone,
        parts,
    );
    assert(opentide_semantics::meaning::ordering(w, p->Window_order) =~= meant_by(w, of)) by {
        reveal(opentide_semantics::meaning::ordering);
        reveal(opentide_semantics::meaning::by);
    }
    assert(opentide_semantics::meaning::says(w, p->Window_before) is None
        && opentide_semantics::meaning::says(w, p->Window_after) is None) by {
        reveal(opentide_semantics::meaning::says);
    }
    assert(table(w, p, at) == Ok::<Table, Stop>(out));
    (from, parts)
}

/// The rows that the node makes of its groups.
#[verifier::spinoff_prover]
proof fn lemma_made_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    values: spec_fn(Record) -> Seq<Value>,
    told: Told,
    good: spec_fn(Record) -> bool,
    groups: Seq<Group>,
    alone: Seq<int>,
    parts: spec_fn(Seq<Key>) -> Seq<int>,
) -> (r: (Seq<int>, Table))
    requires
        p matches means::Plan::Window { order, frame, aggs, .. } && {
            &&& order is Set
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < order->Set_0.len()
                    ==> #[trigger] gives(w, order->Set_0[k].by, here, values(here.row)[k])
            &&& frame is All || frame is Rows
            &&& forall|k: int| 0 <= k < aggs.len() ==> reads_frame(#[trigger] aggs[k])
            &&& each_told(w, aggs, at, good, told)
        },
        forall|row: Record| #[trigger] values(row).len() == p->Window_order->Set_0.len(),
        all_rows_are(rows, good),
        grouped_by(keyed(w, p->Window_partition), rows, at.part(9).part(0), rows.len()) == Ok::<
            opentide_semantics::keys::Groups,
            Stop,
        >(opentide_semantics::keys::Groups { groups, alone }),
        alone == left_alone(keys, rows, rows.len()),
        are_groups(
            groups,
            |k: Seq<Key>| rows_of(key_if(keys, rows), rows.len(), k),
            |k: Seq<Value>| true,
        ),
        forall|k: Seq<Key>|
            is_part(
                rows,
                keys,
                directions(w.env, p->Window_order->Set_0),
                values,
                k,
                #[trigger] parts(k),
            ),
        parts == (|k: Seq<Key>|
            numbers_of(turn_of(w, p->Window_order->Set_0, rows, keys, at.part(9).part(1), k))),
    ensures
        r.1.len() == rows.len(),
        is_order(r.0, rows.len()),
        forall|i: int|
            0 <= i < r.1.len() ==> is_beside(
                w.env,
                rows,
                keys,
                p->Window_aggs,
                p->Window_frame,
                told,
                parts(key_at(keys, rows, r.0[i])),
                r.0[i],
                #[trigger] r.1[i],
            ),
        nodes::window(
            w.env,
            rows,
            keyed(w, p->Window_partition),
            meant_by(w, p->Window_order->Set_0),
            opentide_semantics::meaning::frame(w, p->Window_frame),
            None,
            None,
            meant_aggs(w, p->Window_aggs),
            at.part(9),
        ) == Ok::<Table, Stop>(r.1),
{
    hide(grouped_by);
    hide(ordered);
    hide(made_row);
    hide(is_beside);
    hide(is_part);
    hide(rows_alone);
    let of = p->Window_order->Set_0;
    let (frame, aggs) = (p->Window_frame, p->Window_aggs);
    let top = at.part(9);
    let by = keyed(w, p->Window_partition);
    let ways = meant_by(w, of);
    let sides = directions(w.env, of);
    let framing = opentide_semantics::meaning::frame(w, frame);
    let made = meant_aggs(w, aggs);
    let n = rows.len();
    let here = top.part(1);
    let key = |g: int| as_keys(groups[g].values);
    let turns = Seq::new(groups.len(), |g: int| turn_of(w, of, rows, keys, here, key(g)));
    let some = Seq::new(groups.len(), |g: int| parts(key(g)));
    let outs = Seq::new(
        groups.len(),
        |g: int|
            Seq::new(
                turns[g].len(),
                |i: int| made_row(w.env, made, framing, ways, rows, turns[g], i, top)->Ok_0[0],
            ),
    );
    let so = |r: int, t: Tuple|
        is_beside(w.env, rows, keys, aggs, frame, told, parts(key_at(keys, rows, r)), r, t);
    assert(within(here, at));
    assert forall|g: int| 0 <= g < groups.len() implies ordered(
        w.env,
        ways,
        rows,
        (#[trigger] groups[g]).rows,
        here,
    ) == Ok::<Seq<Placed>, Stop>(turns[g]) && some[g].len() == turns[g].len() by {
        lemma_turn_of(w, of, rows, keys, values, at, here, good, key(g));
    }
    assert forall|g: int, i: int| 0 <= g < groups.len() && 0 <= i < turns[g].len() implies {
        &&& #[trigger] made_row(w.env, made, framing, ways, rows, turns[g], i, top) == Ok::<
            Table,
            Stop,
        >(seq![outs[g][i]])
        &&& so(some[g][i], outs[g][i])
    } by {
        let turn = turns[g];
        lemma_turn_of(w, of, rows, keys, values, at, here, good, key(g));
        lemma_row_made(w, aggs, frame, ways, rows, turn, i, at, top, keys, told, good);
        let out = made_row(w.env, made, framing, ways, rows, turn, i, top)->Ok_0;
        assert(out =~= seq![outs[g][i]]);
        assert(some[g][i] == turn[i].row);
    }
    assert(some.len() == groups.len() && outs.len() == groups.len());
    assert forall|g: int| 0 <= g < some.len() implies (#[trigger] outs[g]).len()
        == some[g].len() by {
        assert(groups[g] == groups[g]);
    }
    assert forall|g: int, i: int| 0 <= g < some.len() && 0 <= i < some[g].len() implies so(
        some[g][i],
        #[trigger] outs[g][i],
    ) by {
        assert(groups[g] == groups[g]);
        assert(made_row(w.env, made, framing, ways, rows, turns[g], i, top) is Ok);
    }
    lemma_window_node(w.env, rows, by, ways, framing, made, top, groups, alone, turns, outs);
    lemma_flat_pairs(some, outs, so);
    lemma_all_once(rows, keys, sides, values, groups, parts, alone, some);
    let from = alone + some.flatten();
    let out = rows_alone(rows, made, alone) + outs.flatten();
    assert(rows_alone(rows, made, alone).len() == alone.len()) by {
        reveal(rows_alone);
    }
    assert(out.len() == from.len());
    lemma_left_alone(keys, rows, n);
    assert forall|i: int| 0 <= i < out.len() implies so(from[i], #[trigger] out[i]) by {
        if i < alone.len() {
            let r = alone[i];
            assert(alone.contains(r));
            lemma_alone_row(
                w,
                rows,
                keys,
                aggs,
                frame,
                told,
                parts(key_at(keys, rows, r)),
                alone,
                i,
            );
        } else {
            assert(out[i] == outs.flatten()[i - alone.len()]);
        }
    }
    (from, out)
}

/// A row that stands alone has none of the values.
proof fn lemma_alone_row(
    w: World,
    rows: Table,
    keys: spec_fn(Record) -> Seq<Value>,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    told: Told,
    part: Seq<int>,
    alone: Seq<int>,
    i: int,
)
    requires
        0 <= i < alone.len(),
        !has_all(keys, rows, alone[i]),
    ensures
        is_beside(
            w.env,
            rows,
            keys,
            aggs,
            frame,
            told,
            part,
            alone[i],
            rows_alone(rows, meant_aggs(w, aggs), alone)[i],
        ),
{
    let made = meant_aggs(w, aggs);
    let r = alone[i];
    let said = Seq::new(aggs.len(), |k: int| Value::Missing);
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    assert(made.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)) =~= Seq::new(
        aggs.len(),
        |k: int| (aggs[k].name, said[k]),
    ));
    assert(said.len() == aggs.len());
}

/// The rows of the node by key.
#[verifier::spinoff_prover]
proof fn lemma_node_groups(
    w: World,
    partition: means::Keyed,
    rows: Table,
    at: Scope,
    keys: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        partition.terms.len() > 0 ==> (partition.missing matches Some(m) && taken(
            w.env,
            m,
        ) is Alone),
        taken(w.env, partition.list) is Whole,
        forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < partition.terms.len()
                ==> #[trigger] gives(w, partition.terms[k], here, keys(here.row)[k]),
        forall|row: Record| #[trigger] keys(row).len() == partition.terms.len(),
        all_rows_are(rows, good),
    ensures
        grouped_by(keyed(w, partition), rows, at.part(9).part(0), rows.len()) matches Ok(found)
            && found.alone == left_alone(keys, rows, rows.len()) && are_groups(
            found.groups,
            |k: Seq<Key>| rows_of(key_if(keys, rows), rows.len(), k),
            |k: Seq<Value>| true,
        ),
{
    reveal(keyed);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::missing_key);
    let by = keyed(w, partition);
    let top = at.part(9).part(0);
    assert forall|i: int| 0 <= i < rows.len() implies row_keys(
        by,
        top.on(i as nat, (#[trigger] rows[i]).row),
    ) == Ok::<Seq<RowKey>, Stop>(keys_of(by, keys(rows[i].row))) by {
        let here = top.on(i as nat, rows[i].row);
        let of = keys(here.row);
        assert(good(rows[i].row));
        assert(within(here, at));
        assert(by.terms.len() == partition.terms.len());
        assert forall|k: int| 0 <= k < by.terms.len() implies #[trigger] (by.terms[k])(
            here.part(k as nat),
        ) == Ok::<Value, Stop>(of[k]) by {
            let there = here.part(k as nat);
            assert(within(there, at));
            assert(gives(w, partition.terms[k], there, keys(there.row)[k]));
            reveal(gives);
            assert(alike(there, there));
        }
        lemma_read(by.terms, here, of);
    }
    lemma_grouped(by, rows, top, keys, rows.len());
}

} // verus!
