//! What a `sequence` finds whose steps each stand once, with nothing that rules an occurrence out:
//! no `where`, `forbid` or step's `within`, no `until`, not `settled`, and a `pick` of every
//! occurrence or of one for each key. Its occurrences are the ways to take one row of each step
//! that fit together, and its rows are theirs, in no order that anything says.
//!
//! An occurrence is spoken of as the numbers of its rows, one in the table of each step.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::each_row;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Run, Scope, Stop, Table, Tuple, behind, each, is_order, picked, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::extreme;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::{lemma_listed, lemma_over, lemma_with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{KeyedBy, as_keys, keys_of, place_of, places, read_all, row_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{prefixed, under};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Slot, StepOf, allowed, cut_off, end_of, entries,
    every, extends, fits, has_settled, near, none_forbidden, one_per_key, output, rows_of,
    sequence, slots, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, below, column, holds, in_order, key,
    lemma_one_is_the_same_key, one, over, place, texts, value_at, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, ListKey, MissingKey, PickKind, StepTies};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::windowed::{gathered, has_key, lemma_gathered_once, lemma_whole_keys, ones, values_of};
#[cfg(verus_keep_ghost)]
use super::{lemma_each, lemma_is_order};

verus! {

/// What the key terms of each step and the term of the order read of a row.
pub ghost struct Reading {
    /// The key of each step.
    pub keys: Seq<Seq<spec_fn(Record) -> Value>>,
    /// The time.
    pub time: spec_fn(Record) -> Value,
}

/// A step with nothing but its rows and its key.
pub open spec fn is_bare(step: StepOf) -> bool {
    &&& !step.forbid
    &&& step.condition is None
    &&& step.within is None
}

/// Whether a sequence is one of those that are spoken of here.
pub open spec fn is_plain(s: SequenceOf) -> bool {
    &&& s.steps.len() > 0
    &&& s.times.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < s.steps.len() ==> s.times[n] == 1 && is_bare(#[trigger] s.steps[n])
    &&& s.until is None
    &&& !s.settled
    &&& !(s.pick is Pending)
    &&& !(s.ties is Pick)
    &&& s.list is Whole
    &&& !(s.missing is Alone)
    &&& s.order.len() == 1
    &&& s.order[0].dir is Asc
}

/// Whether the terms of a sequence read this of a row, wherever they stand.
pub open spec fn reads_steps(s: SequenceOf, r: Reading) -> bool {
    &&& r.keys.len() == s.steps.len()
    &&& forall|n: int|
        0 <= n < s.steps.len() ==> (#[trigger] r.keys[n]).len() == s.steps[n].by.len()
    &&& forall|n: int, j: int, at: Scope|
        0 <= n < s.steps.len() && 0 <= j < s.steps[n].by.len() ==> #[trigger] (s.steps[n].by[j])(at)
            == Ok::<Value, Stop>((r.keys[n][j])(at.row))
    &&& forall|at: Scope| #[trigger] (s.order[0].term)(at) == Ok::<Value, Stop>((r.time)(at.row))
}

/// The values of the key of a row of a step.
pub open spec fn values(s: SequenceOf, r: Reading, n: int, i: int) -> Seq<Value> {
    values_of(r.keys[n], s.steps[n].table[i].row)
}

/// Whether it has a key, so that it is read at all.
pub open spec fn is_keyed(s: SequenceOf, r: Reading, n: int, i: int) -> bool {
    has_key(s.missing, values(s, r, n, i))
}

/// A row of a step as the sequence reads it.
pub open spec fn entry(s: SequenceOf, r: Reading, n: int, i: int) -> Entry {
    let t = s.steps[n].table[i];
    Entry {
        tuple: t,
        nth: i as nat,
        who: who(t),
        key: Shared::Is(as_keys(ones(values(s, r, n, i)))),
        at: one((r.time)(t.row)),
        place: seq![key((r.time)(t.row))],
    }
}

/// The entry of a row that has a key, and none of one that has none.
pub open spec fn entry_if(s: SequenceOf, r: Reading, n: int) -> spec_fn(int) -> Seq<Entry> {
    |i: int|
        if is_keyed(s, r, n, i) {
            seq![entry(s, r, n, i)]
        } else {
            Seq::empty()
        }
}

/// The rows of a step that are read.
pub open spec fn step_rows(s: SequenceOf, r: Reading, n: int) -> Seq<Entry> {
    gathered(s.steps[n].table.len(), entry_if(s, r, n))
}

/// Whether `a` may stand before `b`.
pub open spec fn in_turn(s: SequenceOf, a: Entry, b: Entry) -> bool {
    let stands = opentide_semantics::keys::places(s.order, a.place, b.place, s.order.len());
    ||| stands is Before
    ||| s.ties is Together && stands is Tied
    ||| s.reuse && a.who == b.who
}

/// What any two rows of one occurrence are to each other.
pub open spec fn pair_fits(s: SequenceOf, a: Entry, b: Entry) -> bool {
    &&& a.key == b.key
    &&& near(a, b, s.within, s.edge)
    &&& a.who == b.who ==> s.reuse
}

/// Whether `j` is the number of a row of the step `n` that is read.
pub open spec fn has_row(s: SequenceOf, r: Reading, n: int, j: int) -> bool {
    &&& 0 <= j < s.steps[n].table.len()
    &&& is_keyed(s, r, n, j)
}

/// Whether the rows of the steps `m` and `n` of an occurrence fit each other.
pub open spec fn pair_at(s: SequenceOf, r: Reading, one: Seq<int>, m: int, n: int) -> bool {
    pair_fits(s, entry(s, r, m, one[m]), entry(s, r, n, one[n]))
}

/// Whether the row of the step after `n` comes in turn.
pub open spec fn turn_at(s: SequenceOf, r: Reading, one: Seq<int>, n: int) -> bool {
    s.in_order ==> in_turn(s, entry(s, r, n, one[n]), entry(s, r, n + 1, one[n + 1]))
}

/// Whether rows of the first steps, one of each, fit together.
pub open spec fn fit(s: SequenceOf, r: Reading, one: Seq<int>) -> bool {
    &&& one.len() <= s.steps.len()
    &&& forall|n: int| 0 <= n < one.len() ==> has_row(s, r, n, #[trigger] one[n])
    &&& forall|m: int, n: int| 0 <= m < n < one.len() ==> #[trigger] pair_at(s, r, one, m, n)
    &&& forall|n: int| 0 <= n && n + 1 < one.len() ==> #[trigger] turn_at(s, r, one, n)
}

/// Whether two occurrences are of one key.
pub open spec fn same_key(s: SequenceOf, r: Reading, a: Seq<int>, b: Seq<int>) -> bool {
    entry(s, r, 0, a[0]).key == entry(s, r, 0, b[0]).key
}

/// The entries of an occurrence, or of its beginning.
pub open spec fn entries_of(s: SequenceOf, r: Reading, one: Seq<int>) -> Found {
    Seq::new(one.len(), |n: int| entry(s, r, n, one[n]))
}

/// The columns of the first `n` rows of an occurrence, each under its step's name.
pub open spec fn joined(s: SequenceOf, at: Seq<int>, n: nat) -> Record
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        over(
            joined(s, at, (n - 1) as nat),
            prefixed(s.steps[n - 1].name, s.steps[n - 1].table[at[n - 1]].row),
        )
    }
}

/// The rows of an occurrence.
pub open spec fn rows_at(s: SequenceOf, at: Seq<int>) -> Table {
    Seq::new(at.len(), |n: int| s.steps[n].table[at[n]])
}

/// When they were.
pub open spec fn times_at(s: SequenceOf, r: Reading, at: Seq<int>) -> Seq<Value> {
    Seq::new(at.len(), |n: int| one((r.time)(s.steps[n].table[at[n]].row)))
}

/// The time of the first of some rows in the order of a sequence, or of the last, where rows at
/// the same time have one time.
pub open spec fn end_time(s: SequenceOf, times: Seq<Value>, latest: bool) -> Value
    decreases times.len(),
{
    if times.len() <= 1 {
        times[0]
    } else {
        let best = end_time(s, times.drop_last(), latest);
        let stands = places(s.order, seq![key(times.last())], seq![key(best)], s.order.len());
        if (latest && stands is After) || (!latest && stands is Before) {
            times.last()
        } else {
            best
        }
    }
}

/// It is the least time, or the greatest, where no row lacks one.
pub proof fn lemma_end_time(s: SequenceOf, times: Seq<Value>, latest: bool)
    requires
        s.order.len() == 1,
        s.order[0].dir is Asc,
        times.len() > 0,
        forall|i: int| 0 <= i < times.len() ==> #[trigger] times[i] is Time,
    ensures
        end_time(s, times, latest) is Time,
        end_time(s, times, latest) == extreme(times, latest),
    decreases times.len(),
{
    if times.len() > 1 {
        let less = times.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] is Time by {
            assert(less[i] == times[i]);
        }
        lemma_end_time(s, less, latest);
        reveal_with_fuel(places, 2);
    }
}

/// The row that an occurrence gives.
pub open spec fn occurrence(s: SequenceOf, r: Reading, at: Seq<int>) -> Tuple {
    Tuple {
        row: with(
            with(joined(s, at, s.steps.len()), "first"@, end_time(s, times_at(s, r, at), false)),
            "last"@,
            end_time(s, times_at(s, r, at), true),
        ),
        behind: behind(rows_at(s, at)),
    }
}

/// `each_row` of what never stops is what its numbers give, one after the other.
pub(super) broadcast proof fn lemma_each_row_is<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    of: spec_fn(int) -> Seq<T>,
)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] f(i) matches Ok(x) && x =~= of(i)),
    ensures
        #![trigger each_row(n, f), gathered(n, of)]
        each_row(n, f) == Ok::<Seq<T>, Stop>(gathered(n, of)),
    decreases n,
{
    if n > 0 {
        lemma_each_row_is((n - 1) as nat, f, of);
        let last = f(n - 1);
        assert(last == Ok::<Seq<T>, Stop>(of(n - 1)));
    }
}

/// The rows that are read are those with a key, each once.
pub proof fn lemma_step_rows(s: SequenceOf, r: Reading, n: int)
    ensures
        step_rows(s, r, n).no_duplicates(),
        forall|x: Entry| #[trigger]
            step_rows(s, r, n).contains(x) <==> exists|i: int|
                0 <= i < s.steps[n].table.len() && is_keyed(s, r, n, i) && x == #[trigger] entry(
                    s,
                    r,
                    n,
                    i,
                ),
{
    let len = s.steps[n].table.len();
    let of = entry_if(s, r, n);
    assert forall|g: int| 0 <= g < len implies (#[trigger] of(g)).no_duplicates() by {}
    assert forall|g: int, h: int, x: Entry|
        0 <= g < len && 0 <= h < len && #[trigger] of(g).contains(x) && #[trigger] of(h).contains(
            x,
        ) implies g == h by {
        assert(x == entry(s, r, n, g));
        assert(x == entry(s, r, n, h));
        assert(x.nth == g as nat);
        assert(x.nth == h as nat);
    }
    lemma_gathered_once(len, of);
    assert forall|x: Entry| #[trigger]
        step_rows(s, r, n).contains(x) <==> exists|i: int|
            0 <= i < len && is_keyed(s, r, n, i) && x == #[trigger] entry(s, r, n, i) by {
        if step_rows(s, r, n).contains(x) {
            let g = choose|g: int| 0 <= g < len && #[trigger] of(g).contains(x);
            assert(x == entry(s, r, n, g));
        }
        if exists|i: int|
            0 <= i < len && is_keyed(s, r, n, i) && x == #[trigger] entry(s, r, n, i) {
            let i = choose|i: int|
                0 <= i < len && is_keyed(s, r, n, i) && x == #[trigger] entry(s, r, n, i);
            assert(of(i)[0] == x);
            assert(of(i).contains(x));
        }
    }
}

/// The terms of a step's key read their values, and the order's term the time.
proof fn lemma_terms_read(s: SequenceOf, r: Reading, n: int, at: Scope)
    requires
        is_plain(s),
        reads_steps(s, r),
        0 <= n < s.steps.len(),
    ensures
        read_all(s.steps[n].by, at) == Ok::<Seq<Value>, Stop>(values_of(r.keys[n], at.row)),
        place_of(s.order, at) == Ok::<Seq<Key>, Stop>(seq![key((r.time)(at.row))]),
{
    let by = s.steps[n].by;
    assert(r.keys[n].len() == by.len());
    let f = |i: int| (by[i])(at.part(i as nat));
    assert forall|i: int| 0 <= i < by.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        (r.keys[n][i])(at.row),
    ) by {
        let here = at.part(i as nat);
        assert((by[i])(here) == Ok::<Value, Stop>((r.keys[n][i])(here.row)));
    }
    lemma_each(by.len(), f);
    opentide_semantics::lineage::each_same(by.len(), f, |i: int| (by[i])(at.part(i as nat)));
    let found = each(by.len(), f)->Ok_0;
    assert(found =~= values_of(r.keys[n], at.row)) by {
        assert forall|i: int| 0 <= i < by.len() implies #[trigger] found[i] == values_of(
            r.keys[n],
            at.row,
        )[i] by {
            assert(f(i) == Ok::<Value, Stop>(found[i]));
        }
    }
    let terms = s.order.map_values(|b: opentide_semantics::keys::By| b.term);
    let g = |i: int| (terms[i])(at.part(i as nat));
    assert forall|i: int| 0 <= i < 1 implies #[trigger] g(i) == Ok::<Value, Stop>(
        (r.time)(at.row),
    ) by {
        let here = at.part(i as nat);
        assert((s.order[0].term)(here) == Ok::<Value, Stop>((r.time)(here.row)));
    }
    lemma_each(1, g);
    opentide_semantics::lineage::each_same(1, g, |i: int| (terms[i])(at.part(i as nat)));
    let placed = each(1, g)->Ok_0;
    assert(g(0) == Ok::<Value, Stop>(placed[0]));
    assert(as_keys(placed) =~= seq![key((r.time)(at.row))]);
}

/// The entries of a step are its rows with a key.
proof fn lemma_entries(s: SequenceOf, r: Reading, n: int, at: Scope)
    requires
        is_plain(s),
        reads_steps(s, r),
        0 <= n < s.steps.len(),
    ensures
        entries(s, s.steps[n].table, s.steps[n].by, at) == Ok::<Seq<Entry>, Stop>(
            step_rows(s, r, n),
        ),
{
    let table = s.steps[n].table;
    let by = s.steps[n].by;
    let of = entry_if(s, r, n);
    assert forall|i: int, here: Scope|
        #![trigger table[i], row_keys(KeyedBy { terms: by, missing: s.missing, list: s.list }, here)]
        here.row == table[i].row && 0 <= i < table.len() implies {
        &&& row_keys(KeyedBy { terms: by, missing: s.missing, list: s.list }, here) matches Ok(
            found,
        )
        &&& found == if is_keyed(s, r, n, i) {
            seq![Some(ones(values(s, r, n, i)))]
        } else {
            Seq::empty()
        }
    } by {
        lemma_terms_read(s, r, n, here);
        lemma_whole_keys(
            KeyedBy { terms: by, missing: s.missing, list: s.list },
            values(s, r, n, i),
        );
    }
    assert forall|here: Scope| #[trigger]
        place_of(s.order, here) == Ok::<Seq<Key>, Stop>(seq![key((r.time)(here.row))]) by {
        lemma_terms_read(s, r, n, here);
    }
    broadcast use lemma_each_row_is;

    assert(entries(s, table, by, at) == Ok::<Seq<Entry>, Stop>(gathered(table.len(), of)));
}

/// All the slots of a plain sequence are wanted, one for each step.
proof fn lemma_slots(s: SequenceOf, n: nat)
    requires
        is_plain(s),
        n <= s.steps.len(),
    ensures
        slots(s, n) == Seq::new(n, |i: int| Slot { step: i, forbid: false }),
    decreases n,
{
    if n == 0 {
        assert(slots(s, n) =~= Seq::new(n, |i: int| Slot { step: i, forbid: false }));
    } else {
        lemma_slots(s, (n - 1) as nat);
        assert(is_bare(s.steps[n - 1]));
        assert(s.times[n - 1] == 1);
        assert(slots(s, n) =~= Seq::new(n, |i: int| Slot { step: i, forbid: false }));
    }
}

/// A filter of the numbers below `n` that all pass.
pub(super) proof fn lemma_all_pass(n: nat, p: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] p(i),
    ensures
        Seq::new(n, |i: int| i).filter(p) == Seq::new(n, |i: int| i),
    decreases n,
{
    let all = Seq::new(n, |i: int| i);
    reveal(Seq::filter);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_all_pass(m, p);
        assert(all.drop_last() =~= Seq::new(m, |i: int| i));
        assert(p(n - 1));
        assert(all.filter(p) =~= all);
    } else {
        assert(all.filter(p) =~= all);
    }
}

/// And one that only `k` passes.
pub(super) proof fn lemma_one_passes(n: nat, p: spec_fn(int) -> bool, k: int)
    requires
        forall|i: int| 0 <= i < n ==> (#[trigger] p(i) <==> i == k),
    ensures
        Seq::new(n, |i: int| i).filter(p) == if 0 <= k < n {
            seq![k]
        } else {
            Seq::empty()
        },
    decreases n,
{
    let all = Seq::new(n, |i: int| i);
    let want: Seq<int> = if 0 <= k < n {
        seq![k]
    } else {
        Seq::empty()
    };
    reveal(Seq::filter);
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_one_passes(m, p, k);
        assert(all.drop_last() =~= Seq::new(m, |i: int| i));
        assert(p(n - 1) <==> n - 1 == k);
        assert(all.filter(p) =~= want);
    } else {
        assert(all.filter(p) =~= want);
    }
}

/// Whether a search is that of a plain sequence.
spec fn is_search(x: Search, s: SequenceOf, r: Reading) -> bool {
    &&& x.seq == s
    &&& x.slots == Seq::new(s.steps.len(), |i: int| Slot { step: i, forbid: false })
    &&& x.wanted == Seq::new(s.steps.len(), |i: int| i)
    &&& x.tables == Seq::new(s.steps.len(), |n: int| step_rows(s, r, n))
}

/// Nothing is forbidden.
proof fn lemma_none_forbidden(x: Search, s: SequenceOf, r: Reading, found: Found, n: nat)
    requires
        is_search(x, s, r),
        n <= s.steps.len(),
    ensures
        none_forbidden(x, found, n) == Ok::<bool, Stop>(true),
    decreases n,
{
    if n > 0 {
        lemma_none_forbidden(x, s, r, found, (n - 1) as nat);
        assert(!x.slots[n - 1].forbid);
    }
}

/// The beginning of what fits fits.
proof fn lemma_fit_take(s: SequenceOf, r: Reading, one: Seq<int>, k: int)
    requires
        fit(s, r, one),
        0 <= k <= one.len(),
    ensures
        fit(s, r, one.take(k)),
{
    let less = one.take(k);
    assert forall|n: int| 0 <= n < less.len() implies has_row(s, r, n, #[trigger] less[n]) by {
        assert(less[n] == one[n]);
    }
    assert forall|m: int, n: int| 0 <= m < n < less.len() implies #[trigger] pair_at(
        s,
        r,
        less,
        m,
        n,
    ) by {
        assert(less[m] == one[m] && less[n] == one[n]);
        assert(pair_at(s, r, one, m, n));
    }
    assert forall|n: int| 0 <= n && n + 1 < less.len() implies #[trigger] turn_at(
        s,
        r,
        less,
        n,
    ) by {
        assert(less[n] == one[n] && less[n + 1] == one[n + 1]);
        assert(turn_at(s, r, one, n));
    }
}

/// A row that extends what fits makes what fits.
proof fn lemma_fit_grows(x: Search, s: SequenceOf, r: Reading, one: Seq<int>, j: int)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one),
        one.len() < s.steps.len(),
        has_row(s, r, one.len() as int, j),
        extends(x, entries_of(s, r, one), entry(s, r, one.len() as int, j)),
    ensures
        fit(s, r, one.push(j)),
{
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    let row = entry(s, r, k, j);
    let more = one.push(j);
    assert forall|n: int| 0 <= n < more.len() implies has_row(s, r, n, #[trigger] more[n]) by {
        if n < k {
            assert(more[n] == one[n]);
        }
    }
    assert forall|m: int, n: int| 0 <= m < n < more.len() implies #[trigger] pair_at(
        s,
        r,
        more,
        m,
        n,
    ) by {
        assert(more[m] == one[m]);
        if n < k {
            assert(more[n] == one[n]);
            assert(pair_at(s, r, one, m, n));
        } else {
            let other = found[m];
            assert(other == entry(s, r, m, one[m]));
            assert(x.wanted[m] == m);
            assert(x.slots[x.wanted[m]].step == m);
            assert(pair_fits(s, other, row));
        }
    }
    assert forall|n: int| 0 <= n && n + 1 < more.len() implies #[trigger] turn_at(
        s,
        r,
        more,
        n,
    ) by {
        assert(more[n] == one[n]);
        if n + 1 < k {
            assert(more[n + 1] == one[n + 1]);
            assert(turn_at(s, r, one, n));
        } else {
            assert(more[n + 1] == j);
            assert(found[k - 1] == entry(s, r, n, one[n]));
        }
    }
}

/// And what fits has a row that extends what is before it.
proof fn lemma_fit_extends(x: Search, s: SequenceOf, r: Reading, one: Seq<int>, j: int)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one.push(j)),
        one.len() < s.steps.len(),
    ensures
        extends(x, entries_of(s, r, one), entry(s, r, one.len() as int, j)),
{
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    let row = entry(s, r, k, j);
    let more = one.push(j);
    assert(x.wanted[k] == k);
    assert(x.slots[k].step == k);
    assert(is_bare(x.seq.steps[k]));
    assert(more[k] == j);
    assert forall|i: int| 0 <= i < k implies {
        let other = #[trigger] found[i];
        &&& other.key == row.key
        &&& near(other, row, x.seq.within, x.seq.edge)
        &&& other.who == row.who ==> x.seq.reuse && x.slots[x.wanted[i]].step != k
    } by {
        assert(more[i] == one[i]);
        assert(pair_at(s, r, more, i, k));
        assert(x.wanted[i] == i);
    }
    if k > 0 {
        assert(x.wanted[k - 1] == k - 1);
        assert(x.slots[x.wanted[k - 1]].step == k - 1);
        assert(more[k - 1] == one[k - 1]);
        assert(turn_at(s, r, more, k - 1));
        assert(found[k - 1] == entry(s, r, k - 1, one[k - 1]));
    }
}

/// Whether `all` is a whole occurrence that begins with `one`.
spec fn begins(s: SequenceOf, r: Reading, one: Seq<int>, all: Seq<int>) -> bool {
    &&& all.len() == s.steps.len()
    &&& fit(s, r, all)
    &&& all.take(one.len() as int) == one
}

/// Whether some entries are those of a whole occurrence that begins with `one`.
spec fn is_from(s: SequenceOf, r: Reading, one: Seq<int>, f: Found) -> bool {
    exists|all: Seq<int>| #[trigger] begins(s, r, one, all) && f == entries_of(s, r, all)
}

/// Whether some are all the whole occurrences that begin with `one`, each once.
spec fn all_found(s: SequenceOf, r: Reading, one: Seq<int>, found: Seq<Found>) -> bool {
    &&& found.no_duplicates()
    &&& forall|i: int| 0 <= i < found.len() ==> is_from(s, r, one, #[trigger] found[i])
    &&& forall|all: Seq<int>| #[trigger]
        begins(s, r, one, all) ==> found.contains(entries_of(s, r, all))
}

/// Two occurrences with the same entries are one.
proof fn lemma_entries_of(s: SequenceOf, r: Reading, a: Seq<int>, b: Seq<int>)
    requires
        forall|n: int| 0 <= n < a.len() ==> 0 <= #[trigger] a[n],
        forall|n: int| 0 <= n < b.len() ==> 0 <= #[trigger] b[n],
        entries_of(s, r, a) == entries_of(s, r, b),
    ensures
        a == b,
{
    assert(entries_of(s, r, a).len() == a.len());
    assert(entries_of(s, r, b).len() == b.len());
    assert forall|n: int| 0 <= n < a.len() implies #[trigger] a[n] == b[n] by {
        assert(entries_of(s, r, a)[n] == entry(s, r, n, a[n]));
        assert(entries_of(s, r, b)[n] == entry(s, r, n, b[n]));
        assert(entry(s, r, n, a[n]).nth == a[n] as nat);
        assert(entry(s, r, n, b[n]).nth == b[n] as nat);
    }
    assert(a =~= b);
}

/// A whole occurrence is all there is that begins with it.
proof fn lemma_every_whole(x: Search, s: SequenceOf, r: Reading, one: Seq<int>)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one),
        one.len() == s.steps.len(),
    ensures
        every(x, entries_of(s, r, one)) matches Ok(found) && all_found(s, r, one, found),
{
    let found = entries_of(s, r, one);
    assert(!cut_off(x, found));
    assert(has_settled(x, found));
    lemma_none_forbidden(x, s, r, found, x.slots.len());
    assert(allowed(x, found) == Ok::<bool, Stop>(true));
    assert(every(x, found) == Ok::<Seq<Found>, Stop>(seq![found]));
    let all = seq![found];
    assert(one.take(one.len() as int) =~= one);
    assert(begins(s, r, one, one));
    assert forall|a: Seq<int>| #[trigger] begins(s, r, one, a) implies all.contains(
        entries_of(s, r, a),
    ) by {
        assert(a.take(one.len() as int) =~= a);
        assert(all[0] == found);
    }
    assert(all_found(s, r, one, all));
}

/// The rows of the next step that go on from `one`, and what each gives.
spec fn goes_on(x: Search, s: SequenceOf, r: Reading, one: Seq<int>) -> spec_fn(int) -> Seq<Found> {
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    |p: int|
        if extends(x, found, step_rows(s, r, k)[p]) {
            every(x, found.push(step_rows(s, r, k)[p]))->Ok_0
        } else {
            Seq::empty()
        }
}

/// "`every`: all occurrences" are the ways to take one row of each step that fit together.
proof fn lemma_every(x: Search, s: SequenceOf, r: Reading, one: Seq<int>)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one),
    ensures
        every(x, entries_of(s, r, one)) matches Ok(found) && all_found(s, r, one, found),
    decreases s.steps.len() - one.len(), 1int,
{
    let k = one.len() as int;
    if k == s.steps.len() {
        lemma_every_whole(x, s, r, one);
    } else {
        let rows = step_rows(s, r, k);
        let of = goes_on(x, s, r, one);
        assert forall|p: int| 0 <= p < rows.len() implies #[trigger] goes_right(
            x,
            s,
            r,
            one,
            p,
        ) by {
            lemma_goes_right(x, s, r, one, p);
        }
        lemma_every_unfold(x, s, r, one);
        lemma_every_apart(x, s, r, one);
        assert(entries_of(s, r, one).len() == k);
        assert forall|all: Seq<int>| #[trigger] begins(s, r, one, all) implies gathered(
            rows.len(),
            of,
        ).contains(entries_of(s, r, all)) by {
            lemma_every_reaches(x, s, r, one, all);
        }
    }
}

/// What the row `p` of the next step gives.
spec fn goes_right(x: Search, s: SequenceOf, r: Reading, one: Seq<int>, p: int) -> bool {
    let k = one.len() as int;
    let row = step_rows(s, r, k)[p];
    let of = goes_on(x, s, r, one);
    &&& of(p).no_duplicates()
    &&& forall|i: int|
        0 <= i < of(p).len() ==> is_from(s, r, one, #[trigger] of(p)[i]) && of(p)[i][k] == row
    &&& extends(x, entries_of(s, r, one), row) ==> every(x, entries_of(s, r, one).push(row))
        == Ok::<Seq<Found>, Stop>(of(p))
}

/// It gives the occurrences that go on with it.
proof fn lemma_goes_right(x: Search, s: SequenceOf, r: Reading, one: Seq<int>, p: int)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one),
        one.len() < s.steps.len(),
        0 <= p < step_rows(s, r, one.len() as int).len(),
    ensures
        goes_right(x, s, r, one, p),
    decreases s.steps.len() - one.len(), 0int,
{
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    let rows = step_rows(s, r, k);
    let of = goes_on(x, s, r, one);
    lemma_step_rows(s, r, k);
    assert(rows.contains(rows[p]));
    let j = choose|j: int|
        0 <= j < s.steps[k].table.len() && is_keyed(s, r, k, j) && rows[p] == #[trigger] entry(
            s,
            r,
            k,
            j,
        );
    if extends(x, found, rows[p]) {
        let more = one.push(j);
        lemma_fit_grows(x, s, r, one, j);
        assert(entries_of(s, r, more) =~= found.push(rows[p]));
        lemma_every(x, s, r, more);
        let made = every(x, found.push(rows[p]))->Ok_0;
        assert(of(p) == made);
        assert forall|i: int| 0 <= i < of(p).len() implies is_from(s, r, one, #[trigger] of(p)[i])
            && of(p)[i][k] == rows[p] by {
            assert(is_from(s, r, more, made[i]));
            let all = choose|all: Seq<int>| #[trigger]
                begins(s, r, more, all) && made[i] == entries_of(s, r, all);
            lemma_begins_less(s, r, one, j, all);
            assert(entries_of(s, r, all)[k] == entry(s, r, k, all[k]));
        }
    } else {
        assert(of(p) =~= Seq::<Found>::empty());
    }
}

/// What begins with a longer beginning begins with the shorter.
proof fn lemma_begins_less(s: SequenceOf, r: Reading, one: Seq<int>, j: int, all: Seq<int>)
    requires
        one.len() < s.steps.len(),
        begins(s, r, one.push(j), all),
    ensures
        begins(s, r, one, all),
        all[one.len() as int] == j,
{
    let k = one.len() as int;
    let more = one.push(j);
    assert(all.take(k) =~= more.take(k)) by {
        assert forall|n: int| 0 <= n < k implies all.take(k)[n] == more.take(k)[n] by {
            assert(all.take(k + 1)[n] == more[n]);
        }
    }
    assert(more.take(k) =~= one);
    assert(all.take(k + 1)[k] == more[k]);
}

/// `every` is what the rows of the next step give, one after the other.
proof fn lemma_every_unfold(x: Search, s: SequenceOf, r: Reading, one: Seq<int>)
    requires
        is_plain(s),
        is_search(x, s, r),
        one.len() < s.steps.len(),
        forall|p: int|
            0 <= p < step_rows(s, r, one.len() as int).len() ==> #[trigger] goes_right(
                x,
                s,
                r,
                one,
                p,
            ),
    ensures
        every(x, entries_of(s, r, one)) == Ok::<Seq<Found>, Stop>(
            gathered(step_rows(s, r, one.len() as int).len(), goes_on(x, s, r, one)),
        ),
{
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    let rows = step_rows(s, r, k);
    let of = goes_on(x, s, r, one);
    assert(x.wanted.len() == s.steps.len());
    assert(x.wanted[k] == k);
    assert(x.slots[k].step == k);
    assert(x.tables[k] == rows);
    assert(is_bare(x.seq.steps[k]));
    let f = |i: int|
        if !extends(x, found, rows[i]) {
            Ok(Seq::empty())
        } else {
            match fits(x, k, rows[i], found) {
                Err(stop) => Err(stop),
                Ok(false) => Ok(Seq::empty()),
                Ok(true) => every(x, found.push(rows[i])),
            }
        };
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] f(i) matches Ok(made) && made
        =~= of(i)) by {
        assert(goes_right(x, s, r, one, i));
        assert(fits(x, k, rows[i], found) == Ok::<bool, Stop>(true));
    }
    lemma_each_row_is(rows.len(), f, of);
    opentide_semantics::reading::each_row_same(rows.len(), f, f);
    broadcast use opentide_semantics::reading::each_row_same;

    assert(every(x, found) == each_row(rows.len(), f));
}

/// No occurrence is found twice.
proof fn lemma_every_apart(x: Search, s: SequenceOf, r: Reading, one: Seq<int>)
    requires
        is_plain(s),
        one.len() < s.steps.len(),
        forall|p: int|
            0 <= p < step_rows(s, r, one.len() as int).len() ==> #[trigger] goes_right(
                x,
                s,
                r,
                one,
                p,
            ),
    ensures
        ({
            let found = gathered(step_rows(s, r, one.len() as int).len(), goes_on(x, s, r, one));
            &&& found.no_duplicates()
            &&& forall|i: int| 0 <= i < found.len() ==> is_from(s, r, one, #[trigger] found[i])
        }),
{
    let k = one.len() as int;
    let rows = step_rows(s, r, k);
    let of = goes_on(x, s, r, one);
    let found = gathered(rows.len(), of);
    lemma_step_rows(s, r, k);
    assert forall|g: int| 0 <= g < rows.len() implies (#[trigger] of(g)).no_duplicates() by {
        assert(goes_right(x, s, r, one, g));
    }
    assert forall|g: int, h: int, f: Found|
        0 <= g < rows.len() && 0 <= h < rows.len() && #[trigger] of(g).contains(f) && #[trigger] of(
            h,
        ).contains(f) implies g == h by {
        assert(goes_right(x, s, r, one, g));
        assert(goes_right(x, s, r, one, h));
        let a = choose|a: int| 0 <= a < of(g).len() && #[trigger] of(g)[a] == f;
        let b = choose|b: int| 0 <= b < of(h).len() && #[trigger] of(h)[b] == f;
        assert(of(g)[a][k] == rows[g]);
        assert(of(h)[b][k] == rows[h]);
    }
    lemma_gathered_once(rows.len(), of);
    assert forall|i: int| 0 <= i < found.len() implies is_from(s, r, one, #[trigger] found[i]) by {
        assert(found.contains(found[i]));
        let g = choose|g: int| 0 <= g < rows.len() && #[trigger] of(g).contains(found[i]);
        assert(goes_right(x, s, r, one, g));
        let a = choose|a: int| 0 <= a < of(g).len() && #[trigger] of(g)[a] == found[i];
        assert(is_from(s, r, one, of(g)[a]));
    }
}

/// Every occurrence that begins with `one` is found.
proof fn lemma_every_reaches(x: Search, s: SequenceOf, r: Reading, one: Seq<int>, all: Seq<int>)
    requires
        is_plain(s),
        is_search(x, s, r),
        fit(s, r, one),
        one.len() < s.steps.len(),
        begins(s, r, one, all),
        forall|p: int|
            0 <= p < step_rows(s, r, one.len() as int).len() ==> #[trigger] goes_right(
                x,
                s,
                r,
                one,
                p,
            ),
    ensures
        gathered(step_rows(s, r, one.len() as int).len(), goes_on(x, s, r, one)).contains(
            entries_of(s, r, all),
        ),
    decreases s.steps.len() - one.len(), 0int,
{
    let k = one.len() as int;
    let found = entries_of(s, r, one);
    let rows = step_rows(s, r, k);
    let of = goes_on(x, s, r, one);
    let j = all[k];
    let more = all.take(k + 1);
    lemma_fit_take(s, r, all, k + 1);
    assert(more =~= one.push(j)) by {
        assert forall|n: int| 0 <= n < k implies all[n] == one[n] by {
            assert(all.take(k)[n] == all[n]);
        }
    }
    assert(has_row(s, r, k, all[k]));
    lemma_fit_extends(x, s, r, one, j);
    let row = entry(s, r, k, j);
    lemma_step_rows(s, r, k);
    assert(rows.contains(row));
    let p = choose|p: int| 0 <= p < rows.len() && rows[p] == row;
    assert(goes_right(x, s, r, one, p));
    assert(entries_of(s, r, more) =~= found.push(row));
    lemma_every(x, s, r, more);
    assert(all.take(more.len() as int) =~= more);
    assert(begins(s, r, more, all));
    assert(of(p).contains(entries_of(s, r, all)));
    lemma_in_gathered(rows.len(), of, p, entries_of(s, r, all));
}

/// What one part has, all of them together have.
proof fn lemma_in_gathered<T>(n: nat, of: spec_fn(int) -> Seq<T>, p: int, x: T)
    requires
        0 <= p < n,
        of(p).contains(x),
    ensures
        gathered(n, of).contains(x),
    decreases n,
{
    let before = gathered((n - 1) as nat, of);
    let last = of(n - 1);
    assert(gathered(n, of) == before + last);
    if p == n - 1 {
        let i = choose|i: int| 0 <= i < last.len() && last[i] == x;
        assert((before + last)[before.len() + i] == x);
    } else {
        lemma_in_gathered((n - 1) as nat, of, p, x);
        let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
        assert((before + last)[i] == x);
    }
}

/// Whether `made` has one of `all` for each key, and no other.
pub(super) open spec fn one_of_each(all: Seq<Found>, made: Seq<Found>) -> bool {
    &&& forall|i: int| 0 <= i < made.len() ==> all.contains(#[trigger] made[i])
    &&& forall|i: int, j: int| 0 <= i < j < made.len() ==> !#[trigger] keys_match(made, i, made, j)
    &&& forall|g: int| 0 <= g < all.len() ==> #[trigger] is_covered(made, all, g)
}

/// Whether two found, each in its list, are of one key.
pub(super) open spec fn keys_match(a: Seq<Found>, i: int, b: Seq<Found>, j: int) -> bool {
    a[i][0].key == b[j][0].key
}

/// Whether one of `made` has the key of the one at `g`.
pub(super) open spec fn is_covered(made: Seq<Found>, all: Seq<Found>, g: int) -> bool {
    exists|i: int| 0 <= i < made.len() && #[trigger] keys_match(made, i, all, g)
}

/// "`one`: per key, one that the engine picks": one of each key, and no other.
pub(super) proof fn lemma_one_per_key(all: Seq<Found>)
    ensures
        one_of_each(all, one_per_key(all)),
    decreases all.len(),
{
    if all.len() > 0 {
        let less = all.drop_last();
        lemma_one_per_key(less);
        let before = one_per_key(less);
        let last = all.last();
        if exists|i: int| 0 <= i < before.len() && (#[trigger] before[i])[0].key == last[0].key {
            let i = choose|i: int|
                0 <= i < before.len() && (#[trigger] before[i])[0].key == last[0].key;
            assert(one_per_key(all) == before);
            lemma_one_old(all, before, i);
        } else {
            assert(one_per_key(all) == before.push(last));
            assert forall|i: int| 0 <= i < before.len() implies (#[trigger] before[i])[0].key
                != last[0].key by {}
            lemma_one_new(all, before);
        }
    } else {
        assert(one_per_key(all) =~= Seq::<Found>::empty());
    }
}

/// With one more whose key is there.
proof fn lemma_one_old(all: Seq<Found>, before: Seq<Found>, at: int)
    requires
        all.len() > 0,
        one_of_each(all.drop_last(), before),
        0 <= at < before.len(),
        before[at][0].key == all.last()[0].key,
    ensures
        one_of_each(all, before),
{
    let less = all.drop_last();
    assert forall|i: int| 0 <= i < before.len() implies all.contains(#[trigger] before[i]) by {
        assert(less.contains(before[i]));
        let g = choose|g: int| 0 <= g < less.len() && less[g] == before[i];
        assert(all[g] == before[i]);
    }
    assert forall|g: int| 0 <= g < all.len() implies #[trigger] is_covered(before, all, g) by {
        if g < less.len() {
            assert(is_covered(before, less, g));
            let i = choose|i: int|
                0 <= i < before.len() && #[trigger] keys_match(before, i, less, g);
            assert(less[g] == all[g]);
            assert(keys_match(before, i, all, g));
        } else {
            assert(keys_match(before, at, all, g));
        }
    }
}

/// With one more whose key is new.
proof fn lemma_one_new(all: Seq<Found>, before: Seq<Found>)
    requires
        all.len() > 0,
        one_of_each(all.drop_last(), before),
        forall|i: int| 0 <= i < before.len() ==> (#[trigger] before[i])[0].key != all.last()[0].key,
    ensures
        one_of_each(all, before.push(all.last())),
{
    let less = all.drop_last();
    let made = before.push(all.last());
    assert forall|i: int| 0 <= i < made.len() implies all.contains(#[trigger] made[i]) by {
        if i < before.len() {
            assert(made[i] == before[i]);
            assert(less.contains(before[i]));
            let g = choose|g: int| 0 <= g < less.len() && less[g] == before[i];
            assert(all[g] == made[i]);
        } else {
            assert(all[all.len() - 1] == made[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < made.len() implies !#[trigger] keys_match(
        made,
        i,
        made,
        j,
    ) by {
        assert(made[i] == before[i]);
        if j < before.len() {
            assert(made[j] == before[j]);
            assert(!keys_match(before, i, before, j));
        }
    }
    assert forall|g: int| 0 <= g < all.len() implies #[trigger] is_covered(made, all, g) by {
        if g < less.len() {
            assert(is_covered(before, less, g));
            let i = choose|i: int|
                0 <= i < before.len() && #[trigger] keys_match(before, i, less, g);
            assert(less[g] == all[g]);
            assert(made[i] == before[i]);
            assert(keys_match(made, i, all, g));
        } else {
            assert(made[before.len() as int] == all[g]);
            assert(keys_match(made, before.len() as int, all, g));
        }
    }
}

/// The order that the engine picks has each item, and each as often as it stood.
proof fn lemma_shuffled<T>(e: Env, site: opentide_semantics::env::Site, items: Seq<T>)
    requires
        items.no_duplicates(),
    ensures
        shuffled(e, site, items).no_duplicates(),
        shuffled(e, site, items).len() == items.len(),
        forall|x: T| #[trigger] shuffled(e, site, items).contains(x) <==> items.contains(x),
{
    let n = items.len();
    let order = picked(e, site, n);
    assert(is_order(Seq::new(n, |i: int| i), n));
    assert(is_order(order, n));
    lemma_is_order(order, n);
    let out = shuffled(e, site, items);
    assert forall|i: int, j: int| 0 <= i < out.len() && 0 <= j < out.len() && i != j implies out[i]
        != out[j] by {
        assert(order[i] != order[j]);
    }
    assert forall|x: T| #[trigger] out.contains(x) <==> items.contains(x) by {
        if out.contains(x) {
            let i = choose|i: int| 0 <= i < out.len() && out[i] == x;
            assert(items[order[i]] == x);
        }
        if items.contains(x) {
            let g = choose|g: int| 0 <= g < items.len() && items[g] == x;
            assert(order.contains(g));
            let i = choose|i: int| 0 <= i < order.len() && order[i] == g;
            assert(out[i] == x);
        }
    }
}

/// The output row of the entries of an occurrence has the columns of its first `n` rows.
proof fn lemma_output(x: Search, s: SequenceOf, r: Reading, at: Seq<int>, n: nat)
    requires
        is_search(x, s, r),
        at.len() == s.steps.len(),
        n <= s.steps.len(),
    ensures
        output(x, entries_of(s, r, at), n) == joined(s, at, n),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_output(x, s, r, at, k as nat);
        let found = entries_of(s, r, at);
        let p = |i: int| x.slots[x.wanted[i]].step == n - 1;
        assert forall|i: int| 0 <= i < found.len() implies (#[trigger] p(i) <==> i == k) by {
            assert(x.wanted[i] == i);
        }
        lemma_one_passes(found.len(), p, k);
        let of_step = Seq::new(found.len(), |i: int| i).filter(p).map_values(
            |i: int| found[i].tuple.row,
        );
        assert(of_step =~= seq![s.steps[k].table[at[k]].row]);
        assert(found.len() == s.steps.len());
        let q = |i: int| x.slots[x.wanted[i]].step == n - 1;
        assert forall|i: int| 0 <= i < found.len() implies (#[trigger] q(i) <==> i == k) by {
            assert(x.wanted[i] == i);
        }
        lemma_one_passes(found.len(), q, k);
        assert(Seq::new(found.len(), |i: int| i).filter(q).map_values(|i: int| found[i].tuple.row)
            =~= of_step);
    }
}

/// The time of the first row of an occurrence, or of the last.
proof fn lemma_end(x: Search, s: SequenceOf, r: Reading, at: Seq<int>, latest: bool)
    requires
        is_plain(s),
        x.seq == s,
        at.len() > 0,
    ensures
        end_of(x, s.ties, entries_of(s, r, at), latest).at == end_time(
            s,
            times_at(s, r, at),
            latest,
        ),
        end_of(x, s.ties, entries_of(s, r, at), latest).place == seq![
            key(end_time(s, times_at(s, r, at), latest)),
        ],
    decreases at.len(),
{
    let f = entries_of(s, r, at);
    let times = times_at(s, r, at);
    let n = at.len() - 1;
    lemma_one_is_the_same_key((r.time)(s.steps[n].table[at[n]].row));
    if at.len() > 1 {
        lemma_end(x, s, r, at.drop_last(), latest);
        assert(f.drop_last() =~= entries_of(s, r, at.drop_last()));
        assert(times.drop_last() =~= times_at(s, r, at.drop_last()));
    }
}

/// The row of an occurrence.
proof fn lemma_row_of(x: Search, s: SequenceOf, r: Reading, at: Seq<int>)
    requires
        is_plain(s),
        is_search(x, s, r),
        at.len() == s.steps.len(),
    ensures
        ({
            let f = entries_of(s, r, at);
            &&& with(
                with(output(x, f, s.steps.len()), "first"@, end_of(x, s.ties, f, false).at),
                "last"@,
                end_of(x, s.ties, f, true).at,
            ) == occurrence(s, r, at).row
            &&& behind(f.map_values(|e: Entry| e.tuple)) == occurrence(s, r, at).behind
        }),
{
    let f = entries_of(s, r, at);
    lemma_output(x, s, r, at, s.steps.len());
    lemma_end(x, s, r, at, false);
    lemma_end(x, s, r, at, true);
    assert(f.map_values(|e: Entry| e.tuple) =~= rows_at(s, at));
}

/// What `pick` keeps of all the occurrences.
spec fn is_kept(s: SequenceOf, r: Reading, at: Seq<Seq<int>>) -> bool {
    &&& at.no_duplicates()
    &&& forall|i: int|
        0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len() && fit(s, r, at[i])
    &&& s.pick is Every ==> forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() ==> at.contains(one)
    &&& s.pick is One ==> forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() ==> exists|i: int|
            0 <= i < at.len() && same_key(s, r, #[trigger] at[i], one)
    &&& s.pick is One ==> forall|i: int, j: int|
        0 <= i < j < at.len() ==> !same_key(s, r, #[trigger] at[i], #[trigger] at[j])
}

/// Which occurrences the entries of a list are.
proof fn lemma_numbers(s: SequenceOf, r: Reading, all: Seq<Found>) -> (at: Seq<Seq<int>>)
    requires
        all.no_duplicates(),
        forall|i: int| 0 <= i < all.len() ==> is_from(s, r, Seq::empty(), #[trigger] all[i]),
    ensures
        at.no_duplicates(),
        at.len() == all.len(),
        forall|i: int|
            0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len() && fit(s, r, at[i])
                && all[i] == entries_of(s, r, at[i]),
{
    let at = Seq::new(
        all.len(),
        |i: int|
            choose|a: Seq<int>| #[trigger]
                begins(s, r, Seq::empty(), a) && all[i] == entries_of(s, r, a),
    );
    assert forall|i: int| 0 <= i < at.len() implies (#[trigger] at[i]).len() == s.steps.len()
        && fit(s, r, at[i]) && all[i] == entries_of(s, r, at[i]) by {
        assert(is_from(s, r, Seq::empty(), all[i]));
        let a = choose|a: Seq<int>| #[trigger]
            begins(s, r, Seq::empty(), a) && all[i] == entries_of(s, r, a);
        assert(at[i] == a);
    }
    assert forall|i: int, j: int| 0 <= i < at.len() && 0 <= j < at.len() && i != j implies at[i]
        != at[j] by {
        assert(all[i] == entries_of(s, r, at[i]));
        assert(all[j] == entries_of(s, r, at[j]));
        assert(all[i] != all[j]);
    }
    at
}

/// What `pick` of `every` keeps.
proof fn lemma_pick_every(s: SequenceOf, r: Reading, all: Seq<Found>) -> (at: Seq<Seq<int>>)
    requires
        !(s.pick is One),
        all_found(s, r, Seq::empty(), all),
    ensures
        is_kept(s, r, at),
        entries_at(s, r, all, at),
{
    let at = lemma_numbers(s, r, all);
    assert forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() implies at.contains(one) by {
        let g = lemma_is_found(s, r, all, one);
        lemma_same_numbers(s, r, at, all, g, one);
    }
    at
}

/// Whether the entries of each of `found` are those of the numbers in `at`.
spec fn entries_at(s: SequenceOf, r: Reading, found: Seq<Found>, at: Seq<Seq<int>>) -> bool {
    &&& found.len() == at.len()
    &&& forall|i: int| 0 <= i < at.len() ==> #[trigger] found[i] == entries_of(s, r, at[i])
}

/// A whole occurrence stands among all that were found.
proof fn lemma_is_found(s: SequenceOf, r: Reading, all: Seq<Found>, one: Seq<int>) -> (g: int)
    requires
        all_found(s, r, Seq::empty(), all),
        fit(s, r, one),
        one.len() == s.steps.len(),
    ensures
        0 <= g < all.len(),
        all[g] == entries_of(s, r, one),
{
    assert(one.take(0) =~= Seq::<int>::empty());
    assert(begins(s, r, Seq::empty(), one));
    let f = entries_of(s, r, one);
    assert(all.contains(f));
    choose|g: int| 0 <= g < all.len() && all[g] == f
}

/// The numbers of an occurrence are those with its entries.
proof fn lemma_same_numbers(
    s: SequenceOf,
    r: Reading,
    at: Seq<Seq<int>>,
    all: Seq<Found>,
    g: int,
    one: Seq<int>,
)
    requires
        0 <= g < at.len(),
        fit(s, r, at[g]),
        fit(s, r, one),
        all[g] == entries_of(s, r, at[g]),
        all[g] == entries_of(s, r, one),
    ensures
        at.contains(one),
{
    let a = at[g];
    assert forall|n: int| 0 <= n < one.len() implies 0 <= #[trigger] one[n] by {
        assert(has_row(s, r, n, one[n]));
    }
    assert forall|n: int| 0 <= n < a.len() implies 0 <= #[trigger] a[n] by {
        assert(has_row(s, r, n, a[n]));
    }
    lemma_entries_of(s, r, a, one);
}

/// What `pick` of `one` keeps.
proof fn lemma_pick_one(
    e: Env,
    site: opentide_semantics::env::Site,
    s: SequenceOf,
    r: Reading,
    all: Seq<Found>,
) -> (at: Seq<Seq<int>>)
    requires
        is_plain(s),
        s.pick is One,
        all_found(s, r, Seq::empty(), all),
    ensures
        is_kept(s, r, at),
        entries_at(s, r, one_per_key(shuffled(e, site, all)), at),
{
    let mixed = shuffled(e, site, all);
    lemma_shuffled(e, site, all);
    let found = one_per_key(mixed);
    lemma_one_per_key(mixed);
    lemma_kept_apart(mixed, found);
    assert forall|i: int| 0 <= i < found.len() implies is_from(
        s,
        r,
        Seq::empty(),
        #[trigger] found[i],
    ) by {
        assert(mixed.contains(found[i]));
        assert(all.contains(found[i]));
        let g = choose|g: int| 0 <= g < all.len() && all[g] == found[i];
        assert(is_from(s, r, Seq::empty(), all[g]));
    }
    let at = lemma_numbers(s, r, found);
    assert(entries_at(s, r, found, at));
    assert forall|one: Seq<int>| #[trigger]
        fit(s, r, one) && one.len() == s.steps.len() implies exists|i: int|
        0 <= i < at.len() && same_key(s, r, #[trigger] at[i], one) by {
        let h = lemma_is_found(s, r, all, one);
        assert(all.contains(all[h]));
        assert(mixed.contains(all[h]));
        let g = choose|g: int| 0 <= g < mixed.len() && mixed[g] == all[h];
        lemma_key_kept(s, r, mixed, found, at, g, one);
    }
    lemma_keys_differ(s, r, mixed, found, at);
    at
}

/// The occurrence that is kept for the key of one that was found.
proof fn lemma_key_kept(
    s: SequenceOf,
    r: Reading,
    all: Seq<Found>,
    found: Seq<Found>,
    at: Seq<Seq<int>>,
    g: int,
    one: Seq<int>,
)
    requires
        s.steps.len() > 0,
        one_of_each(all, found),
        entries_at(s, r, found, at),
        forall|i: int| 0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len(),
        0 <= g < all.len(),
        one.len() == s.steps.len(),
        all[g] == entries_of(s, r, one),
    ensures
        exists|i: int| 0 <= i < at.len() && same_key(s, r, #[trigger] at[i], one),
{
    assert(is_covered(found, all, g));
    let i = choose|i: int| 0 <= i < found.len() && #[trigger] keys_match(found, i, all, g);
    assert(found[i] == entries_of(s, r, at[i]));
    assert(at[i].len() == s.steps.len());
    assert(found[i][0] == entry(s, r, 0, at[i][0]));
    assert(all[g][0] == entry(s, r, 0, one[0]));
    assert(same_key(s, r, at[i], one));
}

/// No two that are kept have one key.
proof fn lemma_keys_differ(
    s: SequenceOf,
    r: Reading,
    all: Seq<Found>,
    found: Seq<Found>,
    at: Seq<Seq<int>>,
)
    requires
        s.steps.len() > 0,
        one_of_each(all, found),
        entries_at(s, r, found, at),
        forall|i: int| 0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len(),
    ensures
        forall|i: int, j: int|
            0 <= i < j < at.len() ==> !same_key(s, r, #[trigger] at[i], #[trigger] at[j]),
{
    assert forall|i: int, j: int| 0 <= i < j < at.len() implies !same_key(
        s,
        r,
        #[trigger] at[i],
        #[trigger] at[j],
    ) by {
        assert(found[i] == entries_of(s, r, at[i]));
        assert(found[j] == entries_of(s, r, at[j]));
        assert(at[i].len() == s.steps.len());
        assert(at[j].len() == s.steps.len());
        assert(found[i][0] == entry(s, r, 0, at[i][0]));
        assert(found[j][0] == entry(s, r, 0, at[j][0]));
        assert(!keys_match(found, i, found, j));
    }
}

/// One of each key is each once.
proof fn lemma_kept_apart(all: Seq<Found>, made: Seq<Found>)
    requires
        one_of_each(all, made),
    ensures
        made.no_duplicates(),
{
    assert forall|i: int, j: int|
        0 <= i < made.len() && 0 <= j < made.len() && i != j implies made[i] != made[j] by {
        if i < j {
            assert(!keys_match(made, i, made, j));
        } else {
            assert(!keys_match(made, j, made, i));
        }
    }
}

/// What a plain sequence gives: it never stops, and there is a list `at` of the occurrences that
/// it keeps, a row for each.
pub proof fn lemma_plain_sequence(e: Env, s: SequenceOf, r: Reading, run: Run, scope: Scope) -> (at:
    Seq<Seq<int>>)
    requires
        is_plain(s),
        reads_steps(s, r),
    ensures
        sequence(e, s, run, scope) matches Ok(out) && out.len() == at.len() && forall|k: int|
            0 <= k < out.len() ==> #[trigger] out[k] == occurrence(s, r, at[k]),
        at.no_duplicates(),
        forall|i: int|
            0 <= i < at.len() ==> (#[trigger] at[i]).len() == s.steps.len() && fit(s, r, at[i]),
        s.pick is Every ==> forall|one: Seq<int>| #[trigger]
            fit(s, r, one) && one.len() == s.steps.len() ==> at.contains(one),
        s.pick is One ==> forall|one: Seq<int>| #[trigger]
            fit(s, r, one) && one.len() == s.steps.len() ==> exists|i: int|
                0 <= i < at.len() && same_key(s, r, #[trigger] at[i], one),
        s.pick is One ==> forall|i: int, j: int|
            0 <= i < j < at.len() ==> !same_key(s, r, #[trigger] at[i], #[trigger] at[j]),
{
    let n = s.steps.len();
    let tables = lemma_tables(s, r, scope);
    let x = lemma_search(e, s, r, run, scope, tables);
    let none = Seq::<int>::empty();
    assert(fit(s, r, none));
    lemma_every(x, s, r, none);
    assert(entries_of(s, r, none) =~= Seq::<Entry>::empty());
    let all = every(x, Seq::empty())->Ok_0;
    let site = scope.site.at(opentide_semantics::env::Crumb::Part(4));
    let at = if s.pick is One {
        lemma_pick_one(e, site, s, r, all)
    } else {
        lemma_pick_every(s, r, all)
    };
    let found = if s.pick is One {
        one_per_key(shuffled(e, site, all))
    } else {
        all
    };
    assert(sequence(e, s, run, scope) == Ok::<Table, Stop>(rows_of(x, found, n)));
    lemma_rows_made(x, s, r, found, at);
    at
}

/// The rows that the definition makes of what is found.
proof fn lemma_rows_made(x: Search, s: SequenceOf, r: Reading, found: Seq<Found>, at: Seq<Seq<int>>)
    requires
        is_plain(s),
        is_search(x, s, r),
        is_kept(s, r, at),
        entries_at(s, r, found, at),
    ensures
        rows_of(x, found, s.steps.len()).len() == at.len(),
        forall|k: int|
            0 <= k < at.len() ==> #[trigger] rows_of(x, found, s.steps.len())[k] == occurrence(
                s,
                r,
                at[k],
            ),
{
    let made = rows_of(x, found, s.steps.len());
    assert forall|k: int| 0 <= k < at.len() implies #[trigger] made[k] == occurrence(
        s,
        r,
        at[k],
    ) by {
        assert(found[k] == entries_of(s, r, at[k]));
        assert(at[k].len() == s.steps.len());
        lemma_row_of(x, s, r, at[k]);
    }
}

/// The entries of all steps.
proof fn lemma_tables(s: SequenceOf, r: Reading, scope: Scope) -> (tables: Seq<Seq<Entry>>)
    requires
        is_plain(s),
        reads_steps(s, r),
    ensures
        tables == Seq::new(s.steps.len(), |i: int| step_rows(s, r, i)),
        each(
            s.steps.len(),
            |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat)),
        ) == Ok::<Seq<Seq<Entry>>, Stop>(tables),
{
    let n = s.steps.len();
    let read = |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat));
    assert forall|i: int| 0 <= i < n implies #[trigger] read(i) == Ok::<Seq<Entry>, Stop>(
        step_rows(s, r, i),
    ) by {
        lemma_entries(s, r, i, scope.part(0).part(i as nat));
    }
    lemma_each(n, read);
    let tables = each(n, read)->Ok_0;
    assert(tables =~= Seq::new(n, |i: int| step_rows(s, r, i))) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] tables[i] == step_rows(s, r, i) by {
            assert(read(i) == Ok::<Seq<Entry>, Stop>(tables[i]));
        }
    }
    tables
}

/// The search that the definition makes of a plain sequence.
proof fn lemma_search(
    e: Env,
    s: SequenceOf,
    r: Reading,
    run: Run,
    scope: Scope,
    tables: Seq<Seq<Entry>>,
) -> (x: Search)
    requires
        is_plain(s),
        tables == Seq::new(s.steps.len(), |i: int| step_rows(s, r, i)),
        each(
            s.steps.len(),
            |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat)),
        ) == Ok::<Seq<Seq<Entry>>, Stop>(tables),
    ensures
        is_search(x, s, r),
        sequence(e, s, run, scope) == match every(x, Seq::empty()) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(found) => Ok(
                rows_of(
                    x,
                    if s.pick is One {
                        one_per_key(
                            shuffled(
                                e,
                                scope.site.at(opentide_semantics::env::Crumb::Part(4)),
                                found,
                            ),
                        )
                    } else {
                        found
                    },
                    s.steps.len(),
                ),
            ),
        },
{
    let n = s.steps.len();
    reveal(sequence);
    lemma_slots(s, n);
    let all_slots = slots(s, n);
    let p = |i: int| !all_slots[i].forbid;
    assert forall|i: int| 0 <= i < all_slots.len() implies #[trigger] p(i) by {}
    lemma_all_pass(all_slots.len(), p);
    let until = Seq::<Entry>::empty();
    let by_place = |a: Entry, b: Entry|
        opentide_semantics::keys::places(s.order, a.place, b.place, s.order.len());
    let broken = opentide_semantics::function::sorted(
        shuffled(
            e,
            scope.site.at(opentide_semantics::env::Crumb::Part(2)),
            opentide_semantics::function::sorted(
                opentide_semantics::sequence::once_each(tables.flatten() + until),
                opentide_semantics::sequence::by_event(e.came),
            ),
        ),
        by_place,
    );
    let x = Search {
        seq: s,
        slots: all_slots,
        wanted: Seq::new(all_slots.len(), |i: int| i).filter(p),
        tables,
        until,
        broken,
        run,
        at: scope.part(3),
    };
    broadcast use opentide_semantics::lineage::each_same;

    assert(sequence(e, s, run, scope) == match every(x, Seq::empty()) {
        Err(stop) => Err::<Table, Stop>(stop),
        Ok(found) => Ok(
            rows_of(
                x,
                if s.pick is One {
                    one_per_key(
                        shuffled(e, scope.site.at(opentide_semantics::env::Crumb::Part(4)), found),
                    )
                } else {
                    found
                },
                n,
            ),
        ),
    });
    x
}

// ---- the columns of a row that an occurrence gives ----
/// A record stays in order when a value is put in it.
pub proof fn lemma_with_in_order(r: Record, name: Text, v: Value)
    requires
        in_order(r),
    ensures
        in_order(with(r, name, v)),
    decreases r.len(),
{
    let out = with(r, name, v);
    if r.len() > 0 {
        let (rest, last) = (r.drop_last(), r.last());
        assert(in_order(rest));
        assert(last == r[r.len() - 1]);
        lemma_texts(last.0, name);
        lemma_texts(name, last.0);
        if texts(last.0, name) is Before {
            assert(out == r.push((name, v)));
            assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[k]).0,
            ) is Before by {
                if k == r.len() {
                    if i < r.len() - 1 {
                        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                        lemma_texts_go_on(r[i].0, last.0, name);
                    }
                } else {
                    assert(out[i] == r[i] && out[k] == r[k]);
                }
            }
        } else if texts(last.0, name) is Tied {
            assert(out == rest.push((name, v)));
            assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[k]).0,
            ) is Before by {
                assert(out[i] == r[i]);
                if k < rest.len() {
                    assert(out[k] == r[k]);
                } else {
                    assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                }
            }
        } else {
            let made = with(rest, name, v);
            lemma_with_in_order(rest, name, v);
            assert(out == made.push(last));
            assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[k]).0,
            ) is Before by {
                assert(out[i] == made[i]);
                if k < made.len() {
                    assert(out[k] == made[k]);
                } else {
                    let n = made[i].0;
                    lemma_listed(made, n);
                    lemma_with(rest, name, v, n);
                    if n != name {
                        lemma_listed(rest, n);
                        let q = choose|q: int| 0 <= q < rest.len() && (#[trigger] rest[q]).0 == n;
                        assert(texts(r[q].0, r[r.len() - 1].0) is Before);
                    }
                }
            }
        }
    }
}

/// And when several are.
pub proof fn lemma_over_in_order(r: Record, other: Record)
    requires
        in_order(r),
    ensures
        in_order(over(r, other)),
    decreases other.len(),
{
    if other.len() > 0 {
        lemma_over_in_order(r, other.drop_last());
        lemma_with_in_order(over(r, other.drop_last()), other.last().0, other.last().1);
    }
}

/// A step's name that no column of another can be taken for.
pub open spec fn is_plain_name(name: Text) -> bool {
    &&& name.len() > 0
    &&& name[0] != '$'
    &&& !name.contains('.')
    &&& name != "first"@
    &&& name != "last"@
}

/// Whether the steps have such names, each its own.
pub open spec fn names_apart(s: SequenceOf) -> bool {
    &&& forall|n: int| 0 <= n < s.steps.len() ==> is_plain_name((#[trigger] s.steps[n]).name)
    &&& forall|m: int, n: int|
        0 <= m < n < s.steps.len() ==> (#[trigger] s.steps[m]).name != (#[trigger] s.steps[n]).name
}

/// A column of a row that is a field: it can be read in a step's columns.
pub open spec fn is_field_name(name: Text) -> bool {
    &&& name.len() > 0
    &&& name[0] != '$'
    &&& name[0] != '.'
}

/// The name of a step's column.
pub open spec fn of_step(step: Text, column: Text) -> Text {
    step + seq!['.'] + column
}

/// The column of one step is that of no other.
proof fn lemma_under_is(n: Text, e: Text, m: Text, c: Text)
    requires
        is_plain_name(n),
        is_plain_name(m),
        is_field_name(c),
    ensures
        under(n, e) == of_step(m, c) <==> n == m && e == c,
{
    let want = of_step(m, c);
    assert(want[0] == m[0]);
    if n == m && e == c {
        assert(!opentide_semantics::value::own(e));
    }
    if under(n, e) == want {
        if opentide_semantics::value::own(e) {
            assert(under(n, e)[0] == '$');
        } else {
            let a = of_step(n, e);
            assert(under(n, e) =~= a);
            assert(a[n.len() as int] == '.');
            assert(want[m.len() as int] == '.');
            if n.len() < m.len() {
                assert(want[n.len() as int] == m[n.len() as int]);
                assert(m.contains('.'));
            } else if m.len() < n.len() {
                assert(a[m.len() as int] == n[m.len() as int]);
                assert(n.contains('.'));
            }
            assert(n =~= a.take(n.len() as int));
            assert(m =~= want.take(m.len() as int));
            assert(e =~= a.skip(n.len() as int + 1));
            assert(c =~= want.skip(m.len() as int + 1));
        }
    }
}

/// The columns of a step's row under its name, as they are listed.
spec fn renamed(step: Text, row: Record) -> Record {
    row.map_values(|c: (Text, Value)| (under(step, c.0), c.1))
}

/// Where a step's column stands among them.
proof fn lemma_renamed_place(n: Text, row: Record, m: Text, c: Text)
    requires
        is_plain_name(n),
        is_plain_name(m),
        is_field_name(c),
    ensures
        place(renamed(n, row), of_step(m, c)) == if n == m {
            place(row, c)
        } else {
            -1
        },
    decreases row.len(),
{
    if row.len() > 0 {
        let rest = row.drop_last();
        lemma_renamed_place(n, rest, m, c);
        assert(renamed(n, row).drop_last() =~= renamed(n, rest));
        assert(renamed(n, row).last() == (under(n, row.last().0), row.last().1));
        lemma_under_is(n, row.last().0, m, c);
    } else {
        assert(renamed(n, row) =~= Seq::empty());
    }
}

/// Which columns a step's row has under its name.
proof fn lemma_prefixed_reads(n: Text, row: Record, m: Text, c: Text)
    requires
        is_plain_name(n),
        is_plain_name(m),
        is_field_name(c),
    ensures
        holds(prefixed(n, row), of_step(m, c)) == (n == m && holds(row, c)),
        holds(prefixed(n, row), of_step(m, c)) ==> value_at(prefixed(n, row), of_step(m, c))
            == value_at(row, c),
{
    let x = of_step(m, c);
    let all = renamed(n, row);
    assert(prefixed(n, row) == over(Seq::empty(), all));
    lemma_over(Seq::empty(), all, x);
    lemma_renamed_place(n, row, m, c);
    lemma_place(row, c);
    lemma_place(all, x);
    assert(place(Seq::<(Text, Value)>::empty(), x) == -1);
}

/// No step has a column without a dot that is not a module's own.
proof fn lemma_no_bare(n: Text, row: Record, x: Text)
    requires
        is_plain_name(n),
        x.len() > 0,
        x[0] != '$',
        !x.contains('.'),
    ensures
        !holds(prefixed(n, row), x),
{
    let all = renamed(n, row);
    assert(prefixed(n, row) == over(Seq::empty(), all));
    lemma_over(Seq::empty(), all, x);
    assert(place(Seq::<(Text, Value)>::empty(), x) == -1);
    lemma_listed(all, x);
    if holds(all, x) {
        let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).0 == x;
        let e = row[i].0;
        assert(all[i].0 == under(n, e));
        if opentide_semantics::value::own(e) {
            assert(under(n, e)[0] == '$');
        } else {
            assert(under(n, e) =~= of_step(n, e));
            assert(of_step(n, e)[n.len() as int] == '.');
            assert(x.contains('.'));
        }
    }
}

/// Which columns the joined rows of the first `k` steps have under the name of the step `m`.
proof fn lemma_joined_reads(s: SequenceOf, at: Seq<int>, k: nat, m: int, c: Text)
    requires
        names_apart(s),
        k <= s.steps.len(),
        0 <= m < s.steps.len(),
        is_field_name(c),
    ensures
        holds(joined(s, at, k), of_step(s.steps[m].name, c)) == (m < k && holds(
            s.steps[m].table[at[m]].row,
            c,
        )),
        holds(joined(s, at, k), of_step(s.steps[m].name, c)) ==> value_at(
            joined(s, at, k),
            of_step(s.steps[m].name, c),
        ) == value_at(s.steps[m].table[at[m]].row, c),
    decreases k,
{
    let x = of_step(s.steps[m].name, c);
    if k > 0 {
        let i = k - 1;
        lemma_joined_reads(s, at, i as nat, m, c);
        let (name, row) = (s.steps[i].name, s.steps[i].table[at[i]].row);
        lemma_over(joined(s, at, i as nat), prefixed(name, row), x);
        assert(is_plain_name(s.steps[i].name));
        assert(is_plain_name(s.steps[m].name));
        lemma_prefixed_reads(name, row, s.steps[m].name, c);
        if i != m {
            if i < m {
                assert(s.steps[i].name != s.steps[m].name);
            } else {
                assert(s.steps[m].name != s.steps[i].name);
            }
        }
    } else {
        assert(place(Seq::<(Text, Value)>::empty(), x) == -1);
    }
}

/// They have none without a dot.
proof fn lemma_joined_bare(s: SequenceOf, at: Seq<int>, k: nat, x: Text)
    requires
        names_apart(s),
        k <= s.steps.len(),
        x.len() > 0,
        x[0] != '$',
        !x.contains('.'),
    ensures
        !holds(joined(s, at, k), x),
    decreases k,
{
    if k > 0 {
        let i = k - 1;
        lemma_joined_bare(s, at, i as nat, x);
        let (name, row) = (s.steps[i].name, s.steps[i].table[at[i]].row);
        lemma_over(joined(s, at, i as nat), prefixed(name, row), x);
        assert(is_plain_name(s.steps[i].name));
        lemma_no_bare(name, row, x);
    } else {
        assert(place(Seq::<(Text, Value)>::empty(), x) == -1);
    }
}

/// The joined rows are in order.
proof fn lemma_joined_in_order(s: SequenceOf, at: Seq<int>, k: nat)
    ensures
        in_order(joined(s, at, k)),
    decreases k,
{
    if k > 0 {
        lemma_joined_in_order(s, at, (k - 1) as nat);
        lemma_over_in_order(
            joined(s, at, (k - 1) as nat),
            prefixed(s.steps[k - 1].name, s.steps[k - 1].table[at[k - 1]].row),
        );
    }
}

/// An occurrence's row is in order, and has its two times.
pub proof fn lemma_occurrence_ends(s: SequenceOf, r: Reading, at: Seq<int>)
    ensures
        in_order(occurrence(s, r, at).row),
        column(Value::Map(occurrence(s, r, at).row), "first"@) == end_time(
            s,
            times_at(s, r, at),
            false,
        ),
        column(Value::Map(occurrence(s, r, at).row), "last"@) == end_time(
            s,
            times_at(s, r, at),
            true,
        ),
{
    reveal_strlit("first");
    reveal_strlit("last");
    let first = end_time(s, times_at(s, r, at), false);
    let last = end_time(s, times_at(s, r, at), true);
    let base = joined(s, at, s.steps.len());
    let one = with(base, "first"@, first);
    let row = with(one, "last"@, last);
    assert("first"@.len() != "last"@.len());
    lemma_joined_in_order(s, at, s.steps.len());
    lemma_with_in_order(base, "first"@, first);
    lemma_with_in_order(one, "last"@, last);
    lemma_with(base, "first"@, first, "first"@);
    lemma_with(one, "last"@, last, "first"@);
    lemma_with(one, "last"@, last, "last"@);
    reveal(column);
}

/// No name of fewer characters than a step's name and a dot is held below it.
proof fn lemma_below_name(row: Record, name: Text, c: Text, most: nat)
    requires
        is_plain_name(name),
        most <= name.len() + 1,
        !holds(row, name),
    ensures
        below(Value::Map(row), of_step(name, c), most) == Value::Missing,
    decreases most,
{
    let x = of_step(name, c);
    if 1 < most <= x.len() {
        let at = most - 1;
        if at < name.len() {
            assert(x[at] == name[at]);
            assert(name[at] != '.') by {
                assert(!name.contains('.'));
            }
        } else {
            assert(x.take(at) =~= name);
            lemma_place(row, name);
        }
        lemma_below_name(row, name, c, at as nat);
    }
}

/// What is below a prefix of a step's column is what is below that of the field in its row.
proof fn lemma_below_step(s: SequenceOf, r: Reading, at: Seq<int>, m: int, c: Text, q: nat)
    requires
        names_apart(s),
        at.len() == s.steps.len(),
        0 <= m < s.steps.len(),
        is_field_name(c),
        q <= c.len(),
    ensures
        below(
            Value::Map(occurrence(s, r, at).row),
            of_step(s.steps[m].name, c),
            (s.steps[m].name.len() + 1 + q) as nat,
        ) == below(Value::Map(s.steps[m].table[at[m]].row), c, q),
    decreases q,
{
    let name = s.steps[m].name;
    let x = of_step(name, c);
    let row = occurrence(s, r, at).row;
    let own = s.steps[m].table[at[m]].row;
    let len = name.len() as int;
    assert(is_plain_name(s.steps[m].name));
    lemma_row_bare(s, r, at, name);
    if q == 0 {
        lemma_below_name(row, name, c, (len + 1) as nat);
    } else if q == 1 {
        assert(x[len + 1] == c[0]);
        lemma_below_name(row, name, c, (len + 1) as nat);
    } else {
        let here = len + q;
        let cut = q - 1;
        lemma_below_step(s, r, at, m, c, cut as nat);
        assert(x[here] == c[cut]);
        let less = c.take(cut);
        assert(is_field_name(less));
        assert(x.take(here) =~= of_step(name, less));
        lemma_row_reads(s, r, at, m, less);
        lemma_place(row, x.take(here));
        lemma_place(own, less);
        assert(x.skip(here + 1) =~= c.skip(cut + 1));
    }
}

/// An occurrence's row has no column of a step's name alone.
proof fn lemma_row_bare(s: SequenceOf, r: Reading, at: Seq<int>, name: Text)
    requires
        names_apart(s),
        is_plain_name(name),
    ensures
        !holds(occurrence(s, r, at).row, name),
{
    let first = end_time(s, times_at(s, r, at), false);
    let last = end_time(s, times_at(s, r, at), true);
    let base = joined(s, at, s.steps.len());
    lemma_with(base, "first"@, first, name);
    lemma_with(with(base, "first"@, first), "last"@, last, name);
    lemma_joined_bare(s, at, s.steps.len(), name);
}

/// The columns of an occurrence's row under a step's name are those of its row.
proof fn lemma_row_reads(s: SequenceOf, r: Reading, at: Seq<int>, m: int, c: Text)
    requires
        names_apart(s),
        0 <= m < s.steps.len(),
        is_field_name(c),
    ensures
        holds(occurrence(s, r, at).row, of_step(s.steps[m].name, c)) == holds(
            s.steps[m].table[at[m]].row,
            c,
        ),
        holds(s.steps[m].table[at[m]].row, c) ==> value_at(
            occurrence(s, r, at).row,
            of_step(s.steps[m].name, c),
        ) == value_at(s.steps[m].table[at[m]].row, c),
{
    reveal_strlit("first");
    reveal_strlit("last");
    let name = s.steps[m].name;
    let x = of_step(name, c);
    let first = end_time(s, times_at(s, r, at), false);
    let last = end_time(s, times_at(s, r, at), true);
    let base = joined(s, at, s.steps.len());
    assert(x[name.len() as int] == '.');
    assert(x != "first"@) by {
        if x == "first"@ {
            assert("first"@.contains('.'));
        }
    }
    assert(x != "last"@) by {
        if x == "last"@ {
            assert("last"@.contains('.'));
        }
    }
    lemma_with(base, "first"@, first, x);
    lemma_with(with(base, "first"@, first), "last"@, last, x);
    lemma_joined_reads(s, at, s.steps.len(), m, c);
}

/// A step's column in an occurrence's row reads as the field in the row of that step.
pub proof fn lemma_occurrence_reads(s: SequenceOf, r: Reading, at: Seq<int>, m: int, c: Text)
    requires
        names_apart(s),
        at.len() == s.steps.len(),
        0 <= m < s.steps.len(),
        is_field_name(c),
    ensures
        column(Value::Map(occurrence(s, r, at).row), of_step(s.steps[m].name, c)) == column(
            Value::Map(s.steps[m].table[at[m]].row),
            c,
        ),
{
    let name = s.steps[m].name;
    assert(of_step(name, c).len() == name.len() + 1 + c.len());
    lemma_row_reads(s, r, at, m, c);
    lemma_below_step(s, r, at, m, c, c.len());
    reveal(column);
}

} // verus!
