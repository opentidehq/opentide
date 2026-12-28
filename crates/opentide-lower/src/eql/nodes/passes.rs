//! Whether what the node asks of a row beside other rows says nothing that the query does
//! not: a row with a tiebreaker follows any other with one, and a missing event is at
//! another time than the events beside it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence as Matched, Term as Written};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, Slot, beside, slots};
use opentide_semantics::test::{compare, test};
use opentide_semantics::text::decimal;
use opentide_semantics::truth::{all, any};
use opentide_semantics::value::{Record, Text, Value, column, one};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::super::meaning::column_of;
use super::super::meaning::sequences::times;
use super::super::meaning::steps::{Log, time_of};
use super::super::mirrors::{
    is_beside, is_not_said, is_settled_by, passes_as, rows_before, stages,
};
use super::mirrored::{asked_scope, lemma_field_of};
use super::{
    held, is_apart_from, is_same_time, name_of_step, open_named, present_before, present_from,
    row_at, where_of,
};
use crate::told::pending::{Readings, wanted_of};
use crate::told::{plain, there};

verus! {

// The times.
/// A test finds two times equal when they are one.
proof fn lemma_same_time(w: World, a: int, b: int)
    ensures
        is_same_time(w, Value::Time(a), Value::Time(b)) <==> a == b,
{
    reveal(test);
    let p = plain(means::Op::Eq, Case::Exact);
    let against = seq![Value::Time(b)];
    assert(opentide_semantics::test::compared_with(against, p.elements->Set_0) =~= against) by {
        reveal_with_fuel(Seq::flatten, 3);
    }
    let said = against.map_values(
        |v: Value| compare(w.env, w.module.tokenizers, p, Value::Time(a), v),
    );
    assert(said =~= seq![compare(w.env, w.module.tokenizers, p, Value::Time(a), Value::Time(b))]);
    assert(said[0] == compare(w.env, w.module.tokenizers, p, Value::Time(a), Value::Time(b)));
    assert(said.contains(said[0]));
}

/// A time is at no time that there is not.
proof fn lemma_no_time(w: World, own: Value)
    ensures
        !is_same_time(w, own, Value::Missing),
{
    reveal(test);
    let p = plain(means::Op::Eq, Case::Exact);
    let against = seq![Value::Missing];
    assert(opentide_semantics::test::compared_with(against, p.elements->Set_0) =~= against) by {
        reveal_with_fuel(Seq::flatten, 3);
    }
    let matching = |t: Value|
        any(
            against.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v)),
        );
    assert forall|t: Value| #[trigger] matching(t) is Unknown by {
        let said = against.map_values(|v: Value| compare(w.env, w.module.tokenizers, p, t, v));
        assert(said[0] is Unknown);
        assert(said.contains(said[0]));
    }
}

/// A row with no columns holds nothing.
proof fn lemma_nothing_below(name: Text, most: nat)
    ensures
        opentide_semantics::value::below(Value::Map(Seq::empty()), name, most) == Value::Missing,
    decreases most,
{
    if !(most <= 1 || most > name.len()) {
        lemma_nothing_below(name, (most - 1) as nat);
    }
}

proof fn lemma_nothing_held(name: Text)
    ensures
        held(Seq::<(Text, Value)>::empty(), name) == Value::Missing,
{
    lemma_nothing_below(name, name.len());
    let none = Seq::<(Text, Value)>::empty();
    assert(opentide_semantics::value::place(none, name) == -1);
    assert(!opentide_semantics::value::holds(none, name));
    assert(opentide_semantics::value::below(Value::Map(none), name, name.len()) == Value::Missing);
    reveal_with_fuel(column, 2);
    assert(column(Value::Map(none), name) == Value::Missing);
}

// The steps beside one.
proof fn lemma_present_before(terms: Seq<Written>, n: int)
    requires
        0 <= n <= terms.len(),
    ensures
        match present_before(terms, n) {
            Some(m) => 0 <= m < n && !terms[m].missing && forall|k: int|
                m < k < n ==> (#[trigger] terms[k]).missing,
            None => forall|k: int| 0 <= k < n ==> (#[trigger] terms[k]).missing,
        },
    decreases n,
{
    if n > 0 && terms[n - 1].missing {
        lemma_present_before(terms, n - 1);
    }
}

proof fn lemma_present_from(terms: Seq<Written>, n: int)
    requires
        0 <= n <= terms.len(),
    ensures
        match present_from(terms, n) {
            Some(m) => n <= m < terms.len() && !terms[m].missing && forall|k: int|
                n <= k < m ==> (#[trigger] terms[k]).missing,
            None => forall|k: int| n <= k < terms.len() ==> (#[trigger] terms[k]).missing,
        },
    decreases terms.len() - n,
{
    if n < terms.len() && terms[n].missing {
        lemma_present_from(terms, n + 1);
    }
}

// How many rows the steps have.
proof fn lemma_rows_grow(q: Matched, a: int, b: int)
    requires
        0 <= a <= b <= stages(q).len(),
    ensures
        0 <= rows_before(q, a) <= rows_before(q, b),
    decreases b,
{
    if b > 0 {
        if a < b {
            lemma_rows_grow(q, a, b - 1);
        } else {
            lemma_rows_grow(q, a - 1, b - 1);
        }
    }
}

/// Missing events have no rows.
proof fn lemma_rows_missing(q: Matched, a: int, b: int)
    requires
        0 <= a <= b <= stages(q).len(),
        forall|k: int| a <= k < b ==> (#[trigger] stages(q)[k]).missing,
    ensures
        rows_before(q, b) == rows_before(q, a),
    decreases b - a,
{
    if a < b {
        assert(stages(q)[b - 1].missing);
        lemma_rows_missing(q, a, b - 1);
    }
}

// The slots.
proof fn lemma_filter_same(of: Seq<int>, one: spec_fn(int) -> bool, other: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> one(#[trigger] of[i]) == other(of[i]),
    ensures
        of.filter(one) == of.filter(other),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(one(of[of.len() - 1]) == other(of[of.len() - 1]));
        assert forall|i: int| 0 <= i < of.drop_last().len() implies one(#[trigger] of.drop_last()[i])
            == other(of.drop_last()[i]) by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_filter_same(of.drop_last(), one, other);
    }
}

proof fn lemma_filter_whole(of: Seq<int>, holds: spec_fn(int) -> bool, all: bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> holds(#[trigger] of[i]) == all,
    ensures
        of.filter(holds) == if all {
            of
        } else {
            Seq::<int>::empty()
        },
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(holds(of[of.len() - 1]) == all);
        assert forall|i: int| 0 <= i < of.drop_last().len() implies holds(
            #[trigger] of.drop_last()[i],
        ) == all by {
            assert(of.drop_last()[i] == of[i]);
        }
        lemma_filter_whole(of.drop_last(), holds, all);
        if all {
            assert(of.drop_last().push(of.last()) =~= of);
        }
    } else {
        assert(of =~= Seq::<int>::empty());
    }
}

/// The numbers of the slots that a row fills, of the first `n` steps.
spec fn filled(s: SequenceOf, n: nat) -> Seq<int> {
    let of = slots(s, n);
    Seq::new(of.len(), |i: int| i).filter(|i: int| !of[i].forbid)
}

/// Whether the machine's steps stand as often and are missing where the query's are.
pub open spec fn stand_alike(s: SequenceOf, q: Matched) -> bool {
    &&& s.steps.len() == stages(q).len()
    &&& s.times.len() == stages(q).len()
    &&& forall|n: int|
        0 <= n < stages(q).len() ==> (#[trigger] s.steps[n]).forbid == stages(q)[n].missing
    &&& forall|n: int| 0 <= n < s.times.len() ==> #[trigger] s.times[n] == times(stages(q)[n])
    &&& forall|n: int| 0 <= n < stages(q).len() ==> (#[trigger] s.steps[n]).name == name_of_step(n)
}

/// A row fills the slots step by step: those of step `m` are the ones from the number of
/// rows before it.
proof fn lemma_filled(s: SequenceOf, q: Matched, n: int)
    requires
        stand_alike(s, q),
        0 <= n <= stages(q).len(),
    ensures
        filled(s, n as nat).len() == rows_before(q, n),
        forall|k: int|
            0 <= k < filled(s, n as nat).len() ==> {
                let at = #[trigger] filled(s, n as nat)[k];
                &&& 0 <= at < slots(s, n as nat).len()
                &&& 0 <= slots(s, n as nat)[at].step < n
                &&& !stages(q)[slots(s, n as nat)[at].step].missing
            },
        forall|m: int, k: int|
            0 <= m < n && !stages(q)[m].missing && 0 <= k < filled(s, n as nat).len() ==> (
            slots(s, n as nat)[#[trigger] filled(s, n as nat)[k]].step == m <==> #[trigger] rows_before(
                q,
                m,
            ) <= k < rows_before(q, m + 1)),
    decreases n,
{
    if n == 0 {
        assert(slots(s, 0) =~= Seq::<Slot>::empty());
        reveal(Seq::filter);
        assert(filled(s, 0) =~= Seq::<int>::empty());
    } else {
        lemma_filled(s, q, n - 1);
        let step = n - 1;
        let forbid = stages(q)[step].missing;
        assert(s.steps[step].forbid == forbid);
        assert(s.times[step] == times(stages(q)[step]));
        let count: nat = if forbid {
            1
        } else {
            times(stages(q)[step])
        };
        let before = slots(s, step as nat);
        let block = Seq::new(count, |k: int| Slot { step, forbid });
        let of = slots(s, n as nat);
        assert(of =~= before + block);
        let first = Seq::new(before.len(), |i: int| i);
        let second = Seq::new(count, |k: int| before.len() + k);
        assert(Seq::new(of.len(), |i: int| i) =~= first + second);
        let held_now = |i: int| !of[i].forbid;
        let held_before = |i: int| !before[i].forbid;
        Seq::<int>::filter_distributes_over_add(first, second, held_now);
        assert forall|i: int| 0 <= i < first.len() implies held_now(#[trigger] first[i])
            == held_before(first[i]) by {
            assert(of[i] == before[i]);
        }
        lemma_filter_same(first, held_now, held_before);
        assert forall|i: int| 0 <= i < second.len() implies held_now(#[trigger] second[i])
            == !forbid by {
            assert(of[before.len() + i] == block[i]);
        }
        lemma_filter_whole(second, held_now, !forbid);
        let was = filled(s, step as nat);
        let new = if forbid {
            Seq::<int>::empty()
        } else {
            second
        };
        let now = filled(s, n as nat);
        assert(now =~= was + new);
        assert(rows_before(q, n) == rows_before(q, step) + new.len());
        assert forall|k: int| 0 <= k < now.len() implies {
            let at = #[trigger] now[k];
            &&& 0 <= at < of.len()
            &&& 0 <= of[at].step < n
            &&& !stages(q)[of[at].step].missing
            &&& (k < was.len() ==> of[at] == before[was[k]])
            &&& (k >= was.len() ==> of[at].step == step)
        } by {
            if k < was.len() {
                assert(now[k] == was[k]);
            } else {
                assert(now[k] == second[k - was.len()]);
                assert(of[before.len() + (k - was.len())] == block[k - was.len()]);
            }
        }
        assert forall|m: int, k: int|
            0 <= m < n && !stages(q)[m].missing && 0 <= k < now.len() implies (
        of[#[trigger] now[k]].step == m <==> #[trigger] rows_before(q, m) <= k < rows_before(
            q,
            m + 1,
        )) by {
            lemma_rows_grow(q, m, m);
            if m < step {
                lemma_rows_grow(q, m + 1, step);
                if k < was.len() {
                    assert(now[k] == was[k]);
                } else {
                    assert(of[now[k]].step == step);
                }
            } else {
                if k < was.len() {
                    assert(now[k] == was[k]);
                    assert(of[now[k]].step < step);
                } else {
                    assert(of[now[k]].step == step);
                }
            }
        }
    }
}

// The rows beside one.
/// The name of the step that the row at `i` fills.
spec fn name_at(x: Search, i: int) -> Text {
    x.seq.steps[x.slots[x.wanted[i]].step].name
}

/// Each name has the last row found for it, and only the found rows stand beside.
proof fn lemma_beside_rows(x: Search, at: Scope, found: Found)
    requires
        found.len() <= x.wanted.len(),
        at.of == Map::<Text, Record>::empty(),
    ensures
        forall|i: int|
            0 <= i < found.len() && (forall|j: int|
                i < j < found.len() ==> #[trigger] name_at(x, j) != name_at(x, i)) ==> {
                &&& beside(x, at, found).of.contains_key(#[trigger] name_at(x, i))
                &&& beside(x, at, found).of[name_at(x, i)] == found[i].tuple.row
            },
        forall|name: Text| #[trigger]
            beside(x, at, found).of.contains_key(name) ==> exists|i: int|
                0 <= i < found.len() && beside(x, at, found).of[name] == (
                #[trigger] found[i]).tuple.row,
    decreases found.len(),
{
    if found.len() > 0 {
        let rest = found.drop_last();
        lemma_beside_rows(x, at, rest);
        let last = found.len() - 1;
        let of = beside(x, at, found).of;
        let was = beside(x, at, rest).of;
        assert(of == was.insert(name_at(x, last), found[last].tuple.row));
        assert forall|i: int|
            0 <= i < found.len() && (forall|j: int|
                i < j < found.len() ==> #[trigger] name_at(x, j) != name_at(x, i)) implies {
            &&& of.contains_key(#[trigger] name_at(x, i))
            &&& of[name_at(x, i)] == found[i].tuple.row
        } by {
            if i < last {
                assert(name_at(x, last) != name_at(x, i));
                assert forall|j: int| i < j < rest.len() implies #[trigger] name_at(x, j)
                    != name_at(x, i) by {}
                assert(rest[i] == found[i]);
            }
        }
        assert forall|name: Text| #[trigger] of.contains_key(name) implies exists|i: int|
            0 <= i < found.len() && of[name] == (#[trigger] found[i]).tuple.row by {
            if name == name_at(x, last) {
                assert(of[name] == found[last].tuple.row);
            } else {
                assert(was.contains_key(name));
                let i = choose|i: int|
                    0 <= i < rest.len() && was[name] == (#[trigger] rest[i]).tuple.row;
                assert(rest[i] == found[i]);
            }
        }
    }
}

// What passes.
/// A row with a tiebreaker passes beside rows that have one.
proof fn lemma_follows_passes(
    w: World,
    s: SequenceOf,
    time: Text,
    tie: Text,
    before: int,
    open: Text,
    row: Entry,
    found: Found,
)
    requires
        there(held(row.tuple.row, tie)),
        forall|i: int| 0 <= i < found.len() ==> there(held((#[trigger] found[i]).tuple.row, tie)),
    ensures
        super::may_follow(time, tie, before, open)(w, asked_scope(s, row, found)),
{
    let x = Search {
        seq: s,
        slots: slots(s, s.steps.len()),
        wanted: wanted_of(s),
        tables: arbitrary(),
        until: arbitrary(),
        broken: arbitrary(),
        run: arbitrary(),
        at: arbitrary(),
    };
    let base = Scope::empty(arbitrary()).on(row.nth, row.tuple.row);
    let scope = asked_scope(s, row, found);
    assert(scope == beside(x, base, found));
    assert(scope.row == row.tuple.row) by {
        lemma_beside_row(x, base, found);
    }
    let name = name_of_step(before);
    if scope.of.contains_key(name) {
        if found.len() <= x.wanted.len() {
            lemma_beside_rows(x, base, found);
            let i = choose|i: int|
                0 <= i < found.len() && scope.of[name] == (#[trigger] found[i]).tuple.row;
            assert(there(held(found[i].tuple.row, tie)));
        }
        assert(there(held(row_at(scope, before), tie)));
    } else {
        lemma_nothing_held(time);
        lemma_no_time(w, held(scope.row, time));
    }
}

/// The row asked stays the row.
proof fn lemma_beside_row(x: Search, at: Scope, found: Found)
    ensures
        beside(x, at, found).row == at.row,
    decreases found.len(),
{
    if found.len() > 0 && found.len() <= x.wanted.len() {
        lemma_beside_row(x, at, found.drop_last());
    }
}

/// The last row of a step is the one that its name has.
proof fn lemma_last_row(
    s: SequenceOf,
    q: Matched,
    row: Entry,
    found: Found,
    m: int,
    i: int,
)
    requires
        stand_alike(s, q),
        0 <= m < stages(q).len(),
        !stages(q)[m].missing,
        found.len() == wanted_of(s).len(),
        0 <= i < found.len(),
        rows_before(q, m) <= i,
        i == rows_before(q, m + 1) - 1,
    ensures
        row_at(asked_scope(s, row, found), m) == found[i].tuple.row,
{
    let len = stages(q).len() as int;
    let x = Search {
        seq: s,
        slots: slots(s, s.steps.len()),
        wanted: wanted_of(s),
        tables: arbitrary(),
        until: arbitrary(),
        broken: arbitrary(),
        run: arbitrary(),
        at: arbitrary(),
    };
    let base = Scope::empty(arbitrary()).on(row.nth, row.tuple.row);
    assert(asked_scope(s, row, found) == beside(x, base, found));
    lemma_filled(s, q, len);
    assert(x.wanted == filled(s, len as nat));
    assert(x.slots[x.wanted[i]].step == m);
    assert(name_at(x, i) == name_of_step(m));
    assert forall|j: int| i < j < found.len() implies #[trigger] name_at(x, j) != name_at(x, i) by {
        let other = x.slots[x.wanted[j]].step;
        assert(other != m);
        assert(name_at(x, j) == name_of_step(other));
        opentide_semantics::written::lemma_decimal((m + 1) as nat);
        opentide_semantics::written::lemma_decimal((other + 1) as nat);
    }
    lemma_beside_rows(x, base, found);
}

/// The row beside a missing event is the last of the step before it, and the first of the
/// step after.
proof fn lemma_beside_missing(
    s: SequenceOf,
    q: Matched,
    n: int,
    row: Entry,
    found: Found,
)
    requires
        stand_alike(s, q),
        0 <= n < stages(q).len(),
        stages(q)[n].missing,
        found.len() == wanted_of(s).len(),
    ensures
        ({
            let scope = asked_scope(s, row, found);
            let at = rows_before(q, n);
            &&& scope.row == row.tuple.row
            &&& 0 <= at <= found.len()
            &&& match present_before(stages(q), n) {
                Some(b) => at > 0 && row_at(scope, b) == found[at - 1].tuple.row,
                None => at == 0,
            }
            &&& match present_from(stages(q), n) {
                Some(m) => at < found.len() && (times(stages(q)[m]) == 1 ==> row_at(scope, m)
                    == found[at].tuple.row),
                None => at == found.len(),
            }
        }),
{
    let len = stages(q).len() as int;
    let x = Search {
        seq: s,
        slots: slots(s, s.steps.len()),
        wanted: wanted_of(s),
        tables: arbitrary(),
        until: arbitrary(),
        broken: arbitrary(),
        run: arbitrary(),
        at: arbitrary(),
    };
    let base = Scope::empty(arbitrary()).on(row.nth, row.tuple.row);
    let scope = asked_scope(s, row, found);
    assert(scope == beside(x, base, found));
    lemma_beside_row(x, base, found);
    lemma_filled(s, q, len);
    assert(x.wanted == filled(s, len as nat));
    lemma_beside_rows(x, base, found);
    let at = rows_before(q, n);
    lemma_rows_grow(q, n, len);
    lemma_present_before(stages(q), n);
    if let Some(b) = present_before(stages(q), n) {
        lemma_rows_missing(q, b + 1, n);
        lemma_rows_grow(q, b, b);
        assert(rows_before(q, b + 1) == rows_before(q, b) + times(stages(q)[b]));
        lemma_last_row(s, q, row, found, b, at - 1);
    } else {
        lemma_rows_missing(q, 0, n);
    }
    lemma_present_from(stages(q), n);
    if let Some(m) = present_from(stages(q), n) {
        lemma_rows_missing(q, n, m);
        assert(rows_before(q, m + 1) == rows_before(q, m) + times(stages(q)[m]));
        lemma_rows_grow(q, m + 1, len);
        if times(stages(q)[m]) == 1 {
            lemma_last_row(s, q, row, found, m, at);
        }
    } else {
        lemma_rows_missing(q, n, len);
    }
}

/// What `where_of` asks passes wherever the query asks nothing, and tells a missing event's
/// time from those beside it.
pub proof fn lemma_passes(
    w: World,
    log: Log,
    q: Matched,
    s: SequenceOf,
    r: Readings,
    time: Text,
    tie: Option<Text>,
    open: Text,
)
    requires
        stand_alike(s, q),
        !is_not_said(log, q),
        stages(q).len() <= usize::MAX,
        time == column_of(log.timestamp),
        tie == match log.tiebreaker {
            Some(field) => Some(column_of(field)),
            None => None::<Text>,
        },
        forall|n: int, row: Entry, found: Found|
            0 <= n < stages(q).len() ==> #[trigger] (r.passes)(n, row, found) == match where_of(
                time,
                tie,
                open,
                stages(q),
                n,
            ) {
                Some(holds) => holds(w, asked_scope(s, row, found)),
                None => true,
            },
    ensures
        passes_as(log, q, s, r),
{
    let st = stages(q);
    assert forall|n: int, row: Entry, found: Found|
        0 <= n < st.len() && !st[n].missing && is_settled_by(log, row.tuple.row) && (forall|i: int|
            0 <= i < found.len() ==> is_settled_by(
                log,
                (#[trigger] found[i]).tuple.row,
            )) implies #[trigger] (r.passes)(n, row, found) by {
        if let Some(column) = tie {
            if let Some(before) = present_before(st, n) {
                let field = log.tiebreaker->0;
                lemma_field_of(log, field, row.tuple.row);
                assert forall|i: int| 0 <= i < found.len() implies there(
                    held((#[trigger] found[i]).tuple.row, column),
                ) by {
                    assert(is_settled_by(log, found[i].tuple.row));
                    lemma_field_of(log, field, found[i].tuple.row);
                }
                lemma_follows_passes(w, s, time, column, before, open, row, found);
            }
        }
    }
    assert forall|n: int, row: Entry, found: Found|
        0 <= n < st.len() && st[n].missing && found.len() == wanted_of(s).len() && time_of(
            log,
            row.tuple.row,
        ) is Some && (forall|i: int|
            0 <= i < found.len() ==> time_of(log, (#[trigger] found[i]).tuple.row) is Some) implies (
        #[trigger] (r.passes)(n, row, found) <==> (log.tiebreaker is Some ==> is_beside(
            log,
            rows_before(q, n),
            row,
            found,
        ))) by {
        if log.tiebreaker is Some {
            let scope = asked_scope(s, row, found);
            let at = rows_before(q, n);
            lemma_beside_missing(s, q, n, row, found);
            lemma_present_before(st, n);
            lemma_present_from(st, n);
            let around = super::around(st, n);
            assert(around.len() == 2);
            // Each time beside is one: the test tells them apart as the query does.
            assert forall|i: int| 0 <= i < found.len() implies (is_same_time(
                w,
                held(row.tuple.row, time),
                held((#[trigger] found[i]).tuple.row, time),
            ) <==> time_of(log, row.tuple.row) == time_of(log, found[i].tuple.row)) by {
                lemma_field_of(log, log.timestamp, row.tuple.row);
                lemma_field_of(log, log.timestamp, found[i].tuple.row);
                assert(time_of(log, found[i].tuple.row) is Some);
                lemma_same_time(
                    w,
                    time_of(log, row.tuple.row)->0,
                    time_of(log, found[i].tuple.row)->0,
                );
            }
            if let Some(m) = present_from(st, n) {
                // A step of several runs does not follow a missing event here.
                assert(m > n);
                assert(st[m - 1].missing);
                assert(times(st[m]) == 1) by {
                    assert(st[(m - 1)].missing && !st[m].missing);
                }
            }
            let before_apart = 0 < at <= found.len() ==> time_of(log, row.tuple.row) != time_of(
                log,
                found[at - 1].tuple.row,
            );
            let after_apart = 0 <= at < found.len() ==> time_of(log, row.tuple.row) != time_of(
                log,
                found[at].tuple.row,
            );
            let apart = |i: int|
                around[i] is Some ==> !is_same_time(
                    w,
                    held(scope.row, time),
                    held(row_at(scope, around[i]->0 as int), time),
                );
            assert(apart(0) <==> before_apart);
            assert(apart(1) <==> after_apart);
            assert(is_apart_from(w, scope, time, around) <==> apart(0) && apart(1));
        }
    }
}

} // verus!
