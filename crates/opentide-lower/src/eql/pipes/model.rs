//! What the steps of `decide` do to the rows: the first `run` pipes keep what the meaning's one
//! window of places keeps.
//!
//! Of events a pipe either keeps the first places from the end the first pipe counts from, skips
//! places from there, or, where it counts from the other end, can keep nothing more than is
//! left. Of sequences each pipe keeps the first or last places of what is left, and with at
//! most one turn that is the window moved back inside the rows once, at the end.
//!
//! Only ghost code: a normal build has none of it.
use super::{Rows, Run, Step, step_spec};
use crate::eql::meaning::pipes::{
    Found, Window, computed, counted, kept, lemma_run_after, narrowed, pushed_in, run, run_after,
    taken, window,
};
use opentide_eql::reading::Pipe;
use opentide_semantics::env::Table;
use vstd::prelude::*;

verus! {

/// The lesser of two numbers.
pub(in crate::eql) open(in crate::eql) spec fn lesser(a: int, b: int) -> int {
    if a < b {
        a
    } else {
        b
    }
}

/// The greater of two numbers.
pub(in crate::eql) open(in crate::eql) spec fn greater(a: int, b: int) -> int {
    if a > b {
        a
    } else {
        b
    }
}

/// The rows from `a` and before `b`, none where there are none.
pub(in crate::eql) open(in crate::eql) spec fn rng<T>(s: Seq<T>, a: int, b: int) -> Seq<T> {
    if 0 <= a && a < b && b <= s.len() {
        s.subrange(a, b)
    } else {
        Seq::empty()
    }
}

/// The first `n` rows, or all.
pub(in crate::eql) open(in crate::eql) spec fn first_of<T>(s: Seq<T>, n: int) -> Seq<T> {
    s.take(lesser(greater(n, 0), s.len() as int))
}

/// The last `n` rows, or all.
pub(in crate::eql) open(in crate::eql) spec fn last_of<T>(s: Seq<T>, n: int) -> Seq<T> {
    s.skip(greater(s.len() - greater(n, 0), 0))
}

/// All rows but the first `n`.
pub(in crate::eql) open(in crate::eql) spec fn after_of<T>(s: Seq<T>, n: int) -> Seq<T> {
    s.skip(lesser(greater(n, 0), s.len() as int))
}

/// What the steps do to the rows of a line, which is in the order that the first pipe counts
/// from: a step that counts from the end of the line's front keeps or skips there, and one that
/// counts from the other end, there.
pub(in crate::eql) open(in crate::eql) spec fn applied<T>(
    steps: Seq<Step>,
    front: bool,
    line: Seq<T>,
) -> Seq<T>
    decreases steps.len(),
{
    if steps.len() == 0 {
        line
    } else {
        let before = applied(steps.drop_last(), front, line);
        match steps.last() {
            Step::Keep { count, latest } => if latest == front {
                first_of(before, count as int)
            } else {
                last_of(before, count as int)
            },
            Step::After { skip, latest } => if latest == front {
                after_of(before, skip as int)
            } else {
                first_of(before, before.len() - skip as int)
            },
            Step::Box => before,
        }
    }
}

/// The steps that `decide` takes for the first `k` pipes, and what it has left.
pub(in crate::eql) open(in crate::eql) spec fn states(of: Rows, pipes: Seq<Pipe>, k: nat) -> (
    Seq<Step>,
    Run,
)
    decreases k,
{
    if k == 0 {
        (Seq::empty(), Run { boxed: false, kind: None, first: None, last: None, turned: false })
    } else {
        let (steps, state) = states(of, pipes, (k - 1) as nat);
        let (one, next) = step_spec(state, of, pipes[k - 1]);
        (steps.push(one), next)
    }
}

/// The rows that the meaning keeps of a line: the window of places, moved back inside the rows
/// of sequences.
pub(in crate::eql) open(in crate::eql) spec fn cut(
    found: Found,
    pipes: Seq<Pipe>,
    line: Table,
) -> Table {
    let places = window(Window { lo: 0, hi: pipes[0].count->0 as int }, pipes[0].name@, pipes);
    taken(
        if found is Sequences {
            pushed_in(places, line.len() as int)
        } else {
            places
        },
        line,
    )
}

/// Whether the first pipe counts from the end of the line, which is its far end: the latest
/// events, where it is a `tail` or the query asks for nothing.
pub(in crate::eql) open(in crate::eql) spec fn from_latest(of: Rows, pipes: Seq<Pipe>) -> bool {
    pipes[0].name@ == "tail"@ || of is Everything
}

// ---- Places of a line
/// What the places of a window are of a line.
proof fn lemma_taken_is_rng(w: Window, line: Table)
    ensures
        taken(w, line) == rng(line, greater(w.lo, 0), lesser(w.hi, line.len() as int)),
{
}

/// The first places of some.
proof fn lemma_first_rng<T>(s: Seq<T>, a: int, b: int, c: int)
    requires
        0 <= a,
        b <= s.len(),
        c >= 0,
    ensures
        first_of(rng(s, a, b), c) =~= rng(s, a, lesser(b, a + c)),
{
    if a < b {
        let n = lesser(c, b - a);
        assert(rng(s, a, b) =~= s.subrange(a, b));
        assert(first_of(rng(s, a, b), c) =~= s.subrange(a, a + n));
        if n > 0 {
            assert(lesser(b, a + c) == a + n);
            assert(rng(s, a, lesser(b, a + c)) =~= s.subrange(a, a + n));
        } else {
            assert(rng(s, a, lesser(b, a + c)) =~= Seq::<T>::empty());
        }
    } else {
        assert(first_of(rng(s, a, b), c) =~= Seq::<T>::empty());
        assert(rng(s, a, lesser(b, a + c)) =~= Seq::<T>::empty());
    }
}

/// The last places of some.
proof fn lemma_last_rng<T>(s: Seq<T>, a: int, b: int, c: int)
    requires
        0 <= a,
        b <= s.len(),
        c >= 0,
    ensures
        last_of(rng(s, a, b), c) =~= rng(s, greater(a, b - c), b),
{
    if a < b {
        assert(rng(s, a, b) =~= s.subrange(a, b));
        let m = b - a;
        let keep = lesser(c, m);
        assert(last_of(rng(s, a, b), c) =~= s.subrange(b - keep, b));
        if keep > 0 {
            assert(greater(a, b - c) == b - keep);
            assert(rng(s, greater(a, b - c), b) =~= s.subrange(b - keep, b));
        } else {
            assert(rng(s, greater(a, b - c), b) =~= Seq::<T>::empty());
        }
    } else {
        assert(last_of(rng(s, a, b), c) =~= Seq::<T>::empty());
        assert(rng(s, greater(a, b - c), b) =~= Seq::<T>::empty());
    }
}

/// All places but the first of some.
proof fn lemma_after_rng<T>(s: Seq<T>, a: int, b: int, c: int)
    requires
        0 <= a,
        b <= s.len(),
        c >= 0,
    ensures
        after_of(rng(s, a, b), c) =~= rng(s, lesser(a + c, b), b),
{
    if a < b {
        assert(rng(s, a, b) =~= s.subrange(a, b));
        let n = lesser(c, b - a);
        assert(after_of(rng(s, a, b), c) =~= s.subrange(a + n, b));
        assert(lesser(a + c, b) == a + n);
        assert(rng(s, lesser(a + c, b), b) =~= if a + n < b {
            s.subrange(a + n, b)
        } else {
            Seq::empty()
        });
    } else {
        assert(after_of(rng(s, a, b), c) =~= Seq::<T>::empty());
        assert(rng(s, lesser(a + c, b), b) =~= Seq::<T>::empty());
    }
}

// ---- Which pipe is which
/// A pipe that is computed is a `head` or a `tail`, and the two are not the same.
proof fn lemma_names(pipe: Pipe)
    requires
        counted(pipe),
    ensures
        pipe.name@ == "head"@ || pipe.name@ == "tail"@,
        (pipe.name@ == "head"@) != (pipe.name@ == "tail"@),
{
    reveal_strlit("head");
    reveal_strlit("tail");
    assert("head"@[0] == 'h');
    assert("tail"@[0] == 't');
}

/// Two pipes of one name count from one end.
proof fn lemma_same_name(a: Pipe, b: Pipe)
    requires
        counted(a),
        counted(b),
    ensures
        (a.name@ == b.name@) == ((a.name@ == "tail"@) == (b.name@ == "tail"@)),
{
    lemma_names(a);
    lemma_names(b);
}

// ---- The steps and the run
/// The first `k` steps are those of pipes that are computed, and what they leave is what the
/// meaning's `run_after` goes on from.
pub(in crate::eql) proof fn lemma_states(of: Rows, pipes: Seq<Pipe>, k: nat)
    requires
        !(of is Unsure),
        k <= run(of.found(), pipes),
    ensures
        states(of, pipes, k).0.len() == k,
        !states(of, pipes, k).1.boxed,
        forall|i: int| 0 <= i < k ==> !((#[trigger] states(of, pipes, k).0[i]) is Box),
        run_after(
            of.found(),
            states(of, pipes, k).1.last,
            states(of, pipes, k).1.turned,
            pipes.skip(k as int),
        ) == run(of.found(), pipes) - k,
    decreases k,
{
    lemma_run_after(of.found(), None, false, pipes);
    if k == 0 {
        assert(pipes.skip(0) =~= pipes);
    } else {
        let found = of.found();
        lemma_states(of, pipes, (k - 1) as nat);
        let (steps0, state0) = states(of, pipes, (k - 1) as nat);
        let rest = pipes.skip(k as int - 1);
        lemma_run_after(found, state0.last, state0.turned, rest);
        assert(rest[0] == pipes[k as int - 1]);
        assert(rest.drop_first() =~= pipes.skip(k as int));
        reveal_with_fuel(run_after, 2);
        let (one, next) = step_spec(state0, of, pipes[k as int - 1]);
        assert(computed(found, state0.last, state0.turned, pipes[k as int - 1]));
        let (steps, state) = states(of, pipes, k);
        assert(steps =~= steps0.push(one));
        assert(!(one is Box));
        assert forall|i: int| 0 <= i < k implies !((#[trigger] steps[i]) is Box) by {
            if i < k - 1 {
                assert(steps[i] == steps0[i]);
            }
        }
    }
}

/// The window after the first `k` pipes is that after `k - 1`, narrowed by the last.
proof fn lemma_window_last(pipes: Seq<Pipe>, k: int)
    requires
        1 <= k <= pipes.len(),
    ensures
        window(Window { lo: 0, hi: pipes[0].count->0 as int }, pipes[0].name@, pipes.take(k))
            == narrowed(
            window(
                Window { lo: 0, hi: pipes[0].count->0 as int },
                pipes[0].name@,
                pipes.take(k - 1),
            ),
            pipes[k - 1].name@ == pipes[0].name@,
            pipes[k - 1].count->0 as int,
        ),
{
    let ps = pipes.take(k);
    assert(ps.last() == pipes[k - 1]);
    assert(ps.drop_last() =~= pipes.take(k - 1));
}

// ---- Events
/// One more pipe of events: where it counts from the first one's end it keeps the first places
/// of what is left or skips places, and where from the other end, all of what is left stays.
proof fn lemma_event_step(
    of: Rows,
    first: Pipe,
    p: Pipe,
    state0: Run,
    w1: Window,
    steps0: Seq<Step>,
    line: Table,
)
    requires
        of is Events || of is Everything,
        counted(first),
        counted(p),
        !state0.boxed,
        state0.kind == Some(first.name@ == "tail"@),
        state0.first == Some((first.name@ == "tail"@ || of is Everything, (w1.hi - w1.lo) as u32)),
        0 <= w1.lo <= w1.hi <= first.count->0,
        applied(steps0, first.name@ == "tail"@ || of is Everything, line) =~= taken(w1, line),
    ensures
        ({
            let fl = first.name@ == "tail"@ || of is Everything;
            let (one, next) = step_spec(state0, of, p);
            let w = narrowed(w1, p.name@ == first.name@, p.count->0 as int);
            &&& 0 <= w.lo <= w.hi <= first.count->0
            &&& next.kind == state0.kind
            &&& next.first == Some((fl, (w.hi - w.lo) as u32))
            &&& applied(steps0.push(one), fl, line) =~= taken(w, line)
        }),
{
    let fl = first.name@ == "tail"@ || of is Everything;
    let first_tail = first.name@ == "tail"@;
    let tail = p.name@ == "tail"@;
    lemma_same_name(first, p);
    let same = first_tail == tail;
    let count = p.count->0 as int;
    let (one, next) = step_spec(state0, of, p);
    let steps = steps0.push(one);
    assert(steps.drop_last() =~= steps0);
    assert(steps.last() == one);
    reveal_with_fuel(applied, 2);
    let before = applied(steps0, fl, line);
    let len = line.len() as int;
    let w = narrowed(w1, p.name@ == first.name@, count);
    lemma_taken_is_rng(w1, line);
    lemma_taken_is_rng(w, line);
    let width = w1.hi - w1.lo;
    let top = lesser(w1.hi, len);
    assert(before =~= rng(line, w1.lo, top));
    if !same && count < width {
        assert(one == Step::After { skip: (width - count) as u32, latest: fl });
        assert(w == Window { lo: w1.hi - count, hi: w1.hi });
        lemma_after_rng(line, w1.lo, top, width - count);
        assert(applied(steps, fl, line) =~= after_of(before, width - count));
        assert(lesser(w1.lo + width - count, top) == lesser(w.lo, top));
        assert(rng(line, lesser(w.lo, top), top) =~= rng(line, w.lo, top));
    } else if same {
        assert(one == Step::Keep { count: count as u32, latest: fl });
        assert(w == Window { lo: w1.lo, hi: lesser(w1.lo + count, w1.hi) });
        lemma_first_rng(line, w1.lo, top, count);
        assert(applied(steps, fl, line) =~= first_of(before, count));
        assert(lesser(top, w1.lo + count) == lesser(w.hi, len));
    } else {
        assert(one == Step::Keep { count: count as u32, latest: !fl });
        assert(w == w1);
        assert(before.len() <= width);
        assert(applied(steps, fl, line) =~= last_of(before, count));
        assert(last_of(before, count) =~= before);
    }
}

/// Of events, the steps keep what the meaning's window keeps of the line.
pub(in crate::eql) proof fn lemma_events(of: Rows, pipes: Seq<Pipe>, line: Table, k: nat)
    requires
        of is Events || of is Everything,
        1 <= k <= run(of.found(), pipes),
    ensures
        ({
            let (steps, state) = states(of, pipes, k);
            let w = window(
                Window { lo: 0, hi: pipes[0].count->0 as int },
                pipes[0].name@,
                pipes.take(k as int),
            );
            &&& 0 <= w.lo <= w.hi <= pipes[0].count->0
            &&& state.kind == Some(pipes[0].name@ == "tail"@)
            &&& state.first == Some((from_latest(of, pipes), (w.hi - w.lo) as u32))
            &&& applied(steps, from_latest(of, pipes), line) =~= taken(w, line)
        }),
    decreases k,
{
    let found = of.found();
    lemma_run_after(found, None, false, pipes);
    lemma_states(of, pipes, k);
    let c0 = pipes[0].count->0 as int;
    let w0 = Window { lo: 0, hi: c0 };
    let name = pipes[0].name@;
    let fl = from_latest(of, pipes);
    lemma_window_last(pipes, k as int);
    let (steps, state) = states(of, pipes, k);
    assert(pipes.take(0) =~= Seq::<Pipe>::empty());
    reveal_with_fuel(states, 2);
    reveal_with_fuel(applied, 2);
    if k == 1 {
        let init = Run { boxed: false, kind: None, first: None, last: None, turned: false };
        lemma_states(of, pipes, 0);
        let p = pipes[0];
        assert(computed(found, None, false, p));
        let (one, next) = step_spec(init, of, p);
        assert(steps =~= seq![one]);
        assert(one == Step::Keep { count: c0 as u32, latest: fl });
        assert(steps.drop_last() =~= Seq::<Step>::empty());
        let w = window(w0, name, pipes.take(1));
        assert(window(w0, name, pipes.take(0)) == w0);
        assert(w == Window { lo: 0, hi: c0 });
        lemma_taken_is_rng(w, line);
        assert(applied(steps, fl, line) =~= first_of(line, c0));
        assert(first_of(line, c0) =~= rng(line, 0, lesser(c0, line.len() as int)));
    } else {
        lemma_events(of, pipes, line, (k - 1) as nat);
        lemma_states(of, pipes, (k - 1) as nat);
        let (steps0, state0) = states(of, pipes, (k - 1) as nat);
        let w1 = window(w0, name, pipes.take(k as int - 1));
        let p = pipes[k as int - 1];
        lemma_run_after(found, state0.last, state0.turned, pipes.skip(k as int - 1));
        assert(computed(found, state0.last, state0.turned, p));
        lemma_event_step(of, pipes[0], p, state0, w1, steps0, line);
    }
}

// ---- Sequences
/// The first of the first.
proof fn lemma_first_first<T>(s: Seq<T>, a: int, b: int)
    requires
        a >= 0,
        b >= 0,
    ensures
        first_of(first_of(s, a), b) =~= first_of(s, lesser(a, b)),
{
}

/// The last of the last.
proof fn lemma_last_last<T>(s: Seq<T>, a: int, b: int)
    requires
        a >= 0,
        b >= 0,
    ensures
        last_of(last_of(s, a), b) =~= last_of(s, lesser(a, b)),
{
}

/// With room for all, the last are all.
proof fn lemma_last_all<T>(s: Seq<T>, n: int)
    requires
        n >= s.len(),
    ensures
        last_of(s, n) =~= s,
{
    assert(s.skip(0) =~= s);
}

/// Of sequences, the steps keep what the meaning's window keeps before it is moved back.
pub(in crate::eql) proof fn lemma_sequences<T>(of: Rows, pipes: Seq<Pipe>, line: Seq<T>, k: nat)
    requires
        of is Sequences,
        1 <= k <= run(of.found(), pipes),
    ensures
        ({
            let (steps, state) = states(of, pipes, k);
            let first_tail = pipes[0].name@ == "tail"@;
            let w = window(
                Window { lo: 0, hi: pipes[0].count->0 as int },
                pipes[0].name@,
                pipes.take(k as int),
            );
            &&& 0 <= w.lo <= w.hi <= pipes[0].count->0
            &&& state.last == Some(pipes[k as int - 1].name@ == "tail"@)
            &&& state.turned == (state.last != Some(first_tail))
            &&& !state.turned ==> w.lo == 0
            &&& applied(steps, first_tail, line) =~= last_of(first_of(line, w.hi), w.hi - w.lo)
        }),
    decreases k,
{
    let found = of.found();
    lemma_states(of, pipes, k);
    let c0 = pipes[0].count->0 as int;
    let w0 = Window { lo: 0, hi: c0 };
    let name = pipes[0].name@;
    let first_tail = name == "tail"@;
    lemma_run_after(found, None, false, pipes);
    lemma_window_last(pipes, k as int);
    let (steps, state) = states(of, pipes, k);
    let w = window(w0, name, pipes.take(k as int));
    assert(pipes.take(0) =~= Seq::<Pipe>::empty());
    if k == 1 {
        let (steps0, state0) = states(of, pipes, 0);
        lemma_states(of, pipes, 0);
        let p = pipes[0];
        assert(computed(found, None, false, p));
        assert(window(w0, name, pipes.take(0)) == w0);
        reveal_with_fuel(states, 2);
        reveal_with_fuel(applied, 2);
        assert(steps =~= seq![step_spec(state0, of, p).0]);
        assert(steps[0] == Step::Keep { count: c0 as u32, latest: first_tail });
        assert(steps.drop_last() =~= Seq::<Step>::empty());
        assert(w == Window { lo: 0, hi: c0 });
        assert(applied(steps, first_tail, line) =~= first_of(line, c0));
        lemma_last_all(first_of(line, c0), c0);
    } else {
        lemma_sequences(of, pipes, line, (k - 1) as nat);
        lemma_states(of, pipes, (k - 1) as nat);
        let (steps0, state0) = states(of, pipes, (k - 1) as nat);
        let w1 = window(w0, name, pipes.take(k as int - 1));
        let p = pipes[k as int - 1];
        let tail = p.name@ == "tail"@;
        lemma_run_after(found, state0.last, state0.turned, pipes.skip(k as int - 1));
        assert(pipes.skip(k as int - 1)[0] == p);
        assert(computed(found, state0.last, state0.turned, p));
        lemma_same_name(pipes[0], p);
        let count = p.count->0 as int;
        let (one, next) = step_spec(state0, of, p);
        assert(steps =~= steps0.push(one));
        assert(steps.drop_last() =~= steps0);
        assert(steps.last() == one);
        assert(state == next);
        let before = applied(steps0, first_tail, line);
        let whole = first_of(line, w1.hi);
        assert(w1.lo >= 0 && w1.hi <= c0);
        assert(one == Step::Keep { count: count as u32, latest: tail });
        if tail == first_tail {
            // The same end as the first: no pipe has turned, and the first places are kept.
            assert(!state0.turned);
            assert(w1.lo == 0);
            lemma_last_all(whole, w1.hi);
            assert(before =~= whole);
            assert(applied(steps, first_tail, line) =~= first_of(before, count));
            lemma_first_first(line, w1.hi, count);
            assert(w == Window { lo: 0, hi: lesser(count, w1.hi) });
            lemma_last_all(first_of(line, w.hi), w.hi);
        } else {
            // The other end: the last places of what is left.
            assert(applied(steps, first_tail, line) =~= last_of(before, count));
            lemma_last_last(whole, w1.hi - w1.lo, count);
            assert(w == Window { lo: greater(w1.hi - count, w1.lo), hi: w1.hi });
            assert(w.hi - w.lo == lesser(w1.hi - w1.lo, count));
        }
    }
}

/// A window moved back inside the rows is the last of the first.
proof fn lemma_pushed(w: Window, line: Table)
    requires
        0 <= w.lo <= w.hi,
    ensures
        taken(pushed_in(w, line.len() as int), line) =~= last_of(first_of(line, w.hi), w.hi - w.lo),
{
    let len = line.len() as int;
    let wide = w.hi - w.lo;
    if w.hi <= len {
        assert(pushed_in(w, len) == w);
        assert(taken(w, line) =~= first_of(line, w.hi).skip(w.lo));
    } else if len > wide {
        assert(pushed_in(w, len) == Window { lo: len - wide, hi: len });
        assert(first_of(line, w.hi) =~= line);
        assert(taken(Window { lo: len - wide, hi: len }, line) =~= line.skip(len - wide));
    } else {
        assert(pushed_in(w, len) == Window { lo: 0, hi: wide });
        assert(first_of(line, w.hi) =~= line);
        lemma_last_all(line, wide);
        assert(taken(Window { lo: 0, hi: wide }, line) =~= line);
    }
}

/// What the steps of the first `run` pipes keep of a line is what the meaning keeps.
pub(in crate::eql) proof fn lemma_cut(of: Rows, pipes: Seq<Pipe>, line: Table)
    requires
        !(of is Unsure),
        run(of.found(), pipes) >= 1,
    ensures
        applied(states(of, pipes, run(of.found(), pipes)).0, from_latest(of, pipes), line) =~= cut(
            of.found(),
            pipes.take(run(of.found(), pipes) as int),
            line,
        ),
{
    let n = run(of.found(), pipes);
    lemma_run_after(of.found(), None, false, pipes);
    let used = pipes.take(n as int);
    assert(used[0] == pipes[0]);
    assert(window(Window { lo: 0, hi: used[0].count->0 as int }, used[0].name@, used) == window(
        Window { lo: 0, hi: pipes[0].count->0 as int },
        pipes[0].name@,
        pipes.take(n as int),
    ));
    if of is Sequences {
        lemma_sequences(of, pipes, line, n);
        let w = window(
            Window { lo: 0, hi: pipes[0].count->0 as int },
            pipes[0].name@,
            pipes.take(n as int),
        );
        lemma_pushed(w, line);
    } else {
        lemma_events(of, pipes, line, n);
    }
}

// ---- What `decide` leaves
/// There is a step for each pipe.
pub(in crate::eql) proof fn lemma_states_len(of: Rows, pipes: Seq<Pipe>, k: nat)
    ensures
        states(of, pipes, k).0.len() == k,
    decreases k,
{
    if k > 0 {
        lemma_states_len(of, pipes, (k - 1) as nat);
    }
}

/// The first steps of more are those of fewer.
pub(in crate::eql) proof fn lemma_states_prefix(of: Rows, pipes: Seq<Pipe>, k: nat, m: nat)
    requires
        k <= m,
    ensures
        states(of, pipes, m).0.take(k as int) =~= states(of, pipes, k).0,
    decreases m,
{
    if m > k {
        lemma_states_prefix(of, pipes, k, (m - 1) as nat);
        lemma_states_len(of, pipes, (m - 1) as nat);
        reveal_with_fuel(states, 2);
        let before = states(of, pipes, (m - 1) as nat).0;
        let one = step_spec(states(of, pipes, (m - 1) as nat).1, of, pipes[m - 1]).0;
        assert(states(of, pipes, m).0 =~= before.push(one));
        assert(before.push(one).take(k as int) =~= before.take(k as int));
        assert(states(of, pipes, m).0.take(k as int) =~= before.take(k as int));
    } else {
        lemma_states_len(of, pipes, k);
        assert(states(of, pipes, k).0.take(k as int) =~= states(of, pipes, k).0);
    }
}

/// The rows of a table in an order, in the order that the first pipe counts them from.
pub(in crate::eql) open(in crate::eql) spec fn line_of(
    of: Rows,
    pipes: Seq<Pipe>,
    rows: Table,
    order: Seq<int>,
) -> Table {
    let earliest_first = order.map_values(|i: int| rows[i]);
    if from_latest(of, pipes) {
        earliest_first.reverse()
    } else {
        earliest_first
    }
}

/// What the meaning keeps is the window of places of that line.
pub(in crate::eql) proof fn lemma_kept_is_cut(
    of: Rows,
    pipes: Seq<Pipe>,
    rows: Table,
    order: Seq<int>,
)
    requires
        pipes.len() >= 1,
    ensures
        kept(of.found(), pipes, rows, order) == cut(
            of.found(),
            pipes,
            line_of(of, pipes, rows, order),
        ),
{
}

/// The steps that `decide` takes for the first pipes keep what the meaning keeps.
pub(in crate::eql) proof fn lemma_decided(of: Rows, pipes: Seq<Pipe>, line: Table)
    requires
        !(of is Unsure),
        run(of.found(), pipes) >= 1,
    ensures
        applied(
            states(of, pipes, pipes.len()).0.take(run(of.found(), pipes) as int),
            from_latest(of, pipes),
            line,
        ) =~= cut(of.found(), pipes.take(run(of.found(), pipes) as int), line),
{
    lemma_run_after(of.found(), None, false, pipes);
    lemma_states_prefix(of, pipes, run(of.found(), pipes), pipes.len());
    lemma_cut(of, pipes, line);
}

} // verus!
