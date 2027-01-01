//! When a rule runs, and what each run reads (specs/mir.md, "The alert
//! level").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::alert::{Moment as FormalMoment, moments, run_at, runs, snapped};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{self as formal, Env, Run, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{placed, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, numbers};
use opentide_semantics::words::Edges;

use crate::budget::{self, Budget};
use crate::given::{Ended, Given, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{are_open, given_by, lacking, lemma_open_both, lemma_open_flat};
#[cfg(verus_keep_ghost)]
use crate::held::lemma_rule_opens;
use crate::module::{Choice, Module, Schedule, Timing};
use crate::option::{span, span_above, word};
use crate::readers::{Reader, any_reads};
#[cfg(verus_keep_ghost)]
use crate::readers::{read_by, reads_for};
use crate::scope::Times;
#[cfg(verus_keep_ghost)]
use crate::scope::time_of;
use crate::source::{Event, Seen, Shared};
#[cfg(verus_keep_ghost)]
use crate::source::{are_shared, event_of, events_of, seen_of};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, schedule_of, span_of, spans_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{each_rerun, schedule_opens, timing_opens};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::open_in;

/// "A **trace** is a finite set of events", here in some order, each once, and
/// the times at which a scheduled plan runs. A query with no schedule runs
/// once, at the last, and a `stream` rule at each arrival up to it.
#[verus_verify]
pub struct Trace {
    /// The times, in nanoseconds since the epoch.
    pub times: Vec<i64>,
    /// The events.
    pub events: Vec<Event>,
}

/// When a run happens, whose window is read, and the number of the event that
/// starts it.
#[verus_verify]
#[derive(Clone, Copy)]
struct Moment {
    /// When it runs.
    now: i64,
    /// The time its window is reckoned from.
    from: i64,
    /// The event.
    by: Option<usize>,
}

/// A run: its times, and what starts it.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Turn {
    /// Its times.
    pub(crate) times: Times,
    /// Whether the ends of its window belong to it.
    pub(crate) edges: Edges,
    /// The number of the event at whose arrival it runs.
    pub(crate) by: Option<usize>,
}

/// What a schedule says of each run's window.
#[verus_verify]
struct Window {
    /// How long after its end the run is.
    delay: i64,
    /// What its ends are cut to a multiple of.
    snap: i64,
    /// How far back it starts.
    back: Option<i64>,
    /// Whether the ends belong to it.
    edges: Edges,
}

verus! {

/// A trace, to the definition.
pub open spec fn trace_of(of: Trace) -> formal::Trace {
    formal::Trace { times: of.times@.map_values(|t: i64| t as int), events: events_of(of.events@) }
}

/// The event that starts a run, to the definition.
pub open(crate) spec fn starter(events: Seq<Event>, by: Option<usize>) -> Option<Text> {
    match by {
        Some(i) => Some(events[i as int].id@),
        None => None,
    }
}

/// A moment, to the definition.
spec fn moment_of(events: Seq<Event>, of: Moment) -> FormalMoment {
    FormalMoment { now: of.now as int, from: of.from as int, started_by: starter(events, of.by) }
}

/// Some moments, likewise.
spec fn moments_of(events: Seq<Event>, of: Seq<Moment>) -> Seq<FormalMoment> {
    of.map_values(|x: Moment| moment_of(events, x))
}

/// The order of moments.
spec fn by_time() -> spec_fn(FormalMoment, FormalMoment) -> Order {
    |a: FormalMoment, b: FormalMoment| numbers(a.now, b.now)
}

/// Whether every moment that an event starts names one of so many.
spec fn started(of: Seq<Moment>, n: int) -> bool {
    forall|i: int| 0 <= i < of.len() ==> ((#[trigger] of[i]).by matches Some(k) ==> k < n)
}

/// A run, to the definition.
pub open(crate) spec fn run_of(t: Trace, n: nat, of: Turn) -> Run {
    run_at(
        trace_of(t),
        n,
        of.times.now as int,
        time_of(of.times.start),
        time_of(of.times.end),
        of.edges,
        starter(t.events@, of.by),
    )
}

/// Some runs, likewise.
pub open(crate) spec fn runs_of(t: Trace, of: Seq<Turn>) -> Seq<Run> {
    Seq::new(of.len(), |i: int| run_of(t, i as nat, of[i]))
}

/// Whether a result that is none says what is lacking.
pub open(crate) spec fn only_lacks<X>(of: Given, r: Result<X, Ended>) -> bool {
    match r {
        Ok(_) => true,
        Err(Ended::Lacks(what)) => lacking(of, what),
        Err(_) => false,
    }
}

/// Where a moment goes among those before it.
proof fn lemma_place(all: Seq<FormalMoment>, x: FormalMoment, i: int)
    requires
        0 <= i <= all.len(),
        i == 0 || !(by_time()(all[i - 1], x) is After),
        forall|k: int| i <= k < all.len() ==> by_time()(#[trigger] all[k], x) is After,
    ensures
        placed(all, x, by_time()) == all.insert(i, x),
    decreases all.len(),
{
    if i < all.len() {
        let less = all.drop_last();
        assert(by_time()(all[all.len() - 1], x) is After);
        assert forall|k: int| i <= k < less.len() implies by_time()(
            #[trigger] less[k],
            x,
        ) is After by {
            assert(less[k] == all[k]);
        }
        lemma_place(less, x, i);
        assert(less.insert(i, x).push(all.last()) =~= all.insert(i, x));
    } else {
        assert(all.push(x) =~= all.insert(i, x));
    }
}

/// With one item more.
proof fn lemma_sorted_more(all: Seq<FormalMoment>, x: FormalMoment)
    ensures
        sorted(all.push(x), by_time()) == placed(sorted(all, by_time()), x, by_time()),
{
    assert(all.push(x).drop_last() =~= all);
    assert(all.push(x).last() == x);
}

/// The moment an event arrives.
spec fn arrival(v: formal::Event) -> FormalMoment {
    FormalMoment { now: v.arrived, from: v.arrived, started_by: Some(v.id) }
}

/// The moments of one time of a schedule.
spec fn from_time(from: int, later: Seq<int>) -> Seq<FormalMoment> {
    seq![FormalMoment { now: from, from, started_by: None }] + later.map_values(
        |later: int| FormalMoment { now: from + later, from, started_by: None },
    )
}

/// Those of some times, one after the other.
spec fn from_times(times: Seq<int>, later: Seq<int>) -> Seq<FormalMoment> {
    times.map_values(|from: int| from_time(from, later)).flatten()
}

/// With one time more.
proof fn lemma_time_more(times: Seq<int>, later: Seq<int>, i: int)
    requires
        0 <= i < times.len(),
    ensures
        from_times(times.take(i + 1), later) == from_times(times.take(i), later) + from_time(
            times[i],
            later,
        ),
{
    let of = |from: int| from_time(from, later);
    let some = times.take(i).map_values(of);
    assert(times.take(i + 1).map_values(of) =~= some.push(of(times[i])));
    some.lemma_flatten_push(of(times[i]));
}

} // verus!

/// Puts a moment behind those no later, and says how many were later.
#[verus_spec(
    with
        Ghost(events): Ghost<Seq<Event>>,
    ensures
        moments_of(events, final(out)@) == placed(
            moments_of(events, old(out)@),
            moment_of(events, x),
            by_time(),
        ),
        forall|n: int| started(old(out)@, n) && (x.by matches Some(k) ==> k < n)
            ==> #[trigger] started(final(out)@, n),
)]
fn put(out: &mut Vec<Moment>, x: Moment) -> usize {
    let mut i = out.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= out@.len(),
            forall|k: int| i <= k < out@.len() ==> (#[trigger] out@[k]).now > x.now,
        decreases i,
    ))]
    while i > 0 && out[i - 1].now > x.now {
        i -= 1;
    }
    proof! {
        let all = moments_of(events, out@);
        assert forall|k: int| i <= k < all.len() implies by_time()(
            #[trigger] all[k], moment_of(events, x)) is After by {
            assert(out@[k].now > x.now);
        }
        lemma_place(all, moment_of(events, x), i as int);
        assert(moments_of(events, out@.insert(i as int, x)) =~= all.insert(i as int, moment_of(events, x)));
    }
    let passed = out.len() - i;
    out.insert(i, x);
    passed
}

/// How much later the same window is read again.
#[verus_spec(r =>
    requires
        are_open(*env, each_rerun(spans_of(*of)).flatten()),
    ensures
        only_lacks(*env, r),
        r matches Ok(all) ==> forall|e: Env| #[trigger] extends(e, given_by(*env)) ==> spans_of(
            *of).map_values(|c: means::Choice<int>| taken(e, c)) == all@.map_values(|x: i64| x as int),
)]
fn reruns(env: &Given<'_>, of: &Vec<Choice<i64>>) -> Result<Vec<i64>, Ended> {
    let mut all: Vec<i64> = Vec::with_capacity(of.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            are_open(*env, each_rerun(spans_of(*of)).flatten()),
            i <= of@.len(),
            all@.len() == i,
            forall|e: Env, k: int| 0 <= k < i && #[trigger] extends(e, given_by(*env))
                ==> taken(e, #[trigger] spans_of(*of)[k]) == all@[k] as int,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            let each = each_rerun(spans_of(*of));
            assert(each[i as int] == open_in(span_of(of@[i as int])));
            lemma_open_flat(*env, each, i as int);
        }
        all.push(span(env, &of[i])?);
        i += 1;
    }
    proof! {
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) implies spans_of(*of).map_values(
            |c: means::Choice<int>| taken(e, c)) == all@.map_values(|x: i64| x as int) by {
            assert(spans_of(*of).map_values(|c: means::Choice<int>| taken(e, c)) =~= all@.map_values(
                |x: i64| x as int)) by {
                assert forall|k: int| 0 <= k < of@.len() implies taken(e, spans_of(*of)[k])
                    == #[trigger] all@[k] as int by {}
            }
        }
    }
    Ok(all)
}

/// Holds so many moments more, and the runs they become.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
)]
fn hold_moments(budget: &Budget, many: usize) -> Result<(), Ended> {
    let many = (many as u64).saturating_add(1);
    budget.hold(many.saturating_mul(128))
}

/// Puts the moments of one time among those of the times before.
#[verus_spec(r =>
    with
        Ghost(events): Ghost<Seq<Event>>,
        Ghost(before): Ghost<Seq<FormalMoment>>,
        Ghost(env): Ghost<Given>,
    requires
        moments_of(events, old(out)@) == sorted(before, by_time()),
        started(old(out)@, events.len() as int),
    ensures
        only_lacks(env, r),
        r is Ok ==> moments_of(events, final(out)@) == sorted(
            before + from_time(from as int, later@.map_values(|x: i64| x as int)),
            by_time(),
        ) && started(final(out)@, events.len() as int),
)]
fn put_time(
    budget: &Budget,
    out: &mut Vec<Moment>,
    from: i64,
    later: &Vec<i64>,
) -> Result<(), Ended> {
    proof_decl! {
        let ghost whole = from_time(from as int, later@.map_values(|x: i64| x as int));
    }
    let first = Moment {
        now: from,
        from,
        by: None,
    };
    proof_with! { Ghost(events) }
    let passed = put(out, first);
    budget.spend(passed as u64 / 256)?;
    proof! {
        lemma_sorted_more(before, moment_of(events, first));
        assert(before.push(moment_of(events, first)) =~= before + whole.take(1));
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= later@.len(),
            whole == from_time(from as int, later@.map_values(|x: i64| x as int)),
            moments_of(events, out@) == sorted(before + whole.take(i + 1), by_time()),
            started(out@, events.len() as int),
        decreases later@.len() - i,
    ))]
    while i < later.len() {
        let Some(now) = from.checked_add(later[i]) else {
            return Err(Ended::Lacks(Lacks::Range));
        };
        let next = Moment {
            now,
            from,
            by: None,
        };
        proof_with! { Ghost(events) }
        let passed = put(out, next);
        budget.spend(passed as u64 / 256)?;
        proof! {
            let some = before + whole.take(i + 1);
            lemma_sorted_more(some, moment_of(events, next));
            assert(whole[i + 1] == moment_of(events, next));
            assert(some.push(moment_of(events, next)) =~= before + whole.take(i + 2));
        }
        i += 1;
    }
    proof! { assert(whole.take(i + 1) =~= whole); }
    Ok(())
}

/// The moments of a schedule that runs every so often.
#[verus_spec(r =>
    with
        Ghost(m): Ghost<means::Module>,
    requires
        are_open(*env, schedule_opens(schedule_of(*s))),
        !(s.timing is Stream),
    ensures
        only_lacks(*env, r),
        r matches Ok(all) ==> started(all@, t.events@.len() as int) && forall|e: Env| #[trigger]
            extends(e, given_by(*env)) ==> moments(m, e, schedule_of(*s), trace_of(*t))
                == moments_of(t.events@, all@),
)]
fn at_times(env: &Given<'_>, s: &Schedule, t: &Trace) -> Result<Vec<Moment>, Ended> {
    proof! { broadcast use lemma_open_both; }
    let later = reruns(env, &s.reruns)?;
    proof_decl! {
        let ghost after = later@.map_values(|x: i64| x as int);
        let ghost times = trace_of(*t).times;
    }
    let budget = budget::of(env.env);
    let mut out: Vec<Moment> = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(times.take(0).map_values(|from: int| from_time(from, after)) =~= Seq::empty());
        assert(from_times(times.take(0), after) =~= Seq::empty());
        assert(moments_of(t.events@, out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= t.times@.len(),
            times == trace_of(*t).times,
            times.len() == t.times@.len(),
            after == later@.map_values(|x: i64| x as int),
            moments_of(t.events@, out@) == sorted(from_times(times.take(i as int), after), by_time()),
            started(out@, t.events@.len() as int),
        decreases t.times@.len() - i,
    ))]
    while i < t.times.len() {
        proof! { lemma_time_more(times, after, i as int); }
        hold_moments(&budget, later.len())?;
        proof_with! { Ghost(t.events@), Ghost(from_times(times.take(i as int), after)), Ghost(*env) }
        let done = put_time(&budget, &mut out, t.times[i], &later);
        done?;
        i += 1;
    }
    proof! {
        assert(times.take(i as int) =~= times);
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) implies moments(
            m, e, schedule_of(*s), trace_of(*t)) == moments_of(t.events@, out@) by {
            let sch = schedule_of(*s);
            let of = |from: int|
                seq![FormalMoment { now: from, from, started_by: None }] + sch.reruns.map_values(
                    |later: means::Choice<int>|
                        FormalMoment { now: from + taken(e, later), from, started_by: None },
                );
            assert forall|from: int| #[trigger] of(from) == from_time(from, after) by {
                assert(sch.reruns.map_values(|c: means::Choice<int>| taken(e, c)) == after);
                assert(sch.reruns.len() == after.len());
                assert(of(from) =~= from_time(from, after)) by {
                    assert forall|k: int| 0 <= k < after.len() implies taken(e, sch.reruns[k])
                        == #[trigger] after[k] by {
                        assert(sch.reruns.map_values(|c: means::Choice<int>| taken(e, c))[k]
                            == taken(e, sch.reruns[k]));
                    }
                }
            }
            assert(times.map_values(of) =~= times.map_values(|from: int| from_time(from, after)));
            assert(by_time() =~= |a: FormalMoment, b: FormalMoment| numbers(a.now, b.now));
        }
    }
    Ok(out)
}

/// Those of a rule that runs "at the arrival of each event" it reads.
#[verus_spec(r =>
    with
        Ghost(m): Ghost<Module>,
        Ghost(s): Ghost<means::Schedule>,
    requires
        s.timing is Stream,
        reads_for(m, readers@),
    ensures
        started(r@, t.events@.len() as int),
        forall|e: Env| #[trigger] moments(module_of(m), e, s, trace_of(*t)) == moments_of(t.events@, r@),
)]
fn at_arrivals(readers: &Vec<Reader>, t: &Trace) -> Vec<Moment> {
    let mut out: Vec<Moment> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = trace_of(*t);
        let ghost seen = |v: formal::Event| all.times.len() > 0 && v.arrived <= all.times.last()
            && opentide_semantics::alert::is_read(module_of(m), v.source);
        let ghost of = |v: formal::Event| arrival(v);
    }
    proof! {
        reveal(Seq::filter);
        assert(all.events.take(0).filter(seen).map_values(of) =~= Seq::empty());
        assert(moments_of(t.events@, out@) =~= Seq::empty());
    }
    let last = if t.times.is_empty() {
        None
    } else {
        Some(t.times[t.times.len() - 1])
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= t.events@.len(),
            all == trace_of(*t),
            all.events.len() == t.events@.len(),
            all.times.len() == t.times@.len(),
            last is Some == (all.times.len() > 0),
            last matches Some(last) ==> last as int == all.times.last(),
            reads_for(m, readers@),
            seen == |v: formal::Event| all.times.len() > 0 && v.arrived <= all.times.last()
                && opentide_semantics::alert::is_read(module_of(m), v.source),
            of == |v: formal::Event| arrival(v),
            moments_of(t.events@, out@) == sorted(
                all.events.take(i as int).filter(seen).map_values(of), by_time()),
            started(out@, t.events@.len() as int),
        decreases t.events@.len() - i,
    ))]
    while i < t.events.len() {
        let v = &t.events[i];
        proof_decl! { let ghost some = all.events.take(i as int); }
        proof! {
            reveal(Seq::filter);
            assert(all.events.take(i + 1).drop_last() =~= some);
            assert(all.events.take(i + 1).last() == event_of(*v));
            assert(read_by(readers@, v.source@) == opentide_semantics::alert::is_read(
                module_of(m), v.source@));
        }
        let early = match last {
            Some(last) => v.arrived <= last,
            None => false,
        };
        if early && any_reads(readers, v.source.as_str()) {
            let next = Moment {
                now: v.arrived,
                from: v.arrived,
                by: Some(i),
            };
            proof_with! { Ghost(t.events@) }
            put(&mut out, next);
            proof! {
                let x = moment_of(t.events@, next);
                assert(x == of(event_of(*v)));
                lemma_sorted_more(some.filter(seen).map_values(of), x);
                assert(some.filter(seen).push(event_of(*v)).map_values(of) =~= some.filter(
                    seen).map_values(of).push(x));
            }
        }
        i += 1;
    }
    proof! {
        assert(all.events.take(i as int) =~= all.events);
        let kept = all.events.filter(seen);
        assert(kept.map_values(of) =~= kept.map_values(
            |v: formal::Event| (FormalMoment { now: v.arrived, from: v.arrived, started_by: Some(v.id) })));
        assert(by_time() =~= |a: FormalMoment, b: FormalMoment| numbers(a.now, b.now));
    }
    out
}

/// A whole number that 64 bits hold.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => v == n,
            None => n < i64::MIN || n > i64::MAX,
        },
)]
#[expect(clippy::cast_possible_truncation, reason = "it is in the range")]
fn narrow(n: i128) -> Option<i64> {
    if n < -0x8000_0000_0000_0000 || n > 0x7fff_ffff_ffff_ffff {
        None
    } else {
        Some(n as i64)
    }
}

/// A time cut down to a multiple.
#[verus_spec(r =>
    requires
        -0x1_0000_0000_0000_0000_0000 < at < 0x1_0000_0000_0000_0000_0000,
    ensures
        r matches Some(v) ==> v == snapped(at as int, snap as int),
)]
fn cut_to(at: i128, snap: i64) -> Option<i64> {
    if snap <= 0 {
        return narrow(at);
    }
    let size = i128::from(snap);
    let whole = if at >= 0 {
        at / size
    } else {
        -((-(at + 1)) / size) - 1
    };
    proof! {
        use vstd::arithmetic::div_mod::*;
        if at < 0 {
            let above = -(at + 1);
            lemma_fundamental_div_mod(above as int, size as int);
            lemma_mod_bound(above as int, size as int);
            let (w, rest) = (above as int / size as int, above as int % size as int);
            assert(at as int == (-w - 1) * size + (size - 1 - rest)) by (nonlinear_arith)
                requires at as int == -above - 1, above == size * w + rest;
            lemma_fundamental_div_mod_converse(at as int, size as int, -w - 1, size - 1 - rest);
        }
        assert(whole == at as int / size as int);
        lemma_fundamental_div_mod(at as int, size as int);
        lemma_mod_bound(at as int, size as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(size as int, whole as int);
    }
    narrow(whole * size)
}

verus! {

/// Whether a window is what every environment takes a schedule's to be.
spec fn is_window(env: Given, s: means::Schedule, of: Window) -> bool {
    forall|e: Env| #[trigger]
        extends(e, given_by(env)) ==> {
            &&& taken(e, s.delay) == of.delay
            &&& taken(e, s.snap) == of.snap
            &&& taken(e, s.edges) == of.edges
            &&& s.lookback is Some == of.back is Some
            &&& s.lookback matches Some(back) ==> taken(e, back) == of.back->0
        }
}

/// Where a window ends, and where it starts.
spec fn ends_at(of: Window, from: int) -> (Option<int>, int) {
    let end = from - of.delay;
    (
        match of.back {
            Some(back) => Some(snapped(end - back, of.snap as int)),
            None => None,
        },
        snapped(end, of.snap as int),
    )
}

} // verus!

/// What a schedule says of each run's window.
#[verus_spec(r =>
    requires
        are_open(*env, schedule_opens(schedule_of(*s))),
    ensures
        only_lacks(*env, r),
        r matches Ok(of) ==> is_window(*env, schedule_of(*s), of),
)]
fn window(env: &Given<'_>, s: &Schedule) -> Result<Window, Ended> {
    proof! { broadcast use lemma_open_both; }
    let back = match &s.lookback {
        Some(back) => Some(span(env, back)?),
        None => None,
    };
    Ok(Window {
        delay: span(env, &s.delay)?,
        snap: span_above(env, &s.snap)?,
        back,
        edges: word(env, &s.edges)?,
    })
}

/// A run at a moment.
#[verus_spec(r =>
    with
        Ghost(env): Ghost<Given>,
    ensures
        only_lacks(env, r),
        r matches Ok(r) ==> r.times.now == at.now && r.by == at.by && r.edges == of.edges && time_of(
            r.times.end) == Some(ends_at(*of, at.from as int).1) && time_of(r.times.start) == ends_at(
            *of, at.from as int).0,
)]
fn turn(of: &Window, at: Moment) -> Result<Turn, Ended> {
    let end = i128::from(at.from) - i128::from(of.delay);
    let start = match of.back {
        Some(back) => match cut_to(end - i128::from(back), of.snap) {
            Some(start) => Some(start),
            None => return Err(Ended::Lacks(Lacks::Range)),
        },
        None => None,
    };
    let Some(end) = cut_to(end, of.snap) else {
        return Err(Ended::Lacks(Lacks::Range));
    };
    Ok(Turn {
        times: Times {
            now: at.now,
            start,
            end: Some(end),
        },
        edges: of.edges,
        by: at.by,
    })
}

/// The runs of a rule.
#[verus_spec(r =>
    requires
        m.alert is Some,
        env.module == Some(m),
        reads_for(*m, readers@),
    ensures
        only_lacks(*env, r),
        r matches Ok(r) ==> all_started(*t, r@) && forall|e: Env| #[trigger] extends(e, given_by(*env))
            ==> runs(module_of(*m), trace_of(*t), e) == runs_of(*t, r@),
)]
fn of_rule(
    m: &Module,
    env: &Given<'_>,
    readers: &Vec<Reader>,
    t: &Trace,
) -> Result<Vec<Turn>, Ended> {
    let Some(rule) = &m.alert else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    let s = &rule.schedule;
    proof! { lemma_rule_opens(*env, *rule); }
    let of = window(env, s)?;
    // No run reads `every`, the trace giving the moments, but an answer that the
    // key does not take is refused.
    if let Timing::Every(every) = &s.timing {
        proof! {
            broadcast use lemma_open_both;
            assert(are_open(*env, timing_opens(schedule_of(*s).timing)));
        }
        match span_above(env, every) {
            Err(why) if !matches!(why, Ended::Lacks(Lacks::Open(_))) => return Err(why),
            _ => {}
        }
    }
    let found = if matches!(s.timing, Timing::Stream) {
        proof_with! { Ghost(*m), Ghost(schedule_of(*s)) }
        let found = at_arrivals(readers, t);
        found
    } else {
        proof_with! { Ghost(module_of(*m)) }
        let found = at_times(env, s, t);
        found?
    };
    let mut out: Vec<Turn> = Vec::with_capacity(found.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            out@.len() == i,
            started(found@, t.events@.len() as int),
            forall|k: int| 0 <= k < i ==> is_turn(#[trigger] out@[k], of, found@[k]),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof_with! { Ghost(*env) }
        let next = turn(&of, found[i]);
        out.push(next?);
        i += 1;
    }
    proof! {
        assert(all_started(*t, out@)) by {
            assert forall|k: int| 0 <= k < out@.len() implies ((#[trigger] out@[k]).by matches Some(j)
                ==> j < t.events@.len()) by {
                assert(is_turn(out@[k], of, found@[k]));
                assert(found@[k].by == out@[k].by);
            }
        }
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) implies runs(
            module_of(*m), trace_of(*t), e) == runs_of(*t, out@) by {
            let all = runs(module_of(*m), trace_of(*t), e);
            assert(moments(module_of(*m), e, schedule_of(*s), trace_of(*t)) == moments_of(
                t.events@, found@));
            assert(all.len() == found@.len());
            assert forall|k: int| 0 <= k < all.len() implies all[k] == #[trigger] runs_of(*t, out@)[k] by {
                assert(is_turn(out@[k], of, found@[k]));
                assert(moments_of(t.events@, found@)[k] == moment_of(t.events@, found@[k]));
            }
            assert(all =~= runs_of(*t, out@));
        }
    }
    Ok(out)
}

verus! {

/// Whether a run is the one at a moment.
spec fn is_turn(r: Turn, of: Window, at: Moment) -> bool {
    &&& r.times.now == at.now
    &&& r.by == at.by
    &&& r.edges == of.edges
    &&& time_of(r.times.end) == Some(ends_at(of, at.from as int).1)
    &&& time_of(r.times.start) == ends_at(of, at.from as int).0
}

/// Whether every event that starts a run is one of the trace.
pub open(crate) spec fn all_started(t: Trace, of: Seq<Turn>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]).by matches Some(k) ==> k < t.events@.len())
}

} // verus!

/// "Each run fixes `now`, `start` and `end`."
#[verus_spec(r =>
    requires
        env.module == Some(m),
        reads_for(*m, readers@),
    ensures
        only_lacks(*env, r),
        r matches Ok(r) ==> all_started(*t, r@) && forall|e: Env| #[trigger] extends(e, given_by(*env))
            ==> runs(module_of(*m), trace_of(*t), e) == runs_of(*t, r@),
)]
pub(crate) fn all_runs(
    m: &Module,
    env: &Given<'_>,
    readers: &Vec<Reader>,
    t: &Trace,
) -> Result<Vec<Turn>, Ended> {
    if m.alert.is_some() {
        return of_rule(m, env, readers, t);
    }
    let mut out: Vec<Turn> = Vec::new();
    if !t.times.is_empty() {
        out.push(Turn {
            times: Times {
                now: t.times[t.times.len() - 1],
                start: None,
                end: None,
            },
            edges: Edges::RightOpen,
            by: None,
        });
    }
    proof! {
        assert forall|e: Env| #[trigger] extends(e, given_by(*env)) implies runs(
            module_of(*m), trace_of(*t), e) == runs_of(*t, out@) by {
            assert(trace_of(*t).times.len() == t.times@.len());
            assert(runs(module_of(*m), trace_of(*t), e) =~= runs_of(*t, out@));
        }
    }
    Ok(out)
}

/// The events that "had arrived".
#[verus_spec(r =>
    requires
        are_shared(shared@, t.events@),
    ensures
        seen_of(r@) == trace_of(*t).events.filter(|v: formal::Event| v.arrived <= now),
)]
pub(crate) fn arrived<'a>(t: &'a Trace, shared: &'a Vec<Shared>, now: i64) -> Vec<Seen<'a>> {
    let mut out: Vec<Seen<'a>> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = trace_of(*t).events;
        let ghost seen = |v: formal::Event| v.arrived <= now;
    }
    proof! {
        reveal(Seq::filter);
        assert(seen_of(out@) =~= all.take(0).filter(seen));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= t.events@.len(),
            all == trace_of(*t).events,
            all.len() == t.events@.len(),
            seen == |v: formal::Event| v.arrived <= now,
            seen_of(out@) == all.take(i as int).filter(seen),
            are_shared(shared@, t.events@),
        decreases t.events@.len() - i,
    ))]
    while i < t.events.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == event_of(t.events@[i as int]));
        }
        if t.events[i].arrived <= now {
            proof_decl! { let ghost was = seen_of(out@); }
            out.push(Seen::new(&t.events[i], &shared[i]));
            proof! { assert(seen_of(out@) =~= was.push(event_of(t.events@[i as int]))); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}
