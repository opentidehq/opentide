//! The grid a backtest's times are on: when an interval rule runs in a window,
//! what each run reads, and how a span is cut into the parts a platform allows.
//!
//! Proved with Verus (`.agents/skills/verus/SKILL.md`), over nanoseconds since
//! the epoch:
//!
//! - [`fires`] lists every run of the window, each once and in order, and
//!   nothing else; it refuses exactly when there are more than the caller
//!   takes.
//! - The runs of a rule whose lookback is `n` whole intervals read every
//!   instant between them `n` times, so once when it is one interval
//!   (`lemma_read_as_often_as_the_rule_reads`, over the runs as numbers).
//! - [`reads_whole_bins`] says when counts per bin are what the runs read.
//! - [`cuts`] tiles a span: no gap, no overlap, no empty part, none longer than
//!   asked, and on the midnights where a caller needs them.
//!
//! A run lost here is an alert not counted, and an overlap one counted twice:
//! both are a wrong number that looks right (#5281). A normal build erases the
//! specs and proofs.

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_is_ordered, lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse,
    lemma_mod_multiples_vanish, lemma_small_mod,
};
use vstd::prelude::*;

/// The largest number of nanoseconds, either side of zero, this module takes:
/// past any instant `jiff` holds and any `Duration`.
#[verus_verify]
pub const FAR: i128 = 1_000_000_000_000_000_000_000_000_000_000;

/// Nanoseconds in a UTC day.
#[verus_verify]
pub const DAY: i128 = 86_400_000_000_000;

/// `d` in nanoseconds: under [`FAR`] for every `Duration`.
pub fn nanos(d: std::time::Duration) -> i128 {
    nanos_of(d.as_secs(), d.subsec_nanos())
}

/// `seconds` and `nanos` in nanoseconds. Proved: exactly, without overflow, and
/// under [`FAR`].
#[expect(clippy::cast_lossless, reason = "Verus reasons about `as`; it widens")]
#[verus_spec(r =>
    requires
        nanos < 1_000_000_000,
    ensures
        r == seconds * 1_000_000_000 + nanos,
        0 <= r < FAR,
)]
const fn nanos_of(seconds: u64, nanos: u32) -> i128 {
    seconds as i128 * 1_000_000_000 + nanos as i128
}

/// `n / d` rounded down, for a negative `n` too.
#[verus_spec(q =>
    requires
        d > 0,
    ensures
        q as int == n as int / d as int,
)]
pub const fn floored(n: i128, d: i128) -> i128 {
    if n >= 0 {
        n / d
    } else {
        let past = -(n + 1);
        proof! {
            lemma_fundamental_div_mod(past as int, d as int);
            let q = past as int / d as int;
            let r = past as int % d as int;
            assert(n as int == (-q - 1) * d + (d - r - 1)) by (nonlinear_arith)
                requires
                    past as int == d * q + r,
                    past as int == -(n + 1),
            ;
            lemma_fundamental_div_mod_converse(n as int, d as int, -q - 1, d - r - 1);
            assert(q <= past) by (nonlinear_arith)
                requires
                    past as int == d * q + r,
                    0 <= r,
                    d >= 1,
                    past >= 0,
                    q >= 0,
            ;
        }
        -(past / d) - 1
    }
}

/// The run times of a rule that runs every `every`, `phase` after the epoch,
/// in `[low, high)`: `None` when there are more than `cap`.
#[verus_spec(r =>
    requires
        0 < every <= FAR,
        0 <= phase < every,
        -FAR <= low <= FAR,
        -FAR <= high <= FAR,
    ensures
        r matches Some(times) ==> are_the_runs(times@, low, high, every, phase)
            && times@.len() <= cap,
        r is None ==> more_runs_than(cap as int, low, high, every, phase),
)]
pub fn fires(low: i128, high: i128, every: i128, phase: i128, cap: usize) -> Option<Vec<i128>> {
    // The first run at or after `low`.
    let whole = floored(low - phase + every - 1, every);
    proof! {
        lemma_fundamental_div_mod((low - phase + every - 1) as int, every as int);
        assert(low <= phase + whole * every < low + every) by (nonlinear_arith)
            requires
                low - phase + every - 1 == every * whole + (low - phase + every - 1) as int
                    % every as int,
                0 <= ((low - phase + every - 1) as int % (every as int)) < every,
        ;
        assert(-4 * FAR <= whole * every <= 4 * FAR);
    }
    let first = phase + whole * every;
    let mut times: Vec<i128> = Vec::new();
    let mut at = first;
    proof! {
        assert(first + 0 * every == first);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 < every <= FAR,
            -FAR <= low <= first < low + every,
            low <= FAR,
            -FAR <= high <= FAR,
            first == phase + whole * every,
            at == first + times@.len() * every,
            at == first || at < high + every,
            times@.len() <= cap,
            forall|i: int| 0 <= i < times@.len() ==> #[trigger] times@[i] == first + i * every,
            forall|i: int| 0 <= i < times@.len() ==> #[trigger] times@[i] < high,
        decreases high + every - at,
    ))]
    while at < high {
        if times.len() >= cap {
            proof! {
                lemma_mod_multiples_vanish(whole as int, 0, every as int);
                assert(first - phase == every * whole + 0) by (nonlinear_arith)
                    requires
                        first == phase + whole * every,
                ;
                lemma_small_mod(0, every as nat);
                assert(on_the_grid(first as int, every, phase));
                assert(cap as int == times@.len());
                assert(low <= first && on_the_grid(first as int, every, phase) && first + cap
                    * every < high);
            }
            return None;
        }
        times.push(at);
        proof! {
            assert((times@.len() - 1) * every + every == times@.len() * every) by (nonlinear_arith);
            assert(at == first + (times@.len() - 1) * every);
        }
        at += every;
    }
    proof! {
        lemma_listed(times@, low, high, every, phase, whole as int);
    }
    Some(times)
}

/// Whether a run's read is whole bins of `every`, for every run on the grid of
/// the epoch: whether counts per bin of `every` say what each run read.
///
/// Proved: when it answers yes, a run reads an instant exactly when it reads the
/// start of that instant's bin, and `every` divides a day. A read that ends
/// inside a bin would count events its run does not read (#5376). And it answers no
/// only for a cause: a run would then count an event it does not read, or miss one
/// (or `every` does not divide a day, or nothing is read at all).
#[verus_spec(r =>
    ensures
        r ==> every > 0 && DAY as int % every as int == 0,
        r ==> forall|t: int, x: int|
            t % every as int == 0 ==> (#[trigger] reads(t, lookback as int, delay as int, x)
                <==> reads(t, lookback as int, delay as int, bin_of(x, every as int))),
        !r && every > 0 && lookback > 0 && DAY as int % every as int == 0 ==> exists|x: int|
            reads(0, lookback as int, delay as int, x) != reads(
                0,
                lookback as int,
                delay as int,
                #[trigger] bin_of(x, every as int),
            ),
)]
#[expect(
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; the cast is proved to keep its value"
)]
pub fn reads_whole_bins(every: u128, lookback: u128, delay: u128) -> bool {
    let day = DAY as u128;
    let whole = every > 0 && day % every == 0 && lookback % every == 0 && delay % every == 0;
    proof! {
        if whole {
            assert forall|t: int, x: int| t % every as int == 0 implies (#[trigger] reads(
                t,
                lookback as int,
                delay as int,
                x,
            ) <==> reads(t, lookback as int, delay as int, bin_of(x, every as int))) by {
                lemma_whole_bins(t, every as int, lookback as int, delay as int, x);
            }
        } else if every > 0 && DAY as int % every as int == 0 && lookback > 0 {
            lemma_split_bin(every as int, lookback as int, delay as int);
        }
    }
    whole
}

/// How a span is cut.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cut {
    /// Every length from the start.
    FromTheStart,
    /// Every length from each UTC midnight, and at each midnight.
    WithinDays,
    /// Every length, a number of whole days, on UTC midnights.
    WholeDays,
}

/// `[from, to)` cut into parts of at most `step`, as `cut` says: each part's
/// end is the next one's start. `None` when that takes more than `max` parts.
#[verus_spec(r =>
    requires
        -FAR <= from < to <= FAR,
        0 < step <= 2 * FAR,
        cut is WholeDays ==> step as int % DAY as int == 0,
    ensures
        r matches Some(parts) ==> tiles(parts@, from as int, to as int) && parts@.len() <= max
            && (forall|i: int| 0 <= i < parts@.len() ==> #[trigger] fits(parts@[i], step, cut))
            && (forall|i: int| 0 <= i < parts@.len() - 1 ==> #[trigger] full(parts@[i], step, cut)),
        r is None <==> reach(from as int, max as int, step as int, cut) < to,
)]
pub fn cuts(from: i128, to: i128, step: i128, cut: Cut, max: usize) -> Option<Vec<(i128, i128)>> {
    // Refused before anything is allocated when even whole steps are too many.
    if (to - from - 1) / step >= max as i128 {
        proof! {
            let whole = (to - from - 1) / step as int;
            lemma_fundamental_div_mod(to - from - 1, step as int);
            assert(max * step < to - from) by (nonlinear_arith)
                requires
                    to - from - 1 == step * whole + (to - from - 1) % step as int,
                    0 <= (to - from - 1) % step as int,
                    max <= whole,
                    step > 0,
            ;
            lemma_reach(from as int, max as int, step as int, cut);
        }
        return None;
    }
    let mut parts: Vec<(i128, i128)> = Vec::new();
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            -FAR <= from <= at <= to <= FAR,
            from < to,
            0 < step <= 2 * FAR,
            cut is WholeDays ==> step as int % DAY as int == 0,
            parts@.len() <= max,
            parts@.len() == 0 ==> at == from,
            parts@.len() > 0 ==> tiles(parts@, from as int, at as int),
            forall|i: int| 0 <= i < parts@.len() ==> #[trigger] fits(parts@[i], step, cut),
            at < to ==> at == reach(from as int, parts@.len() as int, step as int, cut),
            at == to ==> parts@.len() > 0 && to <= reach(from as int, parts@.len() as int, step as int, cut),
            at < to ==> forall|i: int| 0 <= i < parts@.len() ==> #[trigger] full(parts@[i], step, cut),
            forall|i: int| 0 <= i < parts@.len() - 1 ==> #[trigger] full(parts@[i], step, cut),
        decreases to - at,
    ))]
    while at < to {
        if parts.len() >= max {
            return None;
        }
        let end = part_end(at, step, cut);
        let next = end.min(to);
        proof_decl! { let ghost before = parts@; }
        parts.push((at, next));
        proof! {
            assert(fits(parts@.last(), step, cut)) by {
                if next < end && !(cut is FromTheStart) {
                    lemma_div_is_ordered(at as int, next - 1, DAY as int);
                    lemma_div_is_ordered(next - 1, end - 1, DAY as int);
                }
            }
            assert forall|i: int| 0 <= i < parts@.len() implies #[trigger] fits(parts@[i], step, cut) by {
                if i < before.len() {
                    assert(parts@[i] == before[i]);
                }
            }
            assert forall|i: int| 0 <= i < parts@.len() - 1 implies #[trigger] full(parts@[i], step, cut) by {
                assert(parts@[i] == before[i]);
            }
            assert(next < to ==> full(parts@.last(), step, cut));
            assert forall|i: int| next < to && 0 <= i < parts@.len() implies #[trigger] full(parts@[i], step, cut) by {
                if i < before.len() {
                    assert(parts@[i] == before[i]);
                }
            }
            assert(tiles(parts@, from as int, next as int)) by {
                assert forall|i: int| 0 < i < parts@.len() implies (#[trigger] parts@[i]).0 == parts@[i - 1].1 by {
                    if i < before.len() {
                        assert(parts@[i] == before[i]);
                    }
                    assert(parts@[i - 1] == before[i - 1]);
                }
                assert forall|i: int| 0 <= i < parts@.len() implies (#[trigger] parts@[i]).0 < parts@[i].1 by {
                    if i < before.len() {
                        assert(parts@[i] == before[i]);
                    }
                }
            }
        }
        at = next;
    }
    proof! {
        lemma_reach_grows(from as int, parts@.len() as int, max as int, step as int, cut);
    }
    Some(parts)
}

/// Where the part that starts at `at` ends, when the span does not end first.
#[verus_spec(end =>
    requires
        -FAR <= at <= FAR,
        0 < step <= 2 * FAR,
        cut is WholeDays ==> step as int % DAY as int == 0,
    ensures
        end as int == end_of(at as int, step as int, cut),
        at < end <= at + step,
        end <= 4 * FAR,
        cut is WithinDays ==> (end - 1) / DAY as int == at as int / DAY as int,
)]
fn part_end(at: i128, step: i128, cut: Cut) -> i128 {
    proof! {
        lemma_end_of(at as int, step as int, cut);
        lemma_fundamental_div_mod(at as int, DAY as int);
    }
    let midnight = floored(at, DAY) * DAY;
    match cut {
        Cut::FromTheStart => at + step,
        Cut::WholeDays => {
            if at == midnight {
                at + step
            } else {
                midnight + DAY
            }
        }
        Cut::WithinDays => {
            let steps = (at - midnight) / step;
            proof! {
                lemma_fundamental_div_mod(at - midnight, step as int);
                assert(0 <= (steps + 1) * step <= DAY + step) by (nonlinear_arith)
                    requires
                        at - midnight == step * steps + (at - midnight) as int % (step as int),
                        0 <= (at - midnight) as int % (step as int),
                        0 <= at - midnight < DAY,
                        steps >= 0,
                        step > 0,
                ;
            }
            (midnight + (steps + 1) * step).min(midnight + DAY)
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether a rule that runs every `every`, `phase` after the epoch, runs at `t`.
pub open spec fn on_the_grid(t: int, every: i128, phase: i128) -> bool {
    (t - phase) % every as int == 0
}

/// Whether `times` are the runs in `[low, high)`: every one, once, in order,
/// and nothing else.
pub open spec fn are_the_runs(
    times: Seq<i128>,
    low: i128,
    high: i128,
    every: i128,
    phase: i128,
) -> bool {
    &&& forall|i: int, j: int| 0 <= i < j < times.len() ==> times[i] < times[j]
    &&& forall|t: i128| #[trigger]
        times.contains(t) <==> low <= t < high && on_the_grid(t as int, every, phase)
}

/// Whether `[low, high)` has more than `cap` runs: one that `cap` others
/// follow inside it.
pub open spec fn more_runs_than(cap: int, low: i128, high: i128, every: i128, phase: i128) -> bool {
    exists|t: int| low <= t && #[trigger] on_the_grid(t, every, phase) && t + cap * every < high
}

/// The times `phase + (whole + i) * every` up to `high` are the runs.
proof fn lemma_listed(times: Seq<i128>, low: i128, high: i128, every: i128, phase: i128, whole: int)
    requires
        0 < every,
        ({
            let first = phase + whole * every;
            &&& low <= first < low + every
            &&& forall|i: int| 0 <= i < times.len() ==> #[trigger] times[i] == first + i * every
            &&& forall|i: int| 0 <= i < times.len() ==> #[trigger] times[i] < high
            &&& first + times.len() * every >= high
        }),
    ensures
        are_the_runs(times, low, high, every, phase),
{
    let first = phase + whole * every;
    assert forall|i: int, j: int| 0 <= i < j < times.len() implies times[i] < times[j] by {
        assert(i * every < j * every) by (nonlinear_arith)
            requires
                i < j,
                every > 0,
        ;
    }
    assert forall|t: i128| #[trigger] times.contains(t) implies low <= t < high && on_the_grid(
        t as int,
        every,
        phase,
    ) by {
        let i = choose|i: int| 0 <= i < times.len() && times[i] == t;
        assert(times[i] == first + i * every);
        assert(i * every >= 0) by (nonlinear_arith)
            requires
                i >= 0,
                every > 0,
        ;
        assert(t - phase == every * (whole + i) + 0) by (nonlinear_arith)
            requires
                t == phase + whole * every + i * every,
        ;
        lemma_mod_multiples_vanish(whole + i, 0, every as int);
        lemma_small_mod(0, every as nat);
    }
    assert forall|t: i128|
        low <= t < high && on_the_grid(t as int, every, phase) implies #[trigger] times.contains(
        t,
    ) by {
        let q = (t - phase) / every as int;
        lemma_fundamental_div_mod(t - phase, every as int);
        let i = q - whole;
        assert(t == first + i * every) by (nonlinear_arith)
            requires
                t - phase == every * q,
                first == phase + whole * every,
                i == q - whole,
        ;
        assert(0 <= i < times.len()) by (nonlinear_arith)
            requires
                t == first + i * every,
                first < low + every,
                low <= t < high,
                first + times.len() * every >= high,
                every > 0,
        ;
        assert(times[i] == t);
    }
}

/// Whether the run at `t` reads the instant `x`.
pub open spec fn reads(t: int, lookback: int, delay: int, x: int) -> bool {
    t - delay - lookback <= x < t - delay
}

/// The start of the bin of `every` that `x` is in, on the grid of the epoch.
pub open spec fn bin_of(x: int, every: int) -> int {
    x / every * every
}

/// A read with an end inside a bin splits it: one of the two ends is an instant
/// whose bin's start is read when it is not, or not when it is.
proof fn lemma_split_bin(every: int, lookback: int, delay: int)
    requires
        every > 0,
        lookback > 0,
        delay >= 0,
        lookback % every != 0 || delay % every != 0,
    ensures
        exists|x: int|
            reads(0, lookback, delay, x) != reads(0, lookback, delay, #[trigger] bin_of(x, every)),
{
    let to = -delay;
    let from = to - lookback;
    lemma_fundamental_div_mod(to, every);
    lemma_fundamental_div_mod(from, every);
    assert(bin_of(to, every) == to - to % every) by (nonlinear_arith)
        requires
            to == every * (to / every) + to % every,
            bin_of(to, every) == to / every * every,
    ;
    assert(bin_of(from, every) == from - from % every) by (nonlinear_arith)
        requires
            from == every * (from / every) + from % every,
            bin_of(from, every) == from / every * every,
    ;
    if from % every != 0 {
        assert(reads(0, lookback, delay, from));
        assert(!reads(0, lookback, delay, bin_of(from, every)));
    } else {
        if to % every == 0 {
            let a = to / every;
            let b = from / every;
            assert(delay == every * (-a) + 0) by (nonlinear_arith)
                requires
                    delay == -to,
                    to == every * a,
            ;
            assert(lookback == every * (a - b) + 0) by (nonlinear_arith)
                requires
                    lookback == to - from,
                    to == every * a,
                    from == every * b,
            ;
            lemma_fundamental_div_mod_converse(delay, every, -a, 0);
            lemma_fundamental_div_mod_converse(lookback, every, a - b, 0);
            assert(false);
        }
        lemma_edge(from / every, to / every, to % every, every);
        assert(from / every * every == from && to / every * every + to % every == to)
            by (nonlinear_arith)
            requires
                from == every * (from / every),
                to == every * (to / every) + to % every,
        ;
        assert(!reads(0, lookback, delay, to));
        assert(reads(0, lookback, delay, bin_of(to, every)));
    }
}

proof fn lemma_whole_bins(t: int, every: int, lookback: int, delay: int, x: int)
    requires
        every > 0,
        t % every == 0,
        lookback % every == 0,
        delay % every == 0,
    ensures
        reads(t, lookback, delay, x) <==> reads(t, lookback, delay, bin_of(x, every)),
{
    lemma_fundamental_div_mod(t, every);
    lemma_fundamental_div_mod(lookback, every);
    lemma_fundamental_div_mod(delay, every);
    lemma_fundamental_div_mod(x, every);
    let from = t / every - delay / every - lookback / every;
    let to = t / every - delay / every;
    let bin = x / every;
    assert(t - delay - lookback == from * every && t - delay == to * every) by (nonlinear_arith)
        requires
            t == every * (t / every),
            delay == every * (delay / every),
            lookback == every * (lookback / every),
            from == t / every - delay / every - lookback / every,
            to == t / every - delay / every,
    ;
    assert(x == bin * every + x % every) by (nonlinear_arith)
        requires
            x == every * bin + x % every,
    ;
    lemma_edge(from, bin, x % every, every);
    lemma_edge(to, bin, x % every, every);
}

/// A bin's start and any instant of it are on the same side of an edge of the
/// grid.
proof fn lemma_edge(edge: int, bin: int, into: int, every: int)
    requires
        0 <= into < every,
    ensures
        edge * every <= bin * every <==> edge * every <= bin * every + into,
{
    assert(edge * every <= bin * every <==> edge <= bin) by (nonlinear_arith)
        requires
            every > 0,
    ;
    assert(edge * every <= bin * every + into <==> edge <= bin) by (nonlinear_arith)
        requires
            0 <= into < every,
    ;
}

/// An instant no run before the first or after the last would read is read by
/// as many runs of the list as the rule itself reads it by: `n` when the
/// lookback is `n` intervals, so exactly once when it is one. Said as: the runs
/// that read `x` are `n` in a row.
pub proof fn lemma_read_as_often_as_the_rule_reads(
    first: int,
    every: int,
    n: int,
    delay: int,
    x: int,
) -> (k: int)
    requires
        every > 0,
        n > 0,
    ensures
        forall|i: int| #[trigger] reads(first + i * every, n * every, delay, x) <==> k <= i < k + n,
{
    let past = x - first + delay;
    let q = past / every;
    lemma_fundamental_div_mod(past, every);
    let k = q + 1;
    assert forall|i: int| #[trigger]
        reads(first + i * every, n * every, delay, x) <==> k <= i < k + n by {
        let r = past % every;
        assert(past < i * every <==> q + 1 <= i) by (nonlinear_arith)
            requires
                past == every * q + r,
                0 <= r < every,
        ;
        assert(i * every - n * every <= past <==> i < q + 1 + n) by (nonlinear_arith)
            requires
                past == every * q + r,
                0 <= r < every,
        ;
    }
    k
}

/// Whether `parts` tile `[from, to)`: the first starts it, each starts where
/// the one before ends, the last ends it, and none is empty.
pub open spec fn tiles(parts: Seq<(i128, i128)>, from: int, to: int) -> bool {
    &&& parts.len() > 0
    &&& parts[0].0 == from
    &&& parts.last().1 == to
    &&& forall|i: int| 0 < i < parts.len() ==> (#[trigger] parts[i]).0 == parts[i - 1].1
    &&& forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).0 < parts[i].1
}

/// Whether a part is no longer than `step`, runs over no place `cut` cuts at,
/// and is inside one UTC day when it has to be.
pub open spec fn fits(part: (i128, i128), step: i128, cut: Cut) -> bool {
    &&& part.1 - part.0 <= step
    &&& part.1 <= end_of(part.0 as int, step as int, cut)
    &&& cut is WithinDays ==> (part.1 - 1) / DAY as int == part.0 as int / DAY as int
}

/// Where a part that starts at `at` ends: as far as `step` and the midnights
/// allow.
pub open spec fn end_of(at: int, step: int, cut: Cut) -> int {
    let midnight = at / DAY as int * DAY;
    match cut {
        Cut::FromTheStart => at + step,
        Cut::WholeDays => if at == midnight {
            at + step
        } else {
            midnight + DAY
        },
        Cut::WithinDays => {
            let end = midnight + ((at - midnight) / step + 1) * step;
            if end < midnight + DAY {
                end
            } else {
                midnight + DAY
            }
        },
    }
}

/// Whether a part goes as far as it may: only the last one may not.
pub open spec fn full(part: (i128, i128), step: i128, cut: Cut) -> bool {
    part.1 == end_of(part.0 as int, step as int, cut)
}

/// How far `n` parts get from `from`, each as long as it may be.
pub open spec fn reach(from: int, n: int, step: int, cut: Cut) -> int
    decreases n,
{
    if n <= 0 {
        from
    } else {
        end_of(reach(from, n - 1, step, cut), step, cut)
    }
}

/// `n` parts get no further than `n` steps.
proof fn lemma_reach(from: int, n: int, step: int, cut: Cut)
    requires
        0 < step,
        0 <= n,
        cut is WholeDays ==> step % DAY as int == 0,
    ensures
        reach(from, n, step, cut) <= from + n * step,
    decreases n,
{
    if n > 0 {
        lemma_reach(from, n - 1, step, cut);
        lemma_end_of(reach(from, n - 1, step, cut), step, cut);
        assert((n - 1) * step + step == n * step) by (nonlinear_arith);
    }
}

/// More parts get no less far.
proof fn lemma_reach_grows(from: int, n: int, m: int, step: int, cut: Cut)
    requires
        0 < step,
        0 <= n <= m,
        cut is WholeDays ==> step % DAY as int == 0,
    ensures
        reach(from, n, step, cut) <= reach(from, m, step, cut),
    decreases m,
{
    if n < m {
        lemma_reach_grows(from, n, m - 1, step, cut);
        lemma_end_of(reach(from, m - 1, step, cut), step, cut);
    }
}

/// A part is not empty, is no longer than `step`, and stays in its day when it
/// has to.
proof fn lemma_end_of(at: int, step: int, cut: Cut)
    requires
        0 < step,
        cut is WholeDays ==> step % DAY as int == 0,
    ensures
        at < end_of(at, step, cut) <= at + step,
        cut is WithinDays ==> (end_of(at, step, cut) - 1) / DAY as int == at / DAY as int,
{
    let day = at / DAY as int;
    let midnight = day * DAY;
    let end = end_of(at, step, cut);
    lemma_fundamental_div_mod(at, DAY as int);
    if cut is WholeDays {
        lemma_fundamental_div_mod(step, DAY as int);
        assert(step >= DAY) by (nonlinear_arith)
            requires
                step > 0,
                step == DAY * (step / DAY as int),
        ;
    }
    if cut is WithinDays {
        let steps = (at - midnight) / step;
        lemma_fundamental_div_mod(at - midnight, step);
        assert(steps * step <= at - midnight < (steps + 1) * step) by (nonlinear_arith)
            requires
                at - midnight == step * steps + (at - midnight) % step,
                0 <= ((at - midnight) % step) < step,
        ;
        assert((steps + 1) * step == steps * step + step) by (nonlinear_arith);
        lemma_fundamental_div_mod_converse(end - 1, DAY as int, day, end - 1 - midnight);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn division_rounds_down_on_both_sides_of_zero() {
        for (n, d, floor) in [
            (7, 5, 1),
            (5, 5, 1),
            (0, 5, 0),
            (-1, 5, -1),
            (-5, 5, -1),
            (-6, 5, -2),
        ] {
            assert_eq!(floored(n, d), floor, "{n} / {d}");
        }
    }

    #[test]
    fn a_duration_is_its_exact_nanoseconds() {
        assert_eq!(nanos(std::time::Duration::new(2, 3)), 2_000_000_003);
        assert!(nanos(std::time::Duration::MAX) < FAR);
    }

    #[test]
    fn the_runs_are_every_instant_of_the_grid_in_the_window() {
        for every in 1..6 {
            for phase in 0..every {
                for low in -9..9 {
                    for high in -9..12 {
                        let runs: Vec<i128> = (low..high)
                            .filter(|t: &i128| t.rem_euclid(every) == phase)
                            .collect();
                        let found = fires(low, high, every, phase, runs.len());
                        assert_eq!(found.as_ref(), Some(&runs), "{low} {high} {every} {phase}");
                        if !runs.is_empty() {
                            assert_eq!(fires(low, high, every, phase, runs.len() - 1), None);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_read_is_whole_bins_only_when_both_its_ends_are_on_one() {
        let hour = 3_600_000_000_000;
        let minute = hour / 60;
        for (every, lookback, delay, whole) in [
            (hour, hour, 0, true),
            (hour, 2 * hour, hour, true),
            (hour, hour, 5 * minute, false),
            (hour, hour + minute, 0, false),
            (hour, hour - minute, minute, false),
            (7 * hour, 7 * hour, 0, false),
            (0, hour, 0, false),
        ] {
            assert_eq!(
                reads_whole_bins(every, lookback, delay),
                whole,
                "{every} {lookback} {delay}"
            );
        }
    }

    #[test]
    fn a_span_is_cut_where_each_kind_says() {
        // A quarter past the start of a day, before 1970, to noon two days on.
        let hour = DAY / 24;
        let from = -2 * DAY + 6 * hour;
        let to = 12 * hour;
        let ends = |step, cut| -> Vec<i128> {
            let parts = cuts(from, to, step, cut, 100).unwrap();
            assert_eq!(parts[0].0, from);
            for pair in parts.windows(2) {
                assert_eq!(pair[0].1, pair[1].0);
            }
            // One part fewer is too few.
            assert_eq!(cuts(from, to, step, cut, parts.len() - 1), None);
            assert_eq!(
                cuts(from, to, step, cut, parts.len()).as_ref(),
                Some(&parts)
            );
            parts.iter().map(|part| part.1).collect()
        };
        assert_eq!(
            ends(DAY, Cut::FromTheStart),
            [from + DAY, from + 2 * DAY, to]
        );
        assert_eq!(ends(DAY, Cut::WholeDays), [-DAY, 0, to]);
        assert_eq!(ends(2 * DAY, Cut::WholeDays), [-DAY, to]);
        assert_eq!(
            ends(10 * hour, Cut::WithinDays),
            [
                -2 * DAY + 10 * hour,
                -2 * DAY + 20 * hour,
                -DAY,
                -DAY + 10 * hour,
                -DAY + 20 * hour,
                0,
                10 * hour,
                to
            ]
        );
    }
}
