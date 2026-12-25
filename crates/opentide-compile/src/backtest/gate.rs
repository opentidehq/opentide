//! The gate: a measurement and its budget become one status and one level
//! (`specs/backtest.md`, Statuses and levels; Exit codes).
//!
//! [`grade`] is the table of the spec, in its order, over named predicates;
//! [`exit_code`] is final: no code 3 (decision D3): exit codes are 0, 1 and 2,
//! and 2 is the command's own.

use opentide_schema::configuration::backtest::Level;

use opentide_schema::platforms::Fidelity;
use vstd::prelude::*;

use super::budget_types::ResolvedBudget;
use super::result::{Breach, ExceptionRef, Measurement, Note, SkipReason, Status};

/// What grading needs besides the measurement and the budget: what the command
/// knows of the change.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts about one change, each read by its own status rule"
)]
pub struct GateContext {
    /// Set when nothing was measured because the rule is unchanged or retired.
    pub skip: Option<SkipReason>,
    /// The tenant could not be queried.
    pub unreachable: bool,
    /// The platform or the rule's type has no backtest.
    pub unsupported: bool,
    /// The change adds an exception that would cover this result.
    pub exception_pending: bool,
    /// The change touches `.opentide/configurations/`.
    pub config_changed: bool,
    /// The exception that applies or is noted.
    pub exception: Option<ExceptionRef>,
}

/// Fewer whole days than this in an effective window is `incomplete`, and a
/// base measured over fewer grandfathers nothing.
pub(super) const MIN_DAYS: u32 = 3;

/// The verdict on one result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graded {
    /// The one status.
    pub status: Status,
    /// Its level.
    pub level: Level,
    /// Why it is `skipped`.
    pub reason: Option<SkipReason>,
    /// The limits it breached.
    pub breaches: Vec<Breach>,
    /// The notes the gate adds (`exception_pending`, `config_changed`).
    pub notes: Vec<Note>,
    /// The exception that applies or is noted.
    pub exception: Option<ExceptionRef>,
}

/// The status and level of `measurement` held to `budget`, with the base
/// version's measurement for grandfathering and `max_increase`.
///
/// The first status of the spec's table that applies, in its order: `skipped`,
/// `unreachable`, `unsupported`, `would_deactivate`, `excepted`,
/// `grandfathered`, `over`, `incomplete`, `no_data`, `within`.
///
/// Pure: nothing is read. What only the command or the executor knows comes in
/// through `context` (`skip`, `unreachable`, `unsupported`, `exception`,
/// `exception_pending`, `config_changed`); a `measurement` with no `fidelity`
/// is `unsupported` too.
///
/// What the caller must know about `base`:
/// - it must be measured over the same window as `measurement`; the gate does
///   not compare windows;
/// - a `base` with no `fidelity` (it was unreachable or unsupported) is no
///   base: it grandfathers nothing and `max_increase` is not checked against
///   it;
/// - a lower-bound `base` grandfathers nothing, but it still feeds
///   `max_increase`: its mean is a floor, so the rise is an upper estimate;
/// - a `base` that is a cut read under a `<`, `<=`, `==` or `!=` trigger
///   ([`Measurement::is_no_bound`]) is no base at all, for either;
/// - a `measurement` that is such a cut read is `incomplete`, whatever its
///   count: it is never `would_deactivate`, `over`, `excepted` or
///   `grandfathered`.
///
/// What the caller must know about `exception`: `context.exception` means "an
/// exception applies" only together with `budget.without_exception`; the gate
/// excepts nothing when that is `None`. The budget resolver (#3635) never sets
/// `without_exception` for a pending or an expired exception, so those are
/// notes (`exception_pending`, `exception_expired`), never `excepted`.
// unproved(pending #5281)
pub fn grade(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
    context: &GateContext,
) -> Graded {
    // A base that is a cut read of a `<`, `<=`, `==` or `!=` rule is no base.
    let base = base.filter(|base| has_figures(base) && !base.is_no_bound());
    let graded = |status: Status, level: Level, breaches: Vec<Breach>| Graded {
        status,
        level,
        reason: if status == Status::Skipped {
            context.skip
        } else {
            None
        },
        breaches,
        notes: notes(budget, context),
        exception: exception_shown(status, budget, context),
    };

    let no_bound = measurement.is_no_bound();
    let estimated = is_estimated(measurement);
    // A cut read under such a trigger is no bound: it is checked against no
    // limit, so it is neither over, nor excepted, nor grandfathered.
    let over = if no_bound {
        Vec::new()
    } else {
        breaches(measurement, budget, base)
    };
    let status = first_status(&Facts {
        skipped: context.skip.is_some(),
        unreachable: context.unreachable,
        measured: !context.unsupported && has_figures(measurement),
        no_bound,
        would_deactivate: measurement.would_deactivate,
        excepted: is_excepted(measurement, budget, base, context, &over),
        over: !over.is_empty(),
        grandfathered: is_grandfathered(measurement, budget, base),
        incomplete: is_incomplete(measurement),
        no_data: has_no_data(measurement),
    });
    let level_if_over = |estimated| level_if_over(budget, estimated);
    let floor = estimated && !measurement.is_lower_bound();
    match status {
        Status::Skipped | Status::Within => graded(status, Level::Off, Vec::new()),
        Status::Unreachable | Status::Incomplete => graded(status, budget.unmeasured, Vec::new()),
        Status::Unsupported => graded(status, Level::Info, Vec::new()),
        Status::WouldDeactivate => {
            graded(status, level_if_over(estimated).max(Level::Warning), over)
        }
        Status::Excepted => {
            let without = budget
                .without_exception
                .as_deref()
                .map_or_else(Vec::new, |without| breaches(measurement, without, base));
            graded(status, Level::Info, without)
        }
        Status::Grandfathered => graded(status, level_if_over(floor).min(Level::Warning), over),
        Status::Over => graded(status, level_if_over(floor), over),
        Status::NoData => graded(status, Level::Warning.min(budget.breach), Vec::new()),
    }
}

/// What decides a status: each is one row's question of the spec's table.
#[verus_verify]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts, each read by its own row of the table"
)]
struct Facts {
    /// Nothing was to be measured.
    skipped: bool,
    /// The tenant could not be queried.
    unreachable: bool,
    /// The rule has a backtest, and it counted something.
    measured: bool,
    /// The count was cut under a trigger that fewer rows can meet: it may be
    /// too high as well as too low.
    no_bound: bool,
    /// A guardrail was crossed.
    would_deactivate: bool,
    /// An exception takes the result back within budget.
    excepted: bool,
    /// A limit is breached.
    over: bool,
    /// The base was over too, and the head is no worse.
    grandfathered: bool,
    /// The count was cut, or the window is under 3 days.
    incomplete: bool,
    /// The source had no events.
    no_data: bool,
}

/// The first status of the spec's table that applies.
///
/// Proved equal to that table ([`table`]). Of what follows from it, and a reader
/// relies on:
/// - `within` is said only of a result that was measured, breaches nothing, was
///   not cut, covers 3 days and had data;
/// - a breached limit is never reported as anything milder than what the table
///   allows: `over`, or `would_deactivate`, `excepted` or `grandfathered` when
///   that is so;
/// - a count that is no bound is evidence for none of those four;
/// - nothing is said of a count that was not made.
#[verus_spec(status =>
    ensures
        status == table(facts),
        status is Within ==> counted(facts) && !facts.incomplete && !facts.no_data && (facts.no_bound
            || !(facts.over || facts.would_deactivate || facts.excepted)),
        counted(facts) && !facts.no_bound && facts.over ==> accuses(status),
        accuses(status) ==> counted(facts) && !facts.no_bound,
)]
fn first_status(facts: &Facts) -> Status {
    if facts.skipped {
        return Status::Skipped;
    }
    if facts.unreachable {
        return Status::Unreachable;
    }
    if !facts.measured {
        return Status::Unsupported;
    }
    if !facts.no_bound {
        if facts.would_deactivate {
            return Status::WouldDeactivate;
        }
        if facts.excepted {
            return Status::Excepted;
        }
        if facts.over {
            return if facts.grandfathered {
                Status::Grandfathered
            } else {
                Status::Over
            };
        }
    }
    if facts.incomplete {
        Status::Incomplete
    } else if facts.no_data {
        Status::NoData
    } else {
        Status::Within
    }
}

/// Whether a measurement counted anything: it has a fidelity (`skipped`,
/// `unreachable` and `unsupported` have none).
fn has_figures(measurement: &Measurement) -> bool {
    measurement.fidelity.is_some()
}

/// Whether the count is an estimate (a sample, or an approximation).
fn is_estimated(measurement: &Measurement) -> bool {
    measurement.fidelity == Some(Fidelity::Estimated)
}

/// The level of a result over `budget`: `estimated_breach` for an estimate,
/// else `breach`.
fn level_if_over(budget: &ResolvedBudget, estimated: bool) -> Level {
    if estimated {
        budget.estimated_breach
    } else {
        budget.breach
    }
}

/// The mean a budget is checked against: a sampled result's interval's upper
/// bound, else the mean.
fn checked_mean(measurement: &Measurement) -> f64 {
    measurement.interval.as_ref().map_or_else(
        || measurement.daily_mean(),
        |interval| interval.daily_mean.high,
    )
}

/// The peak a budget is checked against: a sampled result's interval's upper
/// bound, else the busiest day (0 when no day was measured).
fn checked_peak(measurement: &Measurement) -> f64 {
    measurement.interval.as_ref().map_or_else(
        || peak_alerts(measurement),
        |interval| interval.daily_peak.high,
    )
}

/// The busiest day's alerts; 0 when no day was measured.
fn peak_alerts(measurement: &Measurement) -> f64 {
    measurement
        .peak()
        .map_or(0.0, |peak| f64::from(peak.alerts))
}

/// A peak limit as a float.
#[expect(
    clippy::cast_precision_loss,
    reason = "a daily peak limit is far below 2^52"
)]
fn peak_limit(budget: &ResolvedBudget) -> f64 {
    budget.daily_peak as f64
}

/// The limits `measurement` is strictly over, in the order a result prints
/// them: `daily_mean`, `daily_peak`, `max_increase` (the last only with a base).
fn breaches(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
) -> Vec<Breach> {
    let mut over = Vec::new();
    if checked_mean(measurement) > budget.daily_mean {
        over.push(Breach::DailyMean);
    }
    if checked_peak(measurement) > peak_limit(budget) {
        over.push(Breach::DailyPeak);
    }
    if rises_too_much(measurement, budget, base) {
        over.push(Breach::MaxIncrease);
    }
    over
}

/// Whether the mean rose over the base's by more than `max_increase`; never
/// without a base or without the key. Point estimates, not interval bounds.
fn rises_too_much(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
) -> bool {
    match (budget.max_increase, base) {
        (Some(limit), Some(base)) => measurement.daily_mean() - base.daily_mean() > limit,
        _ => false,
    }
}

/// Whether the base is already over `budget` (the head's resolved budget), on
/// its point estimates.
fn base_is_over(base: &Measurement, budget: &ResolvedBudget) -> bool {
    base.daily_mean() > budget.daily_mean || peak_alerts(base) > peak_limit(budget)
}

/// Whether the base is a figure grandfathering may stand on: exact, and over
/// an effective window of 3 days or more.
fn base_is_measured(base: &Measurement) -> bool {
    !base.is_lower_bound() && base.window.whole_days() >= MIN_DAYS
}

/// Whether the head is no worse than the base: its mean and its peak, each no
/// higher, on point estimates.
fn no_worse_than(measurement: &Measurement, base: &Measurement) -> bool {
    measurement.daily_mean() <= base.daily_mean() && peak_alerts(measurement) <= peak_alerts(base)
}

/// Grandfathering (`grandfather`, Adopting the gate): the base was already
/// over this budget, was measured, and the head is no worse.
fn is_grandfathered(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
) -> bool {
    let Some(base) = base else {
        return false;
    };
    budget.grandfather
        && base_is_measured(base)
        && base_is_over(base, budget)
        && no_worse_than(measurement, base)
}

/// `excepted`: an exception applies, the result is over without it, and with
/// it is within budget (`over` is empty) or `breach` is `off`.
fn is_excepted(
    measurement: &Measurement,
    budget: &ResolvedBudget,
    base: Option<&Measurement>,
    context: &GateContext,
    over: &[Breach],
) -> bool {
    let Some(without) = budget.without_exception.as_deref() else {
        return false;
    };
    context.exception.is_some()
        && !breaches(measurement, without, base).is_empty()
        && (over.is_empty() || budget.breach == Level::Off)
}

/// `incomplete`: a lower bound (the caller has ruled out over budget), or an
/// effective window under 3 days.
fn is_incomplete(measurement: &Measurement) -> bool {
    measurement.is_cut() || measurement.window.whole_days() < MIN_DAYS
}

/// `no_data`: the source was counted and had no events.
fn has_no_data(measurement: &Measurement) -> bool {
    measurement.source_events == Some(0)
}

/// The notes the gate adds: the budget's `exception_expired`, then
/// `exception_pending`, then `config_changed`.
fn notes(budget: &ResolvedBudget, context: &GateContext) -> Vec<Note> {
    let mut notes: Vec<Note> = budget
        .notes
        .iter()
        .copied()
        .filter(|note| *note == Note::ExceptionExpired)
        .collect();
    if context.exception_pending {
        notes.push(Note::ExceptionPending);
    }
    if context.config_changed {
        notes.push(Note::ConfigChanged);
    }
    notes
}

/// The exception a result names: the one that excepted it, or that is pending
/// or expired.
fn exception_shown(
    status: Status,
    budget: &ResolvedBudget,
    context: &GateContext,
) -> Option<ExceptionRef> {
    let named = status == Status::Excepted
        || context.exception_pending
        || budget.notes.contains(&Note::ExceptionExpired);
    if named {
        context.exception.clone()
    } else {
        None
    }
}

/// The command's exit code for the results: 1 when any is at [`Level::Error`],
/// else 0. The status is not consulted: only the level decides. Proved: it is 1 exactly
/// when a result is an error, wherever it is in the list.
#[verus_spec(code =>
    ensures
        code == 1 <==> exists|i: int| 0 <= i < results@.len() && (#[trigger] results@[i]).1 is Error,
        code == 0 || code == 1,
)]
pub fn exit_code(results: &[(Status, Level)]) -> i32 {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= results@.len(),
            forall|i: int| 0 <= i < next ==> !((#[trigger] results@[i]).1 is Error),
        decreases results@.len() - next,
    ))]
    while next < results.len() {
        if matches!(results[next].1, Level::Error) {
            return 1;
        }
        next += 1;
    }
    0
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `off`, `info`, `warning` and `error`, as the schema's crate declares them.
#[verifier::external_type_specification]
#[expect(dead_code, reason = "the proxy only names the type to the verifier")]
pub struct ExLevel(Level);

/// Whether there is a count to judge.
spec fn counted(facts: &Facts) -> bool {
    !facts.skipped && !facts.unreachable && facts.measured
}

/// The spec's table (`specs/backtest.md`, The budget), its first row that applies.
spec fn table(facts: &Facts) -> Status {
    let bound = !facts.no_bound;
    if facts.skipped {
        Status::Skipped
    } else if facts.unreachable {
        Status::Unreachable
    } else if !facts.measured {
        Status::Unsupported
    } else if bound && facts.would_deactivate {
        Status::WouldDeactivate
    } else if bound && facts.excepted {
        Status::Excepted
    } else if bound && facts.over && facts.grandfathered {
        Status::Grandfathered
    } else if bound && facts.over {
        Status::Over
    } else if facts.incomplete {
        Status::Incomplete
    } else if facts.no_data {
        Status::NoData
    } else {
        Status::Within
    }
}

/// Whether `status` says the rule raises too much.
spec fn accuses(status: Status) -> bool {
    status is WouldDeactivate || status is Excepted || status is Grandfathered || status is Over
}

} // verus!

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::Path;

    use jiff::civil::date;

    use super::super::observation::Daily;
    use super::super::result::{LowerBound, Range, SampleInterval};
    use super::super::window::Window;
    use super::*;

    /// The window of `days` whole UTC days.
    fn window(days: u32) -> Window {
        Window::ending_before("2026-12-04T01:00:00Z".parse().unwrap(), days)
    }

    /// A replayed measurement over `days` effective days with these counts a
    /// day: its mean is their total over their number, its peak their maximum.
    fn counted(daily: &[u32], days: u32, fidelity: Fidelity) -> Measurement {
        let mut measurement = Measurement::empty(window(days));
        measurement.alerts = daily.iter().copied().map(u64::from).sum();
        measurement.daily = Daily::new(daily.to_vec());
        measurement.fidelity = Some(fidelity);
        measurement.source_events = Some(1000);
        measurement
    }

    /// A replayed measurement over 14 days, `daily` the counts.
    fn replayed(daily: &[u32]) -> Measurement {
        counted(daily, 14, Fidelity::Replayed)
    }

    /// A measurement with mean 5 and peak `peak` over 14 days.
    fn mean_five_peak(peak: u32) -> Measurement {
        let mut daily = vec![0; 14];
        let mut left = 70;
        for day in &mut daily {
            *day = left.min(peak);
            left -= *day;
        }
        replayed(&daily)
    }

    /// Mean 5 (70 over 14 days), peak 25: exactly at the bundled limits.
    fn at_the_limits() -> Measurement {
        mean_five_peak(25)
    }

    /// 14 days of 3, mean 3, peak 3: within the bundled budget.
    fn quiet() -> Measurement {
        replayed(&[3; 14])
    }

    /// 14 days of 10: mean 10 and peak 10, over only on the mean.
    fn busy() -> Measurement {
        replayed(&[10; 14])
    }

    /// The gate budget the fixtures call `gate`: every level an error but
    /// `estimated_breach`.
    fn strict() -> ResolvedBudget {
        ResolvedBudget {
            breach: Level::Error,
            unmeasured: Level::Error,
            estimated_breach: Level::Warning,
            ..ResolvedBudget::bundled()
        }
    }

    fn context() -> GateContext {
        GateContext::default()
    }

    fn exception() -> ExceptionRef {
        ExceptionRef {
            name: "DET-1432".into(),
            owner: "soc@example.com".into(),
            expires: date(2027, 3, 1),
        }
    }

    fn graded(
        measurement: &Measurement,
        budget: &ResolvedBudget,
        base: Option<&Measurement>,
        context: &GateContext,
    ) -> (Status, Level) {
        let graded = grade(measurement, budget, base, context);
        (graded.status, graded.level)
    }

    fn grade_one(measurement: &Measurement, budget: &ResolvedBudget) -> (Status, Level) {
        graded(measurement, budget, None, &context())
    }

    // --- the table's order: one test per adjacent pair ------------------------

    #[test]
    fn skipped_beats_unreachable() {
        let ctx = GateContext {
            skip: Some(SkipReason::Unchanged),
            unreachable: true,
            ..context()
        };
        assert_eq!(
            graded(&busy(), &strict(), None, &ctx),
            (Status::Skipped, Level::Off)
        );
    }

    #[test]
    fn unreachable_beats_unsupported_at_the_unmeasured_level() {
        let budget = ResolvedBudget {
            unmeasured: Level::Info,
            ..strict()
        };
        let ctx = GateContext {
            unreachable: true,
            unsupported: true,
            ..context()
        };
        assert_eq!(
            graded(&busy(), &budget, None, &ctx),
            (Status::Unreachable, Level::Info)
        );
    }

    #[test]
    fn unsupported_beats_would_deactivate() {
        let mut measurement = busy();
        measurement.would_deactivate = true;
        let ctx = GateContext {
            unsupported: true,
            ..context()
        };
        assert_eq!(
            graded(&measurement, &strict(), None, &ctx),
            (Status::Unsupported, Level::Info)
        );
    }

    #[test]
    fn would_deactivate_beats_excepted() {
        let mut measurement = busy();
        measurement.would_deactivate = true;
        let ctx = GateContext {
            exception: Some(exception()),
            ..context()
        };
        let budget = ResolvedBudget {
            without_exception: Some(Box::new(strict())),
            daily_mean: 60.0,
            ..strict()
        };
        assert_eq!(
            graded(&measurement, &budget, None, &ctx),
            (Status::WouldDeactivate, Level::Error)
        );
    }

    #[test]
    fn excepted_beats_grandfathered() {
        let ctx = GateContext {
            exception: Some(exception()),
            ..context()
        };
        let budget = ResolvedBudget {
            daily_mean: 60.0,
            without_exception: Some(Box::new(strict())),
            ..strict()
        };
        // Within the exception's budget; over without it; also no worse than
        // an over-budget base.
        let base = replayed(&[12; 14]);
        assert_eq!(
            graded(&busy(), &budget, Some(&base), &ctx),
            (Status::Excepted, Level::Info)
        );
        // Without the exception the same facts are grandfathered.
        assert_eq!(
            graded(&busy(), &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
    }

    #[test]
    fn grandfathered_beats_over() {
        let base = replayed(&[12; 14]);
        assert_eq!(
            graded(&busy(), &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
        let off = ResolvedBudget {
            grandfather: false,
            ..strict()
        };
        assert_eq!(
            graded(&busy(), &off, Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn over_beats_incomplete() {
        let mut measurement = busy();
        measurement.lower_bound = vec![LowerBound::Truncated];
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Over, Level::Error)
        );
        let mut within = quiet();
        within.lower_bound = vec![LowerBound::Truncated];
        assert_eq!(
            grade_one(&within, &strict()),
            (Status::Incomplete, Level::Error)
        );
    }

    #[test]
    fn incomplete_beats_no_data() {
        let mut measurement = counted(&[], 2, Fidelity::Replayed);
        measurement.source_events = Some(0);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Incomplete, Level::Error)
        );
        measurement.window = window(3);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::NoData, Level::Warning)
        );
    }

    #[test]
    fn no_data_beats_within() {
        let mut measurement = counted(&[], 14, Fidelity::Native);
        measurement.source_events = Some(0);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::NoData, Level::Warning)
        );
        measurement.source_events = Some(1);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Within, Level::Off)
        );
        measurement.source_events = None;
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Within, Level::Off),
            "an uncounted source proves nothing either way"
        );
    }

    // --- boundaries -------------------------------------------------------------

    #[test]
    fn a_mean_of_exactly_the_limit_is_within_and_just_over_is_not() {
        let measurement = at_the_limits();
        assert_eq!(measurement.daily_mean(), 5.0);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Within, Level::Off)
        );
        let tight = ResolvedBudget {
            daily_mean: 4.999_999_9,
            ..strict()
        };
        let graded = grade(&measurement, &tight, None, &context());
        assert_eq!(graded.status, Status::Over);
        assert_eq!(graded.breaches, vec![Breach::DailyMean]);
    }

    #[test]
    fn a_peak_of_25_is_within_and_26_is_over() {
        assert_eq!(
            grade_one(&mean_five_peak(25), &strict()),
            (Status::Within, Level::Off)
        );
        let graded = grade(&mean_five_peak(26), &strict(), None, &context());
        assert_eq!((graded.status, graded.level), (Status::Over, Level::Error));
        assert_eq!(graded.breaches, vec![Breach::DailyPeak]);
    }

    #[test]
    fn an_effective_window_of_2_days_is_incomplete_and_3_is_not() {
        assert_eq!(
            grade_one(&counted(&[1, 1], 2, Fidelity::Replayed), &strict()),
            (Status::Incomplete, Level::Error)
        );
        assert_eq!(
            grade_one(&counted(&[1, 1, 1], 3, Fidelity::Replayed), &strict()),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn a_zero_day_window_with_no_day_is_incomplete_not_a_panic() {
        let measurement = Measurement {
            fidelity: Some(Fidelity::Replayed),
            ..Measurement::empty(window(1))
        };
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Incomplete, Level::Error)
        );
    }

    // --- sampled results: the interval's upper bound -------------------------------

    fn sampled(point: &[u32], mean_high: f64, peak_high: f64) -> Measurement {
        let mut measurement = counted(point, 14, Fidelity::Estimated);
        measurement.interval = Some(SampleInterval {
            daily_mean: Range {
                low: 0.0,
                high: mean_high,
            },
            daily_peak: Range {
                low: 0.0,
                high: peak_high,
            },
        });
        measurement
    }

    #[test]
    fn a_sampled_mean_is_checked_on_its_upper_bound() {
        let at = sampled(&[3; 14], 5.0, 3.0);
        assert_eq!(grade_one(&at, &strict()), (Status::Within, Level::Off));
        let over = sampled(&[3; 14], 5.000_000_1, 3.0);
        let graded = grade(&over, &strict(), None, &context());
        assert_eq!(
            (graded.status, graded.level),
            (Status::Over, Level::Warning),
            "estimated_breach, because the result is an estimate"
        );
        assert_eq!(graded.breaches, vec![Breach::DailyMean]);
    }

    #[test]
    fn a_sampled_peak_is_checked_on_its_upper_bound() {
        let at = sampled(&[3; 14], 3.0, 25.0);
        assert_eq!(grade_one(&at, &strict()), (Status::Within, Level::Off));
        let over = sampled(&[3; 14], 3.0, 25.5);
        let graded = grade(&over, &strict(), None, &context());
        assert_eq!(graded.status, Status::Over);
        assert_eq!(graded.breaches, vec![Breach::DailyPeak]);
    }

    #[test]
    fn grandfathering_and_max_increase_compare_point_estimates_not_bounds() {
        // The head's upper bound is over; its point estimate is no worse than
        // an over-budget base: grandfathered.
        let head = sampled(&[6; 14], 9.0, 40.0);
        let base = replayed(&[7; 14]);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
        // max_increase reads the point: 6 - 4 = 2, not 9 - 4.
        let budget = ResolvedBudget {
            daily_mean: 60.0,
            daily_peak: 90,
            max_increase: Some(2.0),
            ..strict()
        };
        let base = replayed(&[4; 14]);
        assert_eq!(
            graded(&head, &budget, Some(&base), &context()),
            (Status::Within, Level::Off)
        );
    }

    // --- lower bounds -----------------------------------------------------------------

    #[test]
    fn a_lower_bound_over_budget_is_over_at_breach_even_when_estimated() {
        let mut measurement = counted(&[10; 14], 14, Fidelity::Estimated);
        measurement.lower_bound = vec![LowerBound::TimedOut, LowerBound::QuotaExhausted];
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Over, Level::Error)
        );
        measurement.lower_bound.clear();
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Over, Level::Warning),
            "the same count, exact, is an estimate: estimated_breach"
        );
    }

    #[test]
    fn a_lower_bound_within_budget_is_incomplete_even_when_unmeasured_is_off() {
        let budget = ResolvedBudget {
            unmeasured: Level::Off,
            ..strict()
        };
        let mut measurement = quiet();
        measurement.lower_bound = vec![LowerBound::Partial];
        assert_eq!(
            grade_one(&measurement, &budget),
            (Status::Incomplete, Level::Off)
        );
    }

    // --- a cut read under `<`, `<=`, `==`, `!=` ----------------------------------------

    /// `measurement` as a cut read of a rule whose trigger a cut can meet too.
    fn cut_no_bound(mut measurement: Measurement, reason: LowerBound) -> Measurement {
        measurement.lower_bound = vec![reason];
        measurement.non_monotone = true;
        measurement
    }

    #[test]
    fn a_cut_read_over_budget_of_a_non_monotone_rule_is_incomplete_at_unmeasured() {
        for reason in [
            LowerBound::Truncated,
            LowerBound::Aborted,
            LowerBound::Partial,
            LowerBound::TimedOut,
            LowerBound::QuotaExhausted,
        ] {
            let measurement = cut_no_bound(busy(), reason);
            let graded = grade(&measurement, &strict(), None, &context());
            assert_eq!(
                (graded.status, graded.level),
                (Status::Incomplete, strict().unmeasured),
                "{reason:?}"
            );
            assert!(graded.breaches.is_empty(), "{reason:?}: nothing is checked");
        }
    }

    #[test]
    fn a_guardrail_crossed_on_a_cut_read_that_is_no_bound_is_no_evidence() {
        let mut cut = cut_no_bound(quiet(), LowerBound::Truncated);
        cut.would_deactivate = true;
        assert_eq!(
            grade_one(&cut, &strict()),
            (Status::Incomplete, strict().unmeasured),
            "under `==`: incomplete"
        );
        let mut bound = quiet();
        bound.lower_bound = vec![LowerBound::Truncated];
        bound.would_deactivate = true;
        assert_eq!(
            grade_one(&bound, &strict()),
            (Status::WouldDeactivate, Level::Error),
            "under `>`: a lower bound that crossed a guardrail still would"
        );
        let mut exact = quiet();
        exact.non_monotone = true;
        exact.would_deactivate = true;
        assert_eq!(
            grade_one(&exact, &strict()),
            (Status::WouldDeactivate, Level::Error),
            "an exact read under `==` that crossed one still would"
        );
    }

    #[test]
    fn a_cut_read_within_budget_of_a_non_monotone_rule_is_incomplete_too() {
        let measurement = cut_no_bound(quiet(), LowerBound::Truncated);
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::Incomplete, strict().unmeasured)
        );
    }

    #[test]
    fn a_read_that_was_not_cut_is_graded_as_before_whatever_the_trigger() {
        let mut over = busy();
        over.non_monotone = true;
        assert_eq!(
            grade_one(&over, &strict()),
            (Status::Over, Level::Error),
            "exact and over"
        );
        let mut within = quiet();
        within.non_monotone = true;
        assert_eq!(grade_one(&within, &strict()), (Status::Within, Level::Off));
    }

    #[test]
    fn a_cut_read_of_a_monotone_rule_stays_a_lower_bound() {
        let mut over = busy();
        over.lower_bound = vec![LowerBound::Truncated];
        assert_eq!(grade_one(&over, &strict()), (Status::Over, Level::Error));
        let mut within = quiet();
        within.lower_bound = vec![LowerBound::Truncated];
        assert_eq!(
            grade_one(&within, &strict()),
            (Status::Incomplete, strict().unmeasured)
        );
    }

    #[test]
    fn a_cut_read_of_a_non_monotone_rule_is_not_grandfathered() {
        let base = replayed(&[12; 14]);
        let head = cut_no_bound(busy(), LowerBound::Truncated);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Incomplete, strict().unmeasured)
        );
    }

    #[test]
    fn a_cut_base_of_a_non_monotone_rule_grandfathers_nothing() {
        let head = replayed(&[12; 14]);
        let base = cut_no_bound(replayed(&[12; 14]), LowerBound::Truncated);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_cut_base_of_a_non_monotone_rule_is_no_base_for_max_increase() {
        let head = replayed(&[6; 14]);
        let exact = replayed(&[2; 14]);
        assert_eq!(
            graded(&head, &increase_budget(), Some(&exact), &context()),
            (Status::Over, Level::Error),
            "an exact base: a rise of 4 is over"
        );
        let cut = cut_no_bound(replayed(&[2; 14]), LowerBound::Truncated);
        assert_eq!(
            graded(&head, &increase_budget(), Some(&cut), &context()),
            (Status::Within, Level::Off),
            "a cut base under such a trigger is no base"
        );
        let mut bound = replayed(&[2; 14]);
        bound.lower_bound = vec![LowerBound::Truncated];
        assert_eq!(
            graded(&head, &increase_budget(), Some(&bound), &context()),
            (Status::Over, Level::Error),
            "a lower bound still feeds max_increase"
        );
    }

    #[test]
    fn a_cut_read_of_a_non_monotone_rule_does_not_fill_an_exceptions_headroom() {
        let (budget, context) = excepting();
        let exact = busy();
        assert_eq!(
            graded(&exact, &budget, None, &context),
            (Status::Excepted, Level::Info),
            "an exact read of the same count is excepted"
        );
        let cut = cut_no_bound(busy(), LowerBound::Truncated);
        assert_eq!(
            graded(&cut, &budget, None, &context),
            (Status::Incomplete, budget.unmeasured)
        );
    }

    // --- levels ------------------------------------------------------------------------

    #[test]
    fn over_is_at_breach_and_an_estimate_at_estimated_breach() {
        let budget = ResolvedBudget {
            breach: Level::Error,
            estimated_breach: Level::Info,
            ..strict()
        };
        assert_eq!(grade_one(&busy(), &budget), (Status::Over, Level::Error));
        let estimate = counted(&[10; 14], 14, Fidelity::Estimated);
        assert_eq!(grade_one(&estimate, &budget), (Status::Over, Level::Info));
        let native = counted(&[10; 14], 14, Fidelity::Native);
        assert_eq!(grade_one(&native, &budget), (Status::Over, Level::Error));
    }

    #[test]
    fn over_under_breach_off_is_over_at_off() {
        let budget = ResolvedBudget {
            breach: Level::Off,
            unmeasured: Level::Off,
            estimated_breach: Level::Off,
            ..strict()
        };
        assert_eq!(grade_one(&busy(), &budget), (Status::Over, Level::Off));
    }

    #[test]
    fn would_deactivate_is_never_below_warning() {
        let mut measurement = quiet();
        measurement.would_deactivate = true;
        for (breach, expected) in [
            (Level::Off, Level::Warning),
            (Level::Info, Level::Warning),
            (Level::Warning, Level::Warning),
            (Level::Error, Level::Error),
        ] {
            let budget = ResolvedBudget {
                breach,
                estimated_breach: breach.min(Level::Warning),
                ..strict()
            };
            assert_eq!(
                grade_one(&measurement, &budget),
                (Status::WouldDeactivate, expected),
                "{breach}"
            );
        }
    }

    #[test]
    fn would_deactivate_of_an_estimate_reads_estimated_breach() {
        let mut measurement = counted(&[3; 14], 14, Fidelity::Estimated);
        measurement.would_deactivate = true;
        let budget = ResolvedBudget {
            breach: Level::Error,
            estimated_breach: Level::Error,
            ..strict()
        };
        assert_eq!(
            grade_one(&measurement, &budget),
            (Status::WouldDeactivate, Level::Error)
        );
        assert_eq!(
            grade_one(&measurement, &strict()),
            (Status::WouldDeactivate, Level::Warning),
            "breach is error but estimated_breach is warning"
        );
    }

    #[test]
    fn no_data_is_a_warning_or_the_breach_level_when_that_is_lower() {
        let mut measurement = counted(&[], 14, Fidelity::Replayed);
        measurement.source_events = Some(0);
        for (breach, expected) in [
            (Level::Off, Level::Off),
            (Level::Info, Level::Info),
            (Level::Warning, Level::Warning),
            (Level::Error, Level::Warning),
        ] {
            let budget = ResolvedBudget {
                breach,
                estimated_breach: breach.min(Level::Warning),
                ..strict()
            };
            assert_eq!(
                grade_one(&measurement, &budget),
                (Status::NoData, expected),
                "{breach}"
            );
        }
    }

    #[test]
    fn unreachable_and_incomplete_read_unmeasured() {
        let budget = ResolvedBudget {
            breach: Level::Error,
            unmeasured: Level::Info,
            ..strict()
        };
        let ctx = GateContext {
            unreachable: true,
            ..context()
        };
        assert_eq!(
            graded(&quiet(), &budget, None, &ctx),
            (Status::Unreachable, Level::Info)
        );
        let mut measurement = quiet();
        measurement.lower_bound = vec![LowerBound::Aborted];
        assert_eq!(
            grade_one(&measurement, &budget),
            (Status::Incomplete, Level::Info)
        );
    }

    #[test]
    fn unsupported_is_info_by_the_context_or_by_having_no_fidelity() {
        let ctx = GateContext {
            unsupported: true,
            ..context()
        };
        assert_eq!(
            graded(&quiet(), &strict(), None, &ctx),
            (Status::Unsupported, Level::Info)
        );
        let none = Measurement::empty(window(14));
        assert_eq!(
            grade_one(&none, &strict()),
            (Status::Unsupported, Level::Info)
        );
    }

    #[test]
    fn a_skip_carries_its_reason_and_nothing_else_does() {
        for reason in [
            SkipReason::Unchanged,
            SkipReason::Retired,
            SkipReason::NotCounted,
        ] {
            let ctx = GateContext {
                skip: Some(reason),
                ..context()
            };
            let graded = grade(&quiet(), &strict(), None, &ctx);
            assert_eq!(graded.status, Status::Skipped);
            assert_eq!(graded.reason, Some(reason));
        }
        assert_eq!(grade(&busy(), &strict(), None, &context()).reason, None);
    }

    // --- grandfathering ------------------------------------------------------------------

    #[test]
    fn a_head_equal_to_an_over_budget_base_is_grandfathered() {
        let base = replayed(&[12; 14]);
        let head = replayed(&[12; 14]);
        let graded = grade(&head, &strict(), Some(&base), &context());
        assert_eq!(
            (graded.status, graded.level),
            (Status::Grandfathered, Level::Warning)
        );
        assert_eq!(
            graded.breaches,
            vec![Breach::DailyMean],
            "it still names what it is over"
        );
    }

    #[test]
    fn a_head_one_alert_a_day_higher_than_the_base_is_over() {
        let base = replayed(&[12; 14]);
        let head = replayed(&[13; 14]);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_head_with_a_higher_peak_but_the_same_mean_is_over() {
        // Same total (168 over 14 days: mean 12); the head's peak is 13, the
        // base's 12.
        let base = replayed(&[12; 14]);
        let mut daily = [12; 14];
        daily[0] = 13;
        daily[1] = 11;
        let head = replayed(&daily);
        assert_eq!(head.daily_mean(), base.daily_mean());
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_head_with_a_higher_mean_but_the_same_peak_is_over() {
        let mut base_daily = [12; 14];
        base_daily[1] = 10;
        let base = replayed(&base_daily);
        let head = replayed(&[12; 14]);
        assert_eq!(head.peak().map(|p| p.alerts), base.peak().map(|p| p.alerts));
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_base_over_only_on_its_peak_grandfathers_a_head_over_only_on_its_mean() {
        // Base: mean 5, peak 30 (over on the peak). Head: mean 5, peak 30.
        let base = mean_five_peak(30);
        let head = mean_five_peak(30);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
        // Base over only on the mean.
        let base = replayed(&[6; 14]);
        let head = replayed(&[6; 14]);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
    }

    #[test]
    fn a_base_within_budget_grandfathers_nothing() {
        let base = at_the_limits();
        assert_eq!(
            graded(&busy(), &strict(), Some(&base), &context()),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_base_within_budget_does_not_grandfather_a_sampled_head_over_on_its_bound() {
        // The head's point estimate (3) is no worse than the base's (4), so
        // only "the base is over budget" keeps this from being grandfathered.
        let head = sampled(&[3; 14], 9.0, 3.0);
        let base = replayed(&[4; 14]);
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Warning)
        );
    }

    #[test]
    fn a_base_at_exactly_the_limits_is_not_over_budget() {
        let head = sampled(&[3; 14], 9.0, 3.0);
        let base = at_the_limits();
        assert_eq!(base.daily_mean(), 5.0);
        assert_eq!(base.peak().map(|peak| peak.alerts), Some(25));
        assert_eq!(
            graded(&head, &strict(), Some(&base), &context()),
            (Status::Over, Level::Warning)
        );
    }

    #[test]
    fn a_base_over_on_its_mean_only_grandfathers() {
        let base = replayed(&[6; 14]);
        assert_eq!(base.peak().map(|peak| peak.alerts), Some(6));
        assert_eq!(
            graded(&replayed(&[6; 14]), &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
    }

    #[test]
    fn a_base_over_on_its_peak_only_grandfathers() {
        let base = mean_five_peak(30);
        assert_eq!(base.daily_mean(), 5.0);
        assert_eq!(
            graded(&mean_five_peak(30), &strict(), Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
    }

    #[test]
    fn a_base_that_cannot_be_stood_on_grandfathers_nothing() {
        let head = replayed(&[12; 14]);
        let mut truncated = replayed(&[12; 14]);
        truncated.lower_bound = vec![LowerBound::Truncated];
        let short = counted(&[12, 12], 2, Fidelity::Replayed);
        let unreachable = Measurement::empty(window(14));
        for (name, base) in [
            ("a lower bound", truncated),
            ("two effective days", short),
            ("no fidelity (unreachable)", unreachable),
        ] {
            assert_eq!(
                graded(&head, &strict(), Some(&base), &context()),
                (Status::Over, Level::Error),
                "{name}"
            );
        }
        let three = counted(&[12, 12, 12], 3, Fidelity::Replayed);
        assert_eq!(
            graded(&head, &strict(), Some(&three), &context()),
            (Status::Grandfathered, Level::Warning),
            "three days is enough"
        );
    }

    #[test]
    fn no_base_is_nothing_to_grandfather() {
        assert_eq!(grade_one(&busy(), &strict()), (Status::Over, Level::Error));
    }

    #[test]
    fn grandfathered_is_never_above_warning_and_never_raised() {
        let base = replayed(&[12; 14]);
        for (breach, expected) in [
            (Level::Off, Level::Off),
            (Level::Info, Level::Info),
            (Level::Warning, Level::Warning),
            (Level::Error, Level::Warning),
        ] {
            let budget = ResolvedBudget {
                breach,
                estimated_breach: breach.min(Level::Warning),
                ..strict()
            };
            assert_eq!(
                graded(&busy(), &budget, Some(&base), &context()),
                (Status::Grandfathered, expected),
                "{breach}"
            );
        }
    }

    #[test]
    fn a_base_is_judged_against_the_heads_budget() {
        let base = replayed(&[12; 14]);
        let head = replayed(&[12; 14]);
        let lax = ResolvedBudget {
            daily_mean: 20.0,
            ..strict()
        };
        assert_eq!(
            graded(&head, &lax, Some(&base), &context()),
            (Status::Within, Level::Off)
        );
    }

    // --- max_increase ---------------------------------------------------------------------

    fn increase_budget() -> ResolvedBudget {
        ResolvedBudget {
            daily_mean: 60.0,
            daily_peak: 150,
            max_increase: Some(2.0),
            grandfather: false,
            ..strict()
        }
    }

    #[test]
    fn a_rise_of_exactly_max_increase_is_within_and_more_is_over() {
        let base = replayed(&[4; 14]);
        let at = replayed(&[6; 14]);
        assert_eq!(
            graded(&at, &increase_budget(), Some(&base), &context()),
            (Status::Within, Level::Off)
        );
        let mut daily = [6; 14];
        daily[0] = 20;
        daily[1] = 4;
        let more = replayed(&daily);
        assert!(more.daily_mean() - base.daily_mean() > 2.0);
        let graded = grade(&more, &increase_budget(), Some(&base), &context());
        assert_eq!((graded.status, graded.level), (Status::Over, Level::Error));
        assert_eq!(graded.breaches, vec![Breach::MaxIncrease]);
    }

    #[test]
    fn max_increase_is_not_checked_without_a_base() {
        assert_eq!(
            grade_one(&replayed(&[50; 14]), &increase_budget()),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn max_increase_is_not_checked_against_an_unreachable_base() {
        let unreachable = Measurement::empty(window(14));
        assert_eq!(
            graded(
                &replayed(&[50; 14]),
                &increase_budget(),
                Some(&unreachable),
                &context()
            ),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn a_budget_without_max_increase_ignores_the_rise() {
        let budget = ResolvedBudget {
            max_increase: None,
            ..increase_budget()
        };
        let base = replayed(&[1; 14]);
        assert_eq!(
            graded(&replayed(&[50; 14]), &budget, Some(&base), &context()),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn a_fall_is_never_an_increase() {
        let base = replayed(&[50; 14]);
        assert_eq!(
            graded(
                &replayed(&[1; 14]),
                &increase_budget(),
                Some(&base),
                &context()
            ),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn breaches_come_in_the_fixed_order_mean_peak_increase() {
        let mut daily = [10; 14];
        daily[0] = 30;
        let head = replayed(&daily);
        let base = replayed(&[1; 14]);
        let budget = ResolvedBudget {
            max_increase: Some(2.0),
            grandfather: false,
            ..strict()
        };
        let graded = grade(&head, &budget, Some(&base), &context());
        assert_eq!(
            graded.breaches,
            vec![Breach::DailyMean, Breach::DailyPeak, Breach::MaxIncrease]
        );
    }

    #[test]
    fn a_result_within_budget_names_no_breach() {
        assert!(
            grade(&quiet(), &strict(), None, &context())
                .breaches
                .is_empty()
        );
    }

    #[test]
    fn max_increase_still_applies_to_a_grandfathered_candidate() {
        // Over budget on a base that is over too; no worse (mean 12 vs 12) so
        // grandfathered; a base of 12 and a head of 12 rises by 0.
        let budget = ResolvedBudget {
            max_increase: Some(2.0),
            ..strict()
        };
        let base = replayed(&[12; 14]);
        assert_eq!(
            graded(&replayed(&[12; 14]), &budget, Some(&base), &context()),
            (Status::Grandfathered, Level::Warning)
        );
        // A head no worse than the base cannot rise past it, so max_increase
        // adds nothing here, but it is listed where the head rose and is over.
        let lower_base = replayed(&[6; 14]);
        let graded = grade(&replayed(&[9; 14]), &budget, Some(&lower_base), &context());
        assert_eq!(graded.status, Status::Over);
        assert_eq!(
            graded.breaches,
            vec![Breach::DailyMean, Breach::MaxIncrease]
        );
    }

    // --- exceptions -----------------------------------------------------------------------

    fn excepting() -> (ResolvedBudget, GateContext) {
        let budget = ResolvedBudget {
            daily_mean: 60.0,
            daily_peak: 150,
            without_exception: Some(Box::new(strict())),
            ..strict()
        };
        let ctx = GateContext {
            exception: Some(exception()),
            ..context()
        };
        (budget, ctx)
    }

    #[test]
    fn a_result_over_without_the_exception_and_within_with_it_is_excepted() {
        let (budget, ctx) = excepting();
        let graded = grade(&busy(), &budget, None, &ctx);
        assert_eq!(
            (graded.status, graded.level),
            (Status::Excepted, Level::Info)
        );
        assert_eq!(graded.exception, Some(exception()));
        assert_eq!(
            graded.breaches,
            vec![Breach::DailyMean],
            "what it would have breached without the exception"
        );
    }

    #[test]
    fn a_result_over_the_exceptions_budget_too_is_over() {
        let (budget, ctx) = excepting();
        let graded = grade(&replayed(&[70; 14]), &budget, None, &ctx);
        assert_eq!((graded.status, graded.level), (Status::Over, Level::Error));
        assert_eq!(graded.exception, None);
    }

    #[test]
    fn a_result_within_without_the_exception_is_within() {
        let (budget, ctx) = excepting();
        assert_eq!(
            graded(&quiet(), &budget, None, &ctx),
            (Status::Within, Level::Off)
        );
    }

    #[test]
    fn an_exception_that_sets_breach_off_excepts_an_over_result() {
        let (mut budget, ctx) = excepting();
        budget.daily_mean = 5.0;
        budget.daily_peak = 25;
        budget.breach = Level::Off;
        assert_eq!(
            graded(&busy(), &budget, None, &ctx),
            (Status::Excepted, Level::Info)
        );
    }

    #[test]
    fn an_exception_without_a_budget_to_compare_excepts_nothing() {
        let ctx = GateContext {
            exception: Some(exception()),
            ..context()
        };
        assert_eq!(
            graded(&busy(), &strict(), None, &ctx),
            (Status::Over, Level::Error)
        );
    }

    #[test]
    fn a_budget_that_is_relaxed_but_names_no_exception_excepts_nothing() {
        let (budget, _) = excepting();
        assert_eq!(
            graded(&busy(), &budget, None, &context()),
            (Status::Within, Level::Off)
        );
    }

    // --- notes ----------------------------------------------------------------------------

    #[test]
    fn the_gate_adds_the_notes_in_a_fixed_order() {
        let budget = ResolvedBudget {
            notes: vec![Note::ExceptionExpired],
            ..strict()
        };
        let ctx = GateContext {
            exception_pending: true,
            config_changed: true,
            exception: Some(exception()),
            ..context()
        };
        let graded = grade(&busy(), &budget, None, &ctx);
        assert_eq!(
            graded.notes,
            vec![
                Note::ExceptionExpired,
                Note::ExceptionPending,
                Note::ConfigChanged
            ]
        );
        assert_eq!(graded.exception, Some(exception()));
    }

    #[test]
    fn no_fact_no_note_and_no_exception_shown() {
        let graded = grade(&busy(), &strict(), None, &context());
        assert!(graded.notes.is_empty());
        assert_eq!(graded.exception, None);
    }

    #[test]
    fn only_the_gates_own_notes_are_taken_from_the_budget() {
        let budget = ResolvedBudget {
            notes: vec![Note::Clipped, Note::ExceptionPending],
            ..strict()
        };
        assert!(grade(&busy(), &budget, None, &context()).notes.is_empty());
    }

    #[test]
    fn each_note_stands_alone() {
        let pending = GateContext {
            exception_pending: true,
            ..context()
        };
        assert_eq!(
            grade(&busy(), &strict(), None, &pending).notes,
            vec![Note::ExceptionPending]
        );
        let changed = GateContext {
            config_changed: true,
            ..context()
        };
        assert_eq!(
            grade(&busy(), &strict(), None, &changed).notes,
            vec![Note::ConfigChanged]
        );
        let expired = ResolvedBudget {
            notes: vec![Note::ExceptionExpired],
            ..strict()
        };
        assert_eq!(
            grade(&busy(), &expired, None, &context()).notes,
            vec![Note::ExceptionExpired]
        );
    }

    #[test]
    fn a_pending_or_an_expired_exception_is_shown_on_its_own_and_none_otherwise() {
        let with = |pending: bool| GateContext {
            exception_pending: pending,
            exception: Some(exception()),
            ..context()
        };
        let expired = ResolvedBudget {
            notes: vec![Note::ExceptionExpired],
            ..strict()
        };
        let pending = grade(&busy(), &strict(), None, &with(true));
        assert_eq!(pending.status, Status::Over);
        assert_eq!(pending.exception, Some(exception()));
        let lapsed = grade(&busy(), &expired, None, &with(false));
        assert_eq!(lapsed.status, Status::Over);
        assert_eq!(lapsed.exception, Some(exception()));
        // neither, and not excepted: the exception is not this result's
        let neither = grade(&busy(), &strict(), None, &with(false));
        assert_eq!(neither.status, Status::Over);
        assert_eq!(neither.exception, None);
    }

    // --- the bundled budget ----------------------------------------------------------------

    /// One measurement and context of each status, graded under the bundled
    /// budget: none reaches `error` (the first release fails nothing).
    #[test]
    fn under_the_bundled_budget_no_status_reaches_error() {
        let bundled = ResolvedBudget::bundled();
        let mut truncated = quiet();
        truncated.lower_bound = vec![LowerBound::Truncated];
        let mut deactivated = quiet();
        deactivated.would_deactivate = true;
        let mut no_data = counted(&[], 14, Fidelity::Replayed);
        no_data.source_events = Some(0);
        let estimate = counted(&[10; 14], 14, Fidelity::Estimated);
        let over_base = replayed(&[12; 14]);
        let excepting = ResolvedBudget {
            daily_mean: 60.0,
            without_exception: Some(Box::new(ResolvedBudget::bundled())),
            ..ResolvedBudget::bundled()
        };
        let with_exception = GateContext {
            exception: Some(exception()),
            ..context()
        };
        let skip = GateContext {
            skip: Some(SkipReason::Retired),
            ..context()
        };
        let unreachable = GateContext {
            unreachable: true,
            ..context()
        };
        let unsupported = GateContext {
            unsupported: true,
            ..context()
        };
        let cases: Vec<Graded> = vec![
            grade(&quiet(), &bundled, None, &skip),
            grade(&quiet(), &bundled, None, &unreachable),
            grade(&quiet(), &bundled, None, &unsupported),
            grade(&deactivated, &bundled, None, &context()),
            grade(&busy(), &excepting, None, &with_exception),
            grade(&busy(), &bundled, Some(&over_base), &context()),
            grade(&busy(), &bundled, None, &context()),
            grade(&estimate, &bundled, None, &context()),
            grade(&truncated, &bundled, None, &context()),
            grade(&no_data, &bundled, None, &context()),
            grade(&quiet(), &bundled, None, &context()),
        ];
        let seen: BTreeSet<Status> = cases.iter().map(|graded| graded.status).collect();
        assert_eq!(
            seen,
            Status::ALL.iter().copied().collect::<BTreeSet<_>>(),
            "one case per status"
        );
        let highest = cases.iter().map(|graded| graded.level).max();
        assert_eq!(highest, Some(Level::Warning));
        let pairs: Vec<(Status, Level)> = cases
            .iter()
            .map(|graded| (graded.status, graded.level))
            .collect();
        assert_eq!(exit_code(&pairs), 0);
    }

    // --- the exit code -------------------------------------------------------------------------

    #[test]
    fn no_result_at_error_is_exit_zero() {
        assert_eq!(exit_code(&[]), 0);
        assert_eq!(
            exit_code(&[
                (Status::Within, Level::Off),
                (Status::Over, Level::Warning),
                (Status::Excepted, Level::Info),
            ]),
            0
        );
    }

    #[test]
    fn one_result_at_error_is_exit_one_wherever_it_is() {
        assert_eq!(exit_code(&[(Status::Over, Level::Error)]), 1);
        assert_eq!(
            exit_code(&[
                (Status::Within, Level::Off),
                (Status::Incomplete, Level::Error)
            ]),
            1
        );
        assert_eq!(
            exit_code(&[
                (Status::Unreachable, Level::Error),
                (Status::Within, Level::Off)
            ]),
            1
        );
    }

    #[test]
    fn the_level_decides_not_the_status() {
        for status in Status::ALL {
            assert_eq!(exit_code(&[(*status, Level::Error)]), 1, "{status}");
            assert_eq!(exit_code(&[(*status, Level::Warning)]), 0, "{status}");
        }
    }

    #[test]
    fn the_default_context_carries_no_fact_about_the_change() {
        let context = GateContext::default();
        assert_eq!(context.skip, None);
        assert!(!context.unreachable);
        assert!(!context.unsupported);
        assert!(!context.exception_pending);
        assert!(!context.config_changed);
        assert_eq!(context.exception, None);
    }

    // --- the specifications repository's fixtures ------------------------------------------------

    #[expect(clippy::cast_precision_loss, reason = "fixture numbers are tiny")]
    fn number(value: &toml::Value) -> f64 {
        match value {
            toml::Value::Integer(n) => *n as f64,
            toml::Value::Float(n) => *n,
            other => panic!("{other} is not a number"),
        }
    }

    fn level_of(table: &toml::Table, key: &str) -> Level {
        let name = table[key].as_str().unwrap();
        Level::parse(name).unwrap_or_else(|| panic!("{name} is not a level"))
    }

    /// A resolved budget from a fixture's `[budgets.*]` table.
    fn budget_of(table: &toml::Table) -> ResolvedBudget {
        let mut budget = ResolvedBudget::bundled();
        budget.daily_mean = number(&table["daily_mean"]);
        budget.daily_peak = u64::try_from(table["daily_peak"].as_integer().unwrap()).unwrap();
        budget.max_increase = table.get("max_increase").map(number);
        budget.breach = level_of(table, "breach");
        budget.unmeasured = level_of(table, "unmeasured");
        budget.estimated_breach = level_of(table, "estimated_breach");
        budget.grandfather = table["grandfather"].as_bool().unwrap();
        budget
    }

    /// Counts a day with this mean and this peak over the fewest days that
    /// can hold them, so the measurement's own mean is exactly the fixture's.
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "a rounded, small, non-negative fixture total"
    )]
    fn shaped(mean: f64, peak: u32) -> Vec<u32> {
        if mean == 0.0 && peak == 0 {
            return Vec::new();
        }
        for days in 1..=40_u32 {
            let total = mean * f64::from(days);
            let rounded = total.round();
            if (total - rounded).abs() > 1e-9 {
                continue;
            }
            let total = rounded as u64;
            if total < u64::from(peak) || total > u64::from(peak) * u64::from(days) {
                continue;
            }
            let mut daily = vec![peak];
            let mut left = total - u64::from(peak);
            for _ in 1..days {
                let day = left.min(u64::from(peak));
                daily.push(u32::try_from(day).unwrap());
                left -= day;
            }
            assert_eq!(left, 0);
            return daily;
        }
        panic!("no counts have mean {mean} and peak {peak}");
    }

    fn measurement_of(figures: &toml::Table) -> Measurement {
        let mean = figures.get("daily_mean").map_or(0.0, number);
        let peak = figures
            .get("daily_peak")
            .map_or(0, |peak| u32::try_from(peak.as_integer().unwrap()).unwrap());
        let days = figures.get("effective_days").map_or(14, |days| {
            u32::try_from(days.as_integer().unwrap()).unwrap()
        });
        let daily = shaped(mean, peak);
        let mut measurement = counted(&daily, days, Fidelity::Replayed);
        let fidelity = figures
            .get("fidelity")
            .map(|name| match name.as_str().unwrap() {
                "native" => Fidelity::Native,
                "replayed" => Fidelity::Replayed,
                "estimated" => Fidelity::Estimated,
                other => panic!("fidelity {other}"),
            });
        measurement.fidelity = fidelity;
        // A fixture with no `source_events` has plenty.
        measurement.source_events = Some(
            figures
                .get("source_events")
                .map_or(1000, |n| u64::try_from(n.as_integer().unwrap()).unwrap()),
        );
        if let Some(bounds) = figures.get("lower_bound") {
            measurement.lower_bound = bounds
                .as_array()
                .unwrap()
                .iter()
                .map(|name| LowerBound::parse(name.as_str().unwrap()).unwrap())
                .collect();
        }
        measurement.would_deactivate = figures
            .get("would_deactivate")
            .is_some_and(|flag| flag.as_bool().unwrap());
        assert_eq!(measurement.daily_mean(), mean, "the shaped mean");
        assert_eq!(
            measurement.peak().map_or(0, |peak| peak.alerts),
            peak,
            "the shaped peak"
        );
        measurement
    }

    fn run_case(case: &toml::Table, budgets: &toml::Table) -> (Status, Level) {
        let result = case["result"].as_table().unwrap();
        let mut budget = budget_of(
            budgets[case["budget"].as_str().unwrap()]
                .as_table()
                .unwrap(),
        );
        if let Some(without) = case.get("budget_without_exception") {
            let without = budget_of(budgets[without.as_str().unwrap()].as_table().unwrap());
            budget.without_exception = Some(Box::new(without));
        }
        let mut ctx = context();
        ctx.skip = result
            .get("reason")
            .map(|reason| SkipReason::parse(reason.as_str().unwrap()).unwrap());
        ctx.unreachable = result
            .get("unreachable")
            .is_some_and(|f| f.as_bool().unwrap());
        ctx.unsupported = result
            .get("unsupported")
            .is_some_and(|f| f.as_bool().unwrap());
        ctx.exception = result.get("exception").map(|_| exception());
        let measurement = measurement_of(result);
        let base = result.get("base").map(|base| {
            let base = base.as_table().unwrap();
            let mut figures = base.clone();
            figures.insert("fidelity".into(), "replayed".into());
            let mut base_measurement = measurement_of(&figures);
            if base
                .get("unreachable")
                .is_some_and(|f| f.as_bool().unwrap())
            {
                base_measurement.fidelity = None;
            }
            base_measurement
        });
        let graded = grade(&measurement, &budget, base.as_ref(), &ctx);
        (graded.status, graded.level)
    }

    /// Every case of every file of `fixtures/backtest/status/`, copied verbatim
    /// from opentidehq/specifications.
    #[test]
    fn every_status_fixture_case_of_the_specification_holds() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/backtest/status");
        let mut files = 0;
        let mut cases = 0;
        let mut seen = BTreeSet::new();
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().and_then(|e| e.to_str()) != Some("toml") {
                continue;
            }
            files += 1;
            let text = std::fs::read_to_string(&path).unwrap();
            let file: toml::Table = text.parse().unwrap();
            let budgets = file["budgets"].as_table().unwrap();
            for case in file["case"].as_array().unwrap() {
                let case = case.as_table().unwrap();
                let name = case["name"].as_str().unwrap();
                let expect = case["expect"].as_table().unwrap();
                let status = Status::parse(expect["status"].as_str().unwrap()).unwrap();
                let level = level_of(expect, "level");
                assert_eq!(
                    run_case(case, budgets),
                    (status, level),
                    "{}: {name}",
                    path.file_name().unwrap().to_string_lossy()
                );
                seen.insert(status);
                cases += 1;
            }
        }
        assert_eq!(files, 5, "the five files of the specification");
        assert!(cases >= 50, "{cases} cases");
        assert_eq!(seen, Status::ALL.iter().copied().collect::<BTreeSet<_>>());
    }
}
