//! The anchors `--phases N` replays an aggregating rule at.

use std::time::Duration;

/// `phases` evenly spaced anchors in `[0, every)`: `k * every / phases`, so the
/// runs of phase `k` are those of phase 0 shifted by that much. At least one
/// (the epoch's); `phases` of 0 counts as 1.
pub(super) fn anchors(every: Duration, phases: u32) -> Vec<Duration> {
    let phases = u128::from(phases.max(1));
    let every = every.as_nanos();
    (0..phases)
        .map(|k| {
            let nanos = every * k / phases;
            let seconds = u64::try_from(nanos / 1_000_000_000).unwrap_or(u64::MAX);
            let sub = u32::try_from(nanos % 1_000_000_000).unwrap_or(0);
            Duration::new(seconds, sub)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_phase_is_the_epochs_anchor() {
        assert_eq!(anchors(Duration::from_hours(1), 1), [Duration::ZERO]);
        assert_eq!(anchors(Duration::from_hours(1), 0), [Duration::ZERO]);
    }

    #[test]
    fn n_phases_are_evenly_spaced_across_one_period() {
        assert_eq!(
            anchors(Duration::from_hours(1), 4),
            [
                Duration::ZERO,
                Duration::from_mins(15),
                Duration::from_mins(30),
                Duration::from_mins(45),
            ]
        );
        assert_eq!(
            anchors(Duration::from_hours(6), 3),
            [
                Duration::ZERO,
                Duration::from_hours(2),
                Duration::from_hours(4)
            ]
        );
    }

    #[test]
    fn an_uneven_split_keeps_the_fraction() {
        assert_eq!(
            anchors(Duration::from_secs(10), 3),
            [
                Duration::ZERO,
                Duration::new(3, 333_333_333),
                Duration::new(6, 666_666_666),
            ]
        );
    }
}
