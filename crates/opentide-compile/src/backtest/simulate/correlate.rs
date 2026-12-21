//! Correlation of sub-queries: sequences, matches within a window, per entity
//! (`specs/backtest.md`, Platforms: Exabeam `sequences[]` and
//! `correlation.within`, SentinelOne correlation, Datadog `sequence`).
//!
//! The rows are the matches of the rule's sub-queries, each with its
//! [`label`](Observation::label), its entity (the model's `group_by` values)
//! and its time. A correlation raises when, for one entity, the matches that
//! fall within `within` of one another satisfy it; the row that completes it is
//! the row that goes on to the walk, where the unit, suppression (SentinelOne's
//! `condition.cool_off`, Exabeam's `suppression`) and the cap apply as to any
//! other.

use std::collections::{BTreeMap, VecDeque};
#[cfg(test)]
use std::time::Duration;

#[cfg(test)]
use jiff::Timestamp;
use vstd::prelude::*;

use super::SimError;
use super::unit::{positions, values};
use crate::backtest::alert_model::{AlertModel, Correlation};
use crate::backtest::observation::Observation;
use crate::backtest::window::MAX_NANOS;
#[cfg(verus_keep_ghost)]
use crate::backtest::window::MIN_NANOS;

/// The observations that complete `model`'s correlation, in order of time: the
/// row that completes a sequence for an entity, not the rows that led to it.
/// A model with no correlation returns `observations` as they are.
///
/// **What completes it.** Per entity, the matches within `within` of the row
/// that arrives (`row.at - match.at < within`: a match exactly `within` before
/// is out, as a suppression window ends exactly at its end):
///
/// - *unordered*: every sub-query of `labels` has at least `matches_required`
///   matches (SentinelOne `match_in_order = false`). A label named twice is
///   one sub-query;
/// - *ordered*: `matches_required` matches of the first label, then as many of
///   the second after them, and so on to the last, with any other match
///   between them (`match_in_order = true`, Exabeam's ordered sequences,
///   Datadog's `sequence`). The completion is a greedy scan of the matches in
///   view, which finds a sequence whenever one exists. Matches at one instant
///   keep the input's order.
///
/// **Cost.** Each entity keeps a count per sub-query, updated as matches enter
/// and leave the window, so an unordered push is a check of those counts. An
/// ordered push scans the matches in view only when the new match is of the
/// last label and every label has its count (a completion has to end at the
/// new match, and cannot without them).
///
/// A completion consumes the entity's matches: the next one needs fresh
/// matches, so alerts are disjoint completions, never one match counted into
/// two. Repeats of one entity within a window are the platform's cool-off and
/// suppression to limit, in the walk.
///
/// **Which rows.** Only the rows whose label is one of `labels` take part. A
/// row with no label is the one sub-query's when there is exactly one (a rule
/// with a single sequence needs no labelling), and is ignored when there are
/// several. A model whose `labels` is empty has no sub-query to correlate: its
/// rows come back as they are. `matches_required` of 0 is 1. The entity is the
/// values of `group_by`; with none, the whole rule is one entity.
///
/// **Datadog `sequence`.** A step's `window` is what its own condition is
/// tested over: the backtester's, when it makes the step's matches (the rows
/// carry the step's name as `label`). The one `within` here is the longest a
/// whole sequence can take, the sum of the `within` of every step but the
/// first (each is how soon after the step before it must match), and
/// `ordered` is true. That over-approximates a sequence whose steps all match
/// late (each gap is inside its own `within` only when the sum is), so it can
/// only count more: Datadog is `estimated`. The extractor (04c, 11i) states it
/// the same way.
///
/// The input is read in order of time, ties in the input's order; entities
/// are independent and kept in a `BTreeMap`, so no hash order reaches the
/// output. The ends of a window and a `within` that overflows the clock
/// (never expires) are **(unverified)** against the vendors, which document the
/// window and not the instant it ends at.
///
/// It cannot fail today; the `Result` is the stub's signature.
pub fn correlate(
    model: &AlertModel,
    observations: &[Observation],
) -> Result<Vec<Observation>, SimError> {
    let Some(correlation) = &model.correlation else {
        return Ok(observations.to_vec());
    };
    if correlation.labels.is_empty() {
        return Ok(observations.to_vec());
    }
    let entity_at = positions(&model.columns(), &model.group_by);
    let sub_queries = SubQueries::of(correlation);
    let mut taking: Vec<(&Observation, usize)> = observations
        .iter()
        .filter_map(|row| sub_queries.of_row(row).map(|slot| (row, slot)))
        .collect();
    taking.sort_by_key(|(row, _)| row.at);

    let required = usize::try_from(correlation.matches_required.max(1)).unwrap_or(usize::MAX);
    let mut entities: BTreeMap<Vec<String>, Entity> = BTreeMap::new();
    let mut completed = Vec::new();
    for (row, slot) in taking {
        let entity = entities
            .entry(values(row, &entity_at))
            .or_insert_with(|| Entity::new(sub_queries.count()));
        let at = row.at.as_nanosecond();
        entity.expire(at, correlation.within.as_nanos());
        entity.push(at, slot);
        if entity.satisfied(correlation, &sub_queries, required, slot) {
            completed.push(row.clone());
            entity.clear();
        }
    }
    Ok(completed)
}

/// The sub-queries of a correlation: each distinct label has a slot, the
/// index of its first place in `labels`.
struct SubQueries<'a> {
    labels: &'a [String],
    /// Per place in `labels`, the slot of its label.
    slot_of_place: Vec<usize>,
    /// The slots, each once.
    distinct: Vec<usize>,
}

impl<'a> SubQueries<'a> {
    fn of(correlation: &'a Correlation) -> Self {
        let labels = correlation.labels.as_slice();
        let slot_of_place: Vec<usize> = labels
            .iter()
            .map(|label| labels.iter().position(|named| named == label).unwrap_or(0))
            .collect();
        let distinct = slot_of_place
            .iter()
            .enumerate()
            .filter(|(place, slot)| place == *slot)
            .map(|(place, _)| place)
            .collect();
        Self {
            labels,
            slot_of_place,
            distinct,
        }
    }

    /// How many places `labels` has: the length of `counts`.
    fn count(&self) -> usize {
        self.labels.len()
    }

    /// The sub-query `row` is a match of: its label when the correlation names
    /// it; the one place for an unlabelled row of a one-label correlation;
    /// else none.
    fn of_row(&self, row: &Observation) -> Option<usize> {
        match row.label.as_deref() {
            Some(label) => self.labels.iter().position(|named| named == label),
            None if self.labels.len() == 1 => Some(0),
            None => None,
        }
        .map(|place| self.slot_of_place[place])
    }
}

/// Whether the match at `old` has left the window (`left_window`).
#[expect(
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "Verus reasons about `as`; each cast is proved to keep its value"
)]
#[verus_spec(b =>
    requires
        MIN_NANOS <= old <= MAX_NANOS,
        MIN_NANOS <= now <= MAX_NANOS,
    ensures
        b == left_window(old as int, now as int, within as int),
)]
fn has_left(old: i128, now: i128, within: u128) -> bool {
    if within > (MAX_NANOS - old) as u128 {
        false
    } else {
        now >= old + within as i128
    }
}

/// What one entity has matched that is still in view.
#[verus_verify]
struct Entity {
    /// The matches in view, oldest first, each as its time in nanoseconds
    /// since the epoch and its slot.
    recent: VecDeque<(i128, usize)>,
    /// How many of them each slot has.
    counts: Vec<usize>,
}

#[verus_verify]
impl Entity {
    #[verus_spec(entity => ensures entity.well_formed(), entity.counts@.len() == places)]
    fn new(places: usize) -> Self {
        let entity = Self {
            recent: VecDeque::new(),
            counts: vec![0; places],
        };
        proof! {
            assert(entity.recent@ =~= Seq::<(i128, usize)>::empty());
        }
        entity
    }

    /// Drops the matches that are `within` or more before `now`. A window that
    /// overflows the clock never ends. Proved: what is left is a suffix of
    /// what was in view, and none of it has left the window (the matches are
    /// in order of time); the counts follow, none underflowing.
    #[expect(clippy::len_zero, reason = "vstd specifies `len`, not `is_empty`")]
    #[verus_spec(
        requires
            old(self).well_formed(),
            MIN_NANOS <= now <= MAX_NANOS,
        ensures
            final(self).well_formed(),
            final(self).counts@.len() == old(self).counts@.len(),
            forall|k: int|
                0 <= k < final(self).recent@.len() ==> !left_window(
                    (#[trigger] final(self).recent@[k]).0 as int,
                    now as int,
                    within as int,
                ),
            exists|n: int|
                0 <= n <= old(self).recent@.len() && final(self).recent@ =~= old(
                    self,
                ).recent@.skip(n) && forall|k: int|
                    0 <= k < n ==> left_window(
                        (#[trigger] old(self).recent@[k]).0 as int,
                        now as int,
                        within as int,
                    ),
    )]
    fn expire(&mut self, now: i128, within: u128) {
        proof_decl! { let ghost orig = self.recent@; }
        proof_decl! { let ghost mut dropped = 0int; }
        let mut stopped = false;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                consistent(self.recent@, self.counts@),
                0 <= dropped <= orig.len(),
                self.recent@ =~= orig.skip(dropped),
                forall|k: int|
                    0 <= k < dropped ==> left_window(
                        (#[trigger] orig[k]).0 as int,
                        now as int,
                        within as int,
                    ),
                MIN_NANOS <= now <= MAX_NANOS,
                self.counts@.len() == old(self).counts@.len(),
                stopped ==> self.recent@.len() > 0 && !left_window(
                    self.recent@[0].0 as int,
                    now as int,
                    within as int,
                ),
            decreases self.recent@.len() + if stopped { 0int } else { 1int },
        ))]
        while !stopped && self.recent.len() > 0 {
            let (old, slot) = self.recent[0];
            if has_left(old, now, within) {
                proof! {
                    assert(self.recent@[0] == orig[dropped]);
                    lemma_slot_count_without_first(self.recent@, slot as int);
                    lemma_slot_count_at_most_len(self.recent@.skip(1), slot as int);
                    assert(self.recent@[0].1 == slot);
                    assert(self.counts@[slot as int] == slot_count(self.recent@, slot as int));
                }
                proof_decl! { let ghost before = self.recent@; }
                self.recent.pop_front();
                let count = self.counts[slot];
                self.counts.set(slot, count - 1);
                proof! {
                    let ghost gone = dropped;
                    dropped = dropped + 1;
                    assert(self.recent@ =~= orig.skip(dropped));
                    assert(left_window(orig[gone].0 as int, now as int, within as int));
                    assert forall|s: int| 0 <= s < self.counts@.len() implies #[trigger] self.counts@[s]
                        == slot_count(self.recent@, s) by {
                        lemma_slot_count_without_first(before, s);
                    }
                    assert forall|k: int| 0 <= k < self.recent@.len() implies (
                    #[trigger] self.recent@[k]).1 < self.counts@.len() && MIN_NANOS <= self.recent@[k].0
                        <= MAX_NANOS by {
                        assert(self.recent@[k] == before[k + 1]);
                    }
                    assert(in_order(self.recent@)) by {
                        assert forall|a: int, b: int| 0 <= a < b < self.recent@.len() implies (
                        #[trigger] self.recent@[a]).0 <= (#[trigger] self.recent@[b]).0 by {
                            assert(self.recent@[a] == before[a + 1]);
                            assert(self.recent@[b] == before[b + 1]);
                        }
                    }
                };
            } else {
                proof! {
                    assert(self.recent@[0].0 == old);
                };
                stopped = true;
            }
        }
        proof! {
            // Out of the loop either nothing is left, or the first match
            // has not left the window, and the rest are no earlier.
            assert forall|k: int| 0 <= k < self.recent@.len() implies !left_window(
                (#[trigger] self.recent@[k]).0 as int,
                now as int,
                within as int,
            ) by {
                if k > 0 {
                    assert(self.recent@[0].0 <= self.recent@[k].0);
                }
            }
            assert(0 <= dropped <= orig.len());
        };
    }

    /// Adds a match at `at` of `slot`, no earlier than those in view. Proved:
    /// the slot's count is one more, no other changes, and none overflows.
    #[verus_spec(
        requires
            old(self).well_formed(),
            slot < old(self).counts@.len(),
            MIN_NANOS <= at <= MAX_NANOS,
            old(self).recent@.len() == 0 || old(self).recent@.last().0 <= at,
        ensures
            final(self).well_formed(),
            final(self).recent@ =~= old(self).recent@.push((at, slot)),
            final(self).counts@.len() == old(self).counts@.len(),
            final(self).counts@[slot as int] == old(self).counts@[slot as int] + 1,
            forall|s: int|
                0 <= s < old(self).counts@.len() && s != slot as int ==> final(self).counts@[s]
                    == old(self).counts@[s],
    )]
    fn push(&mut self, at: i128, slot: usize) {
        proof! {
            lemma_slot_count_at_most_len(self.recent@, slot as int);
        }
        proof_decl! { let ghost before = self.recent@; }
        self.recent.push_back((at, slot));
        let _in_view = self.recent.len();
        let count = self.counts[slot];
        proof! {
            // A count never passes the matches in view, which fit a `usize`.
            assert(count as int == slot_count(before, slot as int));
            assert(count < _in_view);
        }
        self.counts.set(slot, count + 1);
        proof! {
            assert(self.recent@.drop_last() =~= before);
            assert forall|s: int| 0 <= s < self.counts@.len() implies #[trigger] self.counts@[s]
                == slot_count(self.recent@, s) by {}
            assert forall|k: int| 0 <= k < self.recent@.len() implies (
            #[trigger] self.recent@[k]).1 < self.counts@.len() && MIN_NANOS <= self.recent@[k].0
                <= MAX_NANOS by {
                if k < before.len() {
                    assert(self.recent@[k] == before[k]);
                }
            }
            assert(in_order(self.recent@)) by {
                assert forall|a: int, b: int| 0 <= a < b < self.recent@.len() implies (
                #[trigger] self.recent@[a]).0 <= (#[trigger] self.recent@[b]).0 by {
                    if b < before.len() {
                        assert(self.recent@[a] == before[a]);
                        assert(self.recent@[b] == before[b]);
                    } else {
                        assert(self.recent@[b] == (at, slot));
                        if a < before.len() {
                            assert(self.recent@[a] == before[a]);
                            assert(before[a].0 <= before.last().0);
                        }
                    }
                }
            }
        };
    }

    /// Forgets every match.
    #[verus_spec(
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).recent@.len() == 0,
            final(self).counts@.len() == old(self).counts@.len(),
            forall|s: int| 0 <= s < final(self).counts@.len() ==> final(self).counts@[s] == 0,
    )]
    fn clear(&mut self) {
        self.recent.clear();
        let mut slot = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.recent@ =~= Seq::<(i128, usize)>::empty(),
                slot <= self.counts@.len(),
                self.counts@.len() == old(self).counts@.len(),
                forall|s: int| 0 <= s < slot ==> #[trigger] self.counts@[s] == 0,
            decreases self.counts@.len() - slot,
        ))]
        while slot < self.counts.len() {
            self.counts.set(slot, 0);
            slot += 1;
        }
        proof! {
            assert forall|s: int| 0 <= s < self.counts@.len() implies #[trigger] self.counts@[s]
                == slot_count(self.recent@, s) by {}
        };
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// How many of the matches in view (`recent`: each a time in nanoseconds and
/// a slot) are of `slot`.
spec fn slot_count(recent: Seq<(i128, usize)>, slot: int) -> nat
    decreases recent.len(),
{
    if recent.len() == 0 {
        0
    } else {
        slot_count(recent.drop_last(), slot) + if recent.last().1 as int == slot {
            1nat
        } else {
            0nat
        }
    }
}

/// The matches in view are in order of time.
spec fn in_order(recent: Seq<(i128, usize)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < recent.len() ==> (#[trigger] recent[a]).0 <= (#[trigger] recent[b]).0
}

/// What an entity holds at rest: every match is of a slot below the number of
/// places and at an instant `jiff` holds, they are in order of time, and each
/// slot's count is the number of matches in view of it.
spec fn consistent(recent: Seq<(i128, usize)>, counts: Seq<usize>) -> bool {
    &&& forall|k: int|
        0 <= k < recent.len() ==> (#[trigger] recent[k]).1 < counts.len() && MIN_NANOS
            <= recent[k].0 <= MAX_NANOS
    &&& in_order(recent)
    &&& forall|s: int| 0 <= s < counts.len() ==> #[trigger] counts[s] == slot_count(recent, s)
}

/// Whether the match at `old` has left a window of `within` nanoseconds when
/// a match arrives at `now`: it is `within` or more before it. A window that
/// overflows the clock never ends.
spec fn left_window(old: int, now: int, within: int) -> bool {
    old + within <= MAX_NANOS as int && now >= old + within
}

proof fn lemma_slot_count_at_most_len(recent: Seq<(i128, usize)>, slot: int)
    ensures
        slot_count(recent, slot) <= recent.len(),
    decreases recent.len(),
{
    if recent.len() > 0 {
        lemma_slot_count_at_most_len(recent.drop_last(), slot);
    }
}

/// The count of a sequence is that of what follows its first match, plus one
/// when the first is of the slot.
proof fn lemma_slot_count_without_first(recent: Seq<(i128, usize)>, slot: int)
    requires
        recent.len() > 0,
    ensures
        slot_count(recent, slot) == slot_count(recent.skip(1), slot) + if recent[0].1 as int
            == slot {
            1nat
        } else {
            0nat
        },
    decreases recent.len(),
{
    if recent.len() > 1 {
        lemma_slot_count_without_first(recent.drop_last(), slot);
        assert(recent.skip(1).drop_last() =~= recent.drop_last().skip(1));
        assert(recent.drop_last()[0] == recent[0]);
        assert(recent.skip(1).last() == recent.last());
    } else {
        assert(recent.skip(1) =~= Seq::<(i128, usize)>::empty());
        assert(recent.drop_last() =~= Seq::<(i128, usize)>::empty());
    }
}

impl Entity {
    /// What every method keeps and expects (a contract on each, not a type
    /// invariant: `VecDeque`'s own `pop_front` may unwind).
    spec fn well_formed(&self) -> bool {
        consistent(self.recent@, self.counts@)
    }
}

} // verus!

impl Entity {
    /// Whether the matches in view satisfy the correlation, the new one being
    /// of `slot`.
    fn satisfied(
        &self,
        correlation: &Correlation,
        sub_queries: &SubQueries<'_>,
        required: usize,
        slot: usize,
    ) -> bool {
        let every_label_has_its_count = sub_queries
            .distinct
            .iter()
            .all(|wanted| self.counts[*wanted] >= required);
        if !every_label_has_its_count {
            return false;
        }
        if !correlation.ordered {
            return true;
        }
        // A completion ends at the new match, so at the last label.
        let last = sub_queries.slot_of_place[sub_queries.labels.len() - 1];
        if slot != last {
            return false;
        }
        // The earliest completion: each label in turn takes the first
        // `required` of its matches after the previous label's.
        let mut stage = 0;
        let mut found = 0;
        for (_, matched) in &self.recent {
            if sub_queries.slot_of_place.get(stage) == Some(matched) {
                found += 1;
                if found == required {
                    stage += 1;
                    found = 0;
                }
            }
        }
        stage == sub_queries.labels.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const T0: &str = "2026-12-01T00:00:00Z";
    const MIN: u64 = 60;

    fn at(seconds: u64) -> Timestamp {
        T0.parse::<Timestamp>().unwrap() + Duration::from_secs(seconds)
    }

    fn model(labels: &[&str], within: Duration, required: u32, ordered: bool) -> AlertModel {
        AlertModel {
            group_by: vec!["host".into()],
            correlation: Some(Correlation {
                labels: labels.iter().map(|label| (*label).to_owned()).collect(),
                within,
                matches_required: required,
                ordered,
            }),
            ..AlertModel::default()
        }
    }

    fn ten_minutes(labels: &[&str], required: u32, ordered: bool) -> AlertModel {
        model(labels, Duration::from_mins(10), required, ordered)
    }

    /// A match of sub-query `label` by `host` `seconds` after `T0`.
    fn row(label: &str, host: &str, seconds: u64) -> Observation {
        Observation::new(at(seconds))
            .with_group([host])
            .with_label(label)
    }

    /// The (label, host, seconds) of the rows that complete the correlation.
    fn completed(model: &AlertModel, rows: &[Observation]) -> Vec<(String, String, u64)> {
        correlate(model, rows)
            .unwrap()
            .into_iter()
            .map(|row| {
                (
                    row.label.unwrap_or_default(),
                    row.group[0].clone(),
                    u64::try_from(row.at.as_second() - at(0).as_second()).unwrap(),
                )
            })
            .collect()
    }

    fn seconds(done: &[(String, String, u64)]) -> Vec<u64> {
        done.iter().map(|(_, _, s)| *s).collect()
    }

    #[test]
    fn a_model_with_no_correlation_returns_its_rows_as_they_are() {
        let rows = [row("a", "h", 50), row("b", "h", 10), row("zz", "h", 30)];
        assert_eq!(correlate(&AlertModel::default(), &rows), Ok(rows.to_vec()));
    }

    #[test]
    fn a_correlation_naming_no_sub_query_returns_its_rows_as_they_are() {
        let rows = [row("a", "h", 50), row("b", "h", 10)];
        let empty = model(&[], Duration::from_mins(10), 1, false);
        assert_eq!(correlate(&empty, &rows), Ok(rows.to_vec()));
    }

    #[test]
    fn no_rows_complete_nothing() {
        assert_eq!(correlate(&ten_minutes(&["a"], 1, false), &[]), Ok(vec![]));
    }

    #[test]
    fn one_sub_query_needing_one_match_passes_each_of_its_matches() {
        let rows = [row("a", "h", 0), row("a", "h", 1), row("a", "h", 2)];
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a"], 1, false), &rows)),
            [0, 1, 2]
        );
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a"], 1, true), &rows)),
            [0, 1, 2]
        );
    }

    #[test]
    fn a_match_of_a_sub_query_the_correlation_does_not_name_takes_no_part() {
        let rows = [row("zz", "h", 0), row("a", "h", 1)];
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a"], 1, false), &rows)),
            [1]
        );
    }

    #[test]
    fn an_unlabelled_row_is_the_only_sub_querys_and_nobodys_among_several() {
        let bare = |s: u64| Observation::new(at(s)).with_group(["h"]);
        let one = ten_minutes(&["a"], 2, false);
        let done = correlate(&one, &[bare(0), bare(1), bare(2)]).unwrap();
        assert_eq!(
            done.iter().map(|r| r.at).collect::<Vec<_>>(),
            [at(1)],
            "two of the only sub-query's matches complete it"
        );
        let several = ten_minutes(&["a", "b"], 1, false);
        assert_eq!(
            correlate(&several, &[bare(0), bare(1), row("a", "h", 2)]),
            Ok(vec![])
        );
    }

    #[test]
    fn a_threshold_of_n_matches_completes_on_the_nth_and_then_starts_again() {
        let rows: Vec<_> = (0..6).map(|k| row("a", "h", k * MIN)).collect();
        // 3 within 10 minutes: the third (at 2m) and the sixth (at 5m); the
        // matches that led to each are consumed.
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a"], 3, false), &rows)),
            [2 * MIN, 5 * MIN]
        );
        // Fewer than 3: none.
        assert_eq!(
            completed(&ten_minutes(&["a"], 3, false), &rows[..2]),
            vec![]
        );
    }

    #[test]
    fn the_window_is_strictly_shorter_than_within() {
        let pair = |gap: u64| [row("a", "h", 0), row("a", "h", gap)];
        let two = ten_minutes(&["a"], 2, false);
        assert_eq!(
            seconds(&completed(&two, &pair(10 * MIN - 1))),
            [10 * MIN - 1]
        );
        assert_eq!(completed(&two, &pair(10 * MIN)), vec![]);
        assert_eq!(completed(&two, &pair(10 * MIN + 1)), vec![]);
        assert_eq!(seconds(&completed(&two, &pair(0))), [0]);
    }

    #[test]
    fn an_old_match_leaves_the_window_while_newer_ones_stay() {
        // 3 within 10m: matches at 0, 6m, 12m, 13m. At 12m the window holds
        // 6m and 12m (0 is out); 13m makes three in view.
        let rows = [
            row("a", "h", 0),
            row("a", "h", 6 * MIN),
            row("a", "h", 12 * MIN),
            row("a", "h", 13 * MIN),
        ];
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a"], 3, false), &rows)),
            [13 * MIN]
        );
    }

    #[test]
    fn a_zero_requirement_is_one() {
        let rows = [row("a", "h", 0), row("a", "h", 1)];
        assert_eq!(
            completed(&ten_minutes(&["a"], 0, false), &rows),
            completed(&ten_minutes(&["a"], 1, false), &rows)
        );
        assert_eq!(completed(&ten_minutes(&["a"], 0, false), &rows).len(), 2);
    }

    #[test]
    fn a_zero_window_completes_on_single_matches_only() {
        let rows = [row("a", "h", 5), row("a", "h", 5), row("a", "h", 6)];
        let two = model(&["a"], Duration::ZERO, 2, false);
        assert_eq!(completed(&two, &rows), vec![]);
        let one = model(&["a"], Duration::ZERO, 1, false);
        assert_eq!(seconds(&completed(&one, &rows)), [5, 5, 6]);
    }

    #[test]
    fn a_window_that_overflows_the_clock_never_ends() {
        let rows = [row("a", "h", 0), row("a", "h", 400 * 86_400)];
        let forever = model(&["a"], Duration::MAX, 2, false);
        assert_eq!(seconds(&completed(&forever, &rows)), [400 * 86_400]);
    }

    #[test]
    fn entities_are_counted_apart_and_interleave() {
        let rows = [
            row("a", "x", 0),
            row("a", "y", MIN),
            row("a", "x", 2 * MIN),
            row("a", "y", 20 * MIN),
        ];
        // Two within 10 minutes: x at 0 and 2m; y's are 19 minutes apart.
        let done = completed(&ten_minutes(&["a"], 2, false), &rows);
        assert_eq!(done, [("a".to_owned(), "x".to_owned(), 2 * MIN)]);
    }

    #[test]
    fn with_no_group_by_the_whole_rule_is_one_entity() {
        let rows = [row("a", "x", 0), row("a", "y", MIN)];
        let none = AlertModel {
            group_by: Vec::new(),
            ..ten_minutes(&["a"], 2, false)
        };
        assert_eq!(seconds(&completed(&none, &rows)), [MIN]);
        assert_eq!(completed(&ten_minutes(&["a"], 2, false), &rows), vec![]);
    }

    #[test]
    fn unordered_sub_queries_complete_in_either_order() {
        let ab = [row("a", "h", 0), row("b", "h", MIN)];
        let ba = [row("b", "h", 0), row("a", "h", MIN)];
        let unordered = ten_minutes(&["a", "b"], 1, false);
        assert_eq!(seconds(&completed(&unordered, &ab)), [MIN]);
        assert_eq!(seconds(&completed(&unordered, &ba)), [MIN]);
        assert_eq!(completed(&unordered, &ab[..1]), vec![]);
    }

    #[test]
    fn an_unordered_correlation_needs_every_sub_query_not_any() {
        let rows = [row("a", "h", 0), row("a", "h", 1), row("a", "h", 2)];
        assert_eq!(
            completed(&ten_minutes(&["a", "b"], 1, false), &rows),
            vec![]
        );
    }

    #[test]
    fn unordered_sub_queries_each_need_their_required_matches() {
        let rows = [
            row("a", "h", 0),
            row("b", "h", 1),
            row("a", "h", 2),
            row("b", "h", 3),
        ];
        assert_eq!(
            seconds(&completed(&ten_minutes(&["a", "b"], 2, false), &rows)),
            [3]
        );
        assert_eq!(
            completed(&ten_minutes(&["a", "b"], 2, false), &rows[..3]),
            vec![]
        );
    }

    #[test]
    fn ordered_sub_queries_complete_in_their_order_only() {
        let ordered = ten_minutes(&["a", "b"], 1, true);
        assert_eq!(
            seconds(&completed(
                &ordered,
                &[row("a", "h", 0), row("b", "h", MIN)]
            )),
            [MIN]
        );
        assert_eq!(
            completed(&ordered, &[row("b", "h", 0), row("a", "h", MIN)]),
            vec![]
        );
        // The wrong order, then the right one, completes at the last b.
        let rows = [row("b", "h", 0), row("a", "h", MIN), row("b", "h", 2 * MIN)];
        assert_eq!(seconds(&completed(&ordered, &rows)), [2 * MIN]);
    }

    #[test]
    fn matches_at_one_instant_keep_the_inputs_order() {
        let ordered = ten_minutes(&["a", "b"], 1, true);
        assert_eq!(
            seconds(&completed(&ordered, &[row("a", "h", 7), row("b", "h", 7)])),
            [7]
        );
        assert_eq!(
            completed(&ordered, &[row("b", "h", 7), row("a", "h", 7)]),
            vec![]
        );
    }

    #[test]
    fn other_matches_may_sit_between_an_ordered_sequences_steps() {
        let ordered = ten_minutes(&["a", "b", "c"], 1, true);
        let rows = [
            row("a", "h", 0),
            row("c", "h", MIN),
            row("a", "h", 2 * MIN),
            row("b", "h", 3 * MIN),
            row("c", "h", 4 * MIN),
        ];
        assert_eq!(seconds(&completed(&ordered, &rows)), [4 * MIN]);
        // Without the b, a and c alone complete nothing.
        let skipped = [rows[0].clone(), rows[1].clone(), rows[4].clone()];
        assert_eq!(completed(&ordered, &skipped), vec![]);
    }

    #[test]
    fn an_ordered_step_needs_its_required_matches_before_the_next_begins() {
        let ordered = ten_minutes(&["a", "b"], 2, true);
        // a b a b: the second a is the second match of `a`, then one b.
        let alternating = [
            row("a", "h", 0),
            row("b", "h", 1),
            row("a", "h", 2),
            row("b", "h", 3),
        ];
        assert_eq!(completed(&ordered, &alternating), vec![]);
        let more = [alternating.as_slice(), &[row("b", "h", 4)]].concat();
        assert_eq!(seconds(&completed(&ordered, &more)), [4]);
        let grouped = [
            row("a", "h", 0),
            row("a", "h", 1),
            row("b", "h", 2),
            row("b", "h", 3),
        ];
        assert_eq!(seconds(&completed(&ordered, &grouped)), [3]);
    }

    #[test]
    fn an_ordered_sequence_must_fit_in_the_window_from_its_first_match() {
        let ordered = ten_minutes(&["a", "b"], 1, true);
        let gap = |gap: u64| [row("a", "h", 0), row("b", "h", gap)];
        assert_eq!(
            seconds(&completed(&ordered, &gap(10 * MIN - 1))),
            [10 * MIN - 1]
        );
        assert_eq!(completed(&ordered, &gap(10 * MIN)), vec![]);
    }

    #[test]
    fn a_completion_consumes_its_matches() {
        let unordered = ten_minutes(&["a", "b"], 1, false);
        // a b completes at b; the a after it has no b yet; the next b pairs it.
        let rows = [
            row("a", "h", 0),
            row("b", "h", MIN),
            row("a", "h", 2 * MIN),
            row("b", "h", 3 * MIN),
        ];
        assert_eq!(seconds(&completed(&unordered, &rows)), [MIN, 3 * MIN]);
        // The b at 1m is not reused with the a at 2m.
        assert_eq!(
            seconds(&completed(&unordered, &rows[..3])),
            [MIN],
            "a b a completes once"
        );
    }

    #[test]
    fn the_input_is_read_in_order_of_time() {
        let mut rows = vec![
            row("a", "h", 0),
            row("b", "h", MIN),
            row("a", "h", 2 * MIN),
            row("b", "h", 3 * MIN),
        ];
        let forward = completed(&ten_minutes(&["a", "b"], 1, true), &rows);
        rows.reverse();
        assert_eq!(
            completed(&ten_minutes(&["a", "b"], 1, true), &rows),
            forward
        );
        assert_eq!(seconds(&forward), [MIN, 3 * MIN]);
    }

    #[test]
    fn a_label_named_twice_is_one_sub_query_unordered_and_two_steps_ordered() {
        let rows = [row("a", "h", 0), row("b", "h", 1), row("a", "h", 2)];
        // Unordered, `a` is one sub-query: a and b complete it at the b.
        let unordered = ten_minutes(&["a", "b", "a"], 1, false);
        assert_eq!(seconds(&completed(&unordered, &rows)), [1]);
        // Ordered, a then b then a again: the last a completes it.
        let ordered = ten_minutes(&["a", "b", "a"], 1, true);
        assert_eq!(seconds(&completed(&ordered, &rows)), [2]);
        let wrong = [row("a", "h", 0), row("a", "h", 1), row("b", "h", 2)];
        assert_eq!(completed(&ordered, &wrong), vec![]);
    }

    #[test]
    fn the_counts_follow_the_window_as_matches_leave_it() {
        // Two of each within 10 minutes. The first a leaves before the end,
        // so the counts must drop with it: a(0) b(1) a(11) b(12) is not two
        // of each in view, while a(0) b(1) a(2) b(3) is.
        let two = ten_minutes(&["a", "b"], 2, false);
        let aged = [
            row("a", "h", 0),
            row("b", "h", MIN),
            row("a", "h", 11 * MIN),
            row("b", "h", 12 * MIN),
        ];
        assert_eq!(completed(&two, &aged), vec![]);
        // And a completion resets them: nothing carries into the next.
        let rows: Vec<_> = [("a", 0), ("a", 1), ("b", 2), ("b", 3), ("b", 4), ("a", 5)]
            .iter()
            .map(|(l, s)| row(l, "h", s * MIN))
            .collect();
        assert_eq!(seconds(&completed(&two, &rows)), [3 * MIN]);
    }

    #[test]
    fn the_output_is_the_completing_row_itself() {
        let done = correlate(
            &ten_minutes(&["a", "b"], 1, true),
            &[
                row("a", "h", 0).with_id("first"),
                row("b", "h", MIN).with_id("second"),
            ],
        )
        .unwrap();
        assert_eq!(done, [row("b", "h", MIN).with_id("second")]);
    }

    #[test]
    fn entities_that_complete_together_come_out_in_input_order() {
        let rows = [
            row("a", "y", 5),
            row("a", "x", 5),
            row("a", "y", 5),
            row("a", "x", 5),
        ];
        let done = completed(&ten_minutes(&["a"], 2, false), &rows);
        assert_eq!(
            done.iter()
                .map(|(_, host, _)| host.as_str())
                .collect::<Vec<_>>(),
            ["y", "x"]
        );
    }

    // ---- The entity, against the body it had before the proof ----

    /// What the entity had: the matches in view and a count per slot, expired
    /// with `Timestamp::checked_add`.
    struct Old {
        recent: VecDeque<(Timestamp, usize)>,
        counts: Vec<usize>,
    }

    impl Old {
        fn expire(&mut self, now: Timestamp, within: Duration) {
            while let Some((old, slot)) = self.recent.front().copied() {
                if old.checked_add(within).map_or(true, |end| now < end) {
                    break;
                }
                self.recent.pop_front();
                self.counts[slot] -= 1;
            }
        }

        fn push(&mut self, at: Timestamp, slot: usize) {
            self.recent.push_back((at, slot));
            self.counts[slot] += 1;
        }
    }

    #[test]
    fn an_entity_expires_and_counts_as_it_did_before_the_proof() {
        let times = {
            let mut all = vec![Timestamp::MIN, Timestamp::MAX, Timestamp::UNIX_EPOCH];
            for mark in [
                Timestamp::MIN.as_second(),
                0,
                1_764_806_400,
                Timestamp::MAX.as_second(),
            ] {
                for offset in [-61, -60, -59, -1, 0, 1, 59, 60, 61] {
                    let second = mark.saturating_add(offset);
                    if let Ok(t) = Timestamp::new(second, 0) {
                        all.push(t);
                    }
                    if let Ok(t) = Timestamp::new(second.max(0), 7) {
                        all.push(t);
                    }
                }
            }
            all.sort();
            all.dedup();
            all
        };
        for within in [
            Duration::ZERO,
            Duration::from_nanos(1),
            Duration::from_secs(60),
            Duration::from_secs(u64::MAX),
            Duration::MAX,
        ] {
            let mut old = Old {
                recent: VecDeque::new(),
                counts: vec![0; 3],
            };
            let mut new = Entity::new(3);
            for (n, at) in times.iter().enumerate() {
                let slot = n % 3;
                let key = at.as_nanosecond();
                old.expire(*at, within);
                new.expire(key, within.as_nanos());
                // What is in view, and each slot's count, are the same; a count
                // is the matches of its slot in view.
                let view: Vec<(i128, usize)> = old
                    .recent
                    .iter()
                    .map(|(t, s)| (t.as_nanosecond(), *s))
                    .collect();
                assert_eq!(
                    new.recent.iter().copied().collect::<Vec<_>>(),
                    view,
                    "{at} {within:?}"
                );
                assert_eq!(new.counts, old.counts, "{at} {within:?}");
                for (s, count) in new.counts.iter().enumerate() {
                    assert_eq!(*count, view.iter().filter(|(_, slot)| *slot == s).count());
                }
                // Nothing left in view has passed its window.
                for (seen, _) in &view {
                    let end = Timestamp::from_nanosecond(*seen)
                        .unwrap()
                        .checked_add(within);
                    assert!(end.is_err() || *at < end.unwrap());
                }
                old.push(*at, slot);
                new.push(key, slot);
                if n % 7 == 6 {
                    // A completion clears the entity.
                    new.clear();
                    old.recent.clear();
                    old.counts.fill(0);
                    assert!(new.recent.is_empty() && new.counts.iter().all(|c| *c == 0));
                }
            }
        }
    }

    #[test]
    fn a_match_exactly_within_before_is_out_and_one_nanosecond_inside_is_in() {
        let mut entity = Entity::new(1);
        let start = at(0).as_nanosecond();
        entity.push(start, 0);
        let within = Duration::from_secs(MIN);
        entity.expire(
            start + within.as_nanos().cast_signed() - 1,
            within.as_nanos(),
        );
        assert_eq!(entity.counts, [1]);
        entity.expire(start + within.as_nanos().cast_signed(), within.as_nanos());
        assert_eq!(entity.counts, [0]);
        assert!(entity.recent.is_empty());
    }
}
