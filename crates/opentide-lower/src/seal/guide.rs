//! Where a draft keeps each part of its query: an index of the draft, asked
//! once for each connective and stage, so that the check takes no more steps
//! than the draft has parts (#4979).
//!
//! Verus: out of scope (rule 2): a wrong answer is not quiet. [`seal`](super::seal)
//! looks at the place each hint names, and refuses the draft when what it
//! needs is not there; that is proved for any hints at all

use std::collections::HashMap;

use opentide_mir::{DEEPEST, Json};
use vstd::prelude::*;

use super::{Guide, Hint, Outline, Place, gather, joins, place_of, under};

#[verus_verify]
impl Guide {
    /// Where each connective and stage of `outline` is in `draft`.
    #[must_use]
    #[verus_verify(external_body)]
    pub fn of(draft: &Json, outline: &Outline) -> Self {
        let mut parts = Vec::new();
        gather(draft, &mut parts, DEEPEST);
        let mut by_place: HashMap<Place, Vec<usize>> = HashMap::new();
        let mut boxes = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let Some(at) = place_of(part) else {
                continue;
            };
            by_place.entry(at).or_default().push(n);
            if under(part, "box").is_some() {
                boxes.push((at, n));
            }
        }
        let boxes = Around::new(boxes);
        let aside = Around::new(
            outline
                .aside
                .iter()
                .enumerate()
                .map(|(n, at)| (*at, n))
                .collect(),
        );
        let excused = |at: Place| {
            aside
                .of(at)
                .map(Hint::Aside)
                .or_else(|| boxes.of(at).map(Hint::Part))
                .unwrap_or(Hint::Nowhere)
        };
        let there = |at: Place| by_place.get(&at).map_or(&[][..], Vec::as_slice);
        Self {
            shapes: outline
                .shapes
                .iter()
                .map(|shape| {
                    there(shape.at)
                        .iter()
                        .find(|&&n| parts.get(n).is_some_and(|part| joins(part, shape)))
                        .map_or_else(|| excused(shape.at), |n| Hint::Part(*n))
                })
                .collect(),
            stages: outline
                .stages
                .iter()
                .map(|at| {
                    there(*at)
                        .first()
                        .map_or_else(|| excused(*at), |n| Hint::Part(*n))
                })
                .collect(),
        }
    }
}

/// Places, asked for one that holds another.
struct Around {
    /// By where they start. Each entry has the one that ends last of those up
    /// to it: if any of them holds a place, that one does.
    ends: Vec<(usize, usize, usize)>,
}

impl Around {
    fn new(mut all: Vec<(Place, usize)>) -> Self {
        all.sort_unstable();
        let mut ends: Vec<(usize, usize, usize)> = Vec::with_capacity(all.len());
        for ((from, to), n) in all {
            let (last, whose) = match ends.last() {
                Some(&(_, last, whose)) if last >= to => (last, whose),
                _ => (to, n),
            };
            ends.push((from, last, whose));
        }
        Self { ends }
    }

    /// One that holds `at`, if there is one.
    fn of(&self, at: Place) -> Option<usize> {
        let up_to = self.ends.partition_point(|(from, ..)| *from <= at.0);
        let (_, last, whose) = self.ends.get(up_to.checked_sub(1)?)?;
        (*last >= at.1).then_some(*whose)
    }
}

#[cfg(test)]
mod tests {
    use super::Around;

    /// Against looking at each, for every place in a short text.
    #[test]
    fn a_place_is_held_exactly_when_one_of_them_holds_it() {
        const LEN: usize = 5;
        let places: Vec<(usize, usize)> = (0..=LEN)
            .flat_map(|from| (from..=LEN).map(move |to| (from, to)))
            .collect();
        for a in &places {
            for b in &places {
                for c in &places {
                    let all = [*a, *b, *c];
                    let index = Around::new(all.iter().copied().zip(0..).collect());
                    for at in &places {
                        let holds = |one: &(usize, usize)| one.0 <= at.0 && at.1 <= one.1;
                        match index.of(*at) {
                            Some(n) => assert!(holds(&all[n]), "{all:?} {at:?} {n}"),
                            None => assert!(!all.iter().any(holds), "{all:?} {at:?}"),
                        }
                    }
                }
            }
        }
        assert_eq!(Around::new(Vec::new()).of((0, 0)), None);
    }
}
