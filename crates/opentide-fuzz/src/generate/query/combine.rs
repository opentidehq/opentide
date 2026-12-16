//! The combinators the query generators are written with (#2769), on top of
//! [`Draw`]: weighted choice, lengths drawn before content, a depth bound, and
//! the flaw that makes a query slightly wrong.

use crate::generate::Draw;

/// One of `items`, each as likely as its weight says (a weight of `0` is never
/// chosen, unless every weight is). With no bytes left, the first item.
///
/// # Panics
/// When `items` is empty.
pub fn weighted<'t, T>(draw: &mut Draw<'_, '_>, items: &'t [(u32, T)]) -> &'t T {
    let total: usize = items.iter().map(|(weight, _)| *weight as usize).sum();
    let Some(((_, last), rest)) = items.split_last() else {
        panic!("weighted: no items");
    };
    if total == 0 {
        return &items[0].1;
    }
    let mut at = draw.below(total);
    // `at` is below the sum of the weights, so when no earlier item takes it the last does.
    for (weight, item) in rest {
        let weight = *weight as usize;
        if at < weight {
            return item;
        }
        at -= weight;
    }
    last
}

/// A list of `min` to `max` items. The length is drawn first, then each item:
/// a mutation of the length byte changes how many items there are without
/// changing what each is.
pub fn list<T>(
    draw: &mut Draw<'_, '_>,
    min: usize,
    max: usize,
    mut item: impl FnMut(&mut Draw<'_, '_>) -> T,
) -> Vec<T> {
    let max = max.max(min);
    let length = min + draw.below(max - min + 1);
    (0..length).map(|_| item(draw)).collect()
}

/// How many items a list has, drawn before any of them: `min` to `max`. For a
/// generator that needs more than the draw to write an item (`list` takes a
/// closure over the draw alone).
pub fn length(draw: &mut Draw<'_, '_>, min: usize, max: usize) -> usize {
    min + draw.below(max.max(min) - min + 1)
}

/// How deep a generator may nest: a subquery in a subquery, an expression in an
/// expression. Past the bound it writes a leaf.
#[derive(Debug, Clone, Copy)]
pub struct Depth {
    left: u8,
}

impl Depth {
    /// A bound of `max` levels.
    #[must_use]
    pub fn new(max: u8) -> Self {
        Self { left: max }
    }

    /// Levels left.
    #[must_use]
    pub fn left(&self) -> u8 {
        self.left
    }

    /// Goes one level down; `false`, and no change, when no level is left. Each
    /// `true` is for a [`Depth::leave`].
    pub fn enter(&mut self) -> bool {
        if self.left == 0 {
            return false;
        }
        self.left -= 1;
        true
    }

    /// Comes back up a level [`Depth::enter`] went down.
    pub fn leave(&mut self) {
        self.left += 1;
    }

    /// Runs `build` one level down, or returns `None` when no level is left.
    pub fn nested<T>(&mut self, build: impl FnOnce(&mut Self) -> T) -> Option<T> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let made = build(self);
        self.left += 1;
        Some(made)
    }
}

/// What can be slightly wrong with a query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Flaw {
    /// A call or an aggregate lacks arguments (`arg_max()`, `dcount()`).
    MissingArgument,
    /// A function, a table or a command the catalog does not have.
    UnknownName,
    /// A list with nothing in it (`project`, `by`, `in ()`, `table`).
    EmptyList,
}

/// The flaw a query has, at most one: it is drawn before the query and applies
/// at the first place that fits it ([`Flaws::take`]); a query with no such
/// place is not flawed.
#[derive(Debug, Clone, Copy)]
pub struct Flaws {
    pending: Option<Flaw>,
}

impl Flaws {
    /// A query with no flaw.
    #[must_use]
    pub fn none() -> Self {
        Self { pending: None }
    }

    /// Draws whether the query is flawed (`percent` in a hundred) and how.
    pub fn draw(draw: &mut Draw<'_, '_>, percent: u8) -> Self {
        if !draw.chance(percent, 100) {
            return Self::none();
        }
        let flaw = *draw.pick_ref(&[Flaw::MissingArgument, Flaw::UnknownName, Flaw::EmptyList]);
        Self {
            pending: Some(flaw),
        }
    }

    /// Whether the query's flaw is `kind` and a place for it is here: true once,
    /// and the flaw is spent.
    pub fn take(&mut self, kind: Flaw) -> bool {
        if self.pending == Some(kind) {
            self.pending = None;
            true
        } else {
            false
        }
    }

    /// Whether a flaw is still to be applied.
    #[must_use]
    pub fn pending(&self) -> bool {
        self.pending.is_some()
    }

    /// The flaw still to be applied, if any: read before a query is written and
    /// again after, it says which flaw the query has (a flaw that found no place
    /// is still pending).
    #[must_use]
    pub fn flaw(&self) -> Option<Flaw> {
        self.pending
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;

    #[test]
    fn weighted_follows_the_weights_and_never_picks_a_zero() {
        let items = [(0, "never"), (1, "rare"), (9, "common")];
        let mut counts = [0usize; 3];
        for seed in 0..2000u32 {
            let bytes = seed.to_le_bytes().repeat(4);
            let mut u = Unstructured::new(&bytes);
            let mut draw = Draw::new(&mut u);
            let chosen = *weighted(&mut draw, &items);
            let at = items
                .iter()
                .position(|(_, name)| *name == chosen)
                .unwrap_or(0);
            counts[at] += 1;
        }
        assert_eq!(counts[0], 0, "{counts:?}");
        assert!(counts[2] > counts[1] * 3, "{counts:?}");
    }

    #[test]
    fn weighted_with_no_bytes_takes_the_first_and_all_zero_weights_are_equal() {
        let mut u = Unstructured::new(&[]);
        let mut draw = Draw::new(&mut u);
        assert_eq!(*weighted(&mut draw, &[(3, "a"), (5, "b")]), "a");
        assert_eq!(*weighted(&mut draw, &[(0, "x"), (0, "y")]), "x");
    }

    #[test]
    fn a_list_draws_its_length_before_its_content() {
        // The first byte sets the length; the bytes after it set the items.
        let short = [0u8, 7, 7, 7, 7, 7];
        let long = [255u8, 7, 7, 7, 7, 7];
        let items = |bytes: &[u8]| {
            let mut u = Unstructured::new(bytes);
            let mut draw = Draw::new(&mut u);
            list(&mut draw, 0, 5, |d| d.below(100))
        };
        let (a, b) = (items(&short), items(&long));
        assert!(a.len() < b.len(), "{a:?} {b:?}");
        assert!(a.len() <= 5 && b.len() <= 5);
        let mut empty = Unstructured::new(&[]);
        assert_eq!(
            list(&mut Draw::new(&mut empty), 2, 4, |d| d.below(9)).len(),
            2,
            "no bytes: the shortest list"
        );
    }

    #[test]
    fn depth_stops_at_its_bound_and_gives_the_levels_back() {
        let mut depth = Depth::new(2);
        let reached = depth.nested(|d| d.nested(|d| d.nested(|_| ()).is_none()));
        assert_eq!(reached, Some(Some(true)));
        assert_eq!(depth.left(), 2, "the levels are given back");
        assert!(Depth::new(0).nested(|_| ()).is_none());
    }

    #[test]
    fn a_flaw_applies_once_at_the_first_place_that_fits() {
        let mut flaws = Flaws {
            pending: Some(Flaw::EmptyList),
        };
        assert!(flaws.pending());
        assert!(
            !flaws.take(Flaw::MissingArgument),
            "a place that does not fit"
        );
        assert!(flaws.take(Flaw::EmptyList));
        assert!(!flaws.take(Flaw::EmptyList), "spent");
        assert!(!flaws.pending());
        let mut none = Flaws::none();
        assert!(!none.take(Flaw::UnknownName));
    }

    #[test]
    fn flaws_are_drawn_at_the_rate_asked_for() {
        let mut flawed = 0;
        for seed in 0..2000u32 {
            let bytes = seed.wrapping_mul(2_654_435_761).to_le_bytes().repeat(4);
            let mut u = Unstructured::new(&bytes);
            if Flaws::draw(&mut Draw::new(&mut u), 20).pending() {
                flawed += 1;
            }
        }
        assert!((250..=550).contains(&flawed), "{flawed} of 2000 at 20%");
        let mut u = Unstructured::new(&[1, 2, 3, 4]);
        assert!(!Flaws::draw(&mut Draw::new(&mut u), 0).pending());
    }
}
