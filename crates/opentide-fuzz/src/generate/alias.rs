//! Anchors and aliases (#1927): the chain of lists a YAML loader has to expand.
//!
//! [`chain`] writes top-level keys, each a list that repeats the list before it through an
//! alias (`l1: &a1 [*a0, *a0, ...]`): a document of a few hundred bytes that expands to
//! `width ^ depth` nodes, the billion laughs. A loader holds it to a budget; a rule file that
//! passes the loader with a chain too deep for the budget is what #1927 put back. The depth and
//! the width are drawn, so that one byte changes how far past the budget a document goes, and the
//! engine need not write five levels of anchors one byte at a time.
//!
//! A name is anchored once: the loader refuses a document that writes one twice, so a level
//! cannot repeat the name of the one above it.

use super::Draw;

/// The most levels a chain has: more than any budget lets through, and few enough that one
/// document stays small.
pub const MAX_DEPTH: usize = 8;

/// The most items a level repeats the one before.
pub const MAX_WIDTH: usize = 12;

/// A chain of anchored lists, as the lines of a block mapping at the root of a document, each
/// ending in a newline. `depth` levels of `width` items; the first level holds plain items. A
/// level's anchor is its own (`&a0`, `&a1`, ...): the loader refuses a name written twice.
pub fn lines(depth: usize, width: usize) -> String {
    let mut text = String::new();
    for level in 0..depth {
        let items = if level == 0 {
            "lol".to_owned()
        } else {
            format!("*a{}", level - 1)
        };
        text.push_str(&format!(
            "alias_{level}: &a{level} [{}]\n",
            vec![items; width].join(", ")
        ));
    }
    text
}

/// A chain of drawn depth (two to [`MAX_DEPTH`]) and width (two to [`MAX_WIDTH`]).
pub fn chain(draw: &mut Draw<'_, '_>) -> String {
    let depth = 2 + draw.below(MAX_DEPTH - 1);
    let width = 2 + draw.below(MAX_WIDTH - 1);
    lines(depth, width)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arbitrary::Unstructured;
    use opentide_schema::node;

    #[test]
    fn a_chain_is_a_document_that_expands_to_width_to_the_depth() {
        let text = lines(3, 4);
        assert_eq!(
            text,
            "alias_0: &a0 [lol, lol, lol, lol]\n\
             alias_1: &a1 [*a0, *a0, *a0, *a0]\n\
             alias_2: &a2 [*a1, *a1, *a1, *a1]\n"
        );
        assert!(node::load(&text).is_ok());
    }

    #[test]
    fn a_chain_with_a_name_written_twice_is_refused_by_the_loader() {
        assert!(node::load("a: &x [1]\nb: &x [*x]\n").is_err());
    }

    #[test]
    fn a_drawn_chain_stays_in_its_bounds_and_covers_them() {
        let (mut shallow, mut deep, mut narrow, mut wide) = (false, false, false, false);
        for seed in 0..=255u8 {
            let data = [seed, seed.wrapping_mul(7), seed.wrapping_add(3), seed];
            let mut u = Unstructured::new(&data);
            let text = chain(&mut Draw::new(&mut u));
            let levels = text.lines().count();
            assert!((2..=MAX_DEPTH).contains(&levels), "{levels}");
            let items = text
                .lines()
                .next()
                .unwrap_or_default()
                .matches("lol")
                .count();
            assert!((2..=MAX_WIDTH).contains(&items), "{items}");
            shallow |= levels == 2;
            deep |= levels == MAX_DEPTH;
            narrow |= items == 2;
            wide |= items == MAX_WIDTH;
        }
        assert!(shallow && deep && narrow && wide);
    }

    #[test]
    fn no_bytes_draw_the_smallest_chain() {
        let mut u = Unstructured::new(&[]);
        assert_eq!(
            chain(&mut Draw::new(&mut u)),
            "alias_0: &a0 [lol, lol]\nalias_1: &a1 [*a0, *a0]\n"
        );
    }
}
