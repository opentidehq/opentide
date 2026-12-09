//! The `core` target: one facet of the core crate a run, picked by the first
//! byte of the input.
//!
//! | Byte % 8 | Facet |
//! |---|---|
//! | 0 | `Json` (`super::json`) |
//! | 1 | `text` and `text_bound` (`super::text`) |
//! | 2 | `ids` (`super::ids`) |
//! | 3 | `duration` (`super::durations`) |
//! | 4 | positions and UTF-16 (`super::positions`) |
//! | 5 | the node tree's builder (`super::builder`) |
//! | 6 | `Workspace::from_files` (`super::sdk`) |
//! | 7 | the small helpers: words, ranges, line tables, masking, shell words (`super::helpers`) |

use arbitrary::Unstructured;

/// The facets, in the order the first byte picks them.
pub const FACETS: u8 = 8;

/// The `core` target.
pub fn core(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.arbitrary::<u8>()? % FACETS {
        0 => super::json::run(u),
        1 => super::text::run(u),
        2 => super::ids::run(u),
        3 => super::durations::run(u),
        4 => super::positions::run(u),
        5 => super::builder::run(u),
        6 => super::sdk::run(u),
        _ => super::helpers::run(u),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..300)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    type Facet = fn(&mut Unstructured<'_>) -> arbitrary::Result<()>;

    /// What a run leaves of `bytes`: whether it passed and the bytes unread.
    fn left_by(run: Facet, bytes: &[u8]) -> (bool, usize) {
        let mut u = Unstructured::new(bytes);
        let outcome = run(&mut u).is_ok();
        (outcome, u.len())
    }

    #[test]
    fn the_first_byte_picks_the_facet_by_its_remainder_by_eight() {
        let facets: [Facet; 8] = [
            super::super::json::run,
            super::super::text::run,
            super::super::ids::run,
            super::super::durations::run,
            super::super::positions::run,
            super::super::builder::run,
            super::super::sdk::run,
            super::super::helpers::run,
        ];
        assert_eq!(usize::from(FACETS), facets.len());
        for seed in 0..12 {
            let tail = bytes_of(seed);
            for (index, facet) in facets.iter().enumerate() {
                for lap in [0_u8, 8, 16] {
                    let mut bytes = vec![index as u8 + lap];
                    bytes.extend_from_slice(&tail);
                    assert_eq!(
                        left_by(core, &bytes),
                        left_by(*facet, &tail),
                        "byte {} of seed {seed}: facet {index}",
                        bytes[0]
                    );
                }
            }
        }
    }
}
