//! `ids`: reading, writing and recognising a UUID.
//!
//! The input's text goes through every reader and the relations between them
//! hold; a UUID drawn from the bytes is spelled every way the module says it
//! reads, and every spelling reads as that UUID.

use arbitrary::{Result, Unstructured};
use opentide_core::ids::{
    Uuid, canonical, finder, is_canonical, is_hyphenated, is_v4, is_versioned, parse,
};

use crate::input::text;

pub fn run(u: &mut Unstructured<'_>) -> Result<()> {
    if u.arbitrary::<bool>()? {
        spelled(u)
    } else {
        relations(text(u));
        Ok(())
    }
}

/// What any text says to the readers.
fn relations(text: &str) {
    let parsed = parse(text);
    let written = canonical(text);
    assert_eq!(parsed.is_some(), written.is_some(), "{text:?}");
    if let (Some(id), Some(written)) = (parsed, &written) {
        // One spelling: lower case, hyphenated 8-4-4-4-12.
        assert_eq!(*written, id.hyphenated().to_string(), "{text:?}");
        assert!(is_canonical(written), "{written}");
        assert!(is_hyphenated(written), "{written}");
        assert_eq!(canonical(written).as_deref(), Some(written.as_str()));
        assert_eq!(parse(written), Some(id));
    }
    if is_canonical(text) {
        assert!(is_hyphenated(text), "{text:?}");
        assert_eq!(canonical(text).as_deref(), Some(text), "{text:?}");
    }
    if is_hyphenated(text) {
        assert_eq!(text.len(), 36, "{text:?}");
        assert!(parse(text).is_some(), "{text:?}");
        assert_eq!(
            canonical(text).as_deref(),
            Some(text.to_ascii_lowercase().as_str()),
            "{text:?}"
        );
    }
    // A rule's id (#4225): exactly the hyphenated form with a version from 1 to 8.
    assert_eq!(
        is_versioned(text),
        is_hyphenated(text)
            && parse(text).is_some_and(|id| (1..=8).contains(&id.get_version_num())),
        "{text:?}"
    );
    if is_v4(text) {
        assert!(is_versioned(text), "{text:?}");
        assert!(is_hyphenated(text), "{text:?}");
        assert_eq!(
            parse(text).map(|id| id.get_version_num()),
            Some(4),
            "{text:?}"
        );
    }
    // The finder takes the hyphenated form in either case, wherever it is.
    let whole = finder()
        .find(text)
        .is_some_and(|found| found.start() == 0 && found.end() == text.len());
    assert_eq!(whole, is_hyphenated(text), "{text:?}");
    for found in finder().find_iter(text) {
        assert!(is_hyphenated(found.as_str()), "{:?}", found.as_str());
    }
}

/// A UUID from the bytes, written in a spelling `ids` says it reads.
fn spelled(u: &mut Unstructured<'_>) -> Result<()> {
    let id = Uuid::from_u128(u.arbitrary::<u128>()?);
    let canonical_text = id.hyphenated().to_string();
    let simple = id.simple().to_string();

    let mut digits = if u.arbitrary::<bool>()? {
        canonical_text.clone()
    } else {
        simple
    };
    if u.arbitrary::<bool>()? {
        digits = digits.to_ascii_uppercase();
    }
    // Hyphens are ignored wherever they are.
    if u.arbitrary::<bool>()? {
        let mut with = String::new();
        for c in digits.chars().filter(|c| *c != '-') {
            if u.int_in_range(0..=5)? == 0 {
                with.push('-');
            }
            with.push(c);
        }
        digits = with;
    }
    let braces = u.arbitrary::<bool>()?;
    let prefix = ["", "urn:", "uuid:", "urn:uuid:"][usize::from(u.int_in_range(0..=3u8)?)];
    let blanks = |u: &mut Unstructured<'_>| -> Result<String> {
        let mut out = String::new();
        for _ in 0..u.int_in_range(0..=2)? {
            out.push([' ', '\t', '\n'][usize::from(u.int_in_range(0..=2u8)?)]);
        }
        Ok(out)
    };
    let spelling = format!(
        "{}{prefix}{}{digits}{}{}",
        blanks(u)?,
        if braces { "{" } else { "" },
        if braces { "}" } else { "" },
        blanks(u)?
    );

    assert_eq!(parse(&spelling), Some(id), "{spelling:?}");
    assert_eq!(
        canonical(&spelling).as_deref(),
        Some(canonical_text.as_str()),
        "{spelling:?}"
    );
    relations(&spelling);
    relations(&canonical_text);
    assert!(is_canonical(&canonical_text));
    assert_eq!(is_v4(&canonical_text), id.get_version_num() == 4);
    assert_eq!(
        is_versioned(&canonical_text),
        (1..=8).contains(&id.get_version_num())
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32, len: usize) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..len)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    /// A drawn UUID is spelled every way `ids` reads, and every spelling reads
    /// back as it: on a spread of inputs the checks all hold.
    #[test]
    fn a_uuid_in_every_spelling_reads_back_as_itself() {
        for seed in 0..800 {
            let mut bytes = vec![1_u8];
            bytes.extend(bytes_of(seed, 80));
            let mut u = Unstructured::new(&bytes);
            assert!(run(&mut u).is_ok(), "{seed}");
        }
    }

    #[test]
    fn the_relations_hold_for_the_texts_that_look_like_ids() {
        for text in [
            "",
            "123e4567-e89b-42d3-a456-426614174000",
            "123E4567-E89B-42D3-A456-426614174000",
            "123e4567-e89b-12d3-a456-426614174000",
            "123e4567e89b42d3a456426614174000",
            "{123e4567-e89b-42d3-a456-426614174000}",
            "urn:uuid:123e4567-e89b-42d3-a456-426614174000",
            "x 123e4567-e89b-42d3-a456-426614174000 y",
            "123e4567-e89b-42d3-a456-42661417400",
            "123e4567-e89b-42d3-a456-4266141740000",
            "not an id",
        ] {
            relations(text);
        }
    }

    #[test]
    fn the_run_reads_its_input_both_ways() {
        let mut bytes = vec![0_u8];
        bytes.extend_from_slice(b"123e4567-e89b-42d3-a456-426614174000");
        let mut u = Unstructured::new(&bytes);
        assert!(run(&mut u).is_ok());
        assert_eq!(u.len(), 0, "the text was not read to the end");
        let mut bytes = vec![1_u8];
        bytes.extend(bytes_of(3, 100));
        let mut u = Unstructured::new(&bytes);
        assert!(run(&mut u).is_ok());
        assert!(!u.is_empty() && u.len() < bytes.len() - 1);
    }
}
