//! `ids`: reading, writing and recognising a UUID.
//!
//! The input's text goes through every reader and the relations between them
//! hold; a UUID drawn from the bytes is spelled every way the module says it
//! reads, and every spelling reads as that UUID.

use arbitrary::{Result, Unstructured};
use opentide_core::ids::{Uuid, canonical, finder, is_canonical, is_hyphenated, is_v4, parse};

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
    if is_v4(text) {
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
    Ok(())
}
