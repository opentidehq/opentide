//! Reading a target's input from `Unstructured`.
//!
//! The targets of the libFuzzer days took the whole input as bytes, or as text
//! when it was valid UTF-8; these two helpers keep that, so a saved input
//! means the same under every driver.

use arbitrary::Unstructured;

/// All the bytes that are left, as `Unstructured::take_rest` returns them
/// (which takes the value, and a target holds a `&mut`).
pub fn rest<'a>(u: &mut Unstructured<'a>) -> &'a [u8] {
    let len = u.len();
    u.bytes(len).unwrap_or_default()
}

/// The longest prefix of the rest that is valid UTF-8, as
/// `<&str>::arbitrary_take_rest` takes it: an input with invalid bytes in it
/// is not rejected whole (the fuzzer would learn nothing from a miss), its
/// text up to the first invalid byte is what runs.
pub fn text<'a>(u: &mut Unstructured<'a>) -> &'a str {
    valid_prefix(rest(u))
}

/// The longest prefix of `bytes` that is valid UTF-8.
pub fn valid_prefix(bytes: &[u8]) -> &str {
    match std::str::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => bytes
            .get(..error.valid_up_to())
            .and_then(|valid| std::str::from_utf8(valid).ok())
            .unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rest_takes_every_byte_and_leaves_none() {
        let mut u = Unstructured::new(b"abc\xff\0");
        assert_eq!(rest(&mut u), b"abc\xff\0");
        assert_eq!(u.len(), 0);
        assert_eq!(rest(&mut u), b"");
    }

    #[test]
    fn text_is_the_whole_input_when_it_is_valid() {
        let mut u = Unstructured::new("héllo 😀".as_bytes());
        assert_eq!(text(&mut u), "héllo 😀");
    }

    #[test]
    fn text_stops_at_the_first_invalid_byte() {
        assert_eq!(valid_prefix(b"abc\xffdef"), "abc");
        assert_eq!(valid_prefix(b"\xff"), "");
        // A character cut in the middle is dropped, not repaired.
        assert_eq!(valid_prefix(&"a😀".as_bytes()[..3]), "a");
        let mut u = Unstructured::new(b"ok\xc3");
        assert_eq!(text(&mut u), "ok");
    }

    #[test]
    fn text_is_what_arbitrary_takes_when_the_input_is_valid() {
        use arbitrary::Arbitrary;
        for data in [&b""[..], b"x", "é".as_bytes(), b"a\nb \0 c"] {
            let theirs = <&str>::arbitrary_take_rest(Unstructured::new(data));
            let mine = text(&mut Unstructured::new(data));
            assert_eq!(theirs.ok(), Some(mine), "{data:?}");
        }
    }
}
