//! Digests and decodings, as other implementations have them. The proof says
//! that the code is the definition; these say that the definition is the
//! standard's.
//!
//! Verus: out of scope (rule 1): tests

use std::fmt::Write as _;

use base64::Engine as _;
use base64::alphabet;
use base64::engine::DecodePaddingMode;
use base64::engine::general_purpose::{GeneralPurpose, GeneralPurposeConfig, STANDARD};
use opentide_mir::{base64_decoded, hash, hex_decoded, url_decoded};
use opentide_semantics::words::{Algorithm, Charset};
use proptest::prelude::*;
use sha2::{Digest as _, Sha256, Sha512};

fn hexadecimal(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut out, b| {
        let _ = write!(out, "{b:02x}");
        out
    })
}

/// What a decoder reads that keeps to RFC 4648, section 4, and does not look at
/// the bits a last character has to spare.
fn standard(text: &str) -> Option<Vec<u8>> {
    let config = GeneralPurposeConfig::new()
        .with_decode_allow_trailing_bits(true)
        .with_decode_padding_mode(DecodePaddingMode::RequireCanonical);
    GeneralPurpose::new(&alphabet::STANDARD, config)
        .decode(text)
        .ok()
}

/// The digests of 301 texts of each length up to 300, which fill one block and
/// several, as Python's hashlib has them.
#[test]
fn a_digest_of_every_length_is_hashlibs() {
    for (algorithm, want) in [
        (
            Algorithm::Md5,
            "cd80b1df5eebf83811df3bdb0a3e754aa26bccabccb437983df53c42c8d4be9f",
        ),
        (
            Algorithm::Sha1,
            "0829ecd51902b8d54ee259f37011295fd2c06dd406dd3257ccb02f3c73d06b01",
        ),
        (
            Algorithm::Sha256,
            "75ee8e21b9c862f3e36fd54149848a8a010f3460a51f6df6a193e70b277ca836",
        ),
        (
            Algorithm::Sha512,
            "3a8bea91e61625b29075aae6547ea7741a898e1e3c9344438ceb9b26298e4cd2",
        ),
    ] {
        let mut all = Sha256::new();
        for length in 0..=300_u32 {
            let text: String = (0..length)
                .filter_map(|i| char::from_u32(97 + (i * 7 + length) % 26))
                .collect();
            all.update(hash(algorithm, &text));
        }
        assert_eq!(hexadecimal(&all.finalize()), want);
    }
}

proptest! {
    #[test]
    fn a_digest_is_sha2s(text in "\\PC{0,300}") {
        prop_assert_eq!(hash(Algorithm::Sha256, &text), hexadecimal(&Sha256::digest(&text)));
        prop_assert_eq!(hash(Algorithm::Sha512, &text), hexadecimal(&Sha512::digest(&text)));
    }

    #[test]
    fn base64_is_read_as_its_standard_says(text in "[A-Za-c0-2+/=]{0,12}|[A-Z=\\- é]{0,9}") {
        let want = standard(&text);
        let latin = want.as_ref().map(|b| b.iter().map(|b| char::from(*b)).collect::<String>());
        prop_assert_eq!(base64_decoded(Some(Charset::Latin1), &text), latin);
        prop_assert_eq!(base64_decoded(None, &text), want.and_then(|b| String::from_utf8(b).ok()));
    }

    /// Any bytes, in every charset.
    #[test]
    fn bytes_are_text_in_a_charset(bytes in prop::collection::vec(
        prop_oneof![any::<u8>(), 0xd6_u8..=0xe1, 0x7e_u8..=0x82], 0..12)) {
        let text = STANDARD.encode(&bytes);
        let units = |high: usize| -> Option<String> {
            let pairs = bytes.chunks(2).map(|two| {
                (two.len() == 2).then(|| u16::from(two[high]) << 8 | u16::from(two[1 - high]))
            });
            String::from_utf16(&pairs.collect::<Option<Vec<u16>>>()?).ok()
        };
        for (charset, want) in [
            (None, String::from_utf8(bytes.clone()).ok()),
            (Some(Charset::Utf8), String::from_utf8(bytes.clone()).ok()),
            (Some(Charset::Utf16Le), units(1)),
            (Some(Charset::Utf16Be), units(0)),
            (Some(Charset::Latin1), Some(bytes.iter().map(|b| char::from(*b)).collect())),
        ] {
            prop_assert_eq!(&base64_decoded(charset, &text), &want);
            prop_assert_eq!(&hex_decoded(charset, &hexadecimal(&bytes)), &want);
            let coded = bytes.iter().fold(String::new(), |mut out, b| {
                let _ = write!(out, "%{b:02X}");
                out
            });
            prop_assert_eq!(&url_decoded(charset, &coded), &want);
        }
    }

    /// A text that is not coded in full decodes only where each `%` has its two
    /// digits, and then as the URL Standard's percent-decode has it.
    #[test]
    fn a_url_is_read_as_its_standard_says(text in "([a-f0-9 é+]|%[0-9a-fA-F]{2}|%){0,8}") {
        let sound = text.split('%').skip(1).all(|after| {
            after.len() >= 2 && after.bytes().take(2).all(|b| b.is_ascii_hexdigit())
        });
        let bytes: Vec<u8> = percent_encoding::percent_decode_str(&text).collect();
        let want = if sound { String::from_utf8(bytes).ok() } else { None };
        prop_assert_eq!(url_decoded(None, &text), want);
    }
}

#[test]
fn hexadecimal_has_two_digits_a_byte_and_no_spaces() {
    assert_eq!(hex_decoded(None, "4a4B"), Some("JK".to_owned()));
    for text in ["4", "4a4", "0x4a", "4a 4b", "4g"] {
        assert_eq!(hex_decoded(None, text), None, "{text}");
    }
}
