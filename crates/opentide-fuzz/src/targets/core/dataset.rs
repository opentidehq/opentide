//! `dataset`: the container of the embedded datasets (`opentide_dataset`), on blobs it did not
//! write. A compiled-in blob is checked by the build script that writes it, so no other target
//! hands the decoder a broken one: its header reader, the error of each field and the length it
//! takes on trust are reached here only (#4123: the fuzz reach of `opentide-dataset` fell below
//! its floor once #4137 brought these lines out of `verus!`).
//!
//! | Byte % 2 | Mode |
//! |---|---|
//! | 0 | the rest is a blob, as it comes |
//! | 1 | a kind bit, a length (four bytes, little endian), then the rest is a frame: the blob is [`header_bytes`] of the two in front of it |
//!
//! Oracles: the header reads as the container's layout says (the reference reader below, written
//! from the layout and not from the decoder); a header the build writes reads back as the kind
//! and the length it was written with; a blob of one kind asked for as the other is `WrongKind`;
//! what decodes has the header's length; and nothing panics.

use arbitrary::{Result, Unstructured};
use opentide_dataset::{
    DatasetError, HEADER_LEN, Kind, MAGIC, VERSION, decode, header_bytes, raw_len, text, value,
};

use crate::input::rest;

/// The most a blob's header may claim for the target to inflate it. The header's length is taken
/// on trust (the build writes it): a few kilobytes of zstd blocks of one repeated byte under a
/// 4 GiB length decode to hundreds of megabytes, past the run's time and memory limits, with the
/// decoder doing what it should. Past this, only the header, `raw_len` and `WrongKind` are checked.
const INFLATE_AT_MOST: usize = 1 << 20;

pub fn dataset(u: &mut Unstructured<'_>) -> Result<()> {
    if u.arbitrary::<u8>()? % 2 == 0 {
        check(rest(u));
    } else {
        let kind = if u.arbitrary::<bool>()? {
            Kind::Postcard
        } else {
            Kind::Text
        };
        let len = u32::from_le_bytes(u.arbitrary()?);
        let mut blob = header_bytes(kind, len).to_vec();
        blob.extend_from_slice(rest(u));
        // The build's header reads back as what it was written with (the proof's
        // `lemma_header_round_trip`, held here on the code a normal build runs).
        assert_eq!(reference(&blob), Ok((kind, len as usize)), "{blob:?}");
        check(&blob);
    }
    Ok(())
}

/// The header of `blob` as the layout reads: the magic, the version, the kind's byte (0 text,
/// 1 postcard), then the raw length in four bytes, little endian.
fn reference(blob: &[u8]) -> std::result::Result<(Kind, usize), DatasetError> {
    let Some(head) = blob.get(..HEADER_LEN) else {
        return Err(DatasetError::NotABlob);
    };
    if head[..3] != MAGIC {
        return Err(DatasetError::NotABlob);
    }
    if head[3] != VERSION {
        return Err(DatasetError::Version(head[3]));
    }
    let kind = match head[4] {
        0 => Kind::Text,
        1 => Kind::Postcard,
        other => return Err(DatasetError::UnknownKind(other)),
    };
    let len = u32::from_le_bytes([head[5], head[6], head[7], head[8]]);
    Ok((kind, len as usize))
}

/// Every reader on `blob`, against the reference reader.
fn check(blob: &[u8]) {
    let header = reference(blob);
    assert_eq!(
        raw_len(blob),
        header.clone().map(|(_, len)| len),
        "{blob:?}"
    );
    let inflate = matches!(header, Ok((_, len)) if len <= INFLATE_AT_MOST);
    for wanted in [Kind::Text, Kind::Postcard] {
        if !inflate && matches!(header, Ok((found, _)) if found == wanted) {
            continue;
        }
        let decoded = decode(blob, wanted);
        match &header {
            Err(error) => assert_eq!(decoded.as_ref().err(), Some(error), "{blob:?}"),
            Ok((found, _)) if *found != wanted => assert_eq!(
                decoded,
                Err(DatasetError::WrongKind {
                    wanted,
                    found: *found
                }),
                "{blob:?}"
            ),
            Ok((_, len)) => {
                if let Ok(out) = &decoded {
                    assert_eq!(out.len(), *len, "{blob:?}");
                }
                assert!(
                    !matches!(
                        decoded,
                        Err(DatasetError::NotABlob
                            | DatasetError::Version(_)
                            | DatasetError::UnknownKind(_)
                            | DatasetError::WrongKind { .. })
                    ),
                    "a header that reads failed as one that does not: {decoded:?}"
                );
            }
        }
    }
    if !inflate && header.is_ok() {
        return;
    }
    // The two typed readers: text is the decoded bytes when they are UTF-8, a value never panics.
    match (text(blob), decode(blob, Kind::Text)) {
        (Ok(read), Ok(bytes)) => assert_eq!(read.as_bytes(), bytes.as_slice()),
        (Err(DatasetError::Utf8), Ok(bytes)) => assert!(std::str::from_utf8(&bytes).is_err()),
        (Err(error), Err(same)) => assert_eq!(error, same),
        (read, bytes) => panic!("text {read:?} against decode {bytes:?}"),
    }
    let _ = value::<Vec<String>>(blob);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A zstd frame of one raw block holding `bytes` (fewer than 256): the single-segment header
    /// with a one-byte content size, then the last block's header and the bytes.
    fn frame(bytes: &[u8]) -> Vec<u8> {
        let n = u32::try_from(bytes.len()).unwrap();
        let block = 1 | (n << 3);
        let mut out = vec![0x28, 0xb5, 0x2f, 0xfd, 0x20, n as u8];
        out.extend_from_slice(&block.to_le_bytes()[..3]);
        out.extend_from_slice(bytes);
        out
    }

    fn run(bytes: &[u8]) {
        dataset(&mut Unstructured::new(bytes)).unwrap();
    }

    #[test]
    fn a_whole_text_blob_decodes_to_its_text() {
        let mut blob = header_bytes(Kind::Text, 5).to_vec();
        blob.extend(frame(b"hello"));
        assert_eq!(text(&blob).unwrap(), "hello");
        run(&[0].iter().chain(&blob).copied().collect::<Vec<_>>());
        let mut crafted = vec![1, 0, 5, 0, 0, 0];
        crafted.extend(frame(b"hello"));
        run(&crafted);
    }

    #[test]
    fn every_header_fault_is_its_error() {
        for (blob, error) in [
            (b"OT".to_vec(), DatasetError::NotABlob),
            (
                b"OTX\x01\x00\x00\x00\x00\x00".to_vec(),
                DatasetError::NotABlob,
            ),
            (
                b"OTD\x02\x00\x00\x00\x00\x00".to_vec(),
                DatasetError::Version(2),
            ),
            (
                b"OTD\x01\x07\x00\x00\x00\x00".to_vec(),
                DatasetError::UnknownKind(7),
            ),
        ] {
            assert_eq!(reference(&blob), Err(error.clone()));
            assert_eq!(raw_len(&blob), Err(error));
            run(&[0].iter().chain(&blob).copied().collect::<Vec<_>>());
        }
    }

    #[test]
    fn a_length_the_frame_does_not_have_and_a_broken_frame_are_errors() {
        let mut short = header_bytes(Kind::Text, 9).to_vec();
        short.extend(frame(b"hello"));
        assert_eq!(
            decode(&short, Kind::Text),
            Err(DatasetError::Length {
                expected: 9,
                actual: 5
            })
        );
        let mut broken = header_bytes(Kind::Postcard, 5).to_vec();
        broken.extend_from_slice(b"not zstd");
        assert!(matches!(
            decode(&broken, Kind::Postcard),
            Err(DatasetError::Frame(_))
        ));
        run(&[0].iter().chain(&short).copied().collect::<Vec<_>>());
        run(&[0].iter().chain(&broken).copied().collect::<Vec<_>>());
    }
}
