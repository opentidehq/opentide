//! The library's entry points fail with `std::io::Error` (#1950), not an
//! `anyhow::Error`: a host that serves a client over its own streams can
//! match the error's kind, and its text is the transport's own.

use std::io::{self, BufRead, Read};

/// A client stream that fails the first time it is read.
struct Broken;

impl Read for Broken {
    fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
        Err(io::Error::new(io::ErrorKind::BrokenPipe, "stdin went away"))
    }
}

impl BufRead for Broken {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        Err(io::Error::new(io::ErrorKind::BrokenPipe, "stdin went away"))
    }

    fn consume(&mut self, _amount: usize) {}
}

#[test]
fn a_stream_that_fails_is_the_io_error_it_raised() {
    let mut output = Vec::new();
    let error: io::Error = opentide_lsp::serve(Broken, &mut output).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
    assert_eq!(error.to_string(), "stdin went away");
}

#[test]
fn the_status_form_fails_the_same_way() {
    let mut output = Vec::new();
    let error: io::Error = opentide_lsp::serve_with_status(Broken, &mut output).unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
}
