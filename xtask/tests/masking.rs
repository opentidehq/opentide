//! Every place that hides a secret from what it writes masks it with the
//! proved kernel, `opentide_core::mask::mask_secrets` (#2632), never with
//! `str::replace` over the secrets in turn: that leaves the part of one that
//! an occurrence of another overlapped (#2932, #2933). This test fails on a
//! `.replace(…)` or `.replacen(…)` call in the sources of `crates/*/src` and
//! `bindings/*/src` (their own test modules included) whose arguments name a
//! mask: an identifier holding `REDACT` (`REDACTED`, `REDACTION_MARKER`) or
//! the `"***"` literal. Line comments are left out, so a comment may still
//! say what the code no longer does.

use std::error::Error;
use std::path::PathBuf;

type TestResult = Result<(), Box<dyn Error>>;

fn root() -> PathBuf {
    PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
}

/// `source` with each line comment (`//` to the end of the line, outside a
/// string literal) blanked, so the scan reads code only.
fn without_line_comments(source: &str) -> String {
    let mut out = String::with_capacity(source.len());
    for line in source.lines() {
        let mut in_string = false;
        let mut escaped = false;
        let mut cut = line.len();
        let bytes = line.as_bytes();
        for (at, &byte) in bytes.iter().enumerate() {
            if in_string {
                match byte {
                    _ if escaped => escaped = false,
                    b'\\' => escaped = true,
                    b'"' => in_string = false,
                    _ => {}
                }
            } else if byte == b'"' {
                in_string = true;
            } else if byte == b'/' && bytes.get(at + 1) == Some(&b'/') {
                cut = at;
                break;
            }
        }
        out.push_str(line.get(..cut).unwrap_or(line));
        out.push('\n');
    }
    out
}

/// The 1-based lines of `source` where a `.replace(` or `.replacen(` call
/// names a mask in its arguments.
fn sequential_masks(source: &str) -> Vec<usize> {
    let code = without_line_comments(source);
    let mut lines = Vec::new();
    for call in [".replace(", ".replacen("] {
        let mut from = 0;
        while let Some(found) = code.get(from..).and_then(|rest| rest.find(call)) {
            let open = from + found + call.len();
            // The arguments: up to the parenthesis that closes the call.
            let mut depth = 1_usize;
            let mut end = open;
            for (at, ch) in code.get(open..).unwrap_or("").char_indices() {
                match ch {
                    '(' => depth += 1,
                    ')' => depth -= 1,
                    _ => {}
                }
                if depth == 0 {
                    end = open + at;
                    break;
                }
            }
            let arguments = code.get(open..end).unwrap_or("");
            if arguments.contains("REDACT") || arguments.contains("\"***\"") {
                lines.push(code.get(..open).unwrap_or("").lines().count());
            }
            from = open;
        }
    }
    lines.sort_unstable();
    lines
}

#[test]
fn no_source_masks_a_secret_with_a_sequential_replace() -> TestResult {
    let sources = xtask::toml_values::read_sources(&root())?;
    assert!(sources.len() > 100, "{} source files", sources.len());
    let mut hits = Vec::new();
    for (path, text) in &sources {
        for line in sequential_masks(text) {
            hits.push(format!("{path}:{line}"));
        }
    }
    assert!(
        hits.is_empty(),
        "mask secrets with opentide_core::mask::mask_secrets, in one call over \
         every secret, not with str::replace in turn (#2932):\n{}",
        hits.join("\n")
    );
    Ok(())
}

#[test]
fn the_scan_finds_a_sequential_replace_in_every_shape() {
    assert_eq!(
        sequential_masks("out = out.replace(&value, REDACTED);"),
        [1]
    );
    assert_eq!(
        sequential_masks("let a = 1;\n.fold(t, |t, s| t.replace(s, \"***\"))"),
        [2]
    );
    // rustfmt's shape for a long call: the mask on a line of its own.
    assert_eq!(
        sequential_masks(
            "x\n    .replace(\n        token.expose(),\n        REDACTION_MARKER,\n    )"
        ),
        [2]
    );
    assert_eq!(sequential_masks("t.replacen(f(a), REDACTED, 1)"), [1]);
}

#[test]
fn the_scan_leaves_other_replaces_and_comments_alone() {
    assert!(sequential_masks("t.replace('+', \"%20\")").is_empty());
    assert!(sequential_masks("t.replace(\"**\", \"*\")").is_empty());
    assert!(sequential_masks("// once: out.replace(&value, REDACTED)").is_empty());
    assert!(sequential_masks("mask_secrets(text, &secrets, REDACTED)").is_empty());
    // A mask after the call, not in it.
    assert!(sequential_masks("t.replace(a, b); f(REDACTED)").is_empty());
    // A `//` inside a string is no comment.
    assert_eq!(sequential_masks("t.replace(\"//\", REDACTED)"), [1]);
}
