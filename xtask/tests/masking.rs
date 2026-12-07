//! Every place that hides a secret from what it writes masks it with the
//! proved kernel, `opentide_core::mask::mask_secrets` (#2632), never with
//! `str::replace` over the secrets in turn: that leaves the part of one that
//! an occurrence of another overlapped (#2932, #2933). This test fails on a
//! `replace` or `replacen` call (`.replace(…)`, `str::replace(…)`,
//! `String::replace(…)`) in the sources of `crates/*/src` and
//! `bindings/*/src` (their own test modules included) whose replacement names
//! a mask: an identifier holding `REDACT` (`REDACTED`, `REDACTION_MARKER`), a
//! string literal holding a run of two or more `*`, or `[redacted]` or
//! `<redacted>` in any case. Line comments are left out, so a comment may
//! still say what the code no longer does. The `wiring` CI job runs it on any
//! `.rs` change (#3074): xtask does not depend on every crate.
//!
//! shortcut: the scan is lexical. A character literal `'"'` is read as a
//! string's opening quote, and a mask held in an identifier without `REDACT`
//! (`MASK`, a `mask` parameter) is not seen; move to a parsed view (`syn`)
//! if such a site turns up.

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

/// The arguments of the call whose `(` ends just before `code`: split at
/// the commas outside parentheses, brackets, braces and string literals, up
/// to the `)` that closes the call.
fn arguments(code: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0;
    let mut in_string = false;
    let mut escaped = false;
    for (at, ch) in code.char_indices() {
        if in_string {
            match ch {
                _ if escaped => escaped = false,
                '\\' => escaped = true,
                '"' => in_string = false,
                _ => {}
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' if depth == 0 => {
                parts.push(code.get(start..at).unwrap_or(""));
                return parts;
            }
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(code.get(start..at).unwrap_or(""));
                start = at + 1;
            }
            _ => {}
        }
    }
    parts
}

/// The string literals of `code`, their contents as written.
fn literals(code: &str) -> Vec<&str> {
    let mut found = Vec::new();
    let mut open: Option<usize> = None;
    let mut escaped = false;
    for (at, ch) in code.char_indices() {
        match open {
            Some(_) if escaped => escaped = false,
            Some(_) if ch == '\\' => escaped = true,
            Some(from) if ch == '"' => {
                found.push(code.get(from..at).unwrap_or(""));
                open = None;
            }
            Some(_) => {}
            None if ch == '"' => open = Some(at + 1),
            None => {}
        }
    }
    found
}

/// Whether `argument`, a replacement, is a mask.
fn is_mask(argument: &str) -> bool {
    argument.contains("REDACT")
        || literals(argument).iter().any(|text| {
            let lower = text.to_ascii_lowercase();
            text.contains("**") || lower.contains("[redacted]") || lower.contains("<redacted>")
        })
}

/// The 1-based lines of `source` where a `replace` or `replacen` call masks
/// with its replacement: the second argument of a method call, the third of
/// `str::replace(text, from, to)`.
fn sequential_masks(source: &str) -> Vec<usize> {
    let code = without_line_comments(source);
    let mut lines = Vec::new();
    let calls = [
        (".replace(", 1),
        (".replacen(", 1),
        ("str::replace(", 2),
        ("str::replacen(", 2),
        ("String::replace(", 2),
        ("String::replacen(", 2),
    ];
    for (call, to) in calls {
        let mut from = 0;
        while let Some(found) = code.get(from..).and_then(|rest| rest.find(call)) {
            let open = from + found + call.len();
            let replacement = arguments(code.get(open..).unwrap_or("")).get(to).copied();
            if replacement.is_some_and(is_mask) {
                lines.push(code.get(..open).unwrap_or("").lines().count());
            }
            from = open;
        }
    }
    lines.sort_unstable();
    lines.dedup();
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
    assert_eq!(sequential_masks("t.replacen(f(a, b), REDACTED, 1)"), [1]);
    // A call through the type, and other spellings of a mask.
    assert_eq!(sequential_masks("str::replace(t, s, \"***\")"), [1]);
    assert_eq!(
        sequential_masks("String::replacen(&t, s, \"****\", 1)"),
        [1]
    );
    assert_eq!(sequential_masks("t.replace(s, \"**\")"), [1]);
    assert_eq!(sequential_masks("t.replace(s, \"[redacted]\")"), [1]);
    assert_eq!(sequential_masks("t.replace(s, \"<Redacted>\")"), [1]);
    // A `)` or a `,` inside a string literal does not end the arguments.
    assert_eq!(sequential_masks("t.replace(\"),\", REDACTED)"), [1]);
    // A `//` inside a string is no comment.
    assert_eq!(sequential_masks("t.replace(\"//\", REDACTED)"), [1]);
}

#[test]
fn the_scan_leaves_other_replaces_and_comments_alone() {
    assert!(sequential_masks("t.replace('+', \"%20\")").is_empty());
    assert!(sequential_masks("t.replace(\"**\", \"\")").is_empty());
    assert!(sequential_masks("t.replace(\"**\", \"*\")").is_empty());
    // Un-masking: the mask is what is replaced, not the replacement.
    assert!(sequential_masks("t.replace(REDACTED, \"\")").is_empty());
    assert!(sequential_masks("// once: out.replace(&value, REDACTED)").is_empty());
    assert!(sequential_masks("mask_secrets(text, &secrets, REDACTED)").is_empty());
    assert!(sequential_masks("std::mem::replace(&mut **a, Re::Empty)").is_empty());
    assert!(sequential_masks("t.replace(\"redacted\", \"x\")").is_empty());
    // A mask after the call, not in it.
    assert!(sequential_masks("t.replace(a, b); f(REDACTED)").is_empty());
}
