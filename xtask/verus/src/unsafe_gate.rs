//! The `unsafe_code` half of `cargo xtask verify-scope` (ADR 0021).
//!
//! The workspace's `unsafe_code` is `deny`, not `forbid`, for one reason: Verus's
//! `assume_specification` is an `unsafe fn` in a proof run (a normal build erases it), and
//! `forbid` cannot be allowed even there. That relaxes a lint for the whole workspace to make room
//! for one module, so this gate holds the room to that module:
//!
//! - **One module may allow it.** `crates/opentide-spec/src/std_specs.rs` carries
//!   `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]`. An `allow`, `expect` or `warn` of
//!   `unsafe_code` anywhere else in a workspace crate's `src/` fails, and so does the module
//!   itself when it lacks the attribute, or allows the lint in a normal build (`allow` outside
//!   `cfg_attr(verus_keep_ghost, ..)`).
//! - **No `unsafe` in a normal build.** The `unsafe` keyword in code (comments and strings left
//!   out) fails in every crate but the two that copy the lint table for it
//!   (`xtask/tests/lint_policy.rs`'s `UNSAFE_CRATES`, whose sites `docs/internal/unsafe.md`
//!   lists).
//!
//! A grep-level reading, not a parse: the sources of a crate are scanned as text with the
//! contents of comments, strings and character literals blanked, so what is left is code.

use crate::scope::Package;
use anyhow::{Context, Result};
use std::path::Path;

/// The one module that holds `assume_specification`s, from the workspace root.
pub const SPECS_MODULE: &str = "crates/opentide-spec/src/std_specs.rs";

/// The attribute that module must carry, as it is written (whitespace aside).
pub const SPECS_ALLOW: &str = "#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]";

/// The packages that copy the workspace's lint table to write `unsafe` (or have it written by
/// their macros): the same two as `xtask/tests/lint_policy.rs`'s `UNSAFE_CRATES`.
pub const UNSAFE_PACKAGES: &[&str] = &["opentide-node", "opentide-fuzz-engine"];

/// A source file: its path from the root and its text.
pub type File = (String, String);

/// `text` with the contents of comments, string literals and character literals replaced by
/// spaces (newlines kept), so that only code is left to search.
#[must_use]
pub fn code_only(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let at = |i: usize| chars.get(i).copied().unwrap_or('\0');
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '/' && at(i + 1) == '/' {
            while i < chars.len() && chars[i] != '\n' {
                out.push(' ');
                i += 1;
            }
        } else if c == '/' && at(i + 1) == '*' {
            let mut depth = 0;
            while i < chars.len() {
                if chars[i] == '/' && at(i + 1) == '*' {
                    depth += 1;
                    out.push_str("  ");
                    i += 2;
                } else if chars[i] == '*' && at(i + 1) == '/' {
                    depth -= 1;
                    out.push_str("  ");
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
        } else if c == 'r' && matches!(at(i + 1), '"' | '#') && raw_start(&chars, i).is_some() {
            let (hashes, body) = raw_start(&chars, i).unwrap_or((0, i + 1));
            out.extend(std::iter::repeat_n(' ', body - i));
            i = body;
            while i < chars.len() {
                if chars[i] == '"' && (0..hashes).all(|k| at(i + 1 + k) == '#') {
                    out.extend(std::iter::repeat_n(' ', 1 + hashes));
                    i += 1 + hashes;
                    break;
                }
                out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                i += 1;
            }
        } else if c == '"' {
            out.push(' ');
            i += 1;
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    out.push(' ');
                    i += 1;
                }
                if i < chars.len() {
                    out.push(if chars[i] == '\n' { '\n' } else { ' ' });
                    i += 1;
                }
            }
            if i < chars.len() {
                out.push(' ');
                i += 1;
            }
        } else if c == '\'' && is_char_literal(&chars, i) {
            out.push(' ');
            i += 1;
            while i < chars.len() && chars[i] != '\'' {
                if chars[i] == '\\' {
                    out.push(' ');
                    i += 1;
                }
                if i < chars.len() {
                    out.push(' ');
                    i += 1;
                }
            }
            if i < chars.len() {
                out.push(' ');
                i += 1;
            }
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

/// For a raw string starting at `chars[i] == 'r'`: its number of `#`s and the index just past
/// its opening quote.
fn raw_start(chars: &[char], i: usize) -> Option<(usize, usize)> {
    let mut j = i + 1;
    while chars.get(j) == Some(&'#') {
        j += 1;
    }
    (chars.get(j) == Some(&'"')).then_some((j - i - 1, j + 1))
}

/// Whether the `'` at `chars[i]` opens a character literal (`'a'`, `'\n'`), not a lifetime.
fn is_char_literal(chars: &[char], i: usize) -> bool {
    match (chars.get(i + 1), chars.get(i + 2)) {
        (Some('\\'), _) => true,
        (Some(c), Some('\'')) => *c != '\'',
        _ => false,
    }
}

/// `text` before byte `at` (empty off a char boundary: `at` comes from a match, so it is on one).
fn head(text: &str, at: usize) -> &str {
    text.get(..at).unwrap_or("")
}

/// `text` from byte `at`.
fn tail(text: &str, at: usize) -> &str {
    text.get(at..).unwrap_or("")
}

/// Whether `c` can be part of an identifier.
fn ident(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

/// The byte offsets where the word `word` stands in `code`.
fn words(code: &str, word: &str) -> Vec<usize> {
    code.match_indices(word)
        .map(|(at, _)| at)
        .filter(|&at| {
            !head(code, at).chars().next_back().is_some_and(ident)
                && !tail(code, at + word.len())
                    .chars()
                    .next()
                    .is_some_and(ident)
        })
        .collect()
}

/// The line (from 1) of a byte offset.
fn line_of(text: &str, at: usize) -> usize {
    head(text, at).matches('\n').count() + 1
}

/// The lint level that governs the `unsafe_code` named at `at`: the nearest `allow`, `expect`,
/// `warn`, `deny` or `forbid` attribute before it.
fn level_at(code: &str, at: usize) -> &'static str {
    let before = head(code, at);
    ["allow", "expect", "warn", "deny", "forbid"]
        .into_iter()
        .filter_map(|level| {
            words(before, level)
                .into_iter()
                .filter(|&w| tail(before, w + level.len()).trim_start().starts_with('('))
                .max()
                .map(|w| (w, level))
        })
        .max()
        .map_or("", |(_, level)| level)
}

/// Whether the lint named at `at` sits inside `cfg_attr(verus_keep_ghost, ..)`.
fn under_verus_keep_ghost(code: &str, at: usize) -> bool {
    let before = head(code, at);
    before.rfind("cfg_attr").is_some_and(|c| {
        tail(before, c)
            .replace(char::is_whitespace, "")
            .starts_with("cfg_attr(verus_keep_ghost,")
    })
}

/// What is wrong with one file's use of `unsafe_code` and `unsafe`.
///
/// `specs` says the file is [`SPECS_MODULE`]; `unsafe_ok` that its crate may write `unsafe`.
#[must_use]
pub fn check_file(path: &str, text: &str, specs: bool, unsafe_ok: bool) -> Vec<String> {
    let code = code_only(text);
    let mut problems = Vec::new();
    for at in words(&code, "unsafe_code") {
        let level = level_at(&code, at);
        if matches!(level, "" | "deny" | "forbid") {
            continue;
        }
        let line = line_of(&code, at);
        if unsafe_ok {
            continue;
        }
        if !specs {
            problems.push(format!(
                "{path}:{line}: `{level}(unsafe_code)`: the workspace denies `unsafe_code`, and \
                 only {SPECS_MODULE} allows it (for a proof run: ADR 0021); write the Verus \
                 specification there, or fix the code"
            ));
        } else if level != "allow" || !under_verus_keep_ghost(&code, at) {
            problems.push(format!(
                "{path}:{line}: {SPECS_MODULE} may allow `unsafe_code` only as `{SPECS_ALLOW}`, \
                 so a normal build keeps the lint"
            ));
        }
    }
    if specs
        && !code
            .replace(char::is_whitespace, "")
            .contains(&SPECS_ALLOW.replace(' ', ""))
    {
        problems.push(format!(
            "{path}: the module of `assume_specification`s must start with `{SPECS_ALLOW}`"
        ));
    }
    if !unsafe_ok {
        for at in words(&code, "unsafe") {
            problems.push(format!(
                "{path}:{}: `unsafe`: no crate but the fuzzing engine and the Node binding \
                 holds any (docs/internal/unsafe.md)",
                line_of(&code, at)
            ));
        }
    }
    problems
}

/// Reads every `.rs` file under the `src/` of each workspace package, with whether the package
/// may write `unsafe`.
pub fn read_all(root: &Path, packages: &[Package]) -> Result<Vec<(File, bool)>> {
    let mut files = Vec::new();
    for package in packages {
        let mut paths = Vec::new();
        collect(root, &package.src, &mut paths)?;
        paths.sort();
        let unsafe_ok = UNSAFE_PACKAGES.contains(&package.name.as_str());
        for path in paths {
            let text = std::fs::read_to_string(root.join(&path))
                .with_context(|| format!("read {path}"))?;
            files.push(((path, text), unsafe_ok));
        }
    }
    Ok(files)
}

/// Appends the `.rs` files below `dir` (from the root) to `out`.
fn collect(root: &Path, dir: &str, out: &mut Vec<String>) -> Result<()> {
    let entries = match std::fs::read_dir(root.join(dir)) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => return Err(error).with_context(|| format!("read {dir}")),
    };
    for entry in entries {
        let entry = entry.with_context(|| format!("read {dir}"))?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let path = format!("{dir}/{name}");
        let kind = entry.file_type().with_context(|| path.clone())?;
        if kind.is_dir() {
            collect(root, &path, out)?;
        } else if kind.is_file() && Path::new(&name).extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// Holds every file to the gate; the problems, one line each.
#[must_use]
pub fn check(files: &[(File, bool)]) -> Vec<String> {
    let mut problems = Vec::new();
    let mut found_specs = false;
    for ((path, text), unsafe_ok) in files {
        let specs = path == SPECS_MODULE;
        found_specs |= specs;
        problems.extend(check_file(path, text, specs, *unsafe_ok));
    }
    if !found_specs {
        problems.push(format!(
            "{SPECS_MODULE}: the module of `assume_specification`s is missing"
        ));
    }
    problems
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bad(text: &str) -> Vec<String> {
        check_file("crates/x/src/lib.rs", text, false, false)
    }

    #[test]
    fn code_alone_is_read() {
        let code = code_only(
            "// allow(unsafe_code)\nlet s = \"unsafe\"; /* unsafe */ let c = 'u'; let l: &'a str;",
        );
        assert!(!code.contains("unsafe"), "{code}");
        assert!(code.contains("let l: &'a str;"), "{code}");
        assert!(!code_only("let r = r#\"unsafe \"x\" \"#;").contains("unsafe"));
    }

    #[test]
    fn an_allow_outside_the_specs_module_fails() {
        for text in [
            "#![allow(unsafe_code)]\n",
            "#[expect(unsafe_code, reason = \"x\")]\nfn f() {}\n",
            "#[expect(\n    clippy::x,\n    unsafe_code,\n    reason = \"x\"\n)]\nfn f() {}\n",
            "#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]\n",
            "#[warn(unsafe_code)]\nfn f() {}\n",
        ] {
            assert_eq!(bad(text).len(), 1, "{text}: {:?}", bad(text));
        }
    }

    #[test]
    fn a_tightening_or_a_mention_passes() {
        for text in [
            "#![deny(unsafe_code)]\n",
            "#![forbid(unsafe_code)]\n",
            "// #[allow(unsafe_code)]\nfn f() {}\n",
            "const WHY: &str = \"allow(unsafe_code)\";\n",
        ] {
            assert_eq!(bad(text), Vec::<String>::new(), "{text}");
        }
    }

    #[test]
    fn the_unsafe_keyword_fails_outside_the_two_crates() {
        assert_eq!(bad("fn f() { unsafe { g() } }\n").len(), 1);
        assert_eq!(bad("#[unsafe(no_mangle)]\nfn f() {}\n").len(), 1);
        assert!(
            check_file(
                "crates/e/src/lib.rs",
                "fn f() { unsafe { g() } }",
                false,
                true
            )
            .is_empty()
        );
        assert!(bad("fn unsafe_things() {}\nlet unsafe_code = 1;\n").is_empty());
    }

    #[test]
    fn the_specs_module_allows_it_only_for_a_proof_run() {
        let ok = "//! specs\n#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]\nuse vstd::prelude::*;\n";
        assert_eq!(
            check_file(SPECS_MODULE, ok, true, false),
            Vec::<String>::new()
        );
        let plain = "#![allow(unsafe_code)]\n#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]\n";
        assert_eq!(check_file(SPECS_MODULE, plain, true, false).len(), 1);
        assert_eq!(check_file(SPECS_MODULE, "//! none\n", true, false).len(), 1);
    }

    #[test]
    fn a_missing_specs_module_fails() {
        assert_eq!(check(&[]).len(), 1);
        let files = [((SPECS_MODULE.to_owned(), format!("{SPECS_ALLOW}\n")), false)];
        assert_eq!(check(&files), Vec::<String>::new());
    }
}
