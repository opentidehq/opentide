//! The `unsafe_code` half of `cargo xtask verify-scope` (ADR 0021).
//!
//! `unsafe_code` is `forbid` in the workspace, and `crates/opentide-spec` alone copies the lint
//! table with `deny`, for one reason: Verus's `assume_specification` is an `unsafe fn` in a proof
//! run (a normal build erases it), and `forbid` cannot be allowed even there. That relaxes the
//! lint for one crate to make room for one module, so this gate holds the room to that module:
//!
//! - **One module may allow it.** `crates/opentide-spec/src/std_specs.rs` carries
//!   `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]`. An `allow`, `expect` or `warn` of
//!   `unsafe_code` anywhere else (outside the two crates that write `unsafe`) fails, whatever
//!   it sits in: `src/`, `tests/`, `benches/`, `examples/` or `build.rs`. The module itself
//!   fails when it lacks the attribute, or when the lint is allowed in any other form: an
//!   `allow` outside `cfg_attr(verus_keep_ghost, ..)`, under another condition, or beside
//!   another attribute (the whole attribute that holds the lint must be the one above).
//! - **No `unsafe` in a normal build.** The `unsafe` keyword in code (comments and strings left
//!   out) fails in every crate but the two that copy the lint table to write it
//!   ([`UNSAFE_PACKAGES`]; `opentide-spec` copies it too, but writes none), whose sites
//!   `docs/internal/unsafe.md` lists.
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

/// The package that holds [`SPECS_MODULE`]: it copies the workspace's lint table with
/// `unsafe_code = "deny"`, and writes no `unsafe`.
pub const SPECS_PACKAGE: &str = "opentide-spec";

/// The packages that copy the workspace's lint table to write `unsafe` (or have it written by
/// their macros). With [`SPECS_PACKAGE`] they are `xtask/tests/lint_policy.rs`'s `UNSAFE_CRATES`,
/// and a test there holds the two lists equal.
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
        } else if c == 'r'
            && let Some((hashes, body)) = raw_start(&chars, i)
        {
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

/// The attribute (`#[..]` or `#![..]`) that holds byte `at`, with its whitespace removed.
fn attribute_at(code: &str, at: usize) -> Option<String> {
    let bytes = code.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            let mut j = i + 1;
            while bytes
                .get(j)
                .is_some_and(|b| *b == b'!' || b.is_ascii_whitespace())
            {
                j += 1;
            }
            if bytes.get(j) == Some(&b'[') {
                let mut depth = 0usize;
                let mut end = j;
                while end < bytes.len() {
                    match bytes[end] {
                        b'[' => depth += 1,
                        b']' => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    end += 1;
                }
                if (i..=end).contains(&at) {
                    return code
                        .get(i..=end)
                        .map(|text| text.replace(char::is_whitespace, ""));
                }
                i = end;
            }
        }
        i += 1;
    }
    None
}

/// Whether the lint named at `at` sits in exactly [`SPECS_ALLOW`]: the attribute that holds it
/// is that attribute, so the `allow` is inside the one `cfg_attr(verus_keep_ghost, ..)`.
fn is_specs_allow(code: &str, at: usize) -> bool {
    attribute_at(code, at).is_some_and(|attribute| attribute == SPECS_ALLOW.replace(' ', ""))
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
        } else if level != "allow" || !is_specs_allow(&code, at) {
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

/// Reads every `.rs` file of each workspace package (`src/`, `tests/`, `benches/`, `examples/`
/// and `build.rs`), with whether the package may write `unsafe`.
pub fn read_all(root: &Path, packages: &[Package]) -> Result<Vec<(File, bool)>> {
    let mut files = Vec::new();
    for package in packages {
        let mut paths = Vec::new();
        let dir = package.src.strip_suffix("/src").unwrap_or(&package.src);
        for part in ["src", "tests", "benches", "examples"] {
            collect(root, &format!("{dir}/{part}"), &mut paths)?;
        }
        let build = format!("{dir}/build.rs");
        if root.join(&build).is_file() {
            paths.push(build);
        }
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

    /// Each kind of comment, string and character literal is blanked to its end, space for
    /// character (newlines kept), and the code after it is kept as it is.
    #[test]
    fn each_literal_and_comment_is_blanked_to_its_end() {
        for (text, code) in [
            ("a // x\nb", "a     \nb"),
            ("a /* x /* y */ z\n */ b", "a               \n    b"),
            ("a /*/ b */ c", "a          c"),
            ("a / b * c", "a / b * c"),
            ("x*y", "x*y"),
            ("a \"x\\\"y\" b", "a        b"),
            ("a \"x\ny\" b", "a   \n   b"),
            ("a r\"x\\\" b", "a       b"),
            ("a r#\"x\"y\"# b", "a          b"),
            ("a r##\"x\"#y\"## b", "a             b"),
            ("a br\"x\" b", "a b     b"),
            ("a r#x b", "a r#x b"),
            ("'a' b", "    b"),
            ("a '\\n' b", "a      b"),
            ("a '\\'' b", "a      b"),
            ("a 'b c'", "a 'b c'"),
            ("a: &'b T", "a: &'b T"),
            ("''", "''"),
        ] {
            assert_eq!(code_only(text), code, "{text:?}");
            assert_eq!(code_only(text).chars().count(), text.chars().count());
        }
    }

    /// A comment, a string or a literal the text ends inside is blanked to the end.
    #[test]
    fn a_literal_or_comment_left_open_is_blanked_to_the_end() {
        for (text, code) in [
            ("a // x", "a     "),
            ("a /* x", "a     "),
            ("a /* x *", "a       "),
            ("a \"x", "a   "),
            ("a \"x\\", "a    "),
            ("a r#\"x\"", "a      "),
            ("a r\"x", "a    "),
            ("a '\\", "a   "),
            ("a '\\n", "a    "),
        ] {
            assert_eq!(code_only(text), code, "{text:?}");
        }
    }

    #[test]
    fn a_quote_in_a_character_literal_opens_no_string() {
        assert_eq!(code_only("ab '\"' d"), "ab     d");
        assert_eq!(bad("fn f() { let q = '\"'; unsafe { g() } }\n").len(), 1);
    }

    #[test]
    fn a_folder_that_cannot_be_listed_is_an_error_and_a_missing_one_holds_nothing() {
        let root = std::env::temp_dir().join(format!("unsafe-gate-list-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("p")).unwrap();
        let package = || Package {
            name: "p".to_owned(),
            src: "p/src".to_owned(),
        };
        assert!(read_all(&root, &[package()]).unwrap().is_empty());
        // The file is `src` itself: Windows says of a folder below a file that it is not there.
        std::fs::write(root.join("p/src"), "").unwrap();
        let error = read_all(&root, &[package()]).unwrap_err();
        assert_eq!(error.to_string(), "read p/src");
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_problem_names_the_line_it_is_on() {
        assert_eq!(
            bad("fn f() {}\n\nfn g() { unsafe { h() } }\n"),
            [
                "crates/x/src/lib.rs:3: `unsafe`: no crate but the fuzzing engine and the Node \
              binding holds any (docs/internal/unsafe.md)"
            ]
        );
        assert!(bad("#[allow(unsafe_code)]\n")[0].starts_with("crates/x/src/lib.rs:1: "));
    }

    #[test]
    fn the_specs_attribute_is_read_however_it_is_spaced() {
        for attribute in [
            SPECS_ALLOW.to_string(),
            SPECS_ALLOW.replacen("#![", "#! [", 1),
            SPECS_ALLOW.replacen("#![", "# ![", 1),
            SPECS_ALLOW.replacen("#![", "#!\n[", 1),
        ] {
            assert_eq!(
                check_file(SPECS_MODULE, &attribute, true, false),
                Vec::<String>::new(),
                "{attribute:?}"
            );
        }
    }

    /// An `allow` that no attribute holds, or one left open, is not the one the module may
    /// carry.
    #[test]
    fn an_allow_that_no_whole_attribute_holds_is_reported() {
        for text in [
            format!("{SPECS_ALLOW}\nm!(allow(unsafe_code));\n"),
            format!("{SPECS_ALLOW}\n#![allow(unsafe_code)\n"),
        ] {
            let problems = check_file(SPECS_MODULE, &text, true, false);
            assert_eq!(problems.len(), 1, "{problems:?}");
            assert!(
                problems[0].starts_with(&format!("{SPECS_MODULE}:2: ")),
                "{problems:?}"
            );
        }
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

    /// The `allow` must sit in the same parentheses as `verus_keep_ghost`: a `cfg_attr` that
    /// closed before it, or another condition, or another item in the attribute, does not count.
    #[test]
    fn the_allow_must_be_inside_the_one_cfg_attr() {
        let lead = format!("{SPECS_ALLOW}\n");
        for text in [
            "#![cfg_attr(feature = \"x\", derive(Debug))]\n#![allow(unsafe_code)]\n",
            "#![cfg_attr(verus_keep_ghost, feature(x))]\n#![allow(unsafe_code)]\n",
            "#![cfg_attr(not(verus_keep_ghost), allow(unsafe_code))]\n",
            "#![cfg_attr(any(verus_keep_ghost, unix), allow(unsafe_code))]\n",
            "#![cfg_attr(verus_keep_ghost, allow(unsafe_code), allow(dead_code))]\n",
            "#![cfg_attr(verus_keep_ghost, expect(unsafe_code))]\n",
            "#[cfg_attr(verus_keep_ghost, allow(unsafe_code))]\nfn f() {}\n",
        ] {
            let found = check_file(SPECS_MODULE, &format!("{lead}{text}"), true, false);
            assert_eq!(found.len(), 1, "{text}: {found:?}");
        }
        let spaced = "#![cfg_attr(\n    verus_keep_ghost,\n    allow(unsafe_code)\n)]\n";
        assert_eq!(
            check_file(SPECS_MODULE, spaced, true, false),
            Vec::<String>::new()
        );
    }

    /// A file of `tests/`, `benches/`, `examples/` or a `build.rs` is read like one of `src/`.
    #[test]
    fn every_target_of_a_package_is_read() {
        let root = std::env::temp_dir().join(format!("unsafe-gate-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (file, text) in [
            ("p/src/lib.rs", "pub fn f() {}\n"),
            ("p/tests/t.rs", "#![allow(unsafe_code)]\n"),
            ("p/benches/b.rs", "fn b() { unsafe { g() } }\n"),
            (
                "p/examples/e.rs",
                "#[expect(unsafe_code, reason = \"x\")]\nfn e() {}\n",
            ),
            ("p/build.rs", "fn main() { unsafe { g() } }\n"),
            // Not Rust: never read.
            ("p/src/notes.md", "unsafe { g() }\n"),
            ("p/src/rs", "unsafe { g() }\n"),
        ] {
            let path = root.join(file);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let package = Package {
            name: "p".to_owned(),
            src: "p/src".to_owned(),
        };
        let files = read_all(&root, &[package]).unwrap();
        let paths: Vec<&str> = files.iter().map(|((path, _), _)| path.as_str()).collect();
        assert_eq!(
            paths,
            [
                "p/benches/b.rs",
                "p/build.rs",
                "p/examples/e.rs",
                "p/src/lib.rs",
                "p/tests/t.rs"
            ]
        );
        let problems: usize = files
            .iter()
            .map(|((path, text), ok)| check_file(path, text, false, *ok).len())
            .sum();
        assert_eq!(problems, 4);
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn a_missing_specs_module_fails() {
        assert_eq!(check(&[]).len(), 1);
        let files = [((SPECS_MODULE.to_owned(), format!("{SPECS_ALLOW}\n")), false)];
        assert_eq!(check(&files), Vec::<String>::new());
    }
}
